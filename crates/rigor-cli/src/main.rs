//! The `rigor` command line: build / seal / verify / explain / import /
//! export / diff / bench.
//!
//! Exit codes: 0 = success (for verify: a VERIFIED_* verdict), 1 = INVALID,
//! 2 = UNSUPPORTED, 3 = UNKNOWN_RESOURCE, 4 = usage/IO error, 5 = other
//! verdicts / internal errors.

mod json;
mod machine;

use rigor_bridges::{
    diff_bundles, explain, export_bundle_exchange, import_exchange, render_diff, ExplainOpts,
};
use rigor_codec::{decode_bundle, decode_challenge, encode_bundle, encode_challenge, Challenge};
use rigor_runtime::{verify_bundle, Receipt, VerifyCache, VerifyOptions};
use rigor_spec::DecoderLimits;
use rigor_spec::{Policy, VerifyVerdict};
use std::io::Read as _;
use std::path::PathBuf;
use std::process::ExitCode;

fn err_exit(msg: impl std::fmt::Display) -> ExitCode {
    eprintln!("error: {msg}");
    ExitCode::from(4)
}

fn read_file(path: &str) -> Result<Vec<u8>, String> {
    if path == "-" {
        let mut buf = Vec::new();
        std::io::stdin()
            .read_to_end(&mut buf)
            .map_err(|e| e.to_string())?;
        Ok(buf)
    } else {
        std::fs::read(path).map_err(|e| format!("cannot read {path}: {e}"))
    }
}

fn read_text(path: &str) -> Result<String, String> {
    let b = read_file(path)?;
    String::from_utf8(b).map_err(|_| format!("{path}: not valid UTF-8"))
}

fn write_out(path: Option<&str>, bytes: &[u8]) -> Result<(), String> {
    match path {
        Some(p) if p != "-" => {
            std::fs::write(p, bytes).map_err(|e| format!("cannot write {p}: {e}"))
        }
        _ => {
            use std::io::Write as _;
            std::io::stdout()
                .write_all(bytes)
                .map_err(|e| e.to_string())
        }
    }
}

struct Args {
    positional: Vec<String>,
    flags: std::collections::HashMap<String, String>,
    switches: std::collections::HashSet<String>,
}

fn parse_args(rest: &[String]) -> Args {
    let mut a = Args {
        positional: Vec::new(),
        flags: Default::default(),
        switches: Default::default(),
    };
    let mut i = 0;
    while i < rest.len() {
        let s = &rest[i];
        if let Some(f) = s.strip_prefix("--") {
            let is_switch = matches!(
                f,
                "assumptions" | "coercions" | "help" | "independent" | "json" | "no-build-cache" | "pin-override"
            );
            if !is_switch && i + 1 < rest.len() && !rest[i + 1].starts_with("--") {
                a.flags.insert(f.to_string(), rest[i + 1].clone());
                i += 2;
            } else {
                a.switches.insert(f.to_string());
                i += 1;
            }
        } else if let Some(f) = s.strip_prefix('-').filter(|x| x.len() == 1) {
            // short flags: -o PATH
            if i + 1 < rest.len() {
                a.flags.insert(f.to_string(), rest[i + 1].clone());
                i += 2;
            } else {
                a.switches.insert(f.to_string());
                i += 1;
            }
        } else {
            a.positional.push(s.clone());
            i += 1;
        }
    }
    a
}

fn policy_of(args: &Args) -> Result<Policy, String> {
    match args.flags.get("policy").map(|s| s.as_str()) {
        None | Some("constructive") => Ok(Policy::constructive()),
        Some("classical") => Ok(Policy::classical()),
        Some(other) => Err(format!("unknown policy '{other}' (constructive|classical)")),
    }
}

fn parsed_decls(src: &str) -> Vec<rigor_front::SDecl> {
    rigor_front::parse_source(src).unwrap_or_default()
}

fn module_header_of(src: &str) -> Option<String> {
    for line in src.lines() {
        let code = line
            .split_once("--")
            .map(|(code, _)| code)
            .unwrap_or(line)
            .trim();
        if code.is_empty() {
            continue;
        }
        return code.strip_prefix("module ").and_then(|rest| {
            let name = rest.split_whitespace().next()?.trim();
            (!name.is_empty()).then(|| name.to_string())
        });
    }
    None
}

fn module_of(src: &str) -> String {
    let parsed = parsed_decls(src)
        .iter()
        .find_map(|d| match d {
            rigor_front::SDecl::Module { name } => Some(name.clone()),
            _ => None,
        })
        .unwrap_or_default();
    if parsed.is_empty() {
        module_header_of(src).unwrap_or_default()
    } else {
        parsed
    }
}

fn module_imports(src: &str) -> Vec<String> {
    parsed_decls(src)
        .iter()
        .flat_map(|d| match d {
            rigor_front::SDecl::Import { modules } => modules.clone(),
            _ => Vec::new(),
        })
        .collect()
}

fn final_profile_strict(src: &str) -> bool {
    let mut strict = true;
    for decl in parsed_decls(src) {
        if let rigor_front::SDecl::Profile { strict: value } = decl {
            strict = value;
        }
    }
    strict
}

fn roots_and_challenges_of(src: &str) -> (Vec<String>, Vec<(String, Vec<String>)>) {
    let mut roots = Vec::new();
    let mut challenges = Vec::new();
    for decl in parsed_decls(src) {
        match decl {
            rigor_front::SDecl::Theorem { name, .. } => roots.push(name),
            rigor_front::SDecl::Challenge { name, roots } => challenges.push((name, roots)),
            _ => {}
        }
    }
    (roots, challenges)
}

/// Order module sources so that imports come before importers, then
/// concatenate into one compilation unit (declaration names are global).
/// Files are visited in CLI order; the sort is stable.
pub(crate) fn order_source_entries(sources: &[(String, String, bool)]) -> Result<Vec<(String, String, bool)>, String> {
    #[derive(Clone, PartialEq, Eq, Hash)]
    enum SourceKey {
        Named(String),
        Unnamed(usize),
    }
    fn key_name(key: &SourceKey) -> String {
        match key {
            SourceKey::Named(name) => name.clone(),
            SourceKey::Unnamed(index) => format!("<unnamed input {index}>"),
        }
    }

    let mut keys = Vec::new();
    let mut by_key: std::collections::HashMap<SourceKey, usize> = Default::default();
    let mut named: std::collections::HashMap<String, SourceKey> = Default::default();
    for (index, _) in sources.iter().enumerate() {
        let src = &sources[index].1;
        let module = module_of(src);
        let key = if module.is_empty() {
            SourceKey::Unnamed(index)
        } else {
            SourceKey::Named(module.clone())
        };
        if let SourceKey::Named(name) = &key {
            if named.insert(name.clone(), key.clone()).is_some() {
                return Err(format!("duplicate module '{name}' among input files"));
            }
        }
        by_key.insert(key.clone(), index);
        keys.push(key);
    }

    let mut ordered: Vec<usize> = Vec::new();
    let mut done: std::collections::HashSet<SourceKey> = Default::default();
    fn visit(
        key: &SourceKey,
        sources: &[(String, String, bool)],
        by_key: &std::collections::HashMap<SourceKey, usize>,
        named: &std::collections::HashMap<String, SourceKey>,
        done: &mut std::collections::HashSet<SourceKey>,
        stack: &mut Vec<SourceKey>,
        ordered: &mut Vec<usize>,
    ) -> Result<(), String> {
        if done.contains(key) {
            return Ok(());
        }
        if stack.iter().any(|k| k == key) {
            return Err(format!("import cycle involving module '{}'", key_name(key)));
        }
        let Some(&index) = by_key.get(key) else {
            return Ok(()); // import of a module not among the inputs: ignore
        };
        stack.push(key.clone());
        for dep in module_imports(&sources[index].1) {
            if let Some(dep_key) = named.get(&dep) {
                visit(dep_key, sources, by_key, named, done, stack, ordered)?;
            }
        }
        stack.pop();
        done.insert(key.clone());
        ordered.push(index);
        Ok(())
    }
    for key in &keys {
        visit(
            key,
            sources,
            &by_key,
            &named,
            &mut done,
            &mut Vec::new(),
            &mut ordered,
        )?;
    }
    Ok(ordered.into_iter().map(|i| sources[i].clone()).collect())
}

pub(crate) fn order_sources(sources: &[(String, String, bool)]) -> Result<String, String> {
    Ok(order_source_entries(sources)?
        .iter()
        .map(|(_, src, _)| src.as_str())
        .collect::<Vec<_>>()
        .join("\n"))
}

fn snake_component(s: &str) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if ch.is_ascii_uppercase() && i > 0 {
            out.push('_');
        }
        out.push(ch.to_ascii_lowercase());
    }
    out
}

fn module_file_matches(path: &std::path::Path, module: &str) -> bool {
    std::fs::read_to_string(path)
        .map(|src| module_of(&src) == module)
        .unwrap_or(false)
}

fn find_stdlib_module(module: &str, importer: &str) -> Option<std::path::PathBuf> {
    let leaf = module.rsplit('.').next().unwrap_or(module);
    let file = format!("{}.rigor", snake_component(leaf));
    let mut roots = Vec::new();
    if importer != "-" {
        let ipath = std::path::Path::new(importer);
        if let Some(parent) = ipath.parent() {
            roots.extend(parent.ancestors().map(|p| p.to_path_buf()));
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        roots.extend(cwd.ancestors().map(|p| p.to_path_buf()));
    }
    let mut seen = std::collections::HashSet::new();
    for base in roots {
        for candidate in [base.join("stdlib").join(&file), base.join(&file)] {
            if seen.insert(candidate.clone())
                && candidate.is_file()
                && module_file_matches(&candidate, module)
            {
                return Some(candidate);
            }
        }
    }
    None
}

fn load_sources_from_queue(
    queue: std::collections::VecDeque<(String, String, bool)>,
) -> Result<Vec<(String, String, bool)>, String> {
    let mut queue = queue;
    let mut supplied_modules: std::collections::HashSet<String> = Default::default();
    for (_, src, explicit) in &queue {
        if *explicit {
            let name = module_of(src);
            if !name.is_empty() {
                supplied_modules.insert(name);
            }
        }
    }

    let mut sources: Vec<(String, String, bool)> = Vec::new();
    let mut loaded_modules: std::collections::HashSet<String> = Default::default();
    while let Some((f, src, explicit)) = queue.pop_front() {
        let name = module_of(&src);
        if !name.is_empty() && loaded_modules.contains(&name) && !explicit {
            continue;
        }
        if !name.is_empty() {
            loaded_modules.insert(name.clone());
        }
        for dep in module_imports(&src) {
            if loaded_modules.contains(&dep) || supplied_modules.contains(&dep) {
                continue;
            }
            if let Some(path) = find_stdlib_module(&dep, &f) {
                let dep_path = path.to_string_lossy().into_owned();
                let dep_src = read_text(&dep_path)?;
                supplied_modules.insert(dep.clone());
                queue.push_back((dep_path, dep_src, false));
            } else {
                return Err(format!("import '{dep}' in {f} was not provided and no matching stdlib module was found"));
            }
        }
        sources.push((f, src, explicit));
    }
    Ok(sources)
}

fn load_sources_with_imports(paths: &[String]) -> Result<Vec<(String, String, bool)>, String> {
    let mut queue: std::collections::VecDeque<(String, String, bool)> = Default::default();
    for f in paths {
        let src = read_text(f)?;
        queue.push_back((f.clone(), src, true));
    }
    load_sources_from_queue(queue)
}

/// Resolve the filesystem import closure for an in-memory source, searching
/// from the current working directory. Used by the interactive machine.
pub(crate) fn load_sources_with_virtual_root(source: &str) -> Result<Vec<(String, String, bool)>, String> {
    let mut queue: std::collections::VecDeque<(String, String, bool)> = Default::default();
    queue.push_back(("<machine>".to_string(), source.to_string(), true));
    load_sources_from_queue(queue)
}

fn build_cache_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("RIGOR_BUILD_CACHE") {
        return PathBuf::from(dir);
    }
    if let Ok(dir) = std::env::var("XDG_CACHE_HOME") {
        return PathBuf::from(dir).join("rigor").join("build");
    }
    if let Ok(home) = std::env::var("HOME") {
        return PathBuf::from(home).join(".cache").join("rigor").join("build");
    }
    PathBuf::from(".rigor-cache").join("build")
}

fn compiler_fingerprint() -> Vec<u8> {
    std::env::current_exe()
        .ok()
        .and_then(|p| std::fs::read(p).ok())
        .map(|bytes| rigor_spec::sha256(&bytes).to_vec())
        .unwrap_or_else(|| env!("CARGO_PKG_VERSION").as_bytes().to_vec())
}

fn dependency_cache_key(dep_source: &str, policy_name: &str) -> String {
    let mut data = b"rigor-build-cache-v1\0".to_vec();
    data.extend(compiler_fingerprint());
    data.extend(policy_name.as_bytes());
    data.push(0);
    data.extend(dep_source.as_bytes());
    rigor_spec::sha256::to_hex(&rigor_spec::sha256(&data))
}

struct BuildCacheLock {
    path: PathBuf,
}

impl Drop for BuildCacheLock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Best-effort cross-process mutex for one cache key. Parallel builds otherwise
/// compile the same large dependency closure concurrently and can multiply peak
/// memory by the test runner's parallelism. A stale lock older than ten minutes
/// is reclaimed; if no lock can be acquired, compilation still proceeds rather
/// than failing the user's build.
fn acquire_build_cache_lock(cache_dir: &std::path::Path, key: &str) -> Option<BuildCacheLock> {
    if std::fs::create_dir_all(cache_dir).is_err() {
        return None;
    }
    let path = cache_dir.join(format!("{key}.lock"));
    for _ in 0..12_000 {
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&path) {
            Ok(mut f) => {
                use std::io::Write as _;
                let _ = writeln!(f, "{}", std::process::id());
                return Some(BuildCacheLock { path });
            }
            Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => return None,
            Err(_) => {
                let stale = std::fs::metadata(&path)
                    .and_then(|m| m.modified())
                    .ok()
                    .and_then(|t| t.elapsed().ok())
                    .map(|age| age.as_secs() > 600)
                    .unwrap_or(false);
                if stale {
                    let _ = std::fs::remove_file(&path);
                }
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
        }
    }
    None
}

fn store_build_cache_artifact(dep_source: &str, policy_name: &str, bytes: &[u8]) {
    let key = dependency_cache_key(dep_source, policy_name);
    let cache_dir = build_cache_dir();
    if std::fs::create_dir_all(&cache_dir).is_err() {
        return;
    }
    let tmp = cache_dir.join(format!("{key}.{}.tmp", std::process::id()));
    if std::fs::write(&tmp, bytes).is_ok() {
        let _ = std::fs::rename(&tmp, cache_dir.join(format!("{key}.rigorb")));
    } else {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// Build or load the trusted kernel environment for one ordered dependency
/// closure. This is shared by batch compilation and interactive machine import
/// preloading. See the cache-safety note on `compile_inputs`.
pub(crate) fn dependency_kernel_from_source(dep_combined: &str, policy_name: &str) -> Result<rigor_kernel::Kernel, String> {
    let key = dependency_cache_key(dep_combined, policy_name);
    let cache_dir = build_cache_dir();
    let cache_path = cache_dir.join(format!("{key}.rigorb"));
    let _cache_lock = acquire_build_cache_lock(&cache_dir, &key);

    if let Ok(bytes) = std::fs::read(&cache_path) {
        if let Ok(kernel) = rigor_runtime::kernel_from_bundle_trusted(&bytes, 20_000_000) {
            return Ok(kernel);
        }
        eprintln!("warning: ignoring unusable build cache entry {}", cache_path.display());
    }

    let dep_module = rigor_front::compile_with(dep_combined, policy_name)?;
    store_build_cache_artifact(dep_combined, policy_name, &dep_module.bundle_bytes);
    rigor_runtime::kernel_from_bundle_trusted(&dep_module.bundle_bytes, 20_000_000)
}

/// Compile explicit inputs while reusing a trusted local artifact for their
/// imported dependency closure. The cached artifact is a producer convenience,
/// not a verification result: every emitted bundle still has to pass the
/// independent verifier. Corrupt or incompatible cache entries are ignored and
/// regenerated.
fn compile_inputs(
    files: &[String],
    policy_name: &str,
    use_build_cache: bool,
) -> Result<rigor_front::CompiledModule, String> {
    let sources = load_sources_with_imports(files)?;
    // A supplied module can still be a prerequisite of an auto-loaded import
    // (for example an explicit NatOrder beside an example that auto-loads
    // RatOrder). Such supplied modules must be inside the cached dependency
    // environment rather than withheld until the target compilation unit.
    let mut imported_modules: std::collections::HashSet<String> = Default::default();
    for (_, src, _) in &sources {
        imported_modules.extend(module_imports(src));
    }
    let is_prerequisite = |src: &str, explicit: bool| {
        explicit && imported_modules.contains(&module_of(src))
    };
    let explicit: Vec<(String, String, bool)> = sources
        .iter()
        .filter(|s| s.2 && !is_prerequisite(&s.1, s.2))
        .cloned()
        .collect();
    let deps: Vec<(String, String, bool)> = sources
        .iter()
        .filter(|s| !s.2 || is_prerequisite(&s.1, s.2))
        .cloned()
        .collect();
    // Unnamed inputs cannot declare their own dependencies, but earlier ones
    // still contribute globals to later auto-loaded modules in the legacy
    // concatenation semantics. Dependency artifacts cannot represent that
    // cross-input coupling, so preserve correctness by using the concatenated
    // path whenever such an input is present.
    let has_unnamed_explicit = sources.iter().any(|s| s.2 && module_of(&s.1).is_empty());
    // A cached dependency artifact can only provide one initial elaboration
    // profile for the whole target unit. With several independent targets the
    // legacy concatenation order may compile some targets before a later
    // liberal dependency, so caching those targets together can change which
    // proof obligations are generated.
    let has_multiple_targets = explicit.len() > 1;
    let full_entries = order_source_entries(&sources)?;
    let dep_entries = order_source_entries(&deps)?;
    // Removing the target nodes before topological sorting can reorder
    // independent prerequisites. That reordering is observable because
    // `profile` directives are positional. Use the cached split only when the
    // dependencies occupy exactly the same prefix they would occupy in the
    // legacy concatenated compilation.
    let deps_are_ordered_prefix = dep_entries.len() <= full_entries.len()
        && full_entries[..dep_entries.len()] == dep_entries[..];
    if deps.is_empty() || !use_build_cache || has_unnamed_explicit || has_multiple_targets || !deps_are_ordered_prefix {
        let combined = full_entries
            .iter()
            .map(|(_, src, _)| src.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let module = rigor_front::compile_with(&combined, policy_name)?;
        if use_build_cache {
            store_build_cache_artifact(&combined, policy_name, &module.bundle_bytes);
        }
        return Ok(module);
    }

    let dep_combined = dep_entries
        .iter()
        .map(|(_, src, _)| src.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    let target_combined = order_sources(&explicit)?;
    let mut dep_roots = Vec::new();
    let mut dep_challenges = Vec::new();
    for (_, src, _) in &dep_entries {
        let (roots, challenges) = roots_and_challenges_of(src);
        dep_roots.extend(roots);
        dep_challenges.extend(challenges);
    }
    let kernel = dependency_kernel_from_source(&dep_combined, policy_name)?;
    let module = rigor_front::compile_with_kernel_prelude(&target_combined, policy_name, kernel, dep_roots, dep_challenges, final_profile_strict(&dep_combined))?;
    if use_build_cache {
        let full_combined = order_sources(&sources)?;
        store_build_cache_artifact(&full_combined, policy_name, &module.bundle_bytes);
    }
    Ok(module)
}

fn cmd_build(args: &Args) -> ExitCode {
    if args.positional.is_empty() {
        return err_exit(
            "usage: rigor build <file.rigor...> [-o out.rigorb] [--challenge NAME] [--policy P] [--no-build-cache]",
        );
    }
    let policy_name = args
        .flags
        .get("policy")
        .cloned()
        .unwrap_or_else(|| "constructive".into());
    match compile_inputs(&args.positional, &policy_name, !args.switches.contains("no-build-cache")) {
        Ok(m) => {
            if let Some(out) = args.flags.get("o") {
                if let Err(e) = write_out(Some(out), &m.bundle_bytes) {
                    return err_exit(e);
                }
                eprintln!(
                    "built {} ({} declarations, {} roots, {} tickets) -> {out}",
                    m.name,
                    m.bundle.declarations.len(),
                    m.roots.len(),
                    m.ticket_count
                );
            } else {
                println!(
                    "{}",
                    rigor_spec::sha256::to_hex(&rigor_spec::sha256::sha256(&m.bundle_bytes))
                );
                for (name, sid) in &m.statement_ids {
                    if m.roots.contains(name) {
                        println!("{name} {sid}");
                    }
                }
            }
            if let Some(ch_name) = args.flags.get("challenge") {
                let ch = Challenge::from_bundle(ch_name, &m.bundle, &m.roots, &policy_name);
                let out = args
                    .flags
                    .get("challenge-out")
                    .cloned()
                    .unwrap_or_else(|| format!("{ch_name}.rigorc"));
                match write_out(Some(&out), &encode_challenge(&ch)) {
                    Ok(()) => eprintln!("challenge {ch_name} -> {out}"),
                    Err(e) => return err_exit(e),
                }
            }
            ExitCode::SUCCESS
        }
        Err(e) => err_exit(e),
    }
}

fn receipt_exit(receipt: &Receipt) -> ExitCode {
    match receipt.verdict {
        v if v.is_verified() => ExitCode::SUCCESS,
        VerifyVerdict::Invalid => ExitCode::from(1),
        VerifyVerdict::Unsupported => ExitCode::from(2),
        VerifyVerdict::UnknownResource => ExitCode::from(3),
        _ => ExitCode::from(5),
    }
}

fn receipts_exit(receipts: &[Receipt]) -> ExitCode {
    if receipts.iter().any(|r| r.verdict == VerifyVerdict::Invalid) {
        return ExitCode::from(1);
    }
    if receipts
        .iter()
        .any(|r| r.verdict == VerifyVerdict::Unsupported)
    {
        return ExitCode::from(2);
    }
    if receipts
        .iter()
        .any(|r| r.verdict == VerifyVerdict::UnknownResource)
    {
        return ExitCode::from(3);
    }
    if receipts.iter().all(|r| r.verdict.is_verified()) {
        return ExitCode::SUCCESS;
    }
    ExitCode::from(5)
}

/// Fast agent/development loop: compile sources and verify the resulting
/// bundle in one command, without requiring callers to manage intermediate
/// artifact paths. Every authored `challenge` declaration is checked; an
/// explicit `--challenge NAME` instead seals all theorem roots under that name.
fn cmd_check(args: &Args) -> ExitCode {
    if args.positional.is_empty() {
        return err_exit("usage: rigor check <file.rigor...> [--challenge NAME] [--policy P] [--workers N] [--cache DIR] [--no-build-cache] [-o out.rigorb] [--receipt out.rigorr]");
    }
    let policy = match policy_of(args) {
        Ok(p) => p,
        Err(e) => return err_exit(e),
    };
    let policy_name = args
        .flags
        .get("policy")
        .cloned()
        .unwrap_or_else(|| "constructive".into());
    let m = match compile_inputs(&args.positional, &policy_name, !args.switches.contains("no-build-cache")) {
        Ok(m) => m,
        Err(e) => return err_exit(e),
    };
    if let Some(out) = args.flags.get("o") {
        if let Err(e) = write_out(Some(out), &m.bundle_bytes) {
            return err_exit(e);
        }
    }
    let challenges: Vec<Option<Challenge>> = match args.flags.get("challenge") {
        Some(name) => vec![Some(Challenge::from_bundle(
            name,
            &m.bundle,
            &m.roots,
            &policy_name,
        ))],
        None if m.challenges.is_empty() => vec![None],
        None => m.challenges.iter().cloned().map(Some).collect(),
    };
    let mut opts = VerifyOptions::default();
    if let Some(w) = args.flags.get("workers") {
        opts.workers = w.parse().unwrap_or(1).max(1);
    }
    opts.independent = args.switches.contains("independent");
    let mut cache = match args.flags.get("cache") {
        Some(dir) => VerifyCache::with_disk(PathBuf::from(dir)),
        None => VerifyCache::new(),
    };
    let mut receipts = Vec::new();
    for challenge in &challenges {
        receipts.push(verify_bundle(
            &m.bundle_bytes,
            challenge.as_ref(),
            &policy,
            &opts,
            Some(&mut cache),
        ));
    }
    let output = if receipts.len() == 1 {
        receipts[0].to_json()
    } else {
        format!(
            "[\n{}\n]",
            receipts
                .iter()
                .map(|r| r.to_json())
                .collect::<Vec<_>>()
                .join(",\n")
        )
    };
    println!("{output}");
    if let Some(out) = args.flags.get("receipt") {
        if let Err(e) = write_out(Some(out), output.as_bytes()) {
            return err_exit(e);
        }
    }
    receipts_exit(&receipts)
}

fn cmd_seal(args: &Args) -> ExitCode {
    if args.positional.len() != 1 {
        return err_exit(
            "usage: rigor seal <in.rigorb> [--name NAME] [--policy P] [-o out.rigorc]",
        );
    }
    let bytes = match read_file(&args.positional[0]) {
        Ok(b) => b,
        Err(e) => return err_exit(e),
    };
    let bundle = match decode_bundle(&bytes, &DecoderLimits::default()) {
        Ok(b) => b,
        Err(e) => return err_exit(format!("cannot decode bundle: {e}")),
    };
    let roots: Vec<String> = bundle
        .roots
        .iter()
        .map(|r| bundle.name_string(*r))
        .collect();
    if roots.is_empty() {
        return err_exit("bundle has no roots to seal");
    }
    let name = args
        .flags
        .get("name")
        .cloned()
        .unwrap_or_else(|| "main".into());
    let policy = args
        .flags
        .get("policy")
        .cloned()
        .unwrap_or_else(|| "constructive".into());
    let ch = Challenge::from_bundle(&name, &bundle, &roots, &policy);
    match write_out(
        args.flags.get("o").map(|s| s.as_str()),
        &encode_challenge(&ch),
    ) {
        Ok(()) => {
            eprintln!("sealed challenge '{name}' covering {} root(s)", roots.len());
            ExitCode::SUCCESS
        }
        Err(e) => err_exit(e),
    }
}

fn cmd_verify(args: &Args) -> ExitCode {
    if args.positional.len() != 1 {
        return err_exit("usage: rigor verify <bundle.rigorb> [--challenge c.rigorc] [--policy P] [--workers N] [--independent] [--cache DIR] [--receipt out.rigorr]");
    }
    let bytes = match read_file(&args.positional[0]) {
        Ok(b) => b,
        Err(e) => return err_exit(e),
    };
    let challenge = match args.flags.get("challenge") {
        Some(path) => {
            let cb = match read_file(path) {
                Ok(b) => b,
                Err(e) => return err_exit(e),
            };
            match decode_challenge(&cb) {
                Ok(c) => Some(c),
                Err(e) => return err_exit(format!("cannot decode challenge: {e}")),
            }
        }
        None => None,
    };
    let policy = match policy_of(args) {
        Ok(p) => p,
        Err(e) => return err_exit(e),
    };
    let mut opts = VerifyOptions::default();
    if let Some(w) = args.flags.get("workers") {
        opts.workers = w.parse().unwrap_or(1).max(1);
    }
    opts.independent = args.switches.contains("independent");
    let mut cache = match args.flags.get("cache") {
        Some(dir) => VerifyCache::with_disk(PathBuf::from(dir)),
        None => VerifyCache::new(),
    };
    let receipt = verify_bundle(&bytes, challenge.as_ref(), &policy, &opts, Some(&mut cache));
    println!("{}", receipt.to_json());
    if let Some(out) = args.flags.get("receipt") {
        if let Err(e) = write_out(Some(out), receipt.to_json().as_bytes()) {
            return err_exit(e);
        }
    }
    receipt_exit(&receipt)
}

fn verdict_from_str(s: &str) -> VerifyVerdict {
    match s {
        "VERIFIED_MATCHED" => VerifyVerdict::VerifiedMatched,
        "VERIFIED_SELF_STATED" => VerifyVerdict::VerifiedSelfStated,
        "INVALID" => VerifyVerdict::Invalid,
        "UNSUPPORTED" => VerifyVerdict::Unsupported,
        "UNKNOWN_RESOURCE" => VerifyVerdict::UnknownResource,
        _ => VerifyVerdict::InternalError,
    }
}

fn receipt_from_json_value(value: &json::Json) -> Option<Receipt> {
    let verdict = verdict_from_str(value.get("verdict")?.as_str()?);
    let string_field = |key: &str| {
        value
            .get(key)
            .and_then(|v| v.as_str())
            .unwrap_or_default()
            .to_string()
    };
    let u64_field = |key: &str| match value.get(key) {
        Some(json::Json::Number(n)) => n.parse().unwrap_or(0),
        _ => 0,
    };
    Some(Receipt {
        verdict,
        roots: Vec::new(),
        profile: string_field("profile"),
        checker_build: string_field("checker_build"),
        policy: string_field("policy"),
        verification_key: string_field("verification_key"),
        challenge_id: value
            .get("challenge_id")
            .and_then(|v| v.as_str())
            .map(str::to_string),
        covered_dependencies: Vec::new(),
        kernel_steps: u64_field("kernel_steps"),
        wall_ms: u64_field("wall_ms"),
        workers: u64_field("workers") as usize,
        bundle_bytes: u64_field("bundle_bytes") as usize,
    })
}

/// Read either one receipt object or the array emitted by `rigor check` for
/// multiple authored challenges. For explanation, surface the worst verdict
/// rather than accidentally reporting only the first challenge.
fn receipt_report_from_json(text: &str) -> Option<Receipt> {
    let parsed = json::parse(text).ok()?;
    let receipts: Vec<Receipt> = match &parsed {
        json::Json::Object(_) => vec![receipt_from_json_value(&parsed)?],
        json::Json::Array(items) => {
            if items.is_empty() {
                return None;
            }
            items
                .iter()
                .map(receipt_from_json_value)
                .collect::<Option<Vec<_>>>()?
        }
        _ => return None,
    };
    for verdict in [
        VerifyVerdict::Invalid,
        VerifyVerdict::Unsupported,
        VerifyVerdict::UnknownResource,
        VerifyVerdict::InternalError,
    ] {
        if let Some(r) = receipts.iter().find(|r| r.verdict == verdict) {
            return Some(r.clone());
        }
    }
    receipts.into_iter().next()
}

fn cmd_explain(args: &Args) -> ExitCode {
    if args.positional.len() != 1 {
        return err_exit("usage: rigor explain <bundle.rigorb> [--receipt r.rigorr] [--assumptions] [--coercions]");
    }
    let bytes = match read_file(&args.positional[0]) {
        Ok(b) => b,
        Err(e) => return err_exit(e),
    };
    let bundle = match decode_bundle(&bytes, &DecoderLimits::default()) {
        Ok(b) => b,
        Err(e) => return err_exit(format!("cannot decode bundle: {e}")),
    };
    let receipt: Option<Receipt> = match args.flags.get("receipt") {
        Some(path) => match read_text(path) {
            Ok(t) => receipt_report_from_json(&t),
            Err(e) => return err_exit(e),
        },
        None => None,
    };
    let text = explain(
        &bundle,
        receipt.as_ref(),
        ExplainOpts {
            assumptions: args.switches.contains("assumptions"),
            coercions: args.switches.contains("coercions"),
            statements: true,
        },
    );
    print!("{text}");
    ExitCode::SUCCESS
}

fn cmd_import(args: &Args) -> ExitCode {
    if args.positional.len() != 1 {
        return err_exit("usage: rigor import <file.rigx> [-o out.rigorb] [--pin-override]");
    }
    let src = match read_text(&args.positional[0]) {
        Ok(s) => s,
        Err(e) => return err_exit(e),
    };
    match import_exchange(&src, args.switches.contains("pin-override")) {
        Ok(imported) => {
            let bundle =
                rigor_codec::encode_kernel(&imported.kernel, &imported.roots, &[], &[], None);
            let bytes = encode_bundle(&bundle);
            if let Some(out) = args.flags.get("o") {
                if let Err(e) = write_out(Some(out), &bytes) {
                    return err_exit(e);
                }
            }
            eprintln!(
                "imported {} declarations ({} inductives, {} axioms), {} terms checked, pin_override={}",
                imported.matrix.declarations,
                imported.matrix.inductives,
                imported.matrix.axioms,
                imported.matrix.terms,
                imported.matrix.pin_override
            );
            ExitCode::SUCCESS
        }
        Err(e) => err_exit(e),
    }
}

fn cmd_export(args: &Args) -> ExitCode {
    if args.positional.len() != 1 {
        return err_exit(
            "usage: rigor export <bundle.rigorb> [-o out.rigx] [--challenge c.rigorc]",
        );
    }
    let bytes = match read_file(&args.positional[0]) {
        Ok(b) => b,
        Err(e) => return err_exit(e),
    };
    let bundle = match decode_bundle(&bytes, &DecoderLimits::default()) {
        Ok(b) => b,
        Err(e) => return err_exit(format!("cannot decode bundle: {e}")),
    };
    let text = export_bundle_exchange(&bundle);
    if let Err(e) = write_out(args.flags.get("o").map(|s| s.as_str()), text.as_bytes()) {
        return err_exit(e);
    }
    if let Some(ch_path) = args.flags.get("challenge") {
        let cb = match read_file(ch_path) {
            Ok(b) => b,
            Err(e) => return err_exit(e),
        };
        match decode_challenge(&cb) {
            Ok(ch) => {
                eprintln!(
                    "challenge '{}' (id {}) covers: {}",
                    ch.name,
                    ch.challenge_id().to_hex(),
                    ch.roots
                        .iter()
                        .map(|r| r.name.clone())
                        .collect::<Vec<_>>()
                        .join(", ")
                );
            }
            Err(e) => return err_exit(format!("cannot decode challenge: {e}")),
        }
    }
    ExitCode::SUCCESS
}

fn cmd_diff(args: &Args) -> ExitCode {
    if args.positional.len() != 2 {
        return err_exit("usage: rigor diff <old.rigorb> <new.rigorb>");
    }
    let mut bundles = Vec::new();
    for p in &args.positional {
        let bytes = match read_file(p) {
            Ok(b) => b,
            Err(e) => return err_exit(e),
        };
        match decode_bundle(&bytes, &DecoderLimits::default()) {
            Ok(b) => bundles.push(b),
            Err(e) => return err_exit(format!("cannot decode {p}: {e}")),
        }
    }
    let report = diff_bundles(&bundles[0], &bundles[1]);
    print!("{}", render_diff(&report));
    ExitCode::SUCCESS
}

fn cmd_bench(args: &Args) -> ExitCode {
    let manifest = rigor_bench::run_all();
    if args.switches.contains("json") {
        println!("{}", rigor_bench::manifest_json(&manifest));
    } else {
        print!("{}", rigor_bench::render_manifest(&manifest));
    }
    ExitCode::SUCCESS
}

const USAGE: &str = "rigor — the Rigor proof language (L36 profile)\n\nusage:\n  rigor check <file.rigor...> [--challenge NAME] [--policy P] [--workers N] [--cache DIR] [--no-build-cache] [-o out.rigorb]\n  rigor machine            # agent-native JSONL proof session (alias: rigor ai)\n  rigor build <file.rigor...> [-o out.rigorb] [--challenge NAME] [--policy P] [--no-build-cache]\n  rigor seal <in.rigorb> [--name NAME] [--policy P] [-o out.rigorc]\n  rigor verify <bundle.rigorb> [--challenge c.rigorc] [--policy P] [--workers N] [--independent] [--cache DIR] [--receipt out.rigorr]\n  rigor explain <bundle.rigorb> [--receipt r.rigorr] [--assumptions] [--coercions]\n  rigor import <file.rigx> [-o out.rigorb] [--pin-override]\n  rigor export <bundle.rigorb> [-o out.rigx]\n  rigor diff <old.rigorb> <new.rigorb>\n  rigor bench [--json]\n";

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().collect();
    if argv.len() < 2 {
        eprintln!("{USAGE}");
        return ExitCode::from(4);
    }
    let args = parse_args(&argv[2..]);
    match argv[1].as_str() {
        "build" => cmd_build(&args),
        "check" => cmd_check(&args),
        "seal" => cmd_seal(&args),
        "verify" => cmd_verify(&args),
        "explain" => cmd_explain(&args),
        "import" => cmd_import(&args),
        "export" => cmd_export(&args),
        "diff" => cmd_diff(&args),
        "bench" => cmd_bench(&args),
        "machine" | "ai" => machine::run(),
        "-h" | "--help" | "help" => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("unknown command '{other}'\n\n{USAGE}");
            ExitCode::from(4)
        }
    }
}
