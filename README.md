# Rigor

Rigor is a proof language and native verifier for the mathematical core of
Lean 4.36.0 (profile `L36-1.0`). It is a producer/checker system: every
accepted artifact is a proof bundle (`.rigorb`) whose declarations the
kernel re-checks from scratch. Certificate plugins and the surface
language are untrusted producers. They may attach conversion tickets as
hints; the checker derives the same judgments either way, and a bad
ticket invalidates the bundle.

The implementation is a dependency-free Rust workspace (SHA-256 and
bignums included) plus an independent Python reimplementation of the
checker for differential testing. It builds and runs fully offline.

## Layout

| Path | Role |
| --- | --- |
| `crates/rigor-spec` | Frozen ABI: RIGB1/RIGC1 tags, domain-separated SHA-256, levels, policies, the three artifact ids |
| `crates/rigor-kernel` | Trusted L36 core: de Bruijn terms, universes (equivalence for all valuations), inductives with kernel-built recursors, quotients, conversion, tickets |
| `crates/rigor-codec` | RIGB1 encoder/decoder and statement/evidence ids |
| `crates/rigor-runtime` | Parallel bundle verifier, cache keyed by the full verification key, JSON receipts |
| `crates/rigor-certificates` | Standard library admitted by the kernel, and six proof-producing plugins (rewriting, polynomial identities, rational Farkas arithmetic, finite enumeration, SAT, interval bounds) |
| `crates/rigor-front` | `.rigor` parser, elaborator, tactics, machine protocol |
| `crates/rigor-bridges` | Pinned `.rigx` exchange, semantic diff, core-derived explanations |
| `crates/rigor-bench` | Tracks A–F. The pinned Lean toolchain is reported as not measured when it is not available; warm and cold runs are never compared as if they were the same thing |
| `crates/rigor-cli` | `rigor` binary, conformance fixtures, corpus, JSONL machine interface |
| `agent/` | Standard-library-only Python client for agent-driven proof sessions |
| `examples/` | Minimal batch and agent-loop examples |
| `ref_checker/` | Second L36 checker, in Python, sharing no code with the Rust kernel |

Three ids are kept distinct. `StatementId` names a declaration, `EvidenceId`
names one proof of it, and `VerificationKey` names a check: checker build,
profile, policy, evidence, covered roots, and ticket-rule version. The
cache is keyed by the verification key, so a different policy or a
different proof is a miss.

## Build and check

```
cargo test --workspace
cargo build -p rigor-cli --release
python3 ref_checker/rigor_check.py some.rigorb
```

`rigor` speaks `check`, `machine`, `build`, `seal`, `verify`, `explain`,
`import`, `export`, `diff`, and `bench`. `verify` exits 0 on a verified bundle, 1 on
`INVALID`, 2 on `UNSUPPORTED`, 3 on `UNKNOWN_RESOURCE`, 4 on usage or IO
failure, and 5 on an internal error. `UNSUPPORTED` means a construct this
checker does not implement. `UNKNOWN_RESOURCE` means a step or size budget
ran out. Neither one is a counterexample, and neither one is a pass.

```
rigor check Module.rigor --challenge main --workers 4
rigor build Module.rigor -o Module.rigorb --challenge main --challenge-out Module.rigorc
rigor verify Module.rigorb --challenge Module.rigorc --workers 4
rigor explain Module.rigorb
rigor bench
```

`rigor check` is the fast development loop: compile and independently verify
in one process, with machine-readable receipts and no intermediate artifact
management. Every authored `challenge` is checked; multiple challenges produce
a JSON array of receipts and the exit code is the worst result. Use `build`
when the bundle or challenge file itself is the desired artifact.

Surface files name their dependencies with `import`. `rigor build` and
`rigor check` resolve missing `Rigor.*` imports from `stdlib/`, order
dependencies before importers, and compile them as one logical unit because
declaration names are global. Content-addressed dependency environments are
reused when that compilation model allows it.

## Agent-first proving

`rigor machine` (alias `rigor ai`) exposes the proof state as newline-delimited
JSON: one command object in, one response object out. It is designed for AI
agents rather than humans. There is no hidden prover authority — suggestions
and tactics are untrusted producer actions, and sealing still admits the
result through the kernel; `seal` can also run the independent runtime
verifier before returning the bundle.

Operations:

| operation | required fields | effect |
| --- | --- | --- |
| `open` | `source` | admit `def`/`axiom`/`inductive` declarations before the first theorem, then open it as a goal |
| `inspect` | — | show context, targets, focus, and closed status |
| `suggest` | — | ranked deterministic tactic hints for the focused goal |
| `apply` | `tactic` | run one surface tactic; failure leaves the state unchanged |
| `cert` | `plugin`, optional `args` | run `poly`, `sat`, or `farkas` certificate production |
| `fork` | `goal` | focus another open goal tag |
| `restore` | `state` | backtrack to an earlier immutable state id |
| `seal` | optional `verify`, `policy`, `path`, `include_bundle` | close the theorem and emit a bundle |
| `quit` | — | end the session |

Every successful proof-step command returns a fresh immutable `state_id`;
`restore` reuses the id of the exact earlier state it reselects. Agents can
branch by saving the id, trying a tactic, and using `restore` when a branch
fails. Responses already include ranked `suggestions` and failure responses
keep the unchanged goals visible, so a simple agent loop needs no extra round
trip.

Minimal session:

```json
{"op":"open","source":"theorem zero_add (given n : Nat) : 0 + n = n := by\n  trivial\n"}
{"op":"apply","tactic":"solve poly"}
{"op":"seal","verify":true,"path":"zero_add.rigorb","include_bundle":false}
{"op":"quit"}
```

Machine `open` sources can use filesystem `import` declarations. On the first
open of a session they are preloaded through the same dependency cache; because
the kernel environment is append-only, later opens cannot add a new import
closure retroactively.

A dependency-free Python client is available at `agent/rigor_machine.py`;
`examples/agent_zero_add.py` demonstrates open → suggested tactic → verified
seal end to end. `examples/zero_add.rigor` is the corresponding batch example.



## What the kernel checks

Dependent type theory with `Prop = Sort 0` and `Type u = Sort (succ u)`.
There is no `Type : Type`. Universe levels are `0`, parameters, `succ`,
`max`, and `imax`, and two levels are convertible only when they agree
under every valuation. Conversion is a typing rule: beta, zeta, delta for
non-opaque definitions, iota (including mutual blocks and Nat literals),
quotient computation, proof irrelevance only for definitionally equal
propositions, and eta.

Inductive blocks are checked for strict positivity. A nested occurrence
is `UNSUPPORTED`, not a silent accept. Recursor types are rebuilt by the
kernel from the inductive declaration; a producer-supplied recursor
signature is never trusted. `Quot`, `Quot.mk`, `Quot.lift`, and `Quot.ind`
are the quotient package; `Quot.sound` is an axiom, so the constructive
policy rejects any root that reaches it and the classical policy accepts
it and reports the assumption.

## Analysis foundation

Rigor now has a small but genuinely kernel-checked constructive analysis
core. `Real` is a bundled Cauchy sequence of rational representatives with
validity and Cauchy proofs; `Real.eq` is eventual closeness. The standard
library constructively proves Cauchy closure under addition, negation, and
multiplication, then packages those operations as `Real.add`, `Real.neg`, and
`Real.mul`. It also proves the real commutative-ring laws, congruence of the
operations, rational embedding through `Real.ofRat`, and the first ordering
facts (`Real.lt`, `Real.le`, and `0 < 1`).

`Complex` is a pair of reals with constructive addition, subtraction,
multiplication, setoid equality, the full commutative-ring laws, conjugation,
norm squared, and a real embedding. `complex_mul_conj` proves that
`z * conj z` is its real norm squared. This is not yet a
complex-analysis library: inversion/division for nonzero reals, order
transitivity, limits, completeness, continuity, derivatives, integrals, and
power series are still missing.

Rational arithmetic uses a raw pair-of-naturals integer representation (`Z`)
chosen for automation rather than sign-case proof scripts. The
proof-producing `solve z` and `solve rat` tactics handle open integer/rational
semiring identities over `+`, `-`, and `*` stated with `Rat.eqv`, including
inversion/division by nonzero closed rational terms. `solve real` automates
open Cauchy-real ring identities by reducing them pointwise to rational
certificates; unlike an oracle, it returns a kernel-checkable proof term.

```rigor
theorem real_distrib_test (given x y z : Real) :
  Real.eq (Real.mul x (Real.add y z))
          (Real.add (Real.mul x y) (Real.mul x z)) := by
  solve real
```

The solver is useful but not yet mature: pointwise rational encodings make
larger real-ring proofs expensive, and first-time complex-library builds can
use many gigabytes of memory. The CLI therefore reuses content-addressed
local dependency artifacts automatically (cache directory controlled by
`RIGOR_BUILD_CACHE`; opt out with `--no-build-cache`). These artifacts are
producer-side compilation caches, not verification evidence: emitted bundles
still require independent kernel verification. On the session VM, rebuilding
`examples/complex.rigor` dropped from 122s/16.2GB cold to 2.45s/252MB warm,
producing a bit-identical bundle that verified successfully. Interactive
machine sessions now preload filesystem imports through the same artifact
cache. Direct real-ring normalization remains active scalability work.

## Lightweightness snapshot

On this checkout the stripped release `rigor` binary is about 2.9 MiB.
Building `stdlib/rat_order.rigor` (including its natural-number dependency,
181 kernel declarations and 39 proof tickets) takes about 0.26s, and
independent Python replay verification takes about 0.12s on the session VM.
The much larger real-ordering example verifies in Rust in about 4.8s
(3.59M kernel steps, 6.08MB bundle) and independently replays in Python in
about 42s/274MB. These numbers are a scalability baseline, not a claim of
parity with Lean.


## Conformance

`crates/rigor-cli/tests/conformance.rs` is the must-pass list: the
dependent transport round trip, indexed `Vec` append (and rejection of a
bad index), mutual `Tree`/`Forest` recursion, quotient computation plus
the `Quot.sound` policy split, a universe-polymorphic identity and the
rejection of `Type : Type`, same-name cache isolation, proof irrelevance
scoped to one proposition, the Farkas certificate `(1, 2)` accepted and
`(1, -2)` rejected, a sealed nonzero-denominator obligation, opaque proof
repair versus transparent invalidation, cache misses across policies,
mutual theorem cycles rejected with per-root coverage, a bad ticket and
an exhausted budget, and identical verdicts for packed and expanded
bundles and for one worker and many.

`crates/rigor-cli/tests/corpus.rs` compiles four families (algebra,
inequalities, structures, number theory), verifies each bundle, and
requires the Python checker to return the same verdict, including on a
truncated bundle.

## Trust

Imported `.rigx` text is re-admitted by the kernel. A mismatched upstream
pin (`lean4:v4.36.0-core-semantics-pin`) is refused unless the caller
passes an explicit override, which the feature matrix records. Receipts
from other tools are never consulted. `sorry` is rejected at parse time.
