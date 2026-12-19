# The Zed Language Specification & Architecture

This directory contains the authoritative specification and implementation architecture for the **Zed** programming language. It defines the language from its founding dataflow premise through its lexical and syntactic grammar, core 7-generator semantics, set-theoretic type and domain system, facets and verification kernel, compilation and runtime model, and tooling and self-hosting architecture.

Every document in this specification is synchronized with the executable artifacts in this repository:

- **LLM & Quick-Reference Authoring Prompt (Canonical `DotAssign` Idiomatic Zed, also served verbatim via `zedc skill --full`):** [`ZED_AUTHORING_PROMPT.md`](ZED_AUTHORING_PROMPT.md)
- **Normative PEG Grammars:** [`../zed/grammar/lexical.peg`](../zed/grammar/lexical.peg), [`../zed/grammar/syntax.peg`](../zed/grammar/syntax.peg), and [`../zed/grammar/notation.peg`](../zed/grammar/notation.peg)
- **Standard Prelude (in Zed):** [`../zed/prelude/`](../zed/prelude/) (`core.zed`, `math.zed`, `text.zed`, `algebras.zed`, `linalg.zed`, `codec.zed`, `codec_text.zed`, `codec_bin.zed`)
- **Reference Corpus (31 End-to-End Programs):** [`../zed/corpus/`](../zed/corpus/)
- **Workspace Engineering Standards:** [`../RUST_STANDARDS.md`](../RUST_STANDARDS.md)
- **Repository Overview:** [`../README.md`](../README.md)

---

## Normative Conventions

Throughout `design/`, normative requirements and informative explanations are explicitly separated:

- The key words **MUST**, **MUST NOT**, **REQUIRED**, **SHALL**, **SHALL NOT**, **SHOULD**, **SHOULD NOT**, and **MAY** denote normative conformance requirements (following RFC 2119). A conforming Zed compiler, interpreter, verifier, or formatter obeys every **MUST** / **SHALL** rule in the chapters covering its supported language profile and target backend.
- Callout blocks labeled **Note (informative)**, **Rationale (informative)**, and **Example (informative)** provide motivation, comparisons, or illustrations; they do not add requirements beyond the normative rules.
- Where prose in Part II and a grammar production in `../zed/grammar/{lexical,syntax,notation}.peg` appear to disagree on token acceptance, the PEG file defines the syntactic acceptance boundary and the prose defines the static-semantic rejection and repair rules applied after parsing.
- Typing judgments in prose use spaced colons (`e : T`); valid Zed source text writes colons flush against names (`x: T = e;`). Lines marked `// ✗` inside code blocks denote programs that a conforming compiler **MUST** reject.

---

## Specification Map (7 Parts, 36 Chapters)

### [Part I — Philosophy and Overview](01-philosophy-and-overview/README.md)

Foundational goals, the acyclic dataflow premise, an example-driven tour of the surface language, and tracked open design questions.

| Chapter | Title | Scope |
|---|---|---|
| [I.1](01-philosophy-and-overview/01-design-philosophy.md) | Design Philosophy, Goals & Pillars | Fundamental Principle, `G1`–`G10`, formal limits, structural consequences, query-iteration duality, Universal Partial Evaluation, `P1`–`P13`, conceptual language strata, non-goals |
| [I.2](01-philosophy-and-overview/02-language-overview.md) | Language Overview & Power Gallery | End-to-end tour of Zed's surface constructs and 20 representative programs illustrating core mechanisms |
| [I.3](01-philosophy-and-overview/03-open-design-questions.md) | Open Design Questions & Surface Ratifications | Tracked open language-design items and ecosystem API ratifications with working defaults |

### [Part II — Lexical and Syntactic Structure](02-lexical-and-syntax/README.md)

Exact tokenization, PEG surface grammar, disambiguation, kernel desugaring, and canonical round-trip formatting.

| Chapter | Title | Scope |
|---|---|---|
| [II.1](02-lexical-and-syntax/01-lexical-structure.md) | Lexical Structure | UTF-8 NFC & BOM checks, 12-codepoint `Bidi_Control` ban, ASCII identifiers, 36 keywords, numbers, strings & interpolation, atoms, annotations, infix tokens, comments |
| [II.2](02-lexical-and-syntax/02-grammar-and-surface.md) | Surface Grammar & Desugaring | PEG notation, `HEAD` flag, 15-tier expression ladder, type & pattern ladders, remap/join calculus, embedded grammars, `DocFence`, kernel desugaring |
| [II.3](02-lexical-and-syntax/03-canonical-formatting.md) | Canonical Minimal-Parentheses Formatting | Round-trip fixed-point laws, AST-only formatter purity, precedence constants, head-safety & block-start guards, layout & trivia rules |

### [Part III — Core Calculus and Operational Semantics](03-core-calculus-and-semantics/README.md)

The 7-generator pure semantic kernel, values, keypaths, collections, generations, streams, DBSP incrementality, and capability ports.

| Chapter | Title | Scope |
|---|---|---|
| [III.1](03-core-calculus-and-semantics/01-kernel-calculus.md) | The 7-Generator Kernel Calculus | `fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`; evaluation order independence; algebraic kernel laws |
| [III.2](03-core-calculus-and-semantics/02-values-and-equality.md) | Values, Morphisms & Equality | Universal morphism model, structural records & tuples, IEEE `totalOrder`, failure atoms, extensional equality |
| [III.3](03-core-calculus-and-semantics/03-collections-and-remapping.md) | Collections, Keypaths, Remapping, Joins & Spreads | Keypath provenance, remap collision law, witness catalog, BiMap `K <-> V`/`.inv` (`#143`), direct-array `first`/`last`/`fold`/`flatMap`/`StrJoin` (`#138`, `#144`), grouping, ordering, scans, 3-region joins, collection spreads (`...`, atom-aware `...?`, literal `if`/`for`) |
| [III.4](03-core-calculus-and-semantics/04-generations-and-recursion.md) | Generations, Loops & Recursion | Time-ordered frames (`-1` sentinel, `t`), `while`/`until`/`break;` checkpoints (`U_k`), `#skippedByBreak`, definedness & lattice `fix` |
| [III.5](03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md) | Streams, Waves & DBSP Incrementality | Ordered streams, bounded epoch waves, `Z^-1` delay, differential delta operators, arrangement sharing, push-pull fusion |
| [III.5b](03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md) | Default-Local & Dot-Exposed Blocks | Default-local `x = e` vs dot-exposed `.x = e`, block-level `local` retirement, outer-scope `x' = f(x)` bare-return exception, single-mutation loop lattice, nested `if..else` three-form trichotomy, `.x` lifting & union return typing |
| [III.6](03-core-calculus-and-semantics/06-ports-capabilities-and-units.md) | Ports, Capabilities, Codecs & Units | Pure-by-default I/O via `MainArgs`, capability grants, replay determinism, lossless codecs, unit/module system & `@hash` pinning |
| [III.7](03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md) | Event Loops & Multiplexed I/O *(Post-`v0.0.1` — Planned)* | Multi-port/stream `EventLoop` reactor, `WaitMode` (`#registered`/`#poll`/`#blocking`), chronological sequencing, keep-alive, reopen backoff supervision, port liveness FSM, `#serial`/`#concurrent`/`#keyed` dispatch, two-tier backpressure |

### [Part IV — Type System, Domains, Facets and Verification](04-type-system-and-verification/README.md)

Set-theoretic semantic subtyping, polynomial abstract domains, bidirectional checking, facets, numerics, proofs, and diagnostics.

| Chapter | Title | Scope |
|---|---|---|
| [IV.1](04-type-system-and-verification/01-set-theoretic-types.md) | Set-Theoretic Types & Subtyping | Carriers, unions/intersections/complements/differences, DNF, open/closed records, coinductive subtyping, emptiness |
| [IV.2](04-type-system-and-verification/02-domains-and-solvers.md) | Domains & Tractable Relational Solvers | Exact intervals, finite sets, congruences, IEEE float intervals, `O(n log n)` difference/UTVPI/acyclic-linear core, WTO solver, deterministic structural refusal |
| [IV.3](04-type-system-and-verification/03-checking-and-narrowing.md) | Type Checking, Narrowing & Overloads | Bidirectional Rules 1–6, occurrence narrowing, failure-atom bubbling (`else #atom -> d`), exhaustive `match`, UFCS & overload dispatch |
| [IV.4](04-type-system-and-verification/04-facets-units-and-security.md) | Facets, Physical Units & Security | Unified facet mechanism, dimensional analysis (`Q^n`), affine/log units, taint tracking, sanitizers, `@cryptosafe` constant-time guarantees |
| [IV.5](04-type-system-and-verification/05-numerics-and-approx.md) | Numerics, Linear Algebra & Opt-In Approximation | Strict IEEE `f64`/`f32` default, precision lattice, `@approx`, `Fixed(m, n)`, `Quant(...)`, seeded stochastic rounding, tensors, forward/reverse AD |
| [IV.6](04-type-system-and-verification/06-contracts-and-proofs.md) | Contracts, Laws, Cost Bounds & Proof Kernel | `@ensure`/`@invariant`, discharge ladder, symbolic Taylor error bounds, `@cost` assertions, sealed `zed-verify` certificate kernel |
| [IV.7](04-type-system-and-verification/07-diagnostics-and-repairs.md) | Diagnostics & Verified Repair Menus | 4-part rejection contract (witness, span/rule-hash, verified closed repair menu, causal derivation), stable `--suppress` hashes |

### [Part V — Compilation, Staging, Optimization and Runtime](05-compilation-and-runtime/README.md)

ZIR representation, interleaved checking and partial evaluation, certificate-verified optimization, codegen targets, runtime, and C FFI.

| Chapter | Title | Scope |
|---|---|---|
| [V.1](05-compilation-and-runtime/01-zir-and-memory.md) | ZIR Representation & Perceus Memory Planning | RVSDG graph arena, typed `EdgeFact`s, alpha-invariant BLAKE3 addressing, borrow inference, exact RC, Perceus reuse, contification |
| [V.2](05-compilation-and-runtime/02-interleaved-check-pe-dag.md) | Interleaved Check/PE DAG & Multi-Stage `mix` | Fact-level `CompileDag`, `pe_dirty` zero-duplication barrier, binding-time specialization, `::zir` introspection, `ends()` |
| [V.3](05-compilation-and-runtime/03-optimization-and-certs.md) | Algebraic Optimization, Fusion & Certificates | 28 algebraic laws, Weld builder fusion, congruence-closure e-graphs, cost models, independent `zed-verify` certificates |
| [V.4](05-compilation-and-runtime/04-codegen-and-targets.md) | Code Generation & Execution Targets | SSA JIT/AOT (`< 1 MB` static binary, DWARF5), SIMD, opt-in quantization lowering, Wasm, MCU/HDL, GPU/MLIR, pure-Zed backend, 7-target zero-external-SDK cross-compilation |
| [V.5](05-compilation-and-runtime/05-runtime-and-parallelism.md) | Runtime, Work-Stealing Parallelism & Arenas | 16-byte `Word` ABI, `FlatMap`/`PMap`/`PVec`/`PAM` `RC == 1` fast paths (`#142`), share-analyzed RC, heartbeat work-stealing scheduler, bit-identical parallel folds, `@memoized` arenas |
| [V.6](05-compilation-and-runtime/06-ffi-and-interoperability.md) | Foreign Function Interface & Interoperability | `@foreign`, `@export("c")`, symmetric `O(n)` DAG-preserving arena marshaling, handle safety (`#lost`), isolation boundaries |
| [V.7](05-compilation-and-runtime/07-reactivity-and-staging-theory.md) | Unified Theory of Reactivity, Hoisting & Multi-Axis PE | Five-tier `ChangeStratum` lattice, hot-path transitive closure, soft-reactive hoisting, four-axis `ReactivityProfile`, closed-form memo/LUT admission, live playground workbench |
| [V.8](05-compilation-and-runtime/08-inverse-futamura-and-live-evolution.md) | Inverse-Futamura Compiler & Live Evolution | Compiler-as-interpreter projections, W^X `LiveCodeTable` dynamic splicing, reactive single-function early-cutoff swapping, leak-free Perceus state reconciliation, 4-tier `LivePatchEngine` |
| [V.9](05-compilation-and-runtime/09-perceus-resources-and-idempotency.md) | Perceus Resources & `idempotentWrite` | Universal `ResourceSpec` (`init`/`onError`/`close` owned by Perceus `rc == 0` with `close_once`), `idempotentWrite` effect trait ($`0 \not\equiv 1`$ vs. $`1 \equiv 2`$) certifying `retry`/`hedge`/rewind/coalescing |

### [Part VI — Tooling, Self-Hosting and System Architecture](06-tooling-and-architecture/README.md)

Developer and agent tooling, 3-stage bootstrap, compiler workspace architecture, and cross-cutting consistency invariants.

| Chapter | Title | Scope |
|---|---|---|
| [VI.1](06-tooling-and-architecture/01-tooling-and-ide.md) | Tooling, CLI, LSP & Debugging | `zedc` CLI, LSP server with `↑ #atom` inlays, structured JSON Agent API, mutation testing, doc-fence checks, DWARF5 debugging |
| [VI.2](06-tooling-and-architecture/02-self-hosting-and-bootstrap.md) | Self-Hosting & Bootstrap Architecture | 3-stage `Zed_0` bootstrap (`stage1 -> stage2 -> stage3` byte identity), diverse double-compiling (DDC), pure-Zed migration path |
| [VI.3](06-tooling-and-architecture/03-compiler-architecture.md) | Compiler Architecture & Verification | 6-layer 22-crate acyclic DAG, `O(1)` `ScopeStack` & `O(log F)` foreign symbol resolution (`#145`), `1,327` zero-trust Lean 4 theorems, 31-program falsification corpus, 4-way differential oracle, hardware-PMU `O(n log n)` scaling discipline |
| [VI.4](06-tooling-and-architecture/04-consistency-and-invariants.md) | Cross-Cutting Consistency & Invariants | End-to-end language invariants, corner-case resolutions, cross-chapter coherence rules |
| [VI.5](06-tooling-and-architecture/05-zed-executor-zedsh-and-shell-semantics.md) | `zed` Executor, `zedsh` Shell, Shell Semantics, Stdio & Playground `show` | Standalone `zed` `.zir`/shebang `.zed` interpreter+JIT binary; `zedsh` shell/REPL; backtick `` `cmd`[args] ``, `\|`, `with stderr:`, `=>`, command concurrency/idempotency annotations, `print*`, and `rowspan`-grouped `show(...)` |

### [Part VII — References](07-references/README.md)

| Chapter | Title | Scope |
|---|---|---|
| [VII.1](07-references/bibliography.md) | Bibliography & Theoretical Foundations | Primary research citations across dataflow, set-theoretic types, abstract interpretation, Perceus RC, DBSP, e-graphs, and numerical error analysis |

---

## Suggested Reading Orders

- **Authoring idiomatic Zed (human or LLM system prompt):** [`ZED_AUTHORING_PROMPT.md`](ZED_AUTHORING_PROMPT.md) → drill down into linked chapters as needed.
- **Learning Zed as a programmer:** [I.1](01-philosophy-and-overview/01-design-philosophy.md) → [I.2](01-philosophy-and-overview/02-language-overview.md) → [II.1](02-lexical-and-syntax/01-lexical-structure.md) → [II.2](02-lexical-and-syntax/02-grammar-and-surface.md) → [III.3](03-core-calculus-and-semantics/03-collections-and-remapping.md) → [IV.3](04-type-system-and-verification/03-checking-and-narrowing.md).
- **Understanding the compiler architecture:** [VI.3](06-tooling-and-architecture/03-compiler-architecture.md) → [`../RUST_STANDARDS.md`](../RUST_STANDARDS.md) → the target Part (II, III, IV, or V) → [VI.4](06-tooling-and-architecture/04-consistency-and-invariants.md).
- **Auditing semantics, safety, and verification:** [I.1](01-philosophy-and-overview/01-design-philosophy.md) → [III.1](03-core-calculus-and-semantics/01-kernel-calculus.md) → [IV.1](04-type-system-and-verification/01-set-theoretic-types.md)–[IV.6](04-type-system-and-verification/06-contracts-and-proofs.md) → [V.3](05-compilation-and-runtime/03-optimization-and-certs.md).

---

## Core Architectural Invariants (At a Glance)

1. **Acyclic Value Dependency Graph:** No mutable places; every binding writes once and evaluation order is solely data dependency.
2. **Seven-Generator Kernel:** All surface constructs lower to `fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, and `port`, checked by a 4-way differential oracle (`zed-kernel` == pre-PE JIT == post-PE JIT == standalone AOT ELF).
3. **Explicit Failure Handling:** Loose failure atoms propagate through expressions and **MUST** be handled by explicit atom patterns in a single `else` clause (`else #atom -> fallback`, `else (#a | #b) -> fallback`, multi-arm `else #a -> x, #b -> y`, explicit wildcard `else #_ -> fallback` / `else _ -> fallback`, or `match`). Bare `else` without a pattern + `->` (`E_SYN_BARE_ELSE`) and chained `else ... else ...` (`E_SYNTAX_CHAINED_ELSE`) are rejected.
4. **Strict IEEE Default, Opt-In Approximation:** Floating-point arithmetic uses strict IEEE 754 `f64`/`f32` and bit-identical canonical tree reductions by default; `@approx`, `Fixed(m, n)`, and `Quant(...)` are strictly opt-in and statically error-bound tracked.
5. **Tractable Polynomial Verification Core:** Core domain analysis runs in deterministic polynomial time (`O(n log n)` relational core) with deterministic structural refusal instead of wall-clock timeouts.
6. **Strictly Acyclic 6-Layer Architecture & Conservative Layering:** Every workspace dependency points strictly downward across 6 acyclic layers (Layers 0–4 compiler/runtime + Layer 5 tooling), and every optional verification, staging, or target stratum strictly extends the core language without reinterpreting valid core programs.
