# I.1 — Design Philosophy, Goals & Pillars

[Specification Index](../README.md) › [Part I](README.md) › Design Philosophy, Goals & Pillars

Zed is a general-purpose programming language designed from one foundational premise: **every program's runtime execution trace is statically determinable at compile time to be an acyclic data-dependency graph (DDG)**. This chapter specifies the design goals (`G1`–`G10`), the Fundamental Principle, the Three-Tier Algebraic DDG Stratification and its structural consequences, Universal Partial Evaluation, the query-iteration duality, the architectural pillars (`P1`–`P13`), the core-versus-optional conceptual strata, and Zed's intentional non-goals.

---

## 1. Design Goals (`G1`–`G10`)

Every mechanism in Zed serves one or more of ten explicit goals. These goals are normative design criteria for resolving specification ambiguities and evaluating proposed extensions.

| ID | Goal | Normative Criterion |
|---|---|---|
| **G1** | **Fast, predictable, parallel-by-default execution** | Ordinary sequential-looking Zed code **SHALL** expose maximal safe parallelism across multicore CPUs (and optional GPU/cluster targets) without threads, locks, or async function coloring, while achieving zero-allocation, zero-overhead native performance on scalar and array kernels. |
| **G2** | **Safety without ceremony** | Memory safety, data-race freedom, bounds safety, null absence, and exhaustive failure handling **SHALL** hold by default without lifetime annotations, manual borrow management, or tracing GC pauses. |
| **G3** | **Deterministic, reproducible semantics** | Pure failure-free computations **SHALL** produce bit-identical results regardless of core count, task scheduling, or evaluation order (the narrow absorbing-Boolean-vs-unhandled-failure race in `&&&`/`\|\|\|` is enumerated in the Determinism Contract, [III.6 §6.1](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#determinism-contract)). External nondeterminism **SHALL** enter exclusively through typed capability ports that support deterministic replay. |
| **G4** | **Human and machine ergonomics** | The surface language **SHALL** be concise, familiar, low-ceremony, and mechanically predictable: one canonical meaning per symbol, fast compilation, and actionable diagnostics with concrete counterexamples and machine-verified closed repair menus. |
| **G5** | **Scripting-to-systems spectrum** | The same language **SHALL** scale smoothly from short unannotated scripts to statically verified, bounded-memory, zero-allocation systems and numerical code, without requiring a rewrite when requirements tighten. |
| **G6** | **Unified semantic core** | Arrays, maps, sets, records, blocks, functions, loops, generations, and streams **SHALL** share one morphism model (`K -> V`) and lower into a small, checkable 7-generator kernel calculus. |
| **G7** | **Opt-in progressive rigor** | Written types, refinement domains, physical units, taint policies, laws, proofs, cost bounds, and opt-in precision tradeoffs **SHALL** form optional layers that check or accelerate programs without altering the semantics of core code. |
| **G8** | **Explicitness and zero hidden magic** | There **SHALL** be no implicit numeric coercions, no user-defined operator overloading, no silent lossy conversions, no silent collision overwrites, and no unchecked exceptions. |
| **G9** | **Verifiable compilation** | Every non-trivial algebraic rewrite, fusion pass, or proof discharge **SHALL** be backed by either a small trusted kernel or an independently verifiable certificate, with differential oracle parity across kernel, JIT, and AOT backends. |
| **G10** | **Self-hosted, modular simplicity** | The language and its standard library **SHALL** be expressive enough to implement Zed's own compiler cleanly in pure value-to-value Zed with strictly acyclic architecture and `O(n log n)` scaling. |

### Goal Precedence

When two goals conflict, conflicts **MUST** be resolved in the following order:

1. **Soundness and determinism (`G2`, `G3`, `G8`, `G9`)** outrank performance heuristics (`G1`) and surface brevity (`G4`). An optimization that changes observable semantics without explicit opt-in is invalid.
2. **Explicit opt-in (`G7`, `G8`)** resolves tension between strict defaults (`G3`) and specialized performance (`G1`, `G5`) — for example, strict IEEE `f64`/`f32` and bit-identical tree reductions are mandatory by default, while `unordered` folds, `@approx`, `Fixed(m, n)`, and `Quant(...)` are explicit opt-ins.
3. **Predictable polynomial checking (`G4`, `G10`)** outranks maximal proof completeness: the core checker **MUST** run in deterministic polynomial time and issue structured refusals rather than stalling or timing out on undecidable queries.

> **Note (informative) — Formal Design Limits:**
> Zed's design explicitly respects five mathematical limits of static analysis:
> 1. **Undecidability of arbitrary program properties (Rice's theorem):** Core checking stays inside decidable polynomial fragments (`O(n log n)` relational domains) and moves unbounded theorems to explicit laws and proof obligations.
> 2. **Termination undecidability (Halting problem):** Non-structural recursion and unbounded scans are accepted in normal mode with explicit warnings, and rejected only under `--total` unless termination evidence (`@measure` or structural descent) is provided.
> 3. **Floating-point non-associativity:** IEEE 754 addition and multiplication are not associative; Zed never silently reassociates floats and instead fixes a canonical balanced-tree reduction unless `unordered` or `@approx` is written explicitly.
> 4. **Cost-model approximations:** Asymptotic and hardware cost estimates are bounded over declared models, not universal wall-clock predictions.
> 5. **Trust base minimization:** Proof search and e-graph optimization are untrusted; soundness rests solely on a small, sealed certificate verifier (`zed-verify`) and the 7-generator semantic kernel (`zed-kernel`).

---

## 2. The Fundamental Principle

> **Fundamental Principle (Normative):**
> A Zed program **SHALL NOT** read the "current" value of a mutable memory location. Every binding names an immutable value defined exactly once from values that already exist. The only ordering relation between two pure computations is data dependency.

Mainstream imperative languages treat memory as mutable *places* whose contents change over time. Because reading a place observes whichever write ran most recently, execution order becomes part of program meaning, serializing independent work and creating aliasing, data races, and deadlocks.

Zed replaces mutable *places* with immutable *facts*:

- A local binding `x = e;` asserts one immutable value for `x`. Rebinding `x` in the same scope is a static error.
- An update to a struct or collection (`p with { x = 3 }`) produces a new value; when the old value is at its static last use (reference count `1`), the compiler reuses its storage in place transparently.
- State evolving over time is represented as an indexed sequence of immutable frames (`loop t { initial x = e; x' = step(x); }`), where `x` reads frame `t` and `x'` defines frame `t + 1`.
- Multiple concurrent contributions to one key are never racy writes; they are combined by a declared associative/commutative reducer (`with reducer((+))`) or separated by distinct keys.

### Three Acyclicity Claims

From the Fundamental Principle follow three structural acyclicity guarantees enforced across the specification:

1. **Value-graph acyclicity:** Pure value definitions within any block or module form a directed acyclic graph (DAG). Cyclic *data* structures (such as arbitrary graphs) are modeled explicitly as maps from node identifiers to node records (`Id ->? Node`), never as cyclic heap pointers.
2. **Heap-pointer acyclicity:** Because a newly allocated heap object can reference only objects that already exist, runtime heap pointers form a strict DAG. Heap reference cycles cannot occur, making exact reference counting complete without a tracing garbage collector or cycle detector.
3. **Evaluation-order independence:** Within a block, source lines enforce human-readable top-down scoping (a name is written above its use), yet line order **SHALL NOT** constrain evaluation order. Any valid topological schedule of the pure dependency DAG produces the exact same value.

### Three-Tier Algebraic DDG Stratification (Normative)

Not every useful program has a single fixed dataflow topology known literally at every node before input arrives: real programs branch on runtime values, index collections dynamically, iterate over evolving state, unfold recursive trees, and react to unbounded event streams. Zed unifies all of these under one compile-time discipline — **Three-Tier Algebraic DDG Stratification** — guaranteeing that **every** reachable runtime execution trace is a strictly acyclic Data Dependency Graph (zero data races, zero deadlocks) in which every data dependency binds to a specific, immutable version or wave of a value or element:

| DDG Tier | Graph Class | Runtime Trace Structure | Compile-Time Algebraic Proof Mechanism |
|---|---|---|---|
| **DDG Tier 1** | **Static DDGs** | Exact origin and version of every value dependency is fixed in source (even when runtime scalar payloads are unknown). | Direct static DAG acyclicity over module imports, top-level bindings, block statements, and intra-step expressions (`topo(u) < topo(v)`). Any cycle is an unconditional compile error. |
| **DDG Tier 2** | **Dynamic DDGs** *(branch-selected & versioned data-dependent indexing)* | (a) Conditionals (`if`, `match`, `else`) activate one static subgraph or another induced directly by the source DDG. (b) Data-dependent indexing and associative access (`a[i]`, `m[k]`, `.patch`, `.splice`, keyed `*.` / scatter / gather) select elements dynamically at run time. | (a) Every branch-selected trace is a subgraph of a statically verified acyclic DDG. (b) Every dynamic read binds to a specific, immutable collection or element version strictly earlier than any write (`ver(read) < ver(write)` — e.g., prior wave, prior generation, or pinned snapshot), OR intra-wave writes carry a static disjoint-partition / algebraic injectivity witness (`O(w log w)` intervals/congruences, witness catalog, `#assertEmpty`, or declared associative/commutative reducer). |
| **DDG Tier 3** | **Higher-Order Dynamic DDGs** *(unfolding & self-similar)* | (a) **Loop & generation unrolling:** sequential or wavefront copies of a step DAG connected strictly to earlier copies. (b) **Recursive unfolding:** acyclic DAGs unfolding inside DAGs down to base cases. (c) **Nested reactive / DBSP wave DDGs:** hierarchical `(outer_wave, inner_coord_1, ..., inner_coord_k)` epoch DAGs. | (a) Positive generation lag (`t - d` with `d >= 1`, bounded dynamic `t - k` with `k : int[1..=W]`) or `d`-dimensional hyperplane wavefront (`n · d_k >= 1`) plus acyclic `U_k` break checkpoints. (b) ZIR-bound `TerminationCert` (structural subterm descent, linear/lexicographic ranking measure, or explicit `@fuel(n)`), jointly covering embedded loops. (c) Strict positive Naiad path-summary cycles (`Δ(C) > 0`) across `z^{-k}` delays and balanced `EnterScope`/`LeaveScope` boundaries. |

### Fail-Closed Compile-Time Algebraic Guarantee (Normative)

> **Unifying DDG Acyclicity Mandate (Normative):**
> Across all three DDG tiers — whether a runtime trace's dependency structure is encoded directly in source (Tier 1), selected or indexed dynamically (Tier 2), or unfolded recursively, iteratively, or reactively (Tier 3) — the compiler **MUST** prove **algebraically at compile time** over the full family of reachable runtime traces that:
> 1. **Exact Version Binding:** Every data dependency targets a specific, immutable version or wave of a value, collection, or element (never a mutable memory cell or an uncommitted concurrent write in the same wave).
> 2. **Well-Founded Trace Acyclicity:** There exists a statically certified, well-founded algebraic partial order (`rank(u) < rank(v)`) strictly increasing along every feasible runtime dependency edge.
>
> **Fail-Closed Rule:** Any construct whose exact version binding or trace acyclicity cannot be proved within Zed's deterministic polynomial verification fragment **MUST** fail compilation cleanly with a structured diagnostic and verified closed repair menu (`P10`). The compiler **SHALL NEVER** silently fall back to unchecked runtime ordering, speculative racy mutation, or unverified self-cycles.

Formal metatheory for this guarantee appears in [III.1 §1.7](../03-core-calculus-and-semantics/01-kernel-calculus-part2.md#17-metatheory), with tier-specific rules in [III.4](../03-core-calculus-and-semantics/04-generations-and-recursion.md) (generations, dynamic indexing, wavefronts, `patch`/`splice`, `fix`, recursion), [III.5](../03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md) (nested reactive waves and DBSP), and [VI.4](../06-tooling-and-architecture/04-consistency-and-invariants.md) (reconciled invariants and corner cases).

---

## 3. Structural Consequences

Removing mutable places simultaneously simplifies nine subsystems that mainstream languages solve with separate, interacting mechanisms:

| # | Subsystem | Direct Consequence in Zed |
|---|---|---|
| **1** | **Automatic Parallelism** | Any two pure subgraphs with no dependency path between them are independent and **MAY** execute concurrently on separate cores with zero race conditions and zero user locks. |
| **2** | **Memory Management** | Exact pause-free reference counting with static last-use drops, borrow inference, domain-driven scalar unboxing, and Perceus refcount-1 in-place reuse — zero tracing GC and zero lifetime annotations. |
| **3** | **Bit-Identical Determinism** | Pure parallel maps and canonical balanced-tree reductions yield bit-identical results across `1` to `N` cores. |
| **4** | **Incremental Computation** | Values and ZIR nodes carry alpha-invariant BLAKE3 content addresses and keypaths; editing an input or function recomputes only the downstream dirty cone (DBSP delta propagation and `@memoized` caches). |
| **5** | **Dead-Code & Demand Pruning** | Unused struct fields, unused block exports, and unqueried collection indexes have no downstream dependents and are pruned statically. |
| **6** | **Keypath Provenance** | Every derived element carries a structural keypath across loop indices, collection keys, generations, and stream waves, unifying debugging provenance, error attribution, and distributed partitioning. |
| **7** | **Equational Optimization** | Pure referential transparency allows algebraic rewrite laws, loop/builder fusion, partial evaluation (`mix`), and e-graph equality saturation without alias analysis. |
| **8** | **Capability-Isolated Effects** | External state enters only through explicit capability ports passed to `main(m: MainArgs)`, making unit testing and deterministic execution replay trivial. |
| **9** | **No Function Coloring** | Waiting on a port value is a data dependency in the graph rather than a separate `async`/`await` type world; latency is tracked as an optional facet, not a coloring split. |

### Universal Partial Evaluation as a Unifying Principle

Mainstream languages routinely bolt together a dozen separate, mutually incompatible sub-languages: a type checker, a constant folder, a restricted `const fn`/`constexpr` dialect, templates/`const generics` vs. dynamic vtables, a `#ifdef`/`#[cfg]` preprocessor, proc-macros and external parser/codec generators, a monolithic runtime archive, loop-invariant hoisting, and a reactive/memoization framework. Beneath the surface, nearly all of these are restricted fragments of **one mathematical mechanism: Partial Evaluation (PE)**.

Because every pure Zed subgraph is referentially transparent and every runtime trace is a statically proved acyclic DDG, Zed elevates Partial Evaluation into a **universal architectural principle** spanning the type checker, standard library, runtime, optimizer, code generator, and live tooling (formalized across the five-tier `ChangeStratum` lattice in [V.7](../05-compilation-and-runtime/07-reactivity-and-staging-theory.md)):

1. **Unified static checking & runtime validation (Domain PE):** Safety predicates (division by zero, array bounds, range refinements, contracts) obey one pure `T | #failureAtom` semantics. Partially evaluating a check against `zed-domains` abstract values proves it statically (eliminating the failure atom and runtime check), refutes it statically (emitting a concrete witness), or leaves it residual as a checked runtime guard.
2. **Zero-overhead `S0` metadata projection:** Physical units (`units("m s^-2")`), taint labels, `@erased` ghost proof fields, and symbolic/AD unit calculus are static-stratum (`S0`) projections paired with runtime values; once verified and specialized, projecting away `S0` fields leaves raw unboxed registers with zero runtime cost.
3. **Runtime-as-specialized-Zed (zero monolithic runtime archive):** The pure-Zed runtime is ordinary library code parameterized by an `S0` `TargetSpec` (`os`, `arch`, `cores`, `threads_allowed`, `freestanding`, `has_fpu`, `has_pmu`). Specializing over `TargetSpec` and tree-shaking eliminates unused runtime subsystems down to `0 B`, downgrades single-core/WASI/freestanding reference counting from atomic to non-atomic without a `no_std` fork, and inlines hot slab/reuse/indexing paths directly into user ZIR.
4. **Stage-polymorphic generics, dimensions & type-checked `BuildEnv`:** Generic functions and shaped tensors (`Matrix(rows, cols)`) specialize via `mix` when type descriptors or dimensions sit at `S0` and lower cleanly through witness tables when dynamic. Platform configuration (`BuildEnv`, `TargetSpec`, CPU feature tiers) is an ordinary typed record — every branch is type-checked unconditionally and dead target branches are erased by PE with zero `#ifdef`/`#[cfg]` bit-rot.
5. **Futamura 1st-projection libraries & static `.rodata` maps:** Bijective text/binary `grammar` codecs, format strings, regex matchers, HTTP/gRPC route tables, DBSP query plans, auto-total constant maps (`{ k -> v }`), and first-class static bijective maps (`K <-> V` forward `m[k]` and inverse `m.inv[v]`, `#143`) are ordinary pure-Zed interpreters/structures specialized by `mix` into zero-heap `.rodata` tables and straight-line native loops.
6. **Staged layouts, wavefront schedules & zero-tax EOP/middleware:** Data-representation policies (`Packed`, `SoA`, `NicheTagged`, `InlineSmall`), tiled anti-diagonal DP wavefront schedules, and capability/Effect-Oriented Programming (`Wire`/`Layer`, logging, tracing) specialize away at `S0`/`I1` — devirtualizing production middleware and reducing disabled tracing/debug checks to zero emitted instructions.

---

## 4. Query-Iteration Duality & Three-Region Joins

In Zed, imperative-style loops over collections and declarative relational queries denote the **same semantic morphisms**:

- A `for` comprehension over two generators filtered by a key equality (`for a in xs, b in ys where a.id == b.id { ... }`) elaborates to the same kernel join as a declarative keyspace remap or `.join(...)`.
- Scatter (`words.group(w -> w.len).count`) and gather (`for n in 0..=maxLen { words.where(w -> w.len == n).count }`) share one kernel normal form up to declared domain bounds.
- Secondary indexes are **demand-driven**: declaring a map `Id ->? Row` that is only ever scanned compiles to a flat unindexed array; an index is materialized only when a keyed probe demands it.

### The Universal Three-Region Join Model

Given two morphisms `A` (domain `D_A`) and `B` (domain `D_B`), every key `k` falls into exactly one of three disjoint regions: **left-only** (`D_A \ D_B`), **shared** (`D_A ∩ D_B`), or **right-only** (`D_B \ D_A`). Every binary collection combination in Zed is defined by choosing for each region whether to *keep* it, *drop* it, or *assert empty* (checked statically when domains suffice, or yielding `#assertEmpty` otherwise):

| Operation | Left-Only (`A \ B`) | Shared (`A ∩ B`) | Right-Only (`B \ A`) | Surface Form / Join Term |
|---|---|---|---|---|
| **Inner join** | drop | keep `(a, b)` | drop | `a && b` / `A.join(B, kind: #inner)` |
| **Left join** | keep `(a, #none)` | keep `(a, b)` | drop | `a && ?b` / `A.join(B, kind: #left)` |
| **Right join** | drop | keep `(a, b)` | keep `(#none, b)` | `b && ?a` / `A.join(B, kind: #right)` |
| **Full outer join** | keep `(a, #none)` | keep `(a, b)` | keep `(#none, b)` | `a \|\| b` / `A.join(B, kind: #outer)` |
| **Anti-join (difference)** | keep `a` | drop | drop | `a && !b` |
| **Exact-domain zip / align** | assert empty | keep `(a, b)` | assert empty | `a == b` / `A.zip(B)` |
| **Disjoint union (`++` / merge)** | keep `a` | assert empty (`#collision`) | keep `b` | `A ++ B` (origin-keyed `Seq`) |

---

## 5. Architectural Pillars (`P1`–`P13`)

Thirteen normative pillars bind the specification together. No language feature or compiler pass **MAY** violate any pillar.

| ID | Pillar | Normative Requirement |
|---|---|---|
| **P1** | **Everything is a morphism** | Scalars (`() -> T`), arrays (`int[0..<n] -> T`), maps (`K ->? V`), sets (`T ->? T`), records, blocks, functions, loops, generations, and streams all share one semantic model `K -> V`. Calling and indexing are one operation. |
| **P2** | **Seven-generator core** | Every surface construct **MUST** elaborate to core pure value forms plus seven kernel generators partitioned into Causality Tier 0 pure (`fam`, `reindex`, `discard`, `fold`, `fix`) and Causality Tier 1 causal (`gen`, `port`). |
| **P3** | **Explicit collision handling** | Keyspace remapping (`as ... into ...`) **MUST NOT** silently overwrite colliding keys. Collisions are resolved statically via injectivity witnesses, preserved inner keys, an explicit reducer `><`, or an explicit `#collision` failure union. |
| **P4** | **Set-theoretic types & exact domains** | Types denote sets of values with true unions (`\|`), intersections (`&`), complements (`!`), differences (`\`), structural records, and domain refinements (`int[lo..=hi]`, `f64[finite]`, `Utf8String[len 1..=80]`). |
| **P5** | **Failure as data** | Partial operations return ordinary union types containing loose failure atoms (`#notFound`, `#outOfBounds`, `#divByZero`, `#ioError`, `#syntaxError`). There are no unchecked exceptions and no implicit `null`. Every `else` fallback **MUST** explicitly name the atom(s) it handles (`else #atom -> d`, `else (#a \| #b) -> d`, multi-arm `else #a -> d1, #b -> d2`, or explicit atom wildcard `else #_ -> d`; bare `else d` is rejected with `E_SYN_BARE_ELSE` and chained `else ... else ...` is rejected with `E_SYNTAX_CHAINED_ELSE`). |
| **P6** | **Generational time, never mutation** | Iterative state is modeled as immutable frames indexed by step number (`-1` initial sentinel, `0..` steps) with explicit primed updates (`x'`) and checkpointed `break;` barriers (`#skippedByBreak`). |
| **P7** | **Capability ports & replay** | All external I/O, clocks, randomness, files, sockets, and processes flow through typed ports injected via `main(m: MainArgs)`. Recording port responses enables deterministic replay. |
| **P8** | **Unified facet metadata** | Physical units, taint labels, algebraic properties, storage bounds, target hints, and precision tags all use one typed facet mechanism (`with facet(...)` / `@facet`), inspected via `::`. |
| **P9** | **Universal partial evaluation & staging** | Compile-time computation, static/dynamic domain checking, generic/dimension specialization, target-specialized runtime elimination, grammar/codec derivation, and reactive hoisting share one uniform partial evaluator (`mix`) and `ChangeStratum` lattice over pure Zed — no separate macro language, `const fn` dialect, or textual preprocessor. |
| **P10** | **Actionable 4-part diagnostics** | Every compiler rejection **MUST** provide: (1) a concrete witness or counterexample, (2) exact span and stable rule hash, (3) a verified closed repair menu whose edits compile past the error, and (4) a concise causal derivation. |
| **P11** | **Certificate-verified optimization** | Optimizations beyond the trusted lowering core (algebraic rewrites, fusion, e-graph saturation, proof tactics) emit checkable certificates validated independently by `zed-verify`. |
| **P12** | **Content-addressed identity** | Every top-level unit and canonical ZIR subgraph has a deterministic, alpha-invariant BLAKE3-256 content address enabling exact caching, reproducible builds, and `@hash(...)` dependency pinning. |
| **P13** | **No-surprises invariance (Inviolable)** | Three strict rules that **SHALL NEVER** be broken: **(1) Context invariance** — every operator and core construct has the exact same meaning in every module (no user operator overloading, no implicit coercions); **(2) No ambient semantic modes** — no compiler flag, pragma, or annotation may silently change the semantics of unmodified arithmetic or control-flow syntax (strict IEEE `f64`/`f32` is always the default; opt-in approximation/quantization is locally explicit); **(3) Stratum monotonicity** — enabling any optional verification, staging, or target stratum **MUST NOT** change the parse tree, type, or value of any valid core program that does not invoke it. |

---

## 6. Conceptual Language Strata (Core to Advanced)

Zed is organized from simplest foundational mechanisms to advanced verification, staging, and multi-target execution as strictly conservative conceptual strata:

| Band | Stratum | Scope & Role |
|---|---|---|
| **Core** | **1. Lexical, Syntactic & Kernel Foundation** | Spans, interner, BLAKE3 hashing, exact numerics, PEG syntax & 110-col `CanonFmt`, 7-generator semantic kernel evaluator (`zed-kernel`), shared graph/arena foundations |
| **Core** | **2. Pure Expressions, Types & Native Execution** | Exact intervals, congruences, `O(n log n)` relational domains, set-theoretic types, canonical RVSDG ZIR & Perceus RC planner, bidirectional checking & narrowing, explicit failure atoms (`else #atom ->`), interleaved Check/PE foundation, standalone `< 1 MB` runtime, native JIT/AOT execution |
| **Core** | **3. Structured Data, Pattern Matching & Modules** | Structural `struct`, width subtyping, `with` updates, UFCS methods, `~infix~` calls, arrow-intersection overloads, exhaustive narrowing `match`, acyclic compilation units, transitive capability grants, `@hash` pinning, standard prelude, dominator contification & zero-frame tail calls |
| **Core** | **4. Collections, Joins & Multicore Parallelism** | Persistent vectors/ropes/`Map`/`Set`/`Seq`, keypath remapping & collision witnesses, 3-region joins, canonical balanced-tree & compensated reductions, 28 algebraic laws & Weld fusion, isolated `zed-verify` proof kernel & Lean 4 audit, heartbeat work-stealing runtime |
| **Core** | **5. Generations, Loops, Recursion & In-Place Reuse** | Acyclic DAG `loop` & generations (`initial` carry-forward, `while`/`until`/`break;` `U_k` checkpoints, `::frames` windows), `.patch`/`.splice`, recursive unions & structural termination, Perceus refcount-1 in-place reuse, Value-Hole TRMC, Frame Callables, intrusive `DropQueue` |
| **Core** | **6. Streams, Waves, Ports, Codecs & DBSP** | Capability-gated ports & deterministic test doubles/replay, layered lossless codecs, persistent stores & resilience combinators, ordered streams, hierarchical epoch waves, DBSP incremental Z-set deltas, `@memoized` fact-address dirty-cone caches |
| **Opt-In Rigor** | **7. Facets, Physical Units, Security & Proofs** | Unified `Facet(E, V)` model, dimensional analysis over $\mathbb{Q}^n$ + affine/log units, taint & `@sanitizer`, `@cryptosafe` constant-time lowering, opt-in `@approx`/`Fixed(m, n)`/`Quant(...)`, tensors/linalg, symbolic calculus & AD (`jvp`/`vjp`/`hvp`), `@ensure`/`@invariant`, `law`/`proof`, `zed.proof --replay-only`, `@cost`, `@equivalent` |
| **Opt-In Staging** | **8. Universal Partial Evaluation, E-Graphs, Grammars & FFI** | Full `mix` partial evaluation, `ChangeStratum` reactivity & `ReactivityProfile`, congruence-closure e-graphs with `zed-verify` certificates, bijective text/binary `struct ... grammar`, algebraic theories & `@decides` normalizers, dual-strategy lowering, `@intrinsic` / `--cpu-tiers`, symmetric `O(n)` DAG-preserving C FFI (`@foreign`, `@export("c")`) |
| **Platform** | **9. Self-Hosting, Multi-Target Lowering & Tooling** | Pure-Zed self-hosted `zedc` (`stage2 == stage3` fixpoint, Wheeler DDC), 8-domain `libzed` standard library, zero-external-SDK 7-target cross-compilation, Wasm/MLIR/LLVM/GPU/C-library backends, LSP/MCP/REPL/debugger/ZedDoc, inverse-Futamura live evolution, interactive Wasm docs workbench |

### Three Optional-Stratum Rules (Normative)

Every feature in the opt-in verification, staging, and platform strata **MUST** obey three rules:

1. **Zero cost when unused:** A core program that does not name an optional facet, proof, grammar, or target annotation **SHALL** compile and run with no additional annotations and no semantic change.
2. **Conservative refinement:** Adding a checking annotation (such as `@ensure`, `@invariant`, `units(...)`, `taint(...)`, or `@cost(...)`) **MAY** reject an invalid program or enable a provably equivalent optimization, and **MUST NOT** alter the observable output of an accepted program.
3. **Explicit opt-in for semantic relaxation:** Any feature that permits controlled approximation or non-canonical ordering (`unordered`, `@approx`, `Fixed(m, n)`, `Quant(...)`) **MUST** be written explicitly at the declaration or expression site and tracked through the facet system so strict code cannot silently absorb approximate values.

---

## 7. Intentional Non-Goals

To preserve simplicity, fast compilation, and `P13`, Zed intentionally excludes six features common in other languages:

1. **No user-defined operator overloading or custom precedence:** Built-in operators have fixed precedence and compiler-owned semantics across all programs. User binary functions can be written infix via `a ~func~ b` at a single fixed precedence tier.
2. **No implicit numeric coercions:** Mixing `int`, `f64`, `f32`, and `rat` requires explicit type application (`f64(n)`, `rat(x)`), eliminating silent precision loss and integer-division surprises.
3. **No shared mutable state, raw locks, or manual thread primitives:** Concurrency is derived from the acyclic data-dependency DAG; external coordination happens exclusively through typed ports.
4. **No tracing garbage collector and no surface lifetime parameters:** Exact reference counting with static borrow inference and Perceus in-place reuse handles memory without GC pauses or borrow-checker annotations.
5. **No unchecked exceptions and no pervasive `null`:** Partiality and errors are ordinary union members (`T | #none`, `T | #notFound`, `T | #ioError`), checked exhaustively.
6. **No separate preprocessor or syntactic macro language:** Compile-time specialization, generic decoding, and parser generation operate through ordinary Zed functions specialized by partial evaluation (`mix`) and typed `::zir` / `T::fields` introspection.
