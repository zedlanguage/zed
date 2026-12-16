[Zed Language Specification](../README.md) › [Part VI — Tooling, Self-Hosting, and Compiler Architecture](README.md) › **04 — Consistency, Invariants, and Design Trade-Offs**

# 4. Consistency, Invariants, and Design Trade-Offs

A language with set-theoretic refinement types, exact floating-point determinism, single-assignment generations, incremental DBSP streams, algebraic fusion, and compile-time partial evaluation must resolve deep cross-cutting tensions coherently. This chapter specifies the normative resolution of the thirteen central architectural tensions, maps every surface operation to the single kernel calculus, records the settled corner-case invariants, and summarizes the major design alternatives considered and rejected.

---

## 4.1 Thirteen Reconciled Architectural Tensions

Every tension below is resolved in the specification itself rather than deferred to heuristics or implementation conventions:

1. **Fusion vs. incrementality (opposite demands on the same edge).**
   - *Tension:* Loop/stream fusion eliminates intermediate materializations, whereas incremental cutoff needs retained previous values to compare against.
   - *Normative resolution:* Every value-graph edge carries an explicit **materialization mode** — `fused`, `memoized(cutoff)`, or `delta` — defaulted by region kind (batch regions default to `fused`; reactive/generational regions default to `memoized` at graph separators) and surfaced in IDE inlays. `@fused` (an assertion) and `@memoized` (a request) fail compilation cleanly rather than flipping silently ([ZIR and Memory](../05-compilation-and-runtime/01-zir-and-memory.md), [Streams, Waves, and DBSP](../03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md)). Linear and bilinear DBSP operators propagate deltas without materializing full snapshots.

2. **Floating-point determinism vs. parallel reduction freedom.**
   - *Tension:* Parallel scheduling wants arbitrary reduction tree shapes, whereas IEEE 754 floating-point addition and multiplication are non-associative.
   - *Normative resolution:* Every floating-point fold defaults to the **canonical balanced tree (`tree`)** whose bit-exact result is independent of thread count or schedule; `compensated` runs Neumaier compensated summation on the same canonical tree for accuracy; `unordered` is an explicit, visible opt-out; exact types (`int`, `rat`, proved associative algebras) remain unrestricted ([Numerics and Approximation](../04-type-system-and-verification/05-numerics-and-approx.md)).

3. **Failure atoms vs. reducer algebra.**
   - *Tension:* Lifting a binary reducer over `T | #err` destroys algebraic laws (associativity, identity, distributivity) or breaks bounded space.
   - *Normative resolution:* Reductions NEVER silently lift failure atoms. A fold runs only over a carrier on which its operator is total. A residual **loose** failure atom bubbles out of the reduction (combining distinct failures by set union, which is always associative, commutative, and idempotent regardless of the fold operator); a residual **family** atom is a static error with a closed repair menu. Integer overflow — the other algebra-breaking hazard — is eliminated at the source by exact semantic `int` ([Values and Equality](../03-core-calculus-and-semantics/02-values-and-equality.md)).

4. **Provenance totality vs. memory cost.**
   - *Tension:* Materializing full value lineage at run time for every scalar would bloat memory by orders of magnitude.
   - *Normative resolution:* Provenance is **type-level by default** (keypaths exist structurally at zero runtime cost) and **record-level strictly on demand** — always for failure atoms reaching output, for declared debug/audit scopes, and for lineage-based fault recovery. Provenance is never probabilistically sampled.

5. **Evaluation-order freedom vs. external ports.**
   - *Tension:* Pure regions permit demand-driven and parallel reordering, whereas external I/O must observe a deterministic order.
   - *Normative resolution:* Port writes are strict boundaries ordered deterministically by their rank domain or write keypath. Speculative execution MUST NEVER perform a port write (apart from the as-observed diagnostic log, which no program code may read); only explicitly idempotent-faceted reads may be speculated ([Ports, Capabilities, and Units](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md)).

6. **Speculation and partial evaluation vs. security and taint.**
   - *Tension:* Partial evaluation specializes code on known data; specializing control flow or code generation on attacker-controlled data creates injection and code-explosion channels.
   - *Normative resolution:* Partial evaluation (`mix`) MUST REFUSE to specialize on any value whose taint facet is not statically proved `#clean` ([Facets, Units, and Security](../04-type-system-and-verification/04-facets-units-and-security.md)).

7. **Total single assignment vs. ergonomic iteration.**
   - *Tension:* Strict single assignment with explicit time indices can become verbose in iterative algorithms.
   - *Normative resolution:* The prime convention (`x' = ...`), automatic loop state carry-forward (`0` or `1` writes per reachable branch, with `W_REDUNDANT_SELF_NEXT_ASSIGN` warning on redundant `x' = x;`), default-local bare bindings vs. dot-exposed `.x = e;`, and loop-as-value expressions keep iteration concise while keeping every read unambiguous (previous committed generation on the right, next generation on the left; [Generations and Recursion](../03-core-calculus-and-semantics/04-generations-and-recursion.md), [Default-Local & Dot-Exposed Blocks](../03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md)).

8. **Grouping ergonomics vs. predictable types.**
   - *Tension:* Implicitly auto-grouping colliding keys makes types drift silently; demanding manual injectivity proofs on every flat rekey is unergonomic.
   - *Normative resolution:* Unwitnessed key collisions are always static errors — never silent overwrites or implicit extra nesting levels. Deeper grouping is always written explicitly (`group` or residue patterns), while the spec-fixed witness catalog keeps valid flat rekeys annotation-free and independent of optimizer heuristics ([Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md)).

9. **Content-addressed identity vs. semantic equivalence.**
   - *Tension:* Program equivalence is undecidable, yet caching, pinning, and certificates require stable identity.
   - *Normative resolution:* Program identity is the BLAKE3 hash of the **α-normalized canonical kernel/ZIR form** under a fixed, spec-versioned, provably terminating canonicalization rewrite set (`[AlphaHash]`). Proved user laws rewrite inside verification and optimization only — never in identity hashing.

10. **Tractable verification fragment vs. expressive predicates.**
    - *Tension:* Rich arbitrary-logic refinement types sacrifice predictability and `O(n log n)` compilation speed.
    - *Normative resolution:* Core domain reasoning is capped deliberately at one tractable `O(n log n)` fragment (exact intervals, congruences, finite sets, IEEE `totalOrder` floats, difference/UTVPI/acyclic linear systems) so the exact same engine serves type checking, branch pruning, and combiner synthesis ([Domains and Solvers](../04-type-system-and-verification/02-domains-and-solvers.md)). Predicates outside the tractable fragment route through deterministic structural refusal, explicit runtime guards, opaque refinements checked at boundaries, or checked proofs — never unbounded solver search.

11. **Persistent history vs. in-place mutation speed.**
    - *Tension:* Time-travel debugging and incremental cutoff retain past versions, whereas tight loops demand zero-allocation in-place updates.
    - *Normative resolution:* Controlled by the same edge modality as Tension 1: retained history lives behind `memoized`/`delta` edges using `O(log n)` persistent balanced trees (`[PAM]`), while unshared hot batch paths run in place via Perceus reference-count-1 reuse (`[Perceus]`, `[FIP]`).

12. **"Everything is a morphism" vs. collection modality distinctions.**
    - *Tension:* Treating arrays, maps, sequences, sets, and streams uniformly risks losing ordering, rank, or boundedness guarantees.
    - *Normative resolution:* All collections share one morphism calculus; rank, relative order, boundedness, and self-map properties are carried uniformly as **domain facets** checked by the same type and facet rules.

13. **Dynamic indexing and unfolding expressiveness vs. compile-time DDG acyclicity.**
    - *Tension:* General-purpose programs need conditional branching, runtime-computed collection indexing (`a[i]`, `m[k]`, `.patch`, `.splice`, scatter/gather), iterative loops, recursion, and nested reactive streams — yet static race-freedom, deadlock-freedom, and exact reference counting require every reachable runtime execution trace to be a strictly acyclic DAG with exact version binding.
    - *Normative resolution:* Zed enforces the **Three-Tier Algebraic DDG Stratification** ([Design Philosophy](../01-philosophy-and-overview/01-design-philosophy.md), [Kernel Calculus §1.7](../03-core-calculus-and-semantics/01-kernel-calculus.md)): Tier 1 static value graphs are checked directly for acyclicity; Tier 2 dynamic graphs inherit branch acyclicity from their enclosing static DAG while data-dependent reads and batch updates bind every dependency to a strictly earlier immutable version/wave (or a statically verified disjoint write partition / algebraic injectivity witness); Tier 3 unfolding graphs prove well-founded acyclicity via positive generation lag / `d`-dimensional hyperplane wavefronts (`n · d_k >= 1`), ZIR-bound `TerminationCert` / `@fuel(n)` unfolding, and strictly positive Naiad cycle summaries (`Δ(C) > 0` across balanced `EnterScope`/`LeaveScope` boundaries). Any construct outside what can be certified at compile time fails closed with a structured repair menu.

---

## 4.2 Operations-to-Kernel Compendium

Every surface operation in Zed elaborates into the small 7-generator kernel calculus ([Kernel Calculus](../03-core-calculus-and-semantics/01-kernel-calculus.md)). The table below provides the authoritative correspondence between surface syntax, kernel form, and resulting domain/value guarantees (`L` = statically guaranteed present keys, `U` = statically possible keys):

| Surface Operation | Kernel Form | Resulting Presence (`L`, `U`) and Value Type | Primary Reference |
| --- | --- | --- | --- |
| `m.map(f)` · remap leaf | `reindex(id, f)` | Keys untouched; `L` and `U` preserved; values become codomain of `f`. | [Set-Theoretic Types](../04-type-system-and-verification/01-set-theoretic-types.md) |
| `m.where(p)` · `for ... where` | `discard` by key selector (`for` follows with `fam`) | `L' = ∅` in general; `L₀` retained wherever `p` is statically proved true on `L₀`. | [Set-Theoretic Types](../04-type-system-and-verification/01-set-theoretic-types.md) |
| `f(m)` with loose atom bubbling out of `m` | `discard` selecting failing positions, `fold` of set union over atoms; call `f(m)` when union empty | Call result with stripped `m` (`L`, `U` kept) if no element fails; else failure atom or `#errs(E ->? E)`. | [Checking and Narrowing](../04-type-system-and-verification/03-checking-and-narrowing.md) |
| `m.rekey(f)` | Witnessed `reindex((k, v) ↦ f(v), id)` | `L'` = known images `f(m[k])` over `L`; `U'` = image of `V` under `f`; `card(dom)` preserved. | [Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md) |
| `m.group(f)` | Widening `reindex` | Outer `L'` = statically known classes over `L` (else `∅`); each inner level exact with `card >= 1`. | [Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md) |
| Truncate `(... -> _)` in remap | `discard` at depth | Dropped levels and unreferenced subtrees pruned semantically. | [Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md) |
| `m >< op` · `m.reduce(op)` | `fold(op, ev)` | `V` if `L != ∅`, `op` has declared `identity(e)`, or `else #empty -> fallback` handles it; else `V \| #empty`. | [Set-Theoretic Types](../04-type-system-and-verification/01-set-theoretic-types.md) |
| `m.scan(op)` | Prefix `fold` | `L` and `U` preserved; `#empty` never arises. | [Set-Theoretic Types](../04-type-system-and-verification/01-set-theoretic-types.md) |
| `.sort(...)` / `asc` / `desc` | Order-fold ⨟ widen | Exact adjoined rank level `int[0..<n]` above original keys (rank-keyed `0..<N` source sorts flat). | [Set-Theoretic Types](../04-type-system-and-verification/01-set-theoretic-types.md) |
| `.orderedValues` | Bijective rekey by source total order | Single flat exact rank level `int[0..<N]`, `N = card(m)`, for any source key domain. | [Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md) |
| Join triple · `zip` · difference | Per-region `discard` ⊎ pairing | Per-region join bounds; `zip` asserts equal keyspaces and transfers guarantees. | [Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md) |
| Multi-`emit` body · `flatMap` | `fam` over emit sites + rank | Exact inner level per entry (possibly empty, never a missing key). | [Grammar and Surface](../02-lexical-and-syntax/02-grammar-and-surface.md) |
| `m.image` | `fold` of set union over `{v}`, innermost level out | Set `V ->? V` of all leaf values; `#empty` never arises (identity `{}`). | [Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md) |
| `m.chunkBy(f)` | Widening `reindex` on rank `(t, v) ↦ (run(t), t)` | Exact outer rank `int[0..<runs]`; each inner level exact with `card >= 1`, retaining source rank. | [Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md) |
| `m' = m.patch(delta)` | Outer join + per-key ranked fold | In-map atoms deleted statically wherever domain bounds exclude them. | [Generations and Recursion](../03-core-calculus-and-semantics/04-generations-and-recursion.md) |
| `xs' = xs.splice(delta)` | Range check, keyed `patch` on `(pos, tag, ord)`, rank pass | Rank level of `n + I - D` entries, or `#outOfBounds` before any edit runs (erased if proved in range). | [Generations and Recursion](../03-core-calculus-and-semantics/04-generations-and-recursion.md) |
| `.first` / `.last` / `.maxBy` / `.minBy` | Selection | Includes `#none` unless `L != ∅` (at every traversed level for `.first`/`.last`). | [Set-Theoretic Types](../04-type-system-and-verification/01-set-theoretic-types.md) |
| Indexed recurrences · piecewise `⊎` · keyed `*.` | `fam` / wavefront `gen` over disjoint regions | Static pairwise disjointness (`#assertEmpty` fail-closed), algebraic injectivity for keyed `*.`, and hyperplane wavefront acyclicity (`n · d_k >= 1`); unprovable overlap or cycle is a compile error. | [Generations and Recursion](../03-core-calculus-and-semantics/04-generations-and-recursion.md) |
| `loop` (guarded / `until` / bounded lookback) | `gen(sentinels, step, guard)` or `fix` | History `::frames` on demand; guards typed by the guard-timing rule; lookbacks require proved lag `>= 1` (constant `t - d` or bounded `t - k` with `k : int[1..=W]`). | [Generations and Recursion](../03-core-calculus-and-semantics/04-generations-and-recursion.md) |
| `Stream` · `z^{-k}` delay · nested incremental `fix` | `gen` / `fix` lifted over `ZBatch` with `EnterScope`/`LeaveScope` | Hierarchical `WaveStamp` (`<=p` / `<=lex`), scope-aligned joins, and mandatory `Δ(C) > 0` cycle acyclicity. | [Streams, Waves, and DBSP](../03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md) |
| `x.fold(alg)` on recursive union | Definedness `fix` (one entry per distinct subterm) | Algebra result type `R`; neither `#empty` nor `#none` arises. | [Set-Theoretic Types](../04-type-system-and-verification/01-set-theoretic-types.md) |
| `m with store(...)` | `port` | `L = ∅` always — every stored collection is partial (`K ->? V`). | [Ports, Capabilities, and Units](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md) |

---

## 4.3 Normative Corner-Case Ledger

The following settled corner cases are normative across all implementations:

1. **Empty collections and identities:**
   - Reducing an empty collection yields the operator's declared identity if present; otherwise `#empty` (handled explicitly via `else #empty -> init`).
   - Exact identities: float `+` has identity `-0.0` (NOT `0.0`, since `(-0.0) + (-0.0) == -0.0` while `0.0 + (-0.0) == +0.0`); float `max`/`min` have identities `-f64(#inf)` and `f64(#inf)`; integer `bitOr`/`bitXor` have identity `0` and `bitAnd` has identity `-1` (all ones at every integer width, never `255` at `u8`).
   - Sorting or mapping an empty collection yields empty; `for` over an empty domain yields an empty morphism; `.first`/`.last` of empty yields `#none`.
   - Any lookup, selection, or non-identity reduction whose target level is **statically proved empty** is rejected at compile time as an operation that always fails (even if an `else #empty -> ...` or `else #none -> ...` handler is attached).
2. **Singleton reduction:** Reducing a 1-element collection always returns that sole element regardless of associativity or order.
3. **`group` never creates empty groups:** Every key emitted by `group` has inner cardinality `>= 1`. Subsequent per-group filters may produce empty inner morphisms; unmatched outer-join sides surface `#none`.
4. **Duplicate keys in map displays:** Duplicate literal keys (`{ "a" -> 1, "a" -> 2 }`) are always a compile error, never last-write-wins. Computed display keys not proved pairwise distinct are rejected with a closed repair menu: distinct keys, `| #collision` return type, or explicit `group` + fold.
5. **Semantic key equality across representations:** `int` keys compare strictly by mathematical value regardless of inferred bit width.
6. **Checked casts (`T(x)`) and rounding:**
   - `T(x)` has general type `T | #invalid | #overflow`, with each atom statically pruned whenever the domain checker proves it impossible.
   - `#overflow` fires when a finite numeric value falls outside a bounded integer, `@checked` integer, or character range. Standard IEEE float casts (`f16`, `bf16`, `f32`, `f64`, `f128`, `tf32`) follow IEEE 754 (and the 9 OCP/FNUZ FP8/FP6/FP4/`e8m0` formats follow their per-format `NanPolicy` / `OverflowMode` in [Codegen and Targets §4.8](../05-compilation-and-runtime/04-codegen-and-targets.md)): values exceeding max finite produce signed infinity carrying the static fact `overflow()`, and inexact conversions round ties-to-even carrying the static fact `inexact()` (no `#inexact` atom exists). `@checked` float types convert overflow/NaN/div-by-zero into ordinary loose atoms (`#overflow`, `#NaN`, `#divByZero`).
   - Casting a float (`f32`/`f64`) to `int` via `int(x)` truncates finite values toward zero and yields `#notFinite` on `NaN` or `±Inf` (matching builtin atom `36` in [Runtime and Parallelism](../05-compilation-and-runtime/05-runtime-and-parallelism.md); `@checked` float ops surface `#NaN` / `#overflow`); casting `rat` to `int` truncates toward zero. Explicit rounding functions (`round`, `round(..., ties: #away)`, `floor`, `ceil`, `trunc`, `awayFromZero`) are provided when a specific rounding direction is desired.
   - Integer casts to float are proved exact for `|n| <= 2^53` (`f64`) and `|n| <= 2^24` (`f32`). Materialized collection lengths have spec bound `int[0..=2^48]`, making `f64(xs::len)` exact on materialized collections while carrying `inexact()` on arbitrary potentially lazy `[T]` parameters unless refined.
   - `int(s, base: b)` supports bases `2..=36` (default `10`, digits `0..9` and `a..z`/`A..Z`); string parsing does not apply source-literal leading-zero or `0x` prefix rules (`int("007") == 7`, `int("0x1F", base: 16) == #invalid`).
7. **NaN and infinity casts:** `f64(#NaN)` yields the canonical quiet NaN and `f64(#inf)` yields positive infinity (negative infinity is `-f64(#inf)`), identically across the 15-format `FloatFormat` family (respecting each format's `NanPolicy` / infinity support, e.g., finite-only `f8e4m3`/`f6*`/`f4e2m1` saturate or canonicalize per spec), with neither `#invalid` nor `inexact()`. Casting `#NaN` or `#inf` to `int` or `rat` is a compile error.
8. **Three distinct absence atoms:**
   - Keyed lookup miss: `#notFound` (or `#outOfBounds` on contiguous integer-interval levels such as arrays, strings, and `::frames`).
   - Empty selection (`.first`, `.last`, `.maxBy`, `.minBy`, outer-join missing side): `#none`.
   - Empty reduction without identity: `#empty`.
   - These three atoms NEVER substitute for one another.
9. **Lexicographic `.first` / `.last`:** On nested morphisms, `.first`/`.last` descend to the leaf at the least (greatest) keypath according to each level's order (rank, `Seq` order, or key order).
10. **Stored atoms vs. signaled absence:** A function or map value returning `#notFound` stores `#notFound` as a value — it does NOT make the key absent from `::domain` (a map is a memoized function and must have identical domain under table or code representations). When a lookup, outer join, or `.first`/`.last` signals an absence atom already present in the value type, the checker warns of the ambiguity and suggests `k in m::domain` narrowing or an explicit wrapper atom `#some(v)`.
11. **Failure atoms in loops and `fix`:**
    - In `gen` loops, a failure atom in a primed variable commits normally as data; a guard evaluating to a non-`bool` failure atom terminates the loop with that failure as its result.
    - In `fix` over a declared lattice carrier, the step MUST be **total on the carrier** (a loose atom in a step output is a static error, never a skipped write, because skipping on failure breaks confluence under chaotic iteration).
12. **Sentinel overlap:** Piecewise boundary equations (`d[-1][j] = ...`, `d[i][-1] = ...`) MUST have statically provable pairwise disjoint domains; overlapping domains are always a collision error even when their values would coincide.
13. **Minimal closure capture and generation capture:** A lambda or nested function captures strictly the enclosing bindings read by its body (held via counted references, never retaining unused enclosing bindings). Inside generation `t`, capturing `x` captures committed `x[t - 1]` and capturing `x'` captures `x[t]` — imperative loop-variable capture bugs are unrepresentable. Closure application acts as a single provenance step.
14. **Recursion depth:** Recursion is fenced in definedness-`fix` regions; compiler evaluation uses heap-allocated worklists rather than host call-stack recursion, supporting at least 20,000 nested calls bounded only by available memory. Memory exhaustion aborts the active wave without corrupting prior committed waves.
15. **Division, modulus, and NaN ordering:**
    - Integer `div` and `rat` `/` by zero yield `#divByZero` (static error if the divisor is proved zero).
    - Standard IEEE float division by `±0.0` yields signed infinity with `divByZero()`, and `0.0 / 0.0` yields canonical NaN with `nan()` (`@checked` float types turn these into loose `#divByZero`/`#NaN` atoms).
    - `mod` requires a strictly positive modulus (`m : int[1..]`, returning `#divByZero` if `m <= 0` is not statically ruled out), and `floatMod` requires a finite divisor statically proved `> 0.0`.
    - Floats whose domain may contain `NaN` or carry `inexact()` trigger a static warning as map keys and are rejected as IEEE `<` ranking comparators unless narrowed (`.where(x -> !x.isNaN)`). At runtime, float map keys use IEEE 754 `totalOrder` with canonical quiet `NaN` (`{NaN -> 1} == {NaN -> 1}` is `true`, `{-0.0 -> 1} == {0.0 -> 1}` is `false`).
16. **Empty ranges:** `0..<0`, `a..=b` with `a > b`, and `a..<b` with `a >= b` are valid empty domains.
17. **Shadowing vs. reassignment:** Rebinding a name in a nested scope shadows the outer binding; same-scope reassignment is forbidden (generations with `x'` are the sole indexed state-transition form).
18. **Unused block bindings emit `W_UNUSED_VALUE` (fatal under `--deny-warnings`):** Every bare block-local `x = e` binding in a block, function body, or loop step MUST be read on at least one reachable branch in its scope; otherwise the compiler emits `W_UNUSED_VALUE` (with a closed repair to discard via `_ = e;` or remove the dead binding; promoted to a fatal error under `--deny-warnings`, see [Default-Local & Dot-Exposed Blocks](../03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md)). Explicitly discarding a value requires `_ = e;` (or a `_`-prefixed name), which still MUST handle any loose failure atom (`else #atom -> ...` or `match`) or propagate it into the enclosing block's result type, because `_` never drops failures. Exempt: function/lambda parameters, top-level declarations, generation variables, and dot-exposed `.x = e;` Form 2 record/loop fields.

<pre><code>total(xs: [<b>int</b>]) -&gt; <b>int</b> {
  s = xs.sum;
  t = xs.map(x -&gt; x * 2).sum;
  s + t
  <i>// Replacing the bare tail expression above with:</i>
  <i>// s  // ✗ Block binding that nothing reads: t is unused</i>
}</code></pre>

19. **Structural morphism equality:** `==` on finite morphisms compares domains and values pointwise; internal content hashes are never observable via `==`.
20. **Semantic truncation pruning:** `(... -> _)` semantically eliminates computation of discarded subtrees unless demanded by another live path.
21. **Wave completion vs. stragglers:** Wave outputs emit once the statically derived frontier proves no in-flight work carries that wave stamp; externally late arrivals form a new wave merged by declared window policy, never mutating a closed wave.
22. **Assertions vs. requests:** `@fused`, `@noalloc`, `@preallocated`, and `@cost` are **compile-time assertions** that reject the build when violated. `@stack`, `@memoized`, and `@memoizationArena` are **plan requests** that constrain representation and fail only when a semantic precondition (such as referential transparency of a `@memoized` key or a proven depth exceeding an explicit `@stack` bound) is violated.
23. **Cyclic value bindings are always compile errors (DDG Tier 1):** Top-level and block-local non-function value definitions (`a = b + 1; b = a + 1;`) form a Tier-1 static DDG and **MUST** be strictly acyclic. Value-binding cycles are unconditional compile errors — never silently widened via fixpoint iteration or deferred to run time.
24. **Algebraic injectivity required for keyed concurrent writes (DDG Tier 2):** Inside a `for` loop or indexed family over a domain of size `> 1`, syntactic mention of the loop key in a `*.` target index is insufficient. The index expression **MUST** carry a statically verified algebraic injectivity witness (proving distinct iterations write distinct keys) or be arbitrated by a declared associative/commutative reducer; non-injective or unverified dynamic targets (`grid[i mod 2]*.relax()`, `grid[i * 0]*.relax()`, `grid[idx[i]]*.relax()`) fail closed at compile time.
25. **Zero-offset, forward, and unversioned dynamic self-reads are compile errors (DDG Tier 2/3):** Within any indexed recurrence or `loop` step, reading the current index/step (`a[i]`, `walk::frames[t]`), a forward index/step (`a[i + 1]`, `walk::frames[t + 1]`), or an unversioned/unbounded dynamic offset (`a[k]`, `walk::frames[t - k]` without `k : int[1..=W]`) is an unconditional compile-time error. Dynamic lookbacks are valid exclusively when statically proved strictly positive and bounded (`k : int[1..=W]`) with complete boundary coverage for `-W..-1`.
26. **Joint verification of recursive unfolding and embedded loops (DDG Tier 3):** Structural or measure-based recursion descent alone does NOT certify termination when a recursive function contains an unverified `gen` loop or non-monotone `fix`. Every `TerminationCert` **MUST** bind directly to the ZIR graph and jointly certify both recursive call-edge descent and every embedded loop/fixpoint region inside its body.
27. **Version-pinned snapshot isolation for `store` and `.latest` (DDG Tier 2/3):** Every read inside a `StoreTxn` or reactive `.latest` wave binds to one immutable snapshot pinned at transaction/wave start (`base_gen` / wave stamp `t`). Concurrent commits MUST NOT leak into an active transaction (zero read-skew), and generation counters MUST fail closed on overflow rather than saturating.

---

## 4.4 Summary of Major Design Alternatives Considered and Rejected

The table below records key architectural alternatives evaluated during Zed's design and the concrete reasons each was declined:

| Area | Alternative Considered | Reason Rejected in Zed |
| --- | --- | --- |
| **Semantic core** | Imperative control-flow graph (CFG) + alias analysis | Reconstructing value dependencies, parallelism legality, and incremental cutoffs from arbitrary mutation and aliasing is undecidable and brittle; single-assignment keypaths delete the problem at the source. |
| **Type system** | Full dependent types (Idris/Lean-style) or unconstrained Hindley-Milner + SMT | Full dependent types sacrifice predictable `O(n log n)` automated checking and require interactive proof tactics for routine code; arbitrary SMT search introduces unpredictable solver timeouts and non-deterministic failures. Set-theoretic types over a tractable `O(n log n)` domain fragment deliver decidable checking, narrowing, and synthesis. |
| **Ad-hoc polymorphism** | Global typeclass / trait coherence tables | Global coherence creates orphan-instance restrictions, diamond ambiguities (`[Mathlib]`), and hidden dictionary dispatch. Zed uses explicit arrow-intersection overloads and first-class interface/model values (`[Locales]`). |
| **Error handling** | Exceptions / stack unwinding, or monadic `Result` wrappers with `?` | Exceptions create invisible control-flow edges breaking dataflow graphs; monadic `Result` forces boilerplate wrapping/unwrapping and splits normal values from errors. Set-theoretic union failure atoms (`T \| #atom`) with explicit `else #atom -> fallback` handlers make errors ordinary data eliminated automatically by domain narrowing. |
| **Memory management** | Tracing garbage collector (mark-sweep / generational) or manual borrow-checked lifetimes (`&'a mut`) | Tracing GC imposes multi-x heap overhead (`[HertzBerger]`), pause latency, and weak-reference non-determinism; manual lifetime annotations complicate higher-order, reactive, and data-parallel code. Acyclic value graphs make exact Perceus RC + static reuse (`[Perceus]`, `[FIP]`) leak-free without a cycle collector or lifetime syntax. |
| **Floating-point safety** | Ambient strict/fast-math mode toggles or compiler flags | Ambient toggles silently alter semantics across module boundaries and break composability. Zed keeps strict IEEE 754 `f64`/`f32` everywhere by default, attaches zero-cost static hazard facts (`overflow()`, `inexact()`, …), offers `@checked` float types where traps-as-atoms are wanted, and makes `@approx`/`Fixed`/`Quant` explicit, bounded opt-ins. |
| **Optimizer architecture** | Fixed ad-hoc pass pipeline (trusted passes) | Fixed pass orders suffer from phase-ordering cliffs and silent miscompilation bugs. Zed combines canonical algebraic laws with equality saturation (`[egg]`) where every rewrite emits a witness checked by the isolated sealed `zed-verify` proof kernel. |
| **Incremental caching** | LRU / size-capped caches or weak ephemeron memo tables (`[SalsaLRU]`, `[Ephemerons]`) | Size caps and weak GC eviction introduce order-dependent, history-dependent thresholds that violate determinism. Zed uses refcounted zero-threshold eviction in the LSP and explicit lifetime-scoped `@memoizationArena` regions in runtime code. |
| **Surface syntax** | Implicit bare `else` catch-alls; implicit operator precedence across unrelated groups | Bare `else` silently swallows newly introduced failure atoms during refactoring — Zed mandates explicit `else #atom -> fallback`. Unrelated operator groups require parentheses (`[Fortress]`) to prevent silent precedence errors; explicit operators (`~infix~`, `><`, `as ... into`, `^`, `.patch`, `.splice`, `initial`, `::frames`) keep every semantic operation visible and canonical. |
| **Backend & bootstrap** | Multiple parallel Rust backends (Cranelift + LLVM + custom IR) before self-hosting | Maintaining multiple backends in Rust duplicates work that must be rewritten on self-hosting. One clean Cranelift SSA JIT+AOT backend carries the Rust bootstrap host; multi-target lowering (`#wasm`, MLIR/LLVM, `#gpu`, `#cluster`, `#mcu`) and pure-Zed 7-target native emitters/linkers are authored cleanly once directly in pure Zed. |
| **FFI & isolation** | Raw unchecked C pointers or copying trees per call | Unchecked pointers defeat memory and taint safety; naive tree copying turns shared DAGs into exponential `O(2^n)` payloads. Zed provides `O(N)` DAG-preserving C FFI (`@foreign`, `@export("c")`), explicit `Assumed(site)` boundary tracking, sealed object symbol boundaries, cryptographic native-bundle locks, and OS-sandboxed process isolation (`[RLBox]`). |
| **Package & agent storage** | Dual binary AST/graph database synchronized with text projections | Maintaining a mutable binary graph database alongside text files creates split-truth merge conflicts, diff opacity, and external-tool incompatibility. Zed keeps `.zed` files as the sole canonical source, pairing lossless canonical formatting and content-addressed ZIR caches with scoped structural CLI tooling (`zedc view`/`query`/`edit`/`rewrite`/`dev`). |
| **Verification & proofs** | Hardcoded library-specific proof predicates in compiler/verifier crates, or arbitrary search timeouts | Baking library theories into compiler or verifier crates bloats the TCB and couples core passes to ecosystem APIs; search cutoffs make builds nondeterministic. Zed keeps `zed-verify` small and general (3-opcode Farkas/Chvátal linear replay, e-graph certificates, 10-constructor LCF `Proof`, user-level `#reflect`/`@decides`) with strict search-vs-replay separation (`zed.proof` + `--replay-only`). |
