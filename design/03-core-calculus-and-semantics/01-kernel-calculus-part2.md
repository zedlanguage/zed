# Kernel Calculus (Part 2 (§1.7–§1.8))

> **Previous:** [Part 1 (§1.1–§1.6)](./01-kernel-calculus.md)

## 1.7 Metatheory

**Normative.** The kernel satisfies foundational acyclicity, confluence, and
parallelism theorems across all three tiers of the **Three-Tier Algebraic DDG
Stratification** ([I.1 §2](../01-philosophy-and-overview/01-design-philosophy.md#2-the-fundamental-principle))
that license race-free parallelism, incremental evaluation, and exact
reference-counted memory management across the compiler.

### Theorem 1 (Static Dependency Acyclicity)

Let `G = (V, E)` be the static value-dependency graph of a well-typed kernel
program with each `gen` loop's history collapsed to its generation region node
and each `fix` collapsed to its fixpoint region node. Then:

1. Every strongly connected component of `G` with at least one edge lies
   strictly inside a `fix` region or crosses a positive generation step
   (`t - d -> t`, `d >= 1`) of a `gen` region. Top-level and block-local
   non-function value bindings (`let` / `Decl::Bind`) NEVER participate in any
   strongly connected component.
2. Within any single step of `gen`, any `fam`, any `reindex`, any `discard`,
   and any `fold`, the intra-step dependency graph is strictly acyclic (a DAG).

*Consequence:* Break checkpoints `U_k` ([Chapter 4](./04-generations-and-recursion.md))
and derived internal queue capacities ([Chapter 6](./06-ports-capabilities-and-units.md))
always terminate in linear time and cannot form internal deadlock cycles.

### Theorem 1a (Compile-Time Algebraic Trace-Acyclicity & Exact-Version-Binding)

Let `P` be a Zed program elaborated to kernel / ZIR form, and let `Traces(P)`
be the family of all runtime execution traces `T = (V_T, E_T)` reachable under
all well-typed inputs and external port schedules. Each vertex
`v = (site, keypath, ver) ∈ V_T` denotes one immutable computed value or
collection element at static program site `site`, structural keypath `keypath`,
and immutable version/wave stamp `ver`; each directed edge `(u, v) ∈ E_T`
denotes a runtime data dependency (`v` reads `u`) or causal port/barrier
ordering.

Define the well-founded algebraic trace-rank space `(R, <_R)` as the product /
lexicographic order over the three DDG stratification tiers:

```text
rank(v) = (unit_rank, wave_stamp, gen_or_hyperplane, term_rank, branch_subdag_topo, elem_ver)
```

where each component is statically certified according to its DDG tier:

1. **DDG Tier 1 (Static DDGs):** Every module import, top-level value binding,
   block binding, and intra-region expression is ordered by `(unit_rank,
   branch_subdag_topo)` with strict static DAG edges `topo(u) < topo(v)`.
2. **DDG Tier 2 (Dynamic DDGs — Branch-Selected & Versioned Data-Dependent Indexing):**
   - *Branch-selected (`if`, `match`, `else`):* Any runtime branch path selects
     a subset of vertices and edges of the enclosing static DAG, strictly
     preserving `branch_subdag_topo(u) < branch_subdag_topo(v)`.
   - *Data-dependent indexing & atomic batch updates (`a[i]`, `m[k]`, `.patch`,
     `.splice`, keyed `*.`, scatter/gather):* Every dynamic lookup targets a
     specific immutable collection or element version `elem_ver` that is
     strictly committed before the dependent write (`ver(read) < ver(write)` —
     prior generation, prior wave, or pinned snapshot), OR concurrent intra-wave
     writes target provably pairwise-disjoint keys (certified by an algebraic
     injectivity witness, interval/congruence disjointness, `#assertEmpty`, or a
     declared associative/commutative reducer).
3. **DDG Tier 3 (Higher-Order Dynamic DDGs — Unfolding & Self-Similar):**
   - *Loop, generation, and wavefront unrolling:* Every loop back-edge crosses a
     strictly positive generation lag `d >= 1` (`t - d < t`, including bounded
     dynamic lookbacks `t - k` with `k : int[1..=W]`), and every multi-dimensional
     indexed recurrence `dp[p]` satisfies a static hyperplane wavefront vector
     `n ∈ Z^d` such that `n · d_k >= 1` for every dependence vector
     `d_k = p - p_src` (`w(p_src) < w(p)` where `w(p) = n · p`).
   - *Recursive unfolding:* Every dynamic recursive call edge strictly decreases
     a well-founded termination rank `term_rank` certified by a ZIR-bound
     `TerminationCert` (structural subterm descent, Farkas/linear ranking
     measure, lexicographic tuple rank, or explicit `@fuel(n)` countdown) —
     jointly certifying every `gen` loop nested inside the recursive body —
     guaranteeing that the unfolded call DAG is finite and well-founded (or,
     outside `total` mode, strictly acyclic along every finite prefix of the
     definedness partial order `⊑` with cycle rejection `CyclicFix`).
   - *Nested reactive & DBSP waves:* Every reactive dataflow edge carries a
     static Naiad progress summary `Δ(u, v)` over hierarchical
     `WaveStamp = (a, c_1, ..., c_k)` with balanced `EnterScope`/`LeaveScope`
     transitions, and every directed cycle `C` in the static reactive graph
     satisfies `Δ(C) > 0` (`wave_stamp(u) <_p wave_stamp(v)`).

**Theorem 1a.** If `P` passes static checking and its ZIR representation carries
valid algebraic ordering evidence (`TraceOrderCert` / kernel typing derivations),
then for **every** trace `T = (V_T, E_T) ∈ Traces(P)`:

1. **Exact Version Binding:** Every edge `(u, v) ∈ E_T` resolves to a unique,
   immutable version/wave `(site, keypath, ver)` of a value or element; no
   read ever observes an uninitialized or concurrently mutating storage cell.
2. **Well-Founded Trace Acyclicity:** `∀ (u, v) ∈ E_T, rank(u) <_R rank(v)` in
   the well-founded partial order `(R, <_R)`. Consequently `T` is strictly
   acyclic: data races, internal deadlocks, and runtime heap reference cycles
   are mathematically impossible across all three DDG tiers.
3. **Fail-Closed Compilation:** Whenever the compiler cannot construct a valid
   static rank and version-binding witness within its deterministic polynomial
   checking fragment, `P` **MUST** be rejected at compile time with a structured
   diagnostic and closed repair menu.

### Theorem 2 (Contraction & Schedule Confluence)

Let `e` be a well-typed kernel term satisfying Theorem 1a whose `reindex` nodes
satisfy keypath injectivity, whose `fix` nodes satisfy `T-Fix` (monotone and
total over an ACC/stable join-semilattice or definedness lattice), whose `fold`
nodes do not use `Unordered`, and whose `port` operations respect `T-Port`
commutation rules. Then:

1. Every fair evaluation schedule (`Pull`, `Rounds`, `Chaotic`, hyperplane
   wavefront, or parallel work-stealing) either diverges in all schedules (for
   non-total `fix`) or converges to the **unique** least fixed point and
   produces **bit-identical** values and ordered port traces.
2. **Contraction Lemma:** Any finite reduction sequence `e ->* v` under
   equational rewrites from Laws 1–28 preserves denotational meaning,
   exact version binding, and termination (preserving demand-honesty for
   non-total subterms).

### Corollary 3 (Parallelism Bound)

For any `fam(D, f)`, `reindex(m, f, w)`, `discard(m, p, S)`, key-only slice of
a counted `gen`, hyperplane wavefront slice `{ p ∈ D | n · p = w }` of a
Tier-3 multi-dimensional recurrence, or `CanonicalTree` `fold`:

- All mutually incomparable vertices under `rank` (all `|D|` family entries, or
  all `|front(w)|` cells on one wavefront hyperplane `w`) have zero dependency
  path between them and are safely executable in parallel with `O(1)` span
  (for `fam`/`reindex`/`discard`/wavefront front) or `O(log |D|)` span (for
  `CanonicalTree` `fold` and parallel prefix scans).
- Result values — including IEEE floating-point sums and seeded random draws
  keyed by keypath — are **invariant** to worker count `P ∈ [1, ∞)`.

---

## 1.8 Reference Evaluator Operational Semantics (Items (a)–(j))

**Normative.** The executable reference evaluator in
[`crates/zed-kernel`](../../crates/zed-kernel/src/lib.rs) defines the
authoritative small-step/iterative operational semantics against which JIT, AOT,
and optimized backends are differentially tested (`JIT == AOT == kernel`).

| Item | Normative Operational Rule |
|---|---|
| **(a) Evaluation Order & Bubbling** | Strict call-by-value for scalar expressions and function arguments. Loose failure atoms bubble out of strict primitives and calls; multiple failing sibling operands preserve errors (never silently swallowing a type error behind a reduced shortcut). Explicit `else #a -> d` catches only listed atom tags. |
| **(b) Iterative Execution** | Evaluation executes on an explicit heap-allocated frame stack (`Vec<Frame>`) rather than host call-stack recursion, guaranteeing zero native stack overflow even on expressions of depth `>= 50,000`. |
| **(c) Arena & Provenance** | Terms reside in a flat `TermArena` addressed by `Copy` `TermId(u32)` handles with a parallel `Vec<Span>` source table, ensuring deterministic span attachment without heap-pointer side tables. |
| **(d) Equality & Surface Order** | Surface `==` implements structural equality with IEEE float equality (`-0.0 == +0.0`, `NaN != NaN` under `==`, canonical NaN payload). Surface ordering (`surface_order` for keys, sorting, and `Min`/`Max`) defines a total order over all comparable carriers with `-0.0 < +0.0` (IEEE `totalOrder`) for keys while preserving IEEE 754-2019 `minimum`/`maximum` NaN propagation. |
| **(e) Exact & Float Primitives** | `Int` (unbounded two's complement), `Rat` (exact reduced fractions), and canonical IEEE 754-2019 `f64` (plus `f32`/`f16`/`bf16` carriers in `zed-num`). `div` is strictly Euclidean (`div_euclid`, defined for all `d != 0`, `#divByZero` on `d == 0`); `mod` requires a strictly positive modulus (`rem_positive`, always in `0..<d`, `#divByZero` on `d <= 0`). |
| **(f) Canonical Balanced-Tree Fold** | Float reductions (`Default` / `CanonicalTree`) group leaves into exact maximal power-of-two blocks from the left (binary decomposition of length `n`), producing a deterministic balanced binary tree of depth `⌈log2 n⌉` whose rounding error is `O(ε log n)` and bit-identical across sequential and parallel execution. `Compensated` runs Neumaier compensated pairs on the same tree. |
| **(g) Deterministic `Fix` & Rollback** | `Fix` supports `Pull`, `Rounds`, and `Chaotic` schedules via `EvalConfig`. Before evaluating any speculative `Fix` step, the evaluator records a `PortTxMark`; if the step suspends with `Stop::Undefined`, uncommitted `#all`/`log` pushes are rolled back cleanly so all three schedules yield identical values and traces. |
| **(h) Pure Regions & Ports** | Inside `fam`, `reindex`, `discard`, `fold`, and `fix`, `PureRegionCtx` permits `#all` ports, `log`, `#distinctKeys` ports with injective keys, `#keypath` ports over ordered levels, and `#interchangeable` ports (except inside keypathless `fold` operators or definedness-recursion bodies, where draws are rejected). Non-commuting `#none` port ops inside pure regions are rejected. |
| **(i) Lookup Failures & Shadowing** | Family lookup `m[k]` yields `#outOfBounds` when `m`'s domain is a contiguous integer interval (`IntRange` / rank array) and `#notFound` when `m` is a sparse map or general partial function. Closures respect lexical shadowing: lambda parameters mask captured outer bindings of the same symbol. |
| **(j) Demand-Driven Lazy Families** | Families (`FamilyArena` / `LazyFamilyNode`) represent finite ranges (`a..<b`, `a..=b`), unbounded open ranges (`a..`), and chained `fam`/`reindex`/`discard`/`take`/`drop`/`slice` views lazily by need. Queries such as `(0..).map(f).where(p).find(q)` and `(0..).map(f).take(k)` terminate in `O(k)` without attempting to walk an unbounded domain. |

---

## Cross-References

- Value semantics, keypaths, equality, and failure bubbling:
  [Chapter 2: Values, Equality & Failure](./02-values-and-equality.md)
- Remap conservation, witness catalog, reductions, joins, and codecs:
  [Chapter 3: Collections, Remapping & Codecs](./03-collections-and-remapping.md)
- Generations, `initial`, `break;` checkpoints, `patch`/`splice`, and `fix` vs `gen`:
  [Chapter 4: Generations, Loops & Recursion](./04-generations-and-recursion.md)
- Reference implementation:
  [`crates/zed-kernel/src/lib.rs`](../../crates/zed-kernel/src/lib.rs)
