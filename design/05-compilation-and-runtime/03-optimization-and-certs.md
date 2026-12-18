# 5.3 Optimization, Fusion, Parallel Synthesis, and Verification Certificates

This chapter specifies Zed's **proof-carrying optimization pipeline** (`zed-opt`), its **independent certificate verifier** (`zed-verify`), algebraic and e-graph normalization, loop/builder fusion, automatic parallelization and fixpoint synthesis, exact convolution, rope string rewrites, debug-build location filtering, and cross-compiler optimization methodology.

---

## 1. Optimization Principles and Soundness Contract

**Normative:** Every optimization in `zed-opt` operates on validated ZIR (`ZirModule`) and obeys three inviolable invariants:

1. **Semantic preservation under strict defaults:** Exact `Int`/`Rat` and fixed-width/sub-byte integer (`i1..=i128`, `u1..=u128`, `t1_58`) semantics, single-`else` multi-arm failure-atom semantics, DAG release ordering, and strict IEEE 754 rounding across all 15 floating-point formats (`f128`..`f4e2m1` + `e8m0`, with canonical quiet NaN) are strictly preserved. Floating-point reassociation, contraction, or precision trade-offs are **forbidden** unless the expression explicitly carries `@approx(relErr:, absErr:)` or uses a canonical balanced-tree compensated reduction (see [05-numerics-and-approx.md](../04-type-system-and-verification/05-numerics-and-approx.md)).
2. **Polynomial boundedness:** No optimization pass may exhibit exponential worst-case blowup. E-matching over associative-commutative operators uses `O(m log m)` flattened multisets; saturation and fusion run under explicit work/node limits with deterministic fallback.
3. **Witness-carrying certificates:** Every transformation emits a machine-checkable `RewriteCertificate` verified independently by `zed-verify`, which has **zero dependency** on `zed-opt` or `zed-check`.

---

## 2. Rewrite Rule Sources

Rewrites draw from exactly three vetted rule sources:

### 2.1 The 28-Law Core Algebraic Catalog

Built into the compiler and verified against the kernel semantics (`zed-kernel`). Law numbering matches the authoritative 28-law kernel catalog in [01-kernel-calculus.md §1.6](../03-core-calculus-and-semantics/01-kernel-calculus.md#16-complete-28-law-algebraic-catalog) (scalar algebraic identities, AC flattening, and projection cancellation run in Tier 1/Tier 2 normalizers in §3):

| Group | Laws (28 Total) | Example Transformation |
|---|---|---|
| **Group A: Family Construction, Remapping, and Filtering (1–6)** | Identity Reindex (`1`), Reindex Fusion (`2`), Fam-Reindex Fusion (`3`), Discard Identity & Fusion (`4`), Discard-Reindex Commutation (`5`), Disjoint Union Distribution (`6`) | `reindex(reindex(m, f, w1), g, w2) -> reindex(m, g ∘ f, w2 ∘ w1)` |
| **Group B: Reductions, Folds, and Dead Code (7–11)** | Empty Fold (`7`), Singleton Fold (`8`), Fold over Disjoint Union (`9`), Map-Reduce Fusion (`10`), Demand-Honest Dead Pruning (`11`) | `fold(reindex(m, (k, v) -> (k', g(k, v)), w), op, z, P) -> fold_fused(m, (acc, k, v) -> op(acc, g(k, v)), z, P)` |
| **Group C: Fixpoints, Generations, and Failure Bubbling (12–18)** | Fix Unfolding (`12`), Fix Fusion / Rolling (`13`), Gen Unfolding & Boundary Peeling (`14`), Gen Key-Only Split (`15`), Failure Strictness & Bubbling (`16`), Explicit `else` Recovery (`17`), Conditional Commuting Conversion (`18`) | `else(#a, [#a -> d_a, #b -> d_b, ...]) -> d_a` (simultaneous single-`else` dispatch without re-catching `d_a`; non-atom values bypass recovery) |
| **Group D: Domains, Joins, Ports, Lookups, and Order (19–28)** | Empty / Singleton Fam (`19`), Discard-Fam Fusion (`20`), Join Algebraic Equivalence (`21`), Predicate Pushdown (`22`), Port Commutation Barrier (`23`), Lookup Through Fam / Reindex / Discard (`24`), Lookup Through Reduce-by-Key (`25`), Order-Preserving Reindex (`26`), Rank-Pass Bijection & Sort Stability (`27`), Order Reversal & Dual Fold (`28`) | `discard(join(A, B), p_A, S) -> join(discard(A, p_A, S), B)` |

### 2.2 Domain-Fact Rewrites

Consuming `EdgeFact.domain` summaries computed by `zed-domains`:
- **Check elimination:** Elides `#divByZero` checks when `0 ∉ interval`, `#outOfBounds` checks when `0 <= i < len`, and `#intOverflow` traps when exact `Int` intervals fit within machine `i64` / `u64`.
- **Congruence strength reduction:** Replaces exact division/modulo by powers of two or known divisors (`x ≡ 0 (mod 2^k)`) with shifts and masks.
- **Finite-set branch pruning:** Eliminates impossible `match` and single-`else` multi-arm `ElseHandle` arms when the scrutinee domain is disjoint from the arm's pattern set.

### 2.3 Proof-Grade User Laws (`@law`)

Users may declare algebraic laws on custom types and functions (e.g., declaring a custom matrix or monoid operation associative, commutative, or having an identity element).
- **Normative:** A user `@law` enters `zed-opt`'s active rewrite table **only** when discharged to `Grade::Proved` by `zed-verify` (see [06-contracts-and-proofs.md](../04-type-system-and-verification/06-contracts-and-proofs.md)). Laws backed only by `@assume` (`Grade::Assumed`) are never applied silently in verified builds.

---

## 3. Two-Tier E-Graph Saturation and Algebraic Normal Forms

### 3.1 Tier 1: Acyclic Linear Canonicalizer (`O(V + E)`)

Before constructing any e-graph, Tier 1 makes a single topological pass over each ZIR region performing deterministic local reductions:
- Exact constant folding (`ConstFoldI64`, exact `Int`/`Rat`, canonical `f64`/`f32` literals via `zed-num`),
- Projection and dead-node elimination,
- Canonical argument ordering for commutative ops,
- Trivial identity/annihilator simplification.

Most boilerplate redundancies vanish in linear time without ever allocating an e-node.

### 3.2 Tier 2: Bounded Equality Saturation with Flattened AC Multisets

Regions that benefit from algebraic restructuring (inner numerical loops, query/join plans, symbolic expressions, auto-diff graphs) enter Tier 2 equality saturation:

1. **Flattened sorted AC multisets (`O(m log m)`):** Every associative-commutative operator (`+`, `*`, `and`, `or`, `min`, `max`, set union/intersection) is represented natively as a single n-ary e-node whose children are stored in a **canonically sorted multiset** of e-class IDs rather than nested binary trees.
   - This eliminates the combinatorial `O(2^m)` / Catalan e-graph explosion caused by naive binary `(a + b) + c == a + (b + c)` rewriting.
   - E-matching an AC pattern of size `k` against an AC multiset of size `m` executes in `O(m log m)` via sorted multiset intersection.
   - When multiple overlapping AC rules match simultaneously, a **non-backtracking ordered pass** deterministically selects rule order by specificity, preventing exponential search backtracking.
2. **Abelian-group and sparse commutative-ring normal forms:**
   - Linear combinations over `Int`/`Rat` normalize to canonical sorted sparse coefficient maps `Σ c_i · v_i + c_0`.
   - Polynomial sub-DAGs normalize to canonical sparse multivariate polynomials (sorted lexicographically by monomial) within an explicit term-count bound.
   - **Schwartz-Zippel rapid refutation:** When verifying whether two large algebraic DAGs are equivalent before investing in symbolic expansion, `zed-opt` evaluates both DAGs at deterministic pseudo-random points modulo large primes (`p > 2^61`). A mismatch yields an immediate concrete counterexample witness in `O(n)` time; only matching candidates proceed to exact symbolic normalization and certificate emission.
3. **Bottom-up cost extraction:** Once saturation reaches fixpoint or hits its explicit iteration/node budget, a bottom-up dynamic program extracts the minimum-cost acyclic ZIR DAG according to the target cost model ([05-runtime-and-parallelism.md](./05-runtime-and-parallelism.md)), taking shared subexpressions (DAG sharing) into account.

---

## 4. Weld Loop/Builder Fusion and Coroutine Flattening

### 4.1 Weld Loop and Builder Fusion

Pipelines of collection producers and consumers (`fam`, `reindex`, `discard`, `fold`, `map`, `filter`, `flatMap`, multi-aggregate reductions) are fused using Weld-style parallel loop + builder IR lowering:

| High-ZIR Pattern | Fused Builder | Intermediate Allocation |
|---|---|---|
| `map` / `filter` / `flatMap` -> array | `Appender(T)` (segmented per-worker buffer merged in `O(p)`) | Zero intermediate arrays |
| `fold` / `sum` / `min` / `max` | `Merger(T, op)` (thread-local accumulator + tree combine) | `O(1)` registers |
| `groupBy` / `reduceByKey` | `DictMerger(K, V, op)` / `GroupMerger(K, V)` | Single output map |
| Indexed scatter / histogram | `VecMerger(T, op)` (in-place when unique; per-worker merge when parallel) | Single output vector |

Multiple consumers reading the same producer (`(sum(xs), max(xs), count(xs))`) undergo **horizontal loop fusion**, executing a single memory pass over `xs` with all accumulators live in registers.

### 4.2 Implicit Generator and Coroutine Flattening

Lazy collection producers and stateful pull-streams (`gen`, ranges, nested comprehensions) are flattened into single zero-allocation `Theta` state machines:
- No heap-allocated coroutine frames,
- No indirect iterator vtables,
- Direct register-carried loop induction variables eligible for SIMD vectorization.

### 4.3 Layout-Abstract Deforestation and Bijective Dimension Remapping

**Normative:** Because High-ZIR `Fam`, `Reindex`, `Group`, and `Discard` nodes specify logical keypaths strictly decoupled from physical storage ([01-zir-and-memory.md](./01-zir-and-memory.md#13-core-nodekind-operations-and-derived-constructs), [03-collections-and-remapping.md](../03-core-calculus-and-semantics/03-collections-and-remapping.md#logical-keypaths-vs-physical-memory-layout)), `zed-opt` performs two complementary layout optimizations prior to Low-ZIR lowering:

1. **Zero-materialization deforestation:** When a producer morphism's output feeds exclusively into fusible consumers (`Fam`, `Reindex`, `Discard`, `Fold`, or joins), no backing container is allocated for the intermediate keyspace; producer-consumer fusion streams elements directly through loop indices and registers.
2. **Compiler-chosen bijective dimension remapping and `is_affine` non-affine swizzle guard:** When a morphism is materialized (e.g., reused across multiple consumers or staged for cache locality, SIMD lanes, or GPU memory coalescing), `zed-opt` may wrap the materialized storage in any witness-certified **bijective** remapping `π` (Catalog Entries 2, 7, 8, or 10 — such as row-major `(r, c)` ↔ column-major `(c, r)`, blocked/tiled coordinates, bank-conflict-free GF(2) bit-swizzles, or AoS ↔ SoA) and fuse `π⁻¹` into every consumer's indexing expression. Because `π` is a bijection protected by the Remap Conservation Law, distinct keys never collapse, logical keypaths remain invariant, and `zed-verify` certifies the rewrite directly via `Reindex`-`Reindex` / `Reindex`-`Fam` composition (Laws 2–3). **Normative `is_affine` guard:** Any strength-reduction, linear stride-stepping, or contiguous vector-load pass MUST check `cert.is_affine == true`; whenever a Catalog Entry 10 XOR bit-swizzle layout sets `is_affine == false`, linear stride-stepping is forbidden and address computation MUST preserve the exact two-level affine+XOR mapping.

### 4.4 Cross-Function Producer-Consumer Fusion and Consumer Hoisting

**Normative:** Collection deforestation extends across function boundaries whenever a pure collection producer feeds a consumer without the intermediate collection escaping (`consume(produce(xs))`, `f3(f2(f1(xs)))`):

1. **Inter-procedural producer-consumer hoisting (`cross_fn_fuse`):** When a non-escaping producer function's output flows directly into a counted `Theta` or Weld-fusible consumer callee, `zed-opt` hoists and fuses the consumer body directly inside the producer loop so elements stream in registers with **`0 B` intermediate heap allocation**. If a candidate pair fails structural or purity preconditions (escaping reference, impure port edge, or `@cryptosafe` boundary crossing), the pass rolls back atomically with zero code bloat.
2. **Recursive, TRMC, and stream deforestation:** Recursive algebraic-tree producers feeding `.fold` consumers (`RecDeforest`), chained Value-Hole TRMC stages (`TrmcStageFuse`), and DBSP push-pull stream chains (`FusedPushPull`) fuse analogously while preserving exact Perceus ownership balance and emitting verifiable `RewriteCertificate` steps.

---

## 5. Parallelization and Fixpoint Synthesis Dispatch

**Normative:** `zed-opt` automatically recognizes structural loop, fold, and fixpoint patterns in ZIR and lowers them to asymptotically optimal parallel or best-first algorithms according to the following closed dispatch table:

| Pattern Recognized | Required Proof / Property | Synthesized Algorithm | Work | Parallel Span / Depth |
|---|---|---|---|---|
| **Associative `fold`** (incl. compensated `f64` sum) | Proved associative `op` (or canonical tree sum) | **Balanced Tree Reduction** | `O(n)` | `O(log n)` |
| **Finite-State Loop (`ScanFSM`)** | Loop-carried state inhabits finite set `S` (`size(S) <= k`) | **Parallel Blelloch Prefix Scan** over state-transition maps `S -> S` | `O(n · size(S))` | `O(log n)` |
| **Linear / Affine Recurrence** | `x_i = A_i · x_{i-1} + b_i` over a semiring (`k × k` state) | **Semiring Matrix Prefix Scan** | `O(n · k^3)` | `O(log n)` |
| **Sequential Fold Pair / Auxiliary State** | Matching left/right folds (**Third Homomorphism Theorem**) or affine/scalar template (**AUX-homsynth**) | **Synthesized List Homomorphism** (parallel map-reduce with synthesized `⊕`) | `O(n)` | `O(log n)` |
| **Constant-Coefficient Linear Recurrence** | `x_n = A · x_{n-1}` with loop-invariant `k × k` matrix `A` | **Repeated Matrix Squaring** (`A^n · x_0`) | `O(k^3 log n)` | `O(log n)` |
| **Monotone Relational `fix`** | Monotone Datalog / set-inclusion step `S_{t+1} = S_t ∪ F(S_t)` | **Semi-Naive Delta Fixpoint** (`Δ_{t+1} = F(S_t, Δ_t) \ S_t`) | Proportional to newly derived facts | Parallel per delta wave |
| **Closed-Semiring Graph Closure** | Linear fixpoint `X = B ⊕ A ⊗ X` on directed graph `G` (SCC sizes `c_i`) | **Tarjan-SCC Block-Triangular Bellman Closure** (diagonal SCCs solved by Kleene closure, DAG propagated topologically) | `Σ O(c_i^3) + O(E)` (respects Kerr `Ω(n^3)` dense lower bound) | `O(max_i (c_i · log c_i) + dag_depth)` |
| **Selective & Superior Fixpoint** | Semiring is **selective** (`a ⊕ b ∈ {a, b}`) and **superior** (`a ⊗ b >= a, b`; e.g., non-negative shortest paths, Viterbi) | **Knuth-Dijkstra Best-First Fixpoint** (priority queue, each node settled once) | `O((V + E) log V)` | Sequential priority wave or Δ-stepping |
| **Arbitrary-Shape Tree Reduction / DP** | Associative/semiring tree fold over unbalanced algebraic tree | **Heavy-Path / Rake-Compress Tree Contraction** | `O(n log n)` | `O(log^2 n)` |
| **Monotone Distributed / Parallel Subgraph** | Proven monotone under **CALM** theorem | **Coordination-Free Parallel Execution** (barriers strictly at non-monotone ops) | `O(work)` | Zero barrier latency inside monotone cones |

> **Note (Complexity & I/O Floor Policy):** Three established complexity floors govern linear-algebra lowering in `zed-opt`: (1) **Semiring closure** obeys Kerr's `Ω(n^3)` lower bound whenever additive inverses are absent, so the cost model reports exact Tarjan SCC block sizes in `::cost`; (2) **Strict IEEE 754 `matmul`** remains `Θ(n^3)` by default because floating-point non-associativity and componentwise accuracy forbid silent Strassen-style rewrites (fast finite bilinear schemes fire automatically only on exact rings via checked-in `BilinearCert` + `@equivalent` crossovers, and on floats strictly under explicit `@approx(...)` + `BilinearCert` + `FPTaylor`); and (3) **Memory traffic** obeys the Hong–Kung `Ω(n^3 / sqrt(M))` I/O lower bound for cache capacity `M`, making hierarchical `ZirLayout` cache/register tiling and memory-coalesced swizzles the primary real-world lever rather than galactic asymptotic matrix-multiplication exponents. Compile-time tensor-rank search (NP-hard), border-rank (`ε -> 0`) degenerations, and galactic asymptotic crossovers exceeding Zed's `2^48` collection bound are explicitly forbidden.

### 5.1 Automatic Recursive-to-DP Lowering (`rec_dp`)

**Normative:** Pure top-level recursive functions whose self-calls shift `d >= 1` integer coordinates by constant affine offsets (while forwarding invariant parameters such as arrays or strings unchanged) are lowered automatically and fail-closed into iterative loops, preserving exact semantics across all inputs (including negative coordinates and arbitrary-precision `BigInt`):

| Recursive Shape | Automatic Lowering | Complexity |
|---|---|---|
| **1D constant-coefficient linear (`L <= 4`)** (e.g., `fib(n)`) | Exact companion-matrix binary exponentiation | `O(L^3 log n)` time, `O(1)` space |
| **1D general bounded-lag (`L <= 8`)** (e.g., nonlinear `f(n - 1) + f(n - 2) + n`) | Rolling `L`-register `Theta` scalar ring (`0 B` heap) | `O(n)` time, `O(1)` registers |
| **`d`-D bounded-lag (`d >= 2`)** (e.g., recursive Levenshtein `lev(i, j)`, 2D/3D LCS, skewed grid DP) | Certified separating hyperplane + unimodular skew into tiled `d`-D affine wavefront with `O(frontier)` ring buffer | `O(Π N_r)` time, `O(N^{d-1})` frontier memory |

### 5.2 General `d`-D Affine Wavefront Auto-Vectorization, Parallelization, and Nested-Loop Lowering

**Normative:** Array-builder recurrences (`d[i][j] = ...`), lowered `d`-D recursive DP nests (§5.1), and general nested `Theta` loops share one unified affine wavefront and loop-nest lowering engine (`loop_nest_opt`):

1. **Certified separating hyperplane & unimodular skewing:** Given dependence vectors `{d_k}`, the planner computes a minimal integer separating hyperplane normal `n` (`n · d_k >= 1` for all `k`), a verified unimodular integer shear pair `(U, U^-1)` (`U · U^-1 = I_d`, `det U = ±1`, `U d_k >= 0`), and an intra-hyperplane SIMD step vector `v ∈ ker(n) ∩ Z^d \ {0}` minimizing linear memory stride. Because `n · v = 0` while `n · d_k >= 1`, the `W` cells `p, p + v, ..., p + (W - 1)v` along each hyperplane are provably data-race-free and execute as a single SIMD strip.
2. **Quantum-gated multicore dispatch & `S0` serial collapse:** Above the calibrated work quantum (`65,536` cells) on multicore targets, independent tiles on each hyperplane wave `w = n · t` dispatch in parallel across cores via `HeartbeatScheduler` with an `O(frontier)` ring buffer (`O(min(m, n))` in 2D, `O(N^2)` in 3D), preserving bit-identical `1-core == N-core` outputs. Below the quantum — or whenever `--single-core` / `--no-threads` specializes `TargetSpec` at `S0` — the nest collapses directly to L1-resident serial SIMD with zero thread-pool overhead.
3. **Nested-loop invariant reduction hoisting & unit-stride modulo strength reduction:** In nested loops whose inner exact-integer reduction is invariant with respect to outer indices (guarded against 0-trip `#divByZero` traps and strictly refusing unannotated floats), `nested_licm` hoists the inner reduction out of the outer loop (`O(N^2) -> O(N)`). For unit-stride `j mod u` / `(i + j) mod u` recurrences with positive loop-invariant `u`, `iv_mod_sr` replaces per-iteration hardware `idiv` with one pre-header remainder plus a branchless wraparound counter, unlocking SIMD vectorization and multicore outer-loop chunking.

---

## 6. Specialized Domain Optimizations

### 6.1 Exact NTT + CRT Integer and Rational Convolution

When a nested sum or polynomial product matches the discrete convolution pattern `c[k] = Σ_{i+j=k} a[i] · b[j]` over exact `Int` or `Rat` (with `n` above the calibrated schoolbook / `BilinearCert`-verified Karatsuba–Toom–Cook crossover):

1. `zed-opt` lowers the `O(n^2)` loop to a **Number-Theoretic Transform (NTT)** evaluated modulo `r` word-sized NTT-friendly primes `p_1, …, p_r` chosen so `Π p_j > 2 · n · M_a · M_b` (derived from `zed-domains` coefficient bounds or dynamic max-magnitude inspection).
2. Results are reconstructed losslessly via exact refusal-safe **Chinese Remainder Theorem** (`zed-num::arith`).
3. **Complexity & exactness:** `O(n log n)` work, `O(log^2 n)` parallel span, and **bit-for-bit exactness** with zero floating-point rounding drift. Across all spec-admissible materialized collection sizes (`<= 2^48`), `O(n log n)` NTT + CRT (bridged by `BilinearCert`-verified Karatsuba/Toom–Cook below crossover) dominates every galactic sub-`n log n` asymptotic construction.

### 6.2 F1–F3 String-Slice Byte-Offset Rewrites on Finger-Tree Ropes

UTF-8, UTF-16, and UTF-32 string operations on immutable ropes (`zed-rt::rope` / augmented finger-tree ropes) undergo three dedicated rewrites:

| Rewrite | Trigger | Effect |
|---|---|---|
| **F1 (Boundary Proof Elision)** | `zed-domains` / provenance proves byte offsets come from UTF-8 char boundaries (e.g., `find`, `split`, regex match, or previous valid slice) | Elides `#invalidUtf8` boundary validation scans (`O(1)` unchecked slice). |
| **F2 (Multi-Encoding Finger-Tree Indexing)** | Indexing or slicing by Unicode scalar (`char`), UTF-8 byte, or UTF-16 code unit | Uses monoidal `(bytes, chars, utf16_units)` subtree annotations on rope nodes for `O(log n)` seeking across all three encodings without flattening. |
| **F3 (Slice-Composition Fusion)** | Chained slices `s[a..b][c..d]` or slice-of-concatenation `(s1 ++ s2)[a..b]` | Fuses into a single byte-offset range query `s[a+c .. a+d]` or routes directly to the non-empty sub-rope without allocating intermediate slice headers. |

### 6.3 Finite Closure Families (Defunctionalization)

When closure escape/flow analysis determines that every closure reaching an indirect `Apply` site belongs to a known finite set `{λ_1, …, λ_k}`:
1. Each closure `λ_i` is represented by a compact integer tag `i` plus a flat value record of its captured variables (no function pointer, no heap closure wrapper if unboxed).
2. The indirect `Apply` rewrites into a direct `Gamma` branch over `i ∈ {0..k-1}`, calling each `λ_i` directly—unlocking inlining, Perceus borrow inference, and loop fusion across higher-order combinators (`map`, `fold`, custom comparators).

### 6.4 Predicated-Tail Vectorization, Boundary-Unswitched Tiling, `FastDiv`, Unsigned Bounds Checks, and Reproducible Autotuning

**Normative:** Pure compiler-internal lowering passes over declarative `Fam`/`Fold`/stencil/tensor RVSDG regions enforce five additional zero-ceremony optimizations without altering observable semantics:

1. **EVL predicated-tail vectorization:** Non-multiple loop remainders lower to a single Effective Vector Length (EVL) masked/predicated vector tail iteration rather than an unrolled scalar epilogue wherever the target supports lane predication (AVX-512, SVE, RVV, GPU warp masks).
2. **Three-region boundary-unswitched tiling (`tile_middle_unswitch_boundaries`):** Tiled loops and generational stencils split into three disjoint index intervals — left boundary, interior middle, and right boundary — hoisting all boundary guards out of the interior region so `zed-domains` statically proves interior accesses in bounds (`0 <= i < len`) and emits 100% branchless interior kernels.
3. **Loop-invariant positive runtime `FastDiv` hoisting:** When an exact integer division or modulo `a div d` / `a mod d` uses a loop-invariant divisor proved positive (`d: int[1..]`), `zed-opt` hoists precomputation of exact `(magic, shift)` parameters outside the loop, replacing hardware `idiv` inside the loop body with multiply-shift instructions certified equal to Euclidean `div`/`mod` across all boundary inputs ([Numerics and Approximation §8.2](../04-type-system-and-verification/05-numerics-and-approx.md#82-kernel-machine-operations-f64-f32-and-int)).
4. **Single-branch unsigned bounds checks (`UInt(idx) < UInt(len)`):** Whenever an indexing operation cannot be statically elided by `zed-domains` (for example, dynamic user indices), Low ZIR emits a single unsigned comparison `UInt(idx) < UInt(len)` catching both negative indices (`idx < 0`) and upper-bound overflows (`idx >= len`) in one branch — halving CPU branch pressure and GPU warp divergence. Build flags that disable bounds checks are strictly forbidden.
5. **Reproducible checked-in autotuning manifests:** Non-deterministic online autotuning during ordinary compilation is forbidden. Target-specific tile sizes and crossover tables are generated offline into versioned, checked-in dispatch manifests whose digests are pinned in `zed.pins` and whose alternate kernel arms are verified semantically identical via `@equivalent` ([Contracts and Proofs §6.2](../04-type-system-and-verification/06-contracts-and-proofs.md#62-equivalent-algorithm-switches)).

---

## 7. Witness-Carrying Certificates and `zed-verify`

### 7.1 Certificate Structure (`zed-opt`)

**Normative:** Every optimization pipeline run returns `(ZirModule, RewriteCertificate)`:

- `initial: ContentAddress`: α-invariant BLAKE3 hash of the input `ZirModule`.
- `final_addr: ContentAddress`: α-invariant BLAKE3 hash of the optimized `ZirModule`.
- `steps: Vec<RewriteStep>`: ordered sequence of atomic `(rule, witness, before, after)` transitions where:
  - `steps[0].before == initial`,
  - `steps[i].before == steps[i - 1].after` for all `i > 0`,
  - `steps.last().after == final_addr`.

Each `RewriteStep` carries a compact rule identifier (`RewriteRule`) and minimal witness payload (matched node IDs, a 3-opcode Farkas / Gomory–Chvátal `LinearCert` witness for domain-fact rewrites such as bounds, overflow, `#divByZero`, or congruence elisions in §2.2, an exact-integer `BilinearCert` witness for finite bilinear-contraction rewrites, or a polynomial normalization witness) enabling fast `O(|step|)` re-checking without re-running e-graph search or invoking `zed-domains`. Non-trivial e-graph, bilinear, and linear-arithmetic certificates persist into the canonical `zed.proof` artifact so `--replay-only` builds verify every optimization step directly without search ([Contracts and Proofs §4.3](../04-type-system-and-verification/06-contracts-and-proofs.md#43-canonical-zedproof-artifacts---replay-only-and-interface-pinned-reuse)).

**Trust boundary for carried `EdgeFact` metadata:** Inside the `zed-verify` TCB, literal constants and constant array lengths/elements are re-derived directly from the ZIR node graph rather than trusting attached annotations. Non-constant `EdgeFact` interval, congruence, UTVPI, and injectivity summaries carry proof-carrying `LinearCert` / domain witnesses replayed directly inside `zed-verify` whenever checked optimization steps rely on them.

### 7.2 Independent Verification Boundary (`zed-verify`)

**Normative:** `zed-verify` sits at Layer 3 (independent of peer Layer 3 crates) and depends **exclusively** on Layer 0/1 workspace crates `zed-ds`, `zed-hash`, `zed-intern`, `zed-num`, `zed-span`, and `zed-zir`. It must **never** depend on `zed-kernel`, `zed-domains`, `zed-opt`, `zed-stage`, `zed-check`, or `zed-codegen`.

1. `zed-verify` re-validates structural well-formedness of both input and output ZIR graphs (`validate_module`), checks exact contiguous hash chaining (`verify_hash_chain`), replays embedded 3-opcode Farkas / Gomory–Chvátal `LinearCert` steps in `O(|cert|)`, and checks each rule witness against the trusted rule kernel.
2. Verification outputs an explicit evidence grade: `Grade::{Assumed, Checked, Proved, Axiom}`.
3. If any certificate fails verification (hash mismatch, broken chain, invalid witness, or semantic drift), compilation **aborts immediately** with an internal compiler error (`VerifyError`) rather than silently emitting unverified code.
4. **Permanent 4-Way Differential Oracle:** Across the test suite and fuzz corpus, compiled outputs are cross-checked for exact bit-for-bit equality across four paths: `zed-kernel` evaluator == pre-opt ZIR == post-opt JIT == post-opt AOT.
5. **Lean 4 Formal Audit & ISA-Generic `MOp` Verification Layer:** Core certificate replayer rules (`verify_hash_chain`, Farkas / Gomory–Chvátal replay, the 10-constructor `Proof` rules, `BilinearCert` exact replay, `FPTaylor` interval-bound checks), pre-`v0.0.1` semantic soundness modules (`SingleElseSemantics` simultaneous multi-arm dispatch, `LrMemoGen` left-recursive PEG memo generation invariance, `Float15Overflow` 15-float saturation vs. IEEE clamping bounds, `TiledWavefront` anti-diagonal schedule equivalence), and the ISA-generic `MOp` machine-code verification layer (`verify/lean/ZedVerify.lean`: `1,327` zero-trust theorems with matching `#guard_msgs in #print axioms` guards (through Wave 13; `verify/lean/baseline.lock` tracks the live merged baseline) across `mop_verify`, verified bitvector/domain peepholes, boundary-only NaN canonicalization, `OutcomeDisjointRestitution`, `SmallBytesRegPack`, `StrictIeeeUnroll4`, `FlatSlabBorrowedRetain`, `AdStrictIeeeCse`, `BiMapInvolutionSubtype`, `HwFloorCeilTrunc`, `NestedRecordThetaSroa`, `InlineSmallStrSliceSplit`, `LemireFastModCmov`, `MlirRuntimeBoundsCap`, `UnionReuseOwnedPromotion`, `HeartbeatDequeWavefront`, `IntDomainHullSpanUnion`, `DbspEmptyDeltaMonotonic`, `LineIndexBimapSoundness`, `MutMethodForm23Bisim`, `CrossFnStreamFusion`, `TwoAxisSpecSoundness`, `StdlibPushdownEquiv`, `SwarTextScanSoundness`, `Slicing8Crc32Deflate`, `RecordWithSroaBisim`, `Stage1ConcatLinear`, `CodecGrammarZeroAlloc`, `SelfhostFixpointWheeler`, `InnerLicmAffineIvSr`, `CryptosafeHoistSwarAscii`, `StrSplitJoinStreaming`, `Unroll4TailPerceusRc`, `StaticStrEqRodata`, and `BytesConcatPerceusGrowth`) are formally verified in Lean 4 (`v4.36.0`) under `lean --trust=0 -DwarningAsError=true` prohibiting `sorryAx` or hidden axioms, exporting canonical conformance vectors checked by `zed-verify`.

---

## 8. Debug-Build Location Rewrite Filter

**Normative:** When compiling with `--debug` (`OptLevel::Fast`), `zed-opt` activates a **source-location preservation filter**:

1. Any algebraic rewrite, loop fusion, or defunctionalization step that would merge distinct source-line expressions, eliminate a named user binding before its lexical end, or reorder observable debug steps is **suppressed** (only location-preserving constant folding and dead-arm pruning remain active).
2. Parallel task forks and keypath-provenance nodes emit dedicated debug metadata hooks (`zed_debug_task`, `zed_debug_keypath`) carried into DWARF 5 sections so debuggers display logical task hierarchies and exact element keypath origins even during parallel execution.

---

## 9. Cross-Compiler Optimization Survey and Defect-Study Methodology

### 9.1 Mapping Classical Compiler Passes to Zed's Static Proofs

Because Zed guarantees heap immutability, construction-rank acyclicity, explicit linear state edges, structured RVSDG regions, and carried `EdgeFact` domain summaries, many costly heuristic analyses in C/C++ compilers (LLVM, GCC) become exact and linear-time—or completely unnecessary:

| Classical C/C++ Pass (LLVM / GCC) | Cost & Fragility in C/C++ | Zed Equivalent on RVSDG ZIR |
|---|---|---|
| Points-to / alias analysis (Andersen, Steensgaard, TBAA) | `O(n^2)`–`O(n^3)` conservative approximations; defeated by raw pointers | **Exact by construction:** immutable heap values never alias mutably; `AliasClass::Unique` comes from `O(V + E)` Perceus analysis; state edges are explicit. |
| Natural-loop & CFG dominance recovery | Requires dominator tree + irreducible-CFG workarounds | **Structural:** all loops are `Theta` regions; all branches are `Gamma` regions. |
| Scalar Evolution (SCEV) & bounds-check elimination | Brittle pattern matching over lowered CFG phis | **Direct `EdgeFact` query:** `zed-domains` intervals, congruences, and UTVPI relations are attached directly to every `ValueId`. |
| Pure function / side-effect inference (`ReadNone` / `ArgMemOnly`) | Whole-program call-graph fixpoint defeated by indirect calls | **Explicit in type & IR:** `Purity` and linear `State` tokens statically separate pure computation from ports. |
| Speculative hoisting & trap safety | Requires proving instructions cannot segfault or divide by zero | **Static failure-atom typing:** absence of `#divByZero` / `#outOfBounds` in the edge type guarantees trap-free hoisting. |
| Auto-vectorization & auto-parallelization | Blocked by loop-carried pointer aliasing | **Direct on `Fam` / `Fold` / Weld builders:** data parallelism is explicit in High/Mid ZIR before loop lowering. |

This survey directly guides the phase ordering of `zed-opt` and informs the compact **pure-Zed self-hosted backend** ([04-codegen-and-targets.md](./04-codegen-and-targets.md)), which can achieve competitive native code quality with a fraction of LLVM's pass count and compile time.

### 9.2 Three-Implementation Defect Studies and Clean-Room Libraries

When designing Zed's standard libraries (such as Dates & Times, Unicode, networking, parsing, and numerical routines) and core compiler passes:
1. **Three-implementation defect study:** Before freezing a library or pass specification, engineers audit known defect classes across at least **three independent prior implementations** (e.g., POSIX/glibc, ICU/`java.time`, Go/Rust standard libraries) so recurring corner cases (leap seconds, DST fold/gap ambiguity, timezone transition tables, calendar arithmetic, UTF-8 overlong sequences, IEEE NaN sign-bit leaks) are eliminated by design.
2. **Three-tier library architecture & pushing-down rule:** Functionality lives in Tier 0 (prelude/core), Tier 1 (standard library `libzed`), or Tier 2 (ecosystem libraries). Whenever an invariant or safety guarantee benefits from compiler verification (e.g., units, codecs, taint, bounds), it is **pushed down** into the type system or core library rather than left to fragile runtime conventions.
3. **Clean-room MIT-compatible licensing:** All core libraries and compiler components are original clean-room implementations under permissive MIT-compatible licensing with zero copyleft contamination in generated binaries.
