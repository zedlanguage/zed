# 3. Collections, Remapping, Reductions, Joins, and Codecs

This chapter specifies Zed's collection algebra: the remap conservation law,
explicit grouping and the fixed injectivity witness catalog, ranking and sort
stability, deterministic canonical-tree reductions and scans, the three-region
join algebra, string carriers and views, push-pull edge duality, and composable
stream/value codec stacks.

---

## 3.1 The Remap Conservation Law

**Normative.** Every transformation of a collection's key structure
(`m as k into k'`, elaborated to `reindex`) obeys the **Remap Conservation
Law**:

> Distinct input keypaths never merge silently into one output keypath. Every
> keypath present in the source family corresponds injectively to a distinct
> keypath in the target family unless entries are explicitly removed by
> `discard` (`where`) or explicitly aggregated by `fold` (`><`).

### Three Legal Structural Moves

| Move | Shape | Meaning | Static Obligation |
|---|---|---|---|
| **Repack** | `(k1, k2) -> (k2, k1)` or nest/unnest | Reorders or regroups keypath coordinates without losing information | Bijection / injectivity witness |
| **Widen** | `k -> (g(k, v), k)` | Adds a derived outer key while preserving the original key `k` as the inner residue | Automatically injective (`Residue` witness) |
| **Truncate** | `(k1, k2) -> k1` | Drops an inner key level | Proved cardinality `<= 1` per `k1`, OR explicit `fold` (`><`) reducing the dropped level |

### Logical Keypaths vs. Physical Memory Layout

**Normative.** A morphism's keypath defines its **logical coordinate space and
provenance**, never a mandatory physical memory layout:

1. **Zero-materialization producer-consumer fusion:** A morphism whose output is
   consumed directly by downstream operations (`fam`, `reindex`, `discard`,
   `fold`) need not be materialized in memory at all. Producer-consumer fusion
   threads logical keypaths purely through loop indices and registers without
   allocating an intermediate container
   ([Section 4](../05-compilation-and-runtime/03-optimization-and-certs.md#4-weld-loopbuilder-fusion-and-coroutine-flattening)).
2. **Bijective dimension remapping over arbitrary storage order:** A logical
   keypath view — for example, row-major `(r, c)` — may be backed by a
   different physical storage layout such as column-major `(c, r)`, blocked/tiled
   coordinates `(r div B, c div B, r mod B, c mod B)`, hierarchical `#hint layout(...)`
   tiles ([Numerics and Approximation §8.4](../04-type-system-and-verification/05-numerics-and-approx.md#84-tensors-shapes-level-units-and-layout)),
   bank-conflict-free XOR bit-swizzles (Catalog Entry 10 below), or Struct-of-Arrays
   (`SoA`). Prior to lowering, the compiler may freely apply any
   witness-certified **bijective** dimension remapping (such as Catalog
   Entries 2, 7, 8, or 10 below) and its inverse at consumer boundaries without loss
   of generality and without collapsing distinct keys. Protected by the Remap
   Conservation Law, physical layout changes never alter observable logical
   keypaths, indexing semantics, provenance, or sort tie-breaking
   ([ZIR Layout Abstraction](../05-compilation-and-runtime/01-zir-and-memory.md#13-core-nodekind-operations-and-derived-constructs)).

### Empty-Level Preservation vs `#emptyLevelDropped`

When filtering a nested family (`K1 ->? (K2 ->? V)`) with a multi-level
prefix-closed `discard` (`TopDown`), an outer key `k1` whose inner entries are
all discarded remains present with value `{}` (the empty family) rather than
vanishing silently. Dropping outer keys whose inner level became empty is always
explicit (e.g., `.where(inner -> inner::len > 0)` or an explicit drop policy
flagged via `#emptyLevelDropped`).

### Key Collision Errors

If two distinct input keypaths may map to the same output key and no
injectivity witness holds, the compiler **rejects** the remap at compile time
with a closed repair menu:
1. Widen via `.group(f)` (keeping source keys as an inner residue level).
2. Aggregate colliding entries via a reduction (`><` or `with reducer(op)`).
3. Supply a witness (use a catalog key map or attach a proved `@injective`
   witness).

---

## 3.2 Grouping and the Injectivity Witness Catalog

### Grouping Is Written, Never Implicit

**Normative.** Grouping is the **Widen** move:

<pre><code><i>// - `m : K1 -&gt;? V`</i>
<i>// - `m.group(f) : K2 -&gt;? (K1 -&gt;? V)`</i>
byDept = employees.group(e -&gt; e.dept);</code></pre>

Because `byDept[d]` retains the original employee key `k1`, no provenance is
lost, lookups remain addressable by `(dept, empId)`, and subsequent reductions
(`byDept.map(g -> g.map(e -> e.salary) >< (+))`) are explicit.

- **`.image`:** Extracts the distinct set of values `Set(V)` from `K ->? V`
  when explicit value deduplication is desired.
- **`classes(links)`:** Partitions keys into equivalence classes under a link
  relation `links`, producing a canonical `ClassId ->? (NodeId ->? ())`
  partition derived deterministically from the minimum key in each connected
  component.

### Fixed Spec-Versioned Injectivity Witness Catalog

**Normative.** To keep compilation deterministic and solver-independent across
compiler versions, `reindex` injectivity is discharged by a fixed,
spec-versioned catalog of syntactic and algebraic witnesses (in addition to
`Identity` and `Residue`):

1. **Identity / literal occurrence:** `k -> k` or constant-tagged injection
   `k -> #tag(k)`.
2. **Tupling and permutation:** Reordering or re-associating keypath tuples
   (`(a, b, c) -> (c, (a, b))`).
3. **Componentwise product:** `(a, b) -> (f(a), g(b))` where `f` and `g` are
   independently witnessed injective.
4. **Widening (residue retention):** `k -> (g(k, v), k)` for any `g`.
5. **Strictly monotone integer or rational arithmetic:** `k -> a * k + b`
   (`a != 0`), negation `k -> -k`, and strictly monotone piecewise functions on
   disjoint intervals.
6. **Contiguous modulo:** `k -> k mod p` (`p > 0`) when `dom(m)` is proved to
   lie within an integer interval of length `<= p`.
7. **Euclidean affine packing and unpacking:** `(i, j) -> i * W + j` when
   `0 <= j < W` (with closed-form inverse `(idx div W, idx mod W)` under
   Euclidean `div`/`mod`).
8. **Full-column-rank integer affine maps:** `k -> A * k + b` over `int^d`
   where integer matrix `A` has full column rank (`rank(A) == d`).
9. **Verified `@injective` and `unique` facets:** A function carrying a
   proof-grade `@injective` witness verified by `zed-verify`, or projection of
   a field carrying a proven `unique` constraint (or `#transactional` store
   unique constraint carrying `| #collision`; see
   [Section 6.8](./06-ports-capabilities-and-units-part2.md#68-stored-collections-and-schema-agreement)).
10. **GF(2)-linear bit-swizzle and two-level affine+XOR bijections:** Bit-level
    linear permutations `y -> x0 ^ Lambda(y)` over $`\mathbb{F}_2^W`$ (`1 <= W <= 64`,
    including bank-conflict-free shared-memory swizzles `swizzle(bits, base, shift)`)
    and two-level compositions `Outer(o) + (x0 ^ Lambda(y))` pairing an integer-affine
    outer tiling with an $`\mathbb{F}_2`$-linear inner bit layout:
    - **Polynomial exact solver (`O(W^2)`, stack-only):** `zed-domains` decides
      injectivity/bijectivity via exact $`\mathbb{F}_2`$ Gaussian elimination over
      `[u64; 64]` with zero heap allocation, emitting exact inverse bit-basis masks
      when full rank, a concrete 2-point `CollisionCounterexample` `(0, v)` with
      verified `f(0) == f(v)` when rank-deficient, and a deterministic
      `InjectivityRefusal` whenever `width_bits == 0 || width_bits > 64`.
    - **Normative `is_affine: bool` guard invariant:** Every `InjectivityWitness`
      and `ZirInjectivityCert` exposes `is_affine: bool` (`true` for integer-affine
      Entries 1–2 and 7–8; `false` for Entry 10 whenever XOR basis masks are
      non-diagonal). Downstream fusion, vectorization, and tiling passes
      ([Optimization and Certificates §4.3](../05-compilation-and-runtime/03-optimization-and-certs.md#43-layout-abstract-deforestation-and-bijective-dimension-remapping))
      MUST reject linear stride-stepping assumptions whenever `is_affine == false`.

---

## 3.3 Ranking, Sort Stability, and `.orderedValues`

**Normative.** Sorting and dense ranking convert an arbitrary ordered level into
a dense rank family `int[0..<n] -> V`:

- **`m.orderedValues`:** Bijectively reindexes `m : K ->? V` onto `0..<m::len`
  in `m`'s key order.
- **`m.sort(asc k1, desc k2, ...)`:** Reindexes `m` onto `0..<m::len` ordered
  lexicographically by the specified key projections (`asc` / `desc`).

### Sort Stability Theorem

**Normative.** Whenever two entries `k_a ↦ v_a` and `k_b ↦ v_b` compare equal
on every sort criterion in `m.sort(...)`, their relative order is broken
**strictly by `m`'s source key order (`k_a < k_b`)**. Because `m`'s keys are
distinct and totally ordered (otherwise `sort` requires an explicit tie-breaker
completing the order), every sort defines a **unique deterministic bijection**,
independent of sorting algorithm or parallel partitioning.

---

## 3.4 Reductions, Canonical Trees, and Scans

**Normative.** Reduction collapses one collection level (`fold` in the kernel),
written `m >< (op, z)`, `m.reduce(op, z)`, or specialized prelude forms
(`m.sum`, `m.min`, `m.max`, `m.all`, `m.any`).

### The Boom Hierarchy of Algebraic Carriers

| Collection Level | Required Algebra on `(op, z)` | Examples |
|---|---|---|
| Ordered sequence / rank array | Associative monoid (or canonical tree for non-associative float ops) | `++`, matrix product, canonical `f64` `+` |
| Bag / multiset | Associative + commutative monoid | `Int` `+`, `Int` `*`, `unordered` float `+` |
| Set (key-only) | Associative + commutative + idempotent semilattice | `min`, `max`, `bitOr`, `bitAnd`, `&&`, `\|\|` |

### Identity Is Explicit Data

Every monoid fold supplies its exact identity `z` as an explicit value (returned
on empty families by Law 7):

| Operator | Carrier | Exact Identity `z` | Normative Reason |
|---|---|---|---|
| `+` | `Int`, `Rat` | `0`, `0r` | Exact additive identity |
| `+` | `f64`, `f32`, `f16`, `bf16` | **`-0.0`** | Unique IEEE additive identity: `(-0.0) + (-0.0) == -0.0`, whereas `(+0.0) + (-0.0) == +0.0` |
| `*` | `Int`, `Rat`, floats | `1`, `1r`, `1.0` | Exact multiplicative identity |
| `bitAnd` | `Int` (unbounded two's complement) | **`-1`** | Infinite leading 1-bits (`-1 & x == x` for all `x: Int`) |
| `bitOr`, `bitXor` | `Int` | `0` | Exact bitwise identity |
| `&&` / `\|\|` | `Bool` | `true` / `false` | Boolean monoid identities |
| `++` | `Utf8String`, `Bytes`, `[T]` | `""`, `[]` | Sequence identity |

### Canonical Balanced Binary-Decomposition Tree

**Normative.** Floating-point addition and multiplication are **not**
associative (`(a + b) + c != a + (b + c)`). To guarantee bit-identical results
across sequential, SIMD, multicore, and distributed execution while keeping
rounding error logarithmic, `Default` and `CanonicalTree` reductions over an
ordered sequence `x_0, x_1, ..., x_{n-1}` of length `n` are defined inductively
by **binary decomposition**:

```text
reduce_tree([])       = z
reduce_tree([x0])     = x0
reduce_tree(x[0..<n]) = op(reduce_tree(x[0..<p]), reduce_tree(x[p..<n]))
                        where p = largest power of 2 strictly less than n
```

- **Tree depth:** `⌈log2 n⌉`.
- **Error bound:** `O(ε log n)` worst-case rounding error (versus `O(ε n)` for
  left-to-right summation).
- **Parallel determinism:** Parallel workers may reduce disjoint maximal
  power-of-two subtrees concurrently in any schedule and combine partial roots
  at the exact canonical split points, yielding **bit-identical** outputs at any
  core count `P`.

### Reduction Policies

| Policy | Behavior | Determinism |
|---|---|---|
| `Default` | Exact associative fold for exact carriers (`Int`, `Rat`, `Bool`); `CanonicalTree` for IEEE floats | Bit-identical across schedules |
| `CanonicalTree` | Explicit canonical balanced binary-decomposition tree on any carrier | Bit-identical across schedules |
| `Compensated` | Neumaier compensated `(sum, err)` summation combined on the canonical balanced tree (`O(ε)` error) | Bit-identical across schedules |
| `Unordered` | Opt-in arbitrary reassociation/reordering requiring associativity + commutativity evidence | Explicitly nondeterministic for floats (enumerated in the determinism contract) |

### Unlifted-Carrier Rule for Failures in Reductions

**Normative.** A binary operator `op : (V, V) -> V` is **not** silently lifted
over loose failure atoms. If `m : K ->? (V | #err)` contains failure atoms and
`op` does not accept `#err` (`consumes_atoms == false`):

- The fold aborts and returns the failures without running `op` on partial good
  elements.
- To reduce valid entries while preserving failures as inspectable data, split
  the family explicitly:

<pre><code>good = xs.where(v -&gt; !(v <b>is</b> <b>#atom</b>));

bad = xs.where(v -&gt; v <b>is</b> <b>#atom</b>);

total = good &gt;&lt; ((+), 0);</code></pre>

Complementary `where` filters over the same source fuse in `zed-opt` into a
single traversal with two builders, paying one pass while keeping failure
handling completely explicit.

### First-Class Prefix Scans

**Normative.** Sequential prefix recurrences `y[i] = op(y[i - 1], x[i])` are
parallelized by parallel prefix scan whenever `op` is associative, and more
generally whenever state-transition composition (`f_i(s) = op(s, x[i])`, which
is **always** associative under function composition `∘`) admits a finite
representation. Three synthesis paths dispatch on the accumulator's tracked
domain:

1. **Finite-state accumulators:** Compiled to transition-table monoids run via
   parallel prefix scan.
2. **Semiring-affine accumulators:** Recurrences affine over `(+, *)`,
   `(max, +)`, `(min, +)`, `(max, min)`, or `(or, and)` compile to small
   matrix-multiplication monoids (making maximum subarray / Kadane's algorithm
   and linear recurrences `O(log n)`-span parallel scans).
3. **Linear-arithmetic accumulators:** Synthesized via weak right inverse
   (third-homomorphism theorem) with obligations discharged in Presburger
   arithmetic.

### 3.4.1 Collection Quantifiers, Parallel Temporal Short-Circuiting, Witness Search & Query Combinators

**Normative.** Collection predicates, searches, pattern-driven projections, and
sequence queries obey one uniform morphism model (`m : (L..U) -> V`): every
predicate or transform callback accepts either 1-arg `v -> ...` or 2-arg
`(k, v) -> ...`, integrates with zero-allocation producer-consumer fusion
(`cross_fn_fuse`), preserves exact two-bound and flow-sensitive narrowing, and
lowers purely derivable combinators from prelude/library source specialized by
Universal PE (`S0`).

1. **Quantifiers as Collection-Indexed `|||` and `&&&` (`any`, `all`, `none`, `>< (&&&)`, `>< (|||)`):**
   - `m.any(p)` (`empty -> false`, absorbing `true`) is the collection-indexed
     generalization of parallel temporal disjunction `|||`; `m.all(p)`
     (`empty -> true`, absorbing `false`) generalizes parallel temporal
     conjunction `&&&`; `m.none(p)` is `!m.any(p)` (`empty -> true`, absorbing
     `false` on `p(v) == true`). Zero-arg `bs.any`, `bs.all`, `bs.none` operate
     on Boolean collections (`V <: bool`), and `bs >< (&&&)` / `bs >< (|||)`
     provide explicit parallel temporal short-circuit reductions (`bool` when
     statically non-empty, else `bool | #empty`).
   - **Cost-gated execution & temporal cancellation:** Below the calibrated
     fork quantum `tau_fork`, pure predicates compile to a zero-allocation fused
     loop exiting immediately on the absorbing Boolean. Above `tau_fork`,
     execution splits across work-stealing chunks under a `CancelGroup`
     (reusing `NodeKind::ParBool` cooperative cancellation so Perceus RCs drain
     to `live_objects() == 0`). Unbounded lazy families (`(0..)`) advance in
     bounded expanding frontier chunks so `(0..).map(f).any(p)` terminates in
     $O(k)$.
   - **Effects, failure atoms, `@cryptosafe`, and DBSP:** Pure and
     `orderIndependentRead` predicates are parallel-eligible by default;
     predicates touching `writesExternal` or `readsOrderDependentExternal` are
     rejected unless annotated `@sequential` (strict key-order short-circuit) or
     pre-forced via `@after(...)`. Failure-free `bool` predicates are 100%
     deterministic; fallible predicates follow `&&&`/`|||` cancellation and
     `--strict` rules. Inside `@cryptosafe` on secret operands, lowering forces
     `full_scan: true` (`ctselect`, zero early exit). On DBSP `Stream`/`ZSet`,
     quantifiers maintain an $`O(\lvert\Delta\rvert)`$ incremental witness counter
     with zero full rescans.
   - **Flow-sensitive narrowing:** `m.any(p) == true` narrows `m` non-empty
     (`L != never` / `len >= 1`); `m.all(v -> v is T)` narrows elements to
     `V & T`; `m.none(v -> v is #err)` subtracts `#err` from `V`; `m.isEmpty` /
     `m.nonEmpty` (uniform across `Array`, `Map`, `Set`, `Bytes`, `Range`,
     `Utf8String`, `IntervalSet`) narrows `len == 0` vs `len >= 1`, and
     `.first`/`.last` omit `#none` whenever `L != never` or `len >= 1`.
   - **Cardinality & membership:** `m.count(p) -> int[0..=m::len]`,
     `x in xs` / `x not in xs` / `xs.contains(x)` extended to `Array` and
     `Bytes` (`xs.any(v -> v == x)`), and `Set` predicates `a.isSubsetOf(b)` /
     `a.isDisjoint(b)` via short-circuit `&&&` in
     $`O(\min(\lvert a\rvert, \lvert b\rvert))`$.
2. **Deterministic Witness Search, Uniqueness & Extrema:**
   - `m.find(p) -> V | #none` and `m.findLast(p) -> V | #none` return the
     earliest/latest witness in key/rank order using **ordered prefix/suffix
     cancellation** (a match at key $`k^*`$ cancels all chunks strictly beyond
     $`k^*`$ while letting earlier chunks finish, preserving 100% determinism).
     `m.findAny(p) -> V | #none` cancels all sibling chunks immediately
     (enumerated as explicitly unordered in the Determinism Contract).
   - `m.findKey(p) -> K | #none`, `m.findEntry(p) -> (K, V) | #none`, and
     `m.findMap(f) -> W | #none` unify index/position and map-key search across
     all morphisms.
   - `m.only -> V | #empty | #multiple` (total `V` when `len == 1`) and
     `m.only(p) -> V | #none | #multiple` extract unique witnesses, cancelling
     immediately upon observing a second match.
   - `m.min`, `m.max`, `m.minBy(f)`, `m.maxBy(f)`, `m.minMax -> (V, V) | #empty`,
     `m.argMin(f)` / `m.argMax(f) -> K | #empty`, and $O(n \log k)$ bounded-heap
     `m.topK(k, by: f)` / `m.bottomK(k, by: f)` complete extrema selection
     (alongside `.fold(init, f)`, `.foldr(init, f)`, `.reduce(op, init)`, and
     `.toArray`).
3. **Pattern-Driven `for ... where match`, Complement-Narrowed Partitioning & Sequence Queries:**
   - `m.whereMap(f)` drops `#none` results in one fused pass (pure stdlib-pushable
     combinator for passing first-class functions `V -> W | #none`).
   - First-class **`for <gens> where match [scrutinee] { Pat [where guard] -> expr, ... }`**
     evolves Zed's `for ... where` comprehension into a zero-sentinel-ambiguity
     pattern filter and projection: non-matching elements are discarded
     structurally (allowing `#none` as an ordinary arm result), plain `match`
     remains 100% exhaustive everywhere, and the checker flags unreachable arms
     and always-empty `where match` (while preserving exact `L` / `len` when
     unguarded arms cover 100% of the scrutinee's type). Both the **implicit
     single-generator shorthand** (`for e in events where match { ... }`,
     targeting `e` or `v` in `k -> v in m`; rejected on multi-generator heads
     with a tuple hint) and the **explicit scrutinee form** (`where match e.kind { ... }`,
     `where match (a, b) { ... }`) are supported; desugars in front-end
     elaboration into core `discard`/`fam` + `Gamma` match with zero new ZIR
     nodes and full `cross_fn_fuse` zero-RAM deforestation.
   - `m.partition(p)` splits in a single fused pass and **complement-narrows**
     type predicates (`m.partition(v -> v is T)` yields
     `(Coll(V & T), Coll(V \ T))`). `m.partitionMap(f)` splits a closed atom
     union into per-tag narrowed collections.
   - **Canonical `.where(p)` (`.filter` deprecated):** `.where(p)` is the sole
     canonical Zed filter across arrays, sets, maps, and ranges (preserving
     morphism keys and `OrderTable` subsequence facts). Legacy `.filter(p)` is
     deprecated with a warning and machine-applicable repair to `.where(p)`.
   - Order-sensitive slicing, runs, windows & dedup: `xs.takeWhile(p)`,
     `xs.dropWhile(p)`, `xs.span(p)`, `xs.splitWhen(p)`, `xs.splitBy(sep)`,
     $O(n + m)$ Two-Way/KMP `startsWith`/`endsWith`/`containsSubseq`/`indexOfSubseq`
     across `[T]`, `Bytes`, and `Utf8String`, parallel `&&&` `xs.isSorted` /
     `xs.isSortedBy(f)` ($`O(1)`$ `true` when `OrderTable` proves sorted),
     zero-copy `xs.windows(w)`, `xs.chunks(k)`, `xs.chunksExact(k)` (exact inner
     length `k` + remainder), `xs.pairs -> [(V, V)]`, $O(n)$ order-preserving
     `xs.distinct` / `xs.distinctBy(f)`, $O(1)$-space consecutive `xs.dedup` /
     `xs.dedupBy(eq)`, and single-pass `m.frequencies` / `m.countsBy(f) -> K' ->? int[1..]`.

<pre><code><i>// Complement-narrowed single-pass split (zero intermediate allocation):</i>
(good, bad) = results.partition(v -&gt; !(v <b>is</b> <b>#atom</b>));

<i>// Implicit &amp; explicit `for ... where match` (zero `#none` sentinel ambiguity):</i>
bigErrs = <b>for</b> e <b>in</b> events <b>where</b> <b>match</b> {
  <b>#timeout</b>(ms:) <b>where</b> ms &gt; 500 -&gt; ms * 2,
  <b>#ioError</b>(code:) -&gt; code,
};

okKinds = <b>for</b> e <b>in</b> events <b>where</b> <b>match</b> e.kind { <b>#ok</b>(v) -&gt; v };

<i>// Parallel temporal short-circuit quantifiers with element narrowing:</i>
ok = records.all(r -&gt; r.checksum_ok()) &amp;&amp;&amp; records.none(r -&gt; r.data <b>is</b> <b>#corrupt</b>);</code></pre>

---

## 3.5 The Three-Region Join Algebra

**Normative.** Joining two families `A : K ->? V_A` and `B : K ->? V_B` over a
common key space `K` partitions `dom(A) ∪ dom(B)` into three disjoint Venn
regions:

1. **Left-only:** `L = dom(A) \ dom(B)`
2. **Both:** `M = dom(A) ∩ dom(B)`
3. **Right-only:** `R = dom(B) \ dom(A)`

Each region is assigned one of three policies: `#keep`, `#drop`, or
`#assertEmpty`.

### Policy Catalog (15 Meaningful Triples)

Out of `3^3 = 27` triples, `12` are degenerate (either dropping/forbidding all
entries or keeping nothing), leaving **15 meaningful relational joins**. The
principal named forms are:

| Named Form | `(Left-only, Both, Right-only)` | Result Value Type | Meaning |
|---|---|---|---|
| `innerJoin` / `join` | `(#drop, #keep, #drop)` | `(V_A, V_B)` | Keys present in both `A` and `B` |
| `zip` | `(#assertEmpty, #keep, #assertEmpty)` | `(V_A, V_B)` | Exact keyspace equality (`dom(A) == dom(B)`) |
| `leftJoin` | `(#keep, #keep, #drop)` | `(V_A, V_B \| #none)` | All keys of `A`; `#none` where `B` lacks `k` |
| `rightJoin` | `(#drop, #keep, #keep)` | `(V_A \| #none, V_B)` | All keys of `B`; `#none` where `A` lacks `k` |
| `outerJoin` | `(#keep, #keep, #keep)` | `(V_A \| #none, V_B \| #none)` | Union of keys; `#none` on missing sides |
| `leftAntiJoin` | `(#keep, #drop, #drop)` | `V_A` | Keys of `A` absent from `B` |
| `rightAntiJoin` | `(#drop, #drop, #keep)` | `V_B` | Keys of `B` absent from `A` |
| `symmetricDiff` | `(#keep, #drop, #keep)` | `#left(V_A) \| #right(V_B)` | Keys present in exactly one side |
| `disjointUnion` (`⊎`) | `(#keep, #assertEmpty, #keep)` | `V_A \| V_B` | Disjoint key domains (`dom(A) ∩ dom(B) == ∅`) |

### Static Region Deletion, `#none` Distinction, and Flat Chains

- **Static region deletion:** If static domain bounds prove a region empty
  (for instance, two arrays both typed `int[0..<n] -> T`), `#assertEmpty` is
  discharged at compile time with zero runtime check, and `#keep` on that
  empty region adds no `#none` to the output value type.
- **Missing `#none` vs stored `#none`:** When `V_B` already includes `#none`
  (e.g., a nullable store column), a `leftJoin` distinguishes "row absent"
  (`#notFound` / outer absence) from "row present with stored `#none`" rather
  than conflating the two.
- **Flat chain tuples vs parenthesized slots:** A flat chain
  `A.join(B).join(C)` produces flat 3-tuples `(a, b, c)` (key sets read left
  to right for query planning), whereas explicit grouping `A.join((B.join(C)))`
  preserves nested tuple structure `(a, (b, c))`.

---

## 3.6 Strings, Character Carriers, and Named Views

**Normative.** Text in Zed separates wire/storage representation from character
level explicitly through four string carriers and named `::` views. `Utf8String`
(the sole string-literal type), `Bytes`, and `char32` are core built-in text
primitives; `U8String`, `Utf16String`, `Utf32String`, `char8`, and `char16`
extend the same carrier and `::` view model in codecs and standard libraries.

### Four String Carriers and Character Types

| Carrier | Stored Unit | Character Level | Count Unit | Validity Invariant |
|---|---|---|---|---|
| `U8String` | `u8` / `char8` | Raw bytes (`u8`) | `B` (bytes) | Arbitrary byte sequence (no UTF-8 check) |
| `Utf8String` | Validated UTF-8 `u8` | Unicode scalar values (`char32`) | `codepoint` (bytes via `::u8` in `B`) | Always well-formed UTF-8 |
| `Utf16String` | `char16` | UTF-16 code units (`char16`) / scalar values via `::codepoints` | `char16` | Sequence of 16-bit units (surrogates validated on `::codepoints`) |
| `Utf32String` | `char32` | Unicode scalar values (`char32`) | `codepoint` | Always valid Unicode scalar values |

### Named Views and Normalization

Every string exposes named `::` views that act as ordinary families (and are
defined as codec layer chains over the carrier's stored units):

- `s::u8` — raw byte family (`int[0..<b] -> u8`, length in `B`).
- `s::char8` — 8-bit character view (`B`).
- `s::chars` / `s::codepoints` — Unicode scalar value family (`codepoint`).
- `s::nfc`, `s::nfd`, `s::nfkc`, `s::nfkd` — Unicode UAX #15 normalization
  views (lossy branching layers: `==` on strings never normalizes implicitly;
  compare normalized views explicitly when canonical equivalence is wanted).
- User-defined views via `countedIn(u)` (e.g.,
  `type Grapheme = Utf8String with countedIn("grapheme");`).

**Cost Model (Cursor vs Lazy Index).** Sequential traversal of `s::codepoints`
runs as an `O(n)` zero-allocation cursor directly over UTF-8 bytes. Random
indexing `s::codepoints[k]` builds a compact block-offset index lazily on first
random lookup (`O(n)` once) and serves subsequent lookups in `O(1)`/`O(log n)`.

### Seven Bounded `Utf8String` Primitives

**Normative.** Alongside the `::` view layers above, the prelude and runtime
provide **seven bounded, zero-ladder `Utf8String` primitives** (`crates/zed-check/src/coll_str.rs`,
`zed/prelude/text.zed`) so character/byte manipulation never requires unbounded
`int` catch-alls or hand-written character-match ladders:

| Primitive | Signature & Static Refinement | Semantics |
|---|---|---|
| `from_codepoint(cp)` | `(cp: int[0..=0xD7FF, 0xE000..=0x10FFFF]) -> Utf8String` | Statically **total** 1-codepoint `Utf8String` constructor (UTF-16 surrogates and out-of-range ints are rejected at compile time). |
| `s.char_at(i)` | `(s: Utf8String, i: int) -> Utf8String \| #outOfBounds` | Returns the `i`-th Unicode scalar as a 1-character `Utf8String` (`#outOfBounds` if `i < 0 \|\| i >= s.len`). On a constant string literal with `i` statically proved inside `0..<s.len`, narrows to statically total `Utf8String`. |
| `s.slice(start, end)` | `(s: Utf8String, start: int, end: int) -> Utf8String` | Clamped Unicode scalar slice `[clamp(start, 0, s.len)..<clamp(end, start, s.len)]` (always valid UTF-8, `""` if `end <= start`). |
| `s.byte_at(i)` | `(s: Utf8String, i: int) -> int[0..=255] \| #outOfBounds` | Returns the `i`-th UTF-8 byte (`#outOfBounds` if `i < 0 \|\| i >= s.byte_len`). On a constant string literal with `i` statically proved inside `0..<s.byte_len`, narrows to statically total `int[0..=255]`. |
| `s.len` / `s.count` / `s.byte_len` | `-> int[0..]` | `s.len` and `s.count` return the Unicode scalar count; `s.byte_len` returns the UTF-8 byte length (all callable via zero-arg UFCS). |
| `s.bytes` | `(s: Utf8String) -> Bytes` | Returns the underlying UTF-8 `Bytes` sequence of `s`. |
| `str_from_bytes(bs)` | `(bs: Bytes) -> Utf8String \| #badEncoding` | Validates UTF-8 and returns `Utf8String`, or `#badEncoding` on ill-formed byte sequences. |

### Sorted Views and Order Reversal (`rev(o)`)

- **Hash-consed sorted views:** Multiple consumers requesting the same sorted
  order of a collection share a single hash-consed sorted index node.
- **`rev(o)` and Law 28:** Reversing an order flips comparison metadata in
  `O(1)` without copying storage. Folding over `rev(m)` satisfies Law 28:
  `fold(rev(m), op, z) = fold(m, flip(op), z)` (with Cayley function-carrier
  lifting for non-associative sequential scans).

---

## 3.7 Push–Pull Edge Duality

**Normative.** Every dataflow transformation between a source family `S` and a
target family `T` admits both a pull orientation (demand `T[k']`, compute
required `S[k]`) and a push orientation (given delta on `S[k]`, emit delta on
`T[k']`). How efficiently an edge executes in both directions is classified
into four invertibility tiers:

| Tier | Edge Class | Key Map Property | Pull Cost | Push Cost | Examples |
|---|---|---|---|---|---|
| 1 | **Bijective** | Closed-form bijection `φ`, `φ^{-1}` | `O(1)` | `O(1)` | `k -> k + c`, transpose `(i, j) -> (j, i)`, `CanonicalCodec` |
| 2 | **Injective (Inverse / Bisect)** | Injective with analytic inverse or monotone `O(log n)` bisection | `O(1)` or `O(log n)` | `O(1)` | Affine pack, strictly monotone map, `Codec` |
| 3 | **Finitely Invertible** | Non-injective with statically bounded finite preimage (`card(φ^{-1}(k')) <= B`) | `O(B)` | `O(1)` | Stencil / tile window `i -> i div B` |
| 4 | **Backlinked / General** | Unbounded or data-dependent preimage | Indexed lookup (secondary index / backlink) | `O(1)` delta update | `group(f)`, arbitrary hash rekey, `LossyCodec` |

- **Compositional meet rule:** Composing edge `e1` and edge `e2` yields the
  meet (weakest tier) of their classes (`Bijective > Injective >
  FinitelyInvertible > Backlinked`).
- **Reduction is the sole keypath fan-in:** Non-reductive edges preserve
  keypaths (at worst via widening); only `fold` merges multiple keypaths into a
  single value.
- **Implementation status of 4-tier invertibility & Option A backlinks:** The
  static 4-tier `EdgeInvertibility` lattice (`Bijective > Injective >
  FinitelyInvertible > Backlinked`) is implemented in `crates/zed-check/src/codec.rs`
  and `lower_remap.rs`. Demand-driven runtime Tier 4 (`Backlinked`) secondary
  index materialization and **Option A** (pure collection/graph-scoped backlinks
  with Perceus reader tracking + wave-scoped QSBR reclamation, zero cycle
  collector) are **planned post-`v0.0.1`** ([`docs/TODO.md` §13](../../docs/TODO.md)).

### 3.7.1 Auto-Total Map Literals (`{ k -> v }`) and First-Class Bijective Maps (`K <-> V`, `K <->? V`, `.inv`)

- **Auto-total constant map literals (implemented):** Map display literals whose
  keys are statically known singletons (`{ #bic -> 0, #orn -> 1, #eon -> 2 }`)
  automatically synthesize a finite exact domain in the checker
  (`crates/zed-check/src/coll_ops/map_guarantee.rs`) and `S0` PE without manual
  `guarantee` annotations, dropping `#notFound` on statically in-domain lookups
  and lowering to zero-allocation constant-map lookups. Pointwise one-shot map
  inversion `.inverse()` (`Prim::MapInverse`, surfacing `#collision` on
  duplicate values) is likewise implemented.
- **First-class bijective maps (`K <-> V`, `K <->? V`, `.inv` — implemented, `#143`):**
  Two-way maps carry first-class bijective types — `K <-> V` (total bijection) and
  `K <->? V` (partial bijection) — supporting forward lookup `m[k]` and cached
  co-indexed inverse lookup `m.inv[v]` in `O(1)` without rebuilding a reverse
  table on demand. Field projection `.inv` resolves **before UFCS shadowing** so
  `m.inv` always projects the inverse bijection even when an `inv` function is in
  scope, and constant `S0` bijective maps constant-fold directly during elaboration:
  - **Injectivity, domain+codomain overwrite, and collision safety:** Static
    `S0` construction verifies value uniqueness at compile time. On dynamic
    bijective maps, `.set(k2, v2)` enforces symmetric domain+codomain overwrite
    semantics (removing any prior colliding `k1 <-> v2` entry cleanly before
    inserting `k2 <-> v2`), whereas `.try_set(k2, v2)` preserves existing
    entries and surfaces an explicit `#collision` failure atom when a duplicate
    value would violate bijectivity.
  - **Universal PE (`S0`) vs. dynamic lowering:** When a bijective map is known
    at `S0`, Universal PE compiles both forward `m[k]` and inverse `m.inv[v]`
    into zero-heap `.rodata` perfect hashes or dense lookup tables (`0 B` heap).
    Dynamic bijective maps use a co-indexed Perceus-managed structure with
    `rc == 1` in-place reuse updating both indices atomically in lockstep.
  - **Unused-inverse lint:** If a bijective map's `.inv` projection is never
    read by any reachable consumer, the compiler emits a warning suggesting a
    downgrade to a one-way map (`K ->? V`) so no reverse index is maintained
    unnecessarily.
- **Direct-array fast paths (`#138`, `#144`):** On direct dense arrays `[T]`,
  `zed-check` skips intermediate `SeqOrderedValues` materialization so `.first`
  and `.last` lower in `O(1)` (`0 B` heap), `.fold` / `.foldl` execute with `0 B`
  intermediate heap allocation, `[Utf8String].concat(sep)` lowers via fused
  `StrJoin`, and pure `.flatMap` lowers via `O(N)` `ArrayPush` rather than
  repeated `SeqConcat`.

---

> **Continued in:** [Part 2 (§3.8)](./03-collections-and-remapping-part2.md)
