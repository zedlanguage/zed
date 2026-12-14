# 1. The Kernel Calculus

This chapter defines Zed's small, trusted core calculus: seven primitive
generators, their elaboration from surface syntax, their typing rules, the
complete 28-law equational algebra, core metatheory, and the operational
semantics of the reference evaluator in
[`crates/zed-kernel`](../../crates/zed-kernel/src/lib.rs).

---

## 1.1 Purpose, Denotation, and Causality

**Normative.** Every surface construct in Zed — functions, structs, collections,
queries, joins, reductions, scans, loops, recursive definitions, reactive
streams, stored tables, codecs, and I/O ports — elaborates into a small core
calculus over seven generators:

1. `fam` — construct a keyed family (morphism) over a domain.
2. `reindex` — transform keys and/or values with an injectivity witness.
3. `discard` — filter entries by a predicate (single-level or prefix-closed).
4. `fold` — collapse one level with a binary operator, identity, and policy.
5. `fix` — compute a least fixed point (monotone lattice or definedness).
6. `gen` — evolve state across explicit integer generations with guards.
7. `port` — cross the sole boundary between pure values and the outside world.

### Semantic Domain

Every Zed value denotes either:

- A **scalar**, **atom** (`#tag(payload...)`), **tuple**, **record**, or
  **closure** (`λx. e` capturing lexical bindings); or
- A **family** (morphism) `m : K ⇀ V`, a partial function from keys `k ∈ K`
  (forming keypaths when nested) to values `v ∈ V`, equipped with an optional
  total order on `K` (see [Chapter 3](./03-collections-and-remapping.md)).

Infinite or open domains (such as `0 ..`, streams, and pure functions `K -> V`)
are represented intensionally and evaluated **by demand**. Materialization is
never forced unless a finite observation (`count`, eager `fold`, strict output)
demands the full domain.

### Causality Tiers: Tier 0 vs Tier 1

The seven generators partition into two causal tiers (orthogonal to the **Three-Tier Algebraic DDG Stratification** in [I.1 §2](../01-philosophy-and-overview/01-design-philosophy.md#2-the-fundamental-principle) and §1.7 below, which classifies how static, dynamic-index/branch, and unfolding runtime execution traces are proved acyclic):

| Causality Tier | Generators | Meaning | Scheduling Freedom |
|---|---|---|---|
| **Causality Tier 0 (Pure)** | `fam`, `reindex`, `discard`, `fold`, `fix` | Referentially transparent values and least fixed points | Arbitrary parallelism, fusion, deduplication, and demand-driven evaluation subject to Laws 1–28 and demand-honesty |
| **Causality Tier 1 (Causal)** | `gen`, `port` | Explicit discrete time (`Gen -> T`) and external boundary interactions | Generation ordering (`t - 1` before `t`) and declared port commutation (`#all`, `#interchangeable`, `#keypath`, `#distinctKeys`, `#none`) |

**Rationale.** Keeping the trusted core at seven generators makes every compiler
pass — type checking, partial evaluation, algebraic optimization (`zed-opt`),
independent rewrite verification (`zed-verify`), and differential testing
against `zed-kernel` — reason about a compact, auditable algebra rather than
dozens of ad-hoc surface forms.

---

## 1.2 Core Syntax and the Seven Generators

**Normative.** Alongside the seven generators, the kernel expression grammar
includes standard pure value forms:

```text
e ::= lit(v)                           -- Int, Rat, F64, Bool, Str, Atom, Range
    | var(x)                           -- lexical variable
    | let x = e1 in e2                 -- strict value binding
    | fn (x1, ..., xn) -> e            -- lexical closure
    | app(e0, [e1, ..., en])           -- strict call-by-value application
    | if e_c then e_t else e_f         -- conditional (atom-bubbling on e_c)
    | match e { p1 -> b1, ... }        -- exhaustive structural pattern match
    | tuple(e1, ..., en)               -- positional tuple
    | record({ f1: e1, ... })          -- structural record
    | record_with(e, { f1: e1, ... })  -- functional field update
    | field(e, name)                   -- field projection
    | atom(tag, [e1, ..., en])         -- tagged atom / failure value
    | else(e, [tag1, ...], fallback)   -- explicit failure-atom recovery
    | prim(op, [e1, ...])              -- scalar/family primitive
    | union(e1, e2)                    -- disjoint keypath union (e1 ⊎ e2)
    -- The Seven Generators:
    | fam(D, k -> e_body)
    | reindex(m, (k, v) -> (k', v'), witness)
    | discard(m, (k, v) -> e_pred, mode)
    | fold(m, op, z, policy)
    | fix(init, step, kind)
    | gen(init, step, guard, guard_pos)
    | port(port_op)
```

### Generator Specifications

1. **`fam(D, k -> e)`**: Builds a family over domain `D` (`IntRange`, finite
   family keys, or stream domain) mapping each `k ∈ D` to `e[k]`. Entries are
   mutually independent and computed on demand.
2. **`reindex(m, (k, v) -> (k', v'), witness)`**: Produces a family whose entries
   are `k' ↦ v'` for each `k ↦ v` in `m`. Key mapping `k ↦ k'` must be
   injective over `dom(m)`. The attached `witness` is one of:
   - `Identity` (`k' = k`, pure value `map`),
   - `Residue` (an explicit inner grouping key retains distinctness), or
   - `Catalog(w)` (a proof witness from the fixed injectivity catalog in
     [Section 3.2](./03-collections-and-remapping.md#32-grouping-and-the-injectivity-witness-catalog)).
   Two distinct source keys mapping to equal target keys produce a collision
   error (static when not proved injective; checked dynamically in the reference
   evaluator).
3. **`discard(m, p, mode)`**: Retains entries satisfying `p(k, v) == true`.
   - `mode = Shallow`: single-level lazy filter (`where`). If `p(k, v)` yields a
     loose failure atom, that atom becomes the entry at key `k` rather than
     dropping key `k`.
   - `mode = TopDown`: prefix-closed multi-level selector that preserves emptied
     inner levels as empty families unless an explicit drop is requested.
4. **`fold(m, op, z, policy)`**: Collapses one level of `m` using binary
   operator `op` and identity element `z` (stored as an explicit value — e.g.,
   `0` for `Int` `+`, `-0.0` for IEEE `f64` `+`, `-1` for unbounded two's
   complement `bitAnd`).
   - `op` is either a kernel binary primitive `Prim` or a closure
     `Func { func, consumes_atoms }`. When `consumes_atoms == false`, any loose
     failure atom in `m` aborts the fold and surfaces as a failure rather than
     being passed to `op`.
   - `policy` is `Default` (canonical balanced binary-decomposition tree for
     floating-point carriers; exact associative fold for exact carriers),
     `CanonicalTree` (forced balanced binary tree on any carrier),
     `Compensated` (Neumaier compensated summation on the canonical tree), or
     explicitly `Unordered` (opt-in nondeterministic reduction).
5. **`fix(init, step, kind)`**: Computes the least fixed point of `step`:
   - `Lattice { join }`: monotone, inflationary ascent `x_{n+1} = join(x_n, step(x_n))`
     starting from `init`, terminating when `x_{n+1} == x_n`. Requires a
     join-semilattice satisfying the ascending chain condition (ACC) or
     `p`-stability.
   - `Definedness { key_var, domain }`: least fixed point over partial maps
     ordered by graph inclusion (`∅` bottom), used for general recursion and
     multi-dimensional recurrences (Section 1.4).
6. **`gen(init, step, guard, guard_pos)`**: Time-ordered generation sequence
   over step index `t = 0, 1, ...`:
   - Frame `-1` holds `init` (and deeper negative boundary frames `-k` when
     declared).
   - `guard_pos = Before` (`while`): `guard` runs before step `t` over frame
     `t - 1`; `false` stops immediately with **no frame `t`**.
   - `guard_pos = After` (`until`): step `t` computes and commits frame `t`,
     then `guard` runs over frame `t`; `true` makes frame `t` the final frame.
   - An atom yielded by a guard stops the loop and becomes the loop's value.
   - `break;` stops inside step `t` at its deterministic checkpoint barrier
     `U_k` without committing primed state updates (see
     [Section 4.3](./04-generations-and-recursion.md#43-guard-timing-and-deterministic-break-checkpoints)).
7. **`port(port_op)`**: External boundary operation:
   - `Read { port }` — read an input port's stream or value.
   - `Lookup { port, key }` — query a lookup port (`main::files`, `m.env`, store).
   - `Push { port, key, value }` — emit to an output port or keyed store,
     returning an acknowledgment (`#ok | #ioError(...) | #timeout | #full`).

---

## 1.3 Surface-to-Kernel Elaboration

**Normative.** Every surface construct elaborates to the seven generators as
specified below.

| Surface Construct | Kernel Elaboration | Notes / Side Conditions |
|---|---|---|
| `[e0, e1, ...]` | `fam(0..<n, i -> e_i)` | Rank-indexed family |
| `{ k0 -> v0, ... }` | `union` of singleton `fam`s | Disjoint key check |
| `m.map(f)` | `reindex(m, (k, v) -> (k, f(v)), Identity)` | Pure value transform |
| `m.where(p)` | `discard(m, (_, v) -> p(v), Shallow)` | Lazy predicate filter |
| `for k in D { body }` (pure, no stops) | `fam(D, k -> body)` | Independent parallel keys |
| `for k in D where p { body }` | `fam(discard(D, p, Shallow), k -> body)` | `where` runs before body |
| `for k in D { while/until/break; body }` | `gen` over ordered ranks of `D`, then `reindex` back to keys | Presburger stops fold to `fam` over exact prefix |
| `for k in D { ... serial port op ... }` | Parallel `fam` for key-only bindings + `gen` over ranks for serial bindings + bijective `reindex` | Order-independent port ops stay in `fam` |
| `m as k into k'` (rekey / remap) | `reindex(m, (k, v) -> (k', v), witness)` | Conservation law; collision rejected |
| `m.group(f)` | `reindex(m, (k, v) -> ((f(k, v), k), v), Residue)` | Widen: original key `k` stays as inner residue |
| `m.orderedValues` / `m.sort(ord)` | `reindex(m, (k, v) -> (rank_ord(k, v), v), Catalog(rank))` | Bijection onto `0..<count`; ties broken by source key |
| `m >< (op, z)` / `m.reduce(op, z)` | `fold(m, op, z, policy)` | `CanonicalTree` default for float carriers |
| `m.foldl(op, z)` / `m.foldr(op, z)` | `gen` over ordered ranks (or reversed ranks) | Sequential order; gives each step a keypath |
| Prefix scan `y[i] = op(y[i-1], x[i])` | `fold` / parallel prefix over associative monoid or Cayley/matrix semiring | Synthesized when transition monoid is finite or affine |
| 3-region joins (`join`, `zip`, `outerJoin`, `antiJoin`) | `fam` over key-set combination + `discard` empty regions + `reindex` | 15 meaningful Venn triples (`#keep`/`#drop`/`#assertEmpty`) |
| `m.patch(delta)` | Full outer join of `m` and `delta` + per-key ranked `gen` fold over `EditRank` | Failure atoms `#exists`/`#missing` stay as entry values |
| `xs.splice(delta)` | Range check (`#outOfBounds`) + `reindex` to `(i, 0\|1, q)` + `patch` + `.orderedValues` | Never shifts indices mid-wave |
| `loop` (monotone, convergence guard) | `fix(init, step, Lattice { join })` | Order-independent chaotic iteration |
| `loop` (general state / `while` / `until` / `break`) | `gen(init, step, guard, guard_pos)` | Explicit clock `Gen -> T` |
| Recursive function / mutual / multi-D recurrence | `fix(∅, step, Definedness { key_var, domain })` | Graph-inclusion lattice over keypaths |
| `m with store(...)` | `port` (`Lookup` / `Push`) | Fusion and erasure stop at store boundary |
| `s.via(c)` / `c1.then(c2)` | Composed stream `fam`/`gen` over `port` base bytes (`::bytes`) | Preserves base byte offset provenance |
| `e else #a -> d1, #b -> d2` | `else(e, [#a -> d1, #b -> d2])` | Single `else` clause with explicit atom patterns or atom wildcard `#_`; bare `else d` (`E_SYN_BARE_ELSE`) and chained `else` (`E_SYNTAX_CHAINED_ELSE`) are illegal |

---

## 1.4 General Recursion as Definedness `fix`

**Normative.** Recursive functions, mutually recursive groups, and
multi-dimensional indexed recurrences (such as `fib[i] = fib[i - 1] + fib[i - 2]`
or `dp[i][j]`) do not introduce a third iteration primitive. They elaborate to
`fix` over the **definedness lattice** `(K ⇀ V, ⊑, ⊥)`:

- **Partial order (`⊑`):** `f ⊑ g` iff `dom(f) ⊆ dom(g)` and
  `∀k ∈ dom(f). f(k) = g(k)`.
- **Bottom (`⊥`):** the empty partial map `∅`.
- **Single-valuedness:** Whenever two definitions attempt to bind the same key
  `k` to incompatible values, the partial map is ill-formed (collision error,
  prevented statically by disjointness of piecewise definitions).
- **Monotonicity:** The step functional `F(f)` evaluates `step` at key `k`
  reading recursive self-calls from `f`. Any read of a key not yet in `dom(f)`
  suspends evaluation of `k` with `Stop::Undefined`. Because `F` only consults
  defined entries of `f` (never testing "is `k` currently undefined?"), `F` is
  monotone and continuous, guaranteeing a unique least fixed point
  `lfp(F) = ⋃_{n ≥ 0} F^n(⊥)`.

### Entry-Level Granularity and Demand-Honesty

An entry in a definedness `fix` is addressed by **keypath**, not necessarily by
a whole record return value. Whenever the coarse call graph over whole results
contains a cycle through a recursive call (identified in `O(V + E)` via Tarjan
SCCs, leaving a component unmarked only when a parameter moves strictly in one
direction on every edge in the cycle), individual result fields are defined
independently as separate keypaths. By the **demand-honesty rule**, the
evaluator never forces a field that its caller does not demand if that field may
diverge; therefore, inlining a recursive call never alters termination or
definedness.

### Schedule Equivalence and Transactional Port Rollback

The reference evaluator supports three execution schedules for `Fix`:

1. **`Pull`:** Demand-driven memoized evaluation from queried keys, detecting
   cyclic self-dependency (`CyclicFix`) immediately.
2. **`Rounds`:** Synchronous Kleene iteration evaluating all pending keys
   against the previous round's map `f_n` to produce `f_{n+1}`.
3. **`Chaotic`:** Asynchronous worklist evaluation updating entries in arbitrary
   fair order as dependencies become defined.

**Normative Invariant (Schedule Determinism).** Evaluating a well-typed `Fix`
with pure or permitted port operations (`#all`, `log`) under `Pull`, `Rounds`,
or `Chaotic` must produce **bit-identical** final values and **identical**
committed port traces. To guarantee this when an entry partially executes and
then suspends with `Stop::Undefined`, the evaluator places a transactional mark
(`PortTxMark`) before each speculative step and **rolls back** all uncommitted
port pushes if the step yields `Stop::Undefined`. Only entries that complete to
a defined value commit their port operations.

---

## 1.5 Kernel Typing Rules

**Normative.** Let `Γ ⊢ e : T | E` denote that expression `e` has value type `T`
and port-effect summary `E` (set of reached port kinds and commutativity
requirements). Two-bound morphism types write `K -> V` when total on `K` and
`K ->? V` when partial (guaranteed subset `G ⊆ K`, permitted superset `P`).

### `T-Fam`

```text
Γ ⊢ D : Domain(K) | E_D
Γ, k : K ⊢ e : V | E_e
order_independent(E_e, K)
------------------------------------------------------  (T-Fam)
Γ ⊢ fam(D, k -> e) : (K -> V) | (E_D ∪ E_e)
```

*Premise:* Every port operation in `E_e` must be order-independent over `K`
(`#all`, `#interchangeable`, `#distinctKeys` with key proved injective in `k`,
or `#keypath` when `K` has an order).

### `T-Reindex`

```text
Γ ⊢ m : (K1 ->? V1) | E_m
Γ, k : K1, v : V1 ⊢ (k', v') : (K2, V2) | E_b
injective_witness(witness, K1, k -> k')
order_independent(E_b, K1)
-------------------------------------------------------------------  (T-Reindex)
Γ ⊢ reindex(m, (k, v) -> (k', v'), witness) : (K2 ->? V2) | (E_m ∪ E_b)
```

*Premise:* `witness` certifies that `k ↦ k'` is injective on `dom(m)` (or
`K2` carries `k` as a residue). Total domain `K1 -> V1` becomes total on
`image(k -> k', K1)`.

### `T-Discard`

```text
Γ ⊢ m : (K ->? V) | E_m
Γ, k : K, v : V ⊢ p : bool | F_p | E_p
order_independent(E_p, K)
------------------------------------------------------------------  (T-Discard)
Γ ⊢ discard(m, p, mode) : (K ->? (V | F_p)) | (E_m ∪ E_p)
```

*Premise:* Any loose failure atoms `F_p` produced by `p` become part of the
entry value type rather than silently dropping entries. The guaranteed domain
shrinks to `{ k ∈ G(m) | p(k, v) proved true }`.

### `T-Fold`

```text
Γ ⊢ m : (K ->? V) | E_m
Γ ⊢ z : A | E_z
Γ ⊢ op : (A, V_good) -> A | F_op | E_op
pure_or_commuting_fold(E_op)
policy_sound(policy, K, op, z, A)
-----------------------------------------------------------------  (T-Fold)
Γ ⊢ fold(m, op, z, policy) : (A | F_m | F_op) | (E_m ∪ E_z ∪ E_op)
```

*Premise:* `V = V_good | F_m` where `F_m` are loose failure atoms not accepted
by `op` (when `consumes_atoms == false`). `E_op` may contain no `#interchangeable`
draws (reduction steps have no stable source keypath) and no non-commuting port
operations. For `policy = Unordered`, `op` must carry associativity and
commutativity evidence; for `Default` / `CanonicalTree` on `f64`, `K` must have
a total order.

### `T-Fix`

```text
-- Lattice form:
Γ ⊢ init : L | E_0      Γ, x : L ⊢ step : L | E_s
monotone(step, join)    chain_condition(L, join)    pure_fix(E_s)
-----------------------------------------------------------------  (T-Fix-Lat)
Γ ⊢ fix(init, step, Lattice { join }) : L | (E_0 ∪ E_s)

-- Definedness form:
Γ, f : (K ->? V), k : K ⊢ step : V | E_s
monotone_definedness(step)    pure_or_log_only(E_s)
-----------------------------------------------------------------  (T-Fix-Def)
Γ ⊢ fix(∅, step, Definedness { k, D }) : (K ->? V) | E_s
```

*Premise:* For `T-Fix-Lat`, `step` **MUST** be total on carrier `L` (no loose failure atoms in any step output), every expression governing a lattice update — including `if`/`match` branch conditions, absence-guard payloads, and helper calls — **MUST** preserve monotonicity with respect to `join`, and `(L, join)` **MUST** carry a static ACC / finite-height witness. Under `total` compiler mode, `T-Fix-Def` additionally requires ZIR-bound descent evidence (`@measure`, structural subterm descent, or lexicographic rank, jointly covering any embedded `gen` loops) or explicit `@fuel(n)` (adding `| #fuelExhausted` to the result).

### `T-Gen`

```text
Γ ⊢ init : S | E_0
Γ, t : int[0..], x : S ⊢ step : (S, F_frame) | E_s
Γ, t : int[0..], x_g : S ⊢ guard : (bool | F_g) | E_g
strict_positive_lag(step)    boundaries_covered(step, init)
-----------------------------------------------------------------  (T-Gen)
Γ ⊢ gen(init, step, guard, pos) : (LoopResult(S, F_frame) | F_g) | (E_0 ∪ E_s ∪ E_g)
```

*Premise:* Every self-read in `step` (whether constant `t - d` with `d >= 1` or bounded dynamic `t - k` with `k : int[1..=W]`) **MUST** be statically proved to have strictly positive lag (`>= 1`) and be covered statically by `init` boundary declarations (`-W..-1`); zero-offset (`t`), forward (`t + d`), and unbounded or unversioned dynamic self-reads are compile-time errors. `x_g` is frame `t - 1` when `pos = Before` (`while`) and frame `t` when `pos = After` (`until`).

### `T-Port`

```text
Γ ⊢ p : ReadPort(V)
----------------------------------  (T-Port-Read)
Γ ⊢ port(Read(p)) : V | {p}

Γ ⊢ p : LookupPort(K, V)    Γ ⊢ k : K
-------------------------------------------------  (T-Port-Lookup)
Γ ⊢ port(Lookup(p, k)) : V | #notFound | {p}

Γ ⊢ p : WritePort(K, V, Ack)    Γ ⊢ k : K    Γ ⊢ v : V
---------------------------------------------------------  (T-Port-Push)
Γ ⊢ port(Push(p, k, v)) : Ack | {p}
```

*Premise:* `Ack` is `#ok | #ioError(...)` plus `#timeout` when `p` declares a
timeout and `#full` when `p` uses overflow policy `#full`. Every port in the
effect summary must be allowed by the build target and granted by every manifest
along the dependency import chain (see
[Section 6.10](./06-ports-capabilities-and-units.md#610-capability-grants-and-foreign-library-tables)).

---

## 1.6 Complete 28-Law Algebraic Catalog

**Normative.** Every rewrite rule performed by `zed-opt` and verified by
`zed-verify` is an instance of Laws 1–28 below. Side conditions are mandatory:
omitting a side condition admits a concrete counterexample.

### Group A: Family Construction, Remapping, and Filtering (Laws 1–6)

| # | Law | Equation | Side Conditions & Rationale |
|---|---|---|---|
| **1** | Identity Reindex | `reindex(m, (k, v) -> (k, v), Identity) = m` | Unconditional. |
| **2** | Reindex Fusion | `reindex(reindex(m, f, w1), g, w2) = reindex(m, g ∘ f, w2 ∘ w1)` | `f` and `g` pure (or order-independent with matching keypaths); witness composes. Eliminates intermediate collections. |
| **3** | Fam-Reindex Fusion | `reindex(fam(D, k -> e), (k, v) -> (k', v'), w) = fam(D', ...)` when `k ↦ k'` is invertible with `inv` on `D' = image(k -> k', D)` | `inv` witnesses bijective domain transport; pure or order-independent bodies. |
| **4** | Discard Identity & Fusion | `discard(m, _ -> true, M) = m`; `discard(discard(m, p, S), q, S) = discard(m, (k, v) -> p(k, v) && q(k, v), S)` | Identity holds when `m` is non-failure (or `M` preserves `m`'s structure without demanding values). Fusion requires `p` pure with left-to-right short-circuit `&&` (so `q` is never evaluated on keys dropped or failed by `p`); for `TopDown`, `p` and `q` operate at compatible depths. |
| **5** | Discard-Reindex Commutation | `discard(reindex(m, (k, v) -> (k', v'), w), q, S) = reindex(discard(m, (k, v) -> q(k', v'), S), (k, v) -> (k', v'), w)` | `v'` pure/total (otherwise dropping keys before computing `v'` could drop a failure atom that `q` would have seen); key-only `q` commutes unconditionally for pure `k'`. |
| **6** | Disjoint Union Distribution | `op(a ⊎ b) = op(a) ⊎ op(b)` for `op ∈ { reindex(_, f, w), discard(_, p, S) }` | Target keys of `reindex(a)` and `reindex(b)` remain disjoint (preserved when `w` is injective on `dom(a) ∪ dom(b)`). |

### Group B: Reductions, Folds, and Dead Code (Laws 7–11)

| # | Law | Equation | Side Conditions & Rationale |
|---|---|---|---|
| **7** | Empty Fold | `fold(∅, op, z, P) = z` | Unconditional; identity `z` is explicit data (`-0.0` for `f64` `+`, `-1` for `bitAnd`). |
| **8** | Singleton Fold | `fold({ k -> v }, op, z, P) = v` (when `v` is non-failure and `z` is identity of `op`) | If `v` is a loose failure atom and `!consumes_atoms`, returns `v` without calling `op`. For `f64` `+` with `v = -0.0`, identity `-0.0` preserves `-0.0 + (-0.0) = -0.0`. |
| **9** | Fold over Disjoint Union | `fold(a ⊎ b, op, z, P) = op(fold(a, op, z, P), fold(b, op, z, P))` | Requires `(op, z)` associative, AND either (i) `op` commutative with `P = Unordered`, or (ii) `a` precedes `b` in key order and `op` is associative on exact carriers (for `CanonicalTree` on `f64`, holds only when `a` and `b` align with a canonical binary power-of-two split). |
| **10** | Map-Reduce Fusion | `fold(reindex(m, (k, v) -> (k', g(k, v)), w), op, z, P) = fold_fused(m, (acc, k, v) -> op(acc, g(k, v)), z, P)` | `k ↦ k'` preserves the reduction order of `P` (strictly order-preserving for ordered/`CanonicalTree` folds; any bijection for commutative `Unordered` folds). |
| **11** | Demand-Honest Dead Pruning | `let x = e1 in e2 = e2` when `x ∉ fv(e2)` | Requires `e1` pure (no non-speculable port op, no unread push acknowledgment), guaranteed terminating (or demand-honest erasure allowed), and containing no `break;` or loop guard. Guards and `break;` are never pruned. |

### Group C: Fixpoints, Generations, and Failure Bubbling (Laws 12–18)

| # | Law | Equation | Side Conditions & Rationale |
|---|---|---|---|
| **12** | Fix Unfolding | `fix(init, step, K) = step(fix(init, step, K))` (at fixed point; for lattice `join(x, step(x)) = x`) | Sound for any well-typed `fix`; defines unfolding and demand-driven lookup. |
| **13** | Fix Fusion (Rolling) | `h(fix(init, f, K)) = fix(h(init), g, K')` | Requires `h` strict and continuous (preserving `⊥` and directed joins) and `h ∘ f = g ∘ h`. Enables loop-invariant hoisting and representation changes across `fix`. |
| **14** | Gen Unfolding & Boundary Peeling | `gen(init, step, g, Before)` splits into step `0` (guard on `init`) followed by `gen(step(0, init), ...)` | Exact for any `k`-step peel; used to eliminate runtime boundary checks on negative offsets `-1 .. -k`. |
| **15** | Gen Key-Only Split | In `gen` with known exact step count `N` (or unconditional steps), bindings reading only `t` and outer scope factor into `fam(0..<N, t -> ...)` | Must not speculate past a runtime `while`/`until`/`break;` test; `@cryptosafe` secret loops are excluded from counting. |
| **16** | Failure Strictness & Bubbling | `prim(op, ..., #a, ...) = #a` (or `#errs(...)` on multi-operand failure merge) | Applies to all strict primitives and non-atom-consuming calls; stops at the 10 hard boundaries of [Section 2.6](./02-values-and-equality.md#26-failure-as-data-and-atom-bubbling) (notably `else`, `match`, `is`, `==`, `!=`, tuple/record/family construction, and short-circuit `&&`/`\|\|`/`implies`/`if`). |
| **17** | Explicit `else` Recovery | `else(#a, [#a, ...], d) = d`; `else(#b, [#a, ...], d) = #b` (`#b ∉ [#a, ...]`); `else(v, S, d) = v` (`v` non-atom) | Recovery matches only listed failure atoms; non-failure values never evaluate `d`. |
| **18** | Conditional Commuting Conversion | `E[if c then t else f] = if c then E[t] else E[f]` | Requires `E[_]` strict and pure (no duplicated non-speculable port op or code blowup without cost approval). |

### Group D: Domains, Joins, Ports, Lookups, and Order (Laws 19–28)

| # | Law | Equation | Side Conditions & Rationale |
|---|---|---|---|
| **19** | Empty / Singleton Fam | `fam(∅, f) = ∅`; `fam({ k }, f) = { k -> f(k) }` | Preserves failure atoms produced by `f(k)` as the entry at `k`. |
| **20** | Discard-Fam Fusion | `discard(fam(D, k -> e), (k, v) -> p(k, v), S)` fuses into single pass computing `e` and testing `p` | If `p` depends only on `k`, `discard(D, k -> p(k))` filters the domain before evaluating `e` (provided `e` is not demanded to report failures on dropped keys). |
| **21** | Join Algebraic Equivalence | Inner/outer joins commute up to tuple slot swap and associate up to flat tuple re-association | Holds for pure inputs; `#assertEmpty` obligations remain invariant under re-association. |
| **22** | Predicate Pushdown | `discard(join(A, B), p_A, S) = join(discard(A, p_A, S), B)` | `p_A` reads only keys/values of `A` and is pure; region policy on `A`-only side must be `#drop` (or `#keep` consistently with inner/left join semantics) so pushed filter does not alter outer-join `#none` presence or `#assertEmpty` checks. |
| **23** | Port Commutation Barrier | Two port ops `p1`, `p2` may reorder or run concurrently iff their ports are distinct OR the port declares `#all`, `#interchangeable` (outside keypathless folds/definedness recursion), `#distinctKeys` with proved `k1 ≠ k2`, or `#keypath` with ordered keys | Never reorder across `@after`, data dependencies, or `#none` ports. Never CSE or deduplicate `#interchangeable` operations. |
| **24** | Lookup Through Fam / Reindex / Discard | `fam(D, f)[k] = if k ∈ D then f(k) else miss(D)`; `reindex(m, (k, v) -> (φ(k), g(k, v)), w)[k'] = g(φ^{-1}(k'), m[φ^{-1}(k')])`; `discard(m, p, S)[k]` checks `m[k]` then `p(k, m[k])` | `miss(D)` is `#outOfBounds` for integer-interval domains and `#notFound` otherwise. Avoids materializing whole collections for point queries (push-pull duality). |
| **25** | Lookup Through Reduce-by-Key | `group(m, f).map(g -> fold(g, op, z, P))[k'] = fold(discard(m, (k, v) -> f(k, v) == k', S), op, z, P)` | Reduces a single group on demand without computing sibling groups; requires `op` non-failing or sibling errors not masked. |
| **26** | Order-Preserving Reindex | If `φ : K1 -> K2` is strictly monotone (`k1 < k2 ⟹ φ(k1) < φ(k2)`), then `reindex(m, (k, v) -> (φ(k), g(k, v)), w)` preserves key iteration order without re-sorting | Eliminates `O(n log n)` re-sort passes after monotone affine/offset key remaps. |
| **27** | Rank-Pass Bijection & Sort Stability | `m.orderedValues` is a bijection `0..<count` preserving `m`'s key order; `m.sort(ord)` breaks equal-key ties by `m`'s source key order | Guarantees deterministic total tie-breaking for every sort and rank query. |
| **28** | Order Reversal & Dual Fold | `fold(rev(m), op, z, P) = fold(m, flip(op), z, P_dual)` where `flip(op)(a, b) = op(b, a)` | For exact associative operators, `P_dual` reverses tree association; for non-associative sequential folds, lifts via the Cayley function-carrier monoid `(A -> A, ∘, id)` so reverse-order scans remain composable. |

**Note (Why Side Conditions Matter).** Every side condition above corresponds to
a real semantic trap: for instance, Law 9 fails for floating-point addition if
splits do not match the canonical binary-decomposition tree; Law 5 fails if `v'`
can emit `#divByZero` on a key that `q` drops; Law 22 fails on a left outer join
if a predicate on the right table is pushed below the join (changing unmatched
left rows). All 28 laws are validated against finite models and property suites
in `zed-kernel` and checked as explicit proof certificates in `zed-verify`.

---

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
