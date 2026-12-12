# 4. Generations, Loops, Batch Mutation, and Recursion

This chapter specifies Zed's model of state, discrete time, and iteration:
generations as `Gen -> T`, `initial` and `with carryForward`, boundary
coverage, `while`/`until` timing and deterministic `break;` checkpoints, `for`
stops, `patch` and `splice` wave edits, inferred retention windows, and the
unification of general recursion with monotone `fix`.

---

## 4.1 Mutable State as `Gen -> T`

**Normative.** Zed has one model of mutable state: **a variable that varies
over time is a morphism from generation index to value (`Gen -> T`)**.
Assignment does not overwrite a shared memory cell; it defines the next
generation `t` from committed earlier generations.

```zed
sim = loop {
  initial .pos = p0;  // sentinel value at frame -1
  initial .vel = v0;
  pos' = pos + vel * dt;  // x' builds frame t; bare x reads frame t - 1
  vel' = vel + accel(pos) * dt;
  until pos'.x > bound;
};
```

### Naming Rules and Step Clock

- `loop t { ... }` binds the explicit step index `t = 0, 1, ...`; `loop { ... }`
  leaves `t` implicit.
- Inside step `t`, bare `x` **always** denotes the single pre-update value from
  generation `t - 1` (frame `-1` sentinel at `t = 0`), and `x'` defines
  generation `t`. Any statement or expression inside the loop body — including
  other primed updates (`b' = a' * 2;`), step-locals (`doubled = acc' * 2;`),
  branches, `break;` guards, `until` guards, and a Form 3 bare return tail —
  may read `x'`; readers of `x'` are DAG-scheduled strictly after `x' = ...`
  computes, and intra-step dependency cycles fail closed with
  `E_GEN_BREAK_CHECKPOINT_CYCLE`. Only pre-step `while` guards cannot read `x'`
  (`E_GEN_PRIMED_READ`). Because bare `x` never silently aliases `x'`, a Form 3
  loop ending with bare `acc` returns the **penultimate** value (`s_{N-1}` for
  `N >= 1`, `s_0` for `N = 0`), whereas ending with `acc'` returns the final
  computed value (`s_N`, or `s_0` on `0` steps).
- **Entries vs steps:** Inside a `loop` body, `x[k]` ALWAYS indexes entry `k`
  of the value `x` from step `t - 1` (never step `k`). Reading `k >= 2` steps
  back requires binding the loop to a name (`walk = loop t { ... }`) and
  reading `walk::frames[t - k].x`. Inside its own body, `walk` may appear only
  before `::frames` (reading `walk.x` inside `walk` is a cycle and is rejected).
- **Which names are generation variables:** Determined purely by the loop text.
  A name `x` is a generation variable iff the body updates it via `x' = ...`,
  `x' <- e`, or a mutating method call `x*.m(...)` (or `p.field*.m(...)`
  updating root variable `p`). Every other top-level binding in the body is a
  **step-local** at keypath `(loop, t, name)`.
- **Frame fields and dot-exposure (`DotAssign`):** For every executed step `t`
  (`0 <= t < sim::len`), `sim::frames[t]` is a record containing every
  dot-exposed generation variable — exposed either as `.x` via `initial .x = ...;`
  or directly as `.x'` via a top-level `.x' = ...;` in the loop body (e.g.
  `last_acc = loop i { initial acc = 0; ... .acc' = acc + v; }.acc';`) — and
  every dot-exposed top-level step binding (`.y = ...;`). Bare `initial h = ...;`
  and bare `tmp = ...;` are block-local by default and hidden from both the
  frame and the loop result (`local` inside loop/block bodies is rejected with
  `E_RETIRED_LOCAL_BINDING`, and `.x' = ...;` nested inside `if`/`match` or
  outside a `loop` is rejected with `E_DOT_ON_STATE_UPDATE`; see
  [Chapter III.5b](./05-default-local-and-dot-exposed-blocks.md)). Bindings in
  nested blocks are never frame fields.

### `initial` Statements and `with carryForward`

**Normative.**

1. **`initial` forms:** `initial` is a declaration prefix valid only inside a
   `loop` body (at any statement position; data dependencies, not line order,
   govern evaluation):
   - `initial x = e;` or `initial x: T = e;`
   - Tuple destructuring: `initial pos, vel = (p0, v0);` (no `_` wildcard)
   - Deeper boundaries: `initial walk::frames[-2].p = -1;` or range
     `initial walk::frames[i in -k..<-1].x = f(i);`
2. **Scope and uniqueness:**
   - Every name bound by `initial` must be updated by the loop body.
   - `e` is evaluated once before step 0 and may read only names in scope
     outside the loop (not generation variables, step-locals, or `t`).
   - Each `(variable, negative frame index)` boundary entry must be defined by
     **at most one** `initial` statement (checked by key value, not syntax:
     `initial x = a;` beside `initial walk::frames[-1].x = b;` is a collision
     even when `a == b`).
   - `initial` outside a loop or under `local` (`local initial ...`) is
     rejected. Indexed definitions outside loops keep their `with` clause:
     `cdf[i in 0..<n] = cdf[i - 1] + p[i] with cdf[-1] = 0;`.
3. **Automatic carry-forward (`0` or `1` writes per reachable branch) — amended by [Chapter III.5b §3](./05-default-local-and-dot-exposed-blocks.md#3-path-sensitive-single-mutation-per-loop-iteration-enforcement):**
   - Under canonical `DotAssign` semantics, **every** loop state variable carries forward
     automatically by default: any reachable branch in the loop body may assign
     `x'` either **zero times** (implicitly `x' = x`) or **at most one time**
     (`<= 1`; `>= 2` is rejected by `E_DUPLICATE_NEXT_STATE_ASSIGN`), and
     outer-scope `x'` mutations are exempt from `if`/`match` exposed-field-set
     agreement across branches. Writing an explicit no-op `x' = x;` emits
     warning `W_REDUNDANT_SELF_NEXT_ASSIGN`.
   - *(Legacy bootstrap compatibility)*: legacy `initial x = e with carryForward;`
     was previously required to opt into implicit `x' = x;` carry-forward and
     is now redundant (accepted with a migration warning to omit `with carryForward`).
   - Inside an indexed definition or `for` body over a domain of size `> 1`,
     a `*.` call whose receiver index does not carry a statically verified
     **algebraic injectivity witness** in the loop key (from the witness
     catalog in [Section 3.2](./03-collections-and-remapping.md#32-grouping-and-the-injectivity-witness-catalog))
     **MUST** be rejected as a write collision (even with `carryForward`).
     Mere syntactic mention of the loop key in the index expression is **NOT**
     sufficient: `d[i in 0..<2] = c*.a()`, `grid[i mod 2]*.relax()`,
     `grid[i * 0]*.relax()`, and unverified data-dependent scatter
     `grid[idx[i]]*.relax()` are all rejected unless arbitrated by a declared
     associative/commutative reducer, whereas `old[i in cells] = grid[i]*.relax()`
     (identity witness) or `grid[2 * i + 1]*.relax()` (affine witness) writes
     provably distinct entries `grid'[idx(i)]` and updates `grid` on every path.

---

## 4.2 Static Boundary Coverage, Dynamic Lookbacks, and Wavefront Acyclicity

**Normative.** Every self-read in a loop or indexed family **MUST** satisfy
both **exact version binding** and **strict well-founded acyclicity** under
[Theorem 1a](./01-kernel-calculus.md#17-metatheory) (DDG Tiers 2 and 3), and
every self-read below the domain **MUST** land statically on a declared
boundary entry.

- **Fail-closed rejection of cyclic, forward, and unversioned self-reads:**
  Every zero-offset self-read (`a[i]`, `walk::frames[t].x`), every forward
  self-read (`a[i + 1]`, `walk::frames[t + 1].x`), every constant self-read
  landing inside or above the defining domain (`a[5]` when `5` is not strictly
  below every reading index), and every unversioned dynamic self-read (`a[k]`
  where `a` is the family currently being defined) is an **unconditional
  compile-time error** (never turning into `#notFound` or `#outOfBounds` at run
  time, and never silently skipped when domain bounds are symbolic).
- **Bounded dynamic lookbacks (DDG Tier 2 / Tier 3 versioned indexing):**
  Reading `walk::frames[t - k].x` or `a[i - k]` with a runtime-computed offset
  `k` is accepted **if and only if** the domain checker statically proves
  `k : int[1..=W]` for a finite compile-time upper bound `W >= 1` (ensuring
  strictly positive lag `t - k < t` for every runtime value of `k`, binding
  each dynamic read to a strictly earlier committed version) AND all boundary
  frames `-W..-1` are statically covered by `initial` / `with` declarations.
  Any dynamic offset that may be `<= 0` or lacks a static upper bound `W` is
  rejected fail-closed.
- **General `d`-dimensional hyperplane wavefront acyclicity (DDG Tier 3):**
  For any `d`-dimensional indexed recurrence `dp[p]` (`p ∈ D ⊆ Z^d`, `d >= 1`)
  with self-read dependence vectors `d_1, ..., d_m ∈ Z^d` (where each read
  accesses `p - d_k`, so `d_k = p - p_src`), the compiler **MUST** certify an
  integer **hyperplane schedule vector** `n ∈ Z^d` such that
  `n · d_k >= 1` for every `k ∈ 1..=m` (and `n · p` is lower-bounded on `D`).
  This generalizes simple row-major positive-cone schedules (`n = (1, 1)`) to
  arbitrary acyclic multi-dimensional stencils and interval/CYK dynamic
  programming (such as `dp[i][j]` reading `dp[i + 1][j]` and `dp[i][j - 1]`
  with hyperplane `w(i, j) = j - i`, i.e., `n = (-1, 1)`). Every cell on a
  hyperplane level `{ p ∈ D | n · p = w }` depends strictly on earlier levels
  `< w` and executes in parallel with zero synchronization races. If no such
  hyperplane `n` exists (for example, `d_k = (0, ..., 0)` or conflicting
  directions `(+1, 0)` and `(-1, 0)`), compilation **MUST** fail closed.
- **Missing boundaries are compile-time errors:** Every self-read below `D`
  not statically proved covered by declared boundaries is rejected at compile
  time.
- **Implicit distance-1 sentinel reads:** Three constructs implicitly require
  the frame `-1` sentinel `initial x = e;`: (1) a `while` guard, (2) a `while`
  loop that may execute zero steps (whose exported final value is the
  sentinel), and (3) any loop state variable left un-updated on some
  step path (automatic carry-forward).
- **Complexity:** In 1D, `R` self-reads against `B` boundary declarations (each
  range entry counting as one) are checked in `O((R + B) log B)` by sorting and
  merging covered runs. In multiple dimensions, each self-read emits one
  `#assertEmpty` obligation `φ(D) \ (D ∪ B) == ∅` discharged by the polynomial
  domain constraint solver (failing closed whenever an axis interval cannot be
  extracted symbolically).
- **No read below storage:** Compiled code never performs runtime bounds checks
  on statically proved constant-distance self-reads. Lowering either preloads
  the boundary window into the initial ring buffer, stores negative frames
  directly below index `0` of a demanded `::frames` allocation, or peels the
  first `k` iterations. Bounded dynamic lookbacks `t - k` (`k : int[1..=W]`)
  index the `W + 1`-slot ring buffer with zero out-of-bounds possibility.

---

## 4.3 Guard Timing and Deterministic `break;` Checkpoints

**Normative.** Guard keywords determine exact step timing unconditionally;
guards have type `bool` (or a union with failure atoms).

### `while` and `until`

- **`while c` (`GuardPos::Before`):** Executes **first** in step `t`, over
  frame `t - 1` (sentinels at `t = 0`) and `t`, before any other statement. If
  `c` is `false`, the loop terminates immediately and step `t` produces **no
  frame**. A loop failing `while` at `t = 0` runs 0 steps (`::len == 0`) and
  exports sentinel values.
- **`until c` (`GuardPos::After`):** Executes **last** in step `t`, after all
  step-locals and primed updates (`x'`) complete, with bare names reading frame
  `t - 1` and primed names reading frame `t`. If `c` is `true`, frame `t` is
  the final committed frame. An `until`-only loop always runs at least one step
  (`::len >= 1`).
- **Atom-yielding guards:** If a `while` or `until` guard evaluates to a loose
  failure atom `#a`, the loop stops immediately (`while` with no frame `t`;
  `until` after frame `t` completes) and the loop's own value becomes `#a`.

### `break;` and Upstream Decision Closures (`U_k`)

**Normative.** `break;` terminates the innermost enclosing `loop` or `for`
(rejected inside lambdas or functions declared inside the loop). It carries no
value and has type `Never`.

When a step hits `break;`, it terminates as the final step **before committing
any primed state updates** of that step. Every `break;` is demanded like a
guard and is never pruned by Law 11.

To make multiple `break;` statements 100% deterministic under parallel
intra-step execution without relying on statement line order:

1. **Reach condition:** The conjunction of `if` / `match` conditions guarding a
   `break;`.
2. **Decision closure:** The reach condition together with every step binding
   and primed update (`x'`) read directly or transitively to compute it.
   Because primed updates participate as nodes in the unified intra-step DAG,
   a `break;` guard may read `x'` (scheduled strictly after `x' = ...` computes
   the candidate next value); if the `break;` fires, **atomic rollback still
   preserves every generation variable's pre-step value `t - 1`** without
   committing the candidate `x'`.
3. **Checkpoint DAG and levels:** `b2` depends on `b1` iff `b2`'s reach
   condition reads `b1`'s reach condition (directly or through bindings).
   Because intra-step dataflow is acyclic (Theorem 1), the `break`s form a DAG.
   Level `1` breaks depend on no other `break`; level `k` breaks depend on
   maximum level `k - 1`.
4. **Merged checkpoint closures (`U_k`):** Checkpoint `k` consists of all breaks
   at level `k`, with merged upstream closure `U_k` equal to the union of
   decision closures of all breaks at levels `1..=k`.
5. **Phased execution:** Phase `k` computes only `U_k \ U_{k-1}` and evaluates
   all level-`k` breaks. At barrier `k`:
   - If **any** break at level `k` fires, the step stops immediately. No
     binding, port operation, or primed state update outside `U_k` runs or
     commits.
   - Every generation variable keeps its pre-step value from frame `t - 1` (so
     generation variables keep their un-skipped type `T`!).
   - Every top-level step-local outside `U_k` holds `#skippedByBreak` in the
     final frame (so its type is `T | #skippedByBreak` at frame `::len - 1`,
     and plain `T` wherever `t < ::len - 1` is statically proved; bindings in
     `U_1` never skip and keep plain `T`).
   - Only after all checkpoints pass without firing do the remaining
     step-locals, remaining primed updates `x' = ...`, remaining port
     operations, and `until` guards execute and commit frame `t`.

Computing checkpoint levels takes two linear `O(b + e)` topological passes and
is immune to deadlocks and core-count races. Intra-step and checkpoint DAG
acyclicity is a **mandatory fail-closed compile-time check**: if any cycle is
detected among step-locals, primed updates (`x'`), or `break;` checkpoints,
compilation **MUST** reject the loop with `E_GEN_BREAK_CHECKPOINT_CYCLE` rather
than falling back to source statement order.

#### Worked Checkpoint Examples

- **Independent breaks (parallel-safe):**
  ```zed
  r = loop i {
    while i < n;
    initial .s = 0;
    a = xs[i];
    b = ys[i];
    if a < 0 {
      break;
    };  // b1: level 1
    if b < 0 {
      break;
    };  // b2: level 1
    na = a * 2;  // outside U_1
    s' = s + a + b;  // outside U_1 (never commits on break)
  };
  ```
  Both `b1` and `b2` share checkpoint 1 with `U_1 = { a, b }`. Whether `b1`,
  `b2`, or both fire, `a` and `b` are present, `na` is `#skippedByBreak`, and
  `r.s` retains frame `i - 1`'s value identically regardless of worker order.
- **Dependent breaks with a port:** If `b3` depends on `q` computed from `neg`
  (tested by `b1`), then `b1` is level 1 (`U_1`), `b3` is level 2 (`U_2`), and
  a port push `out <- t;` outside `U_2` never executes when either checkpoint
  fires.

---

## 4.4 Loop Values, Histories, Exact Step Counts, and `for` Stops

### Loop Values and Bounded Histories (`::frames`)

**Normative.** `loop` and `for` bodies obey the uniform four-form block value and effect rule of [Values and Equality — Blocks, Exposed Bindings, `local` Masking, and `return`](./02-values-and-equality.md#blocks-exposed-bindings-local-masking-and-return):

- In Form 0 (functionally empty effect-only body: no bare expression and zero dot-exposed `.x` bindings), the loop/conditional cannot be assigned (`E_EMPTY_BLOCK_VALUE`) and MUST carry an observable effect (`writesExternal`, `break;`, `emit`, or a generation update `x' =`/`x*.m()`) or it is statically rejected (`E_DEAD_EFFECTLESS_BLOCK`).
- In Form 2 (dot-exposed bindings body with no bare (non-assignment) expression: dot-exposed `initial .pos = ...;` variables, dot-exposed `.y = ...;` step bindings, and bare private helper bindings freely coexisting), `sim.pos` reads the final committed value of generation variable `pos` (frame `sim::len - 1`, or sentinel `-1` if `sim::len == 0`), and `sim.y` for any dot-exposed top-level step binding `.y` has type `T` (or `T | #outOfBounds` if `sim::len` may be 0, and `| #skippedByBreak` if a `break;` can skip `y`). Bare `initial` and step bindings remain private and are omitted from both `sim` and `sim::frames[i]`; a Form 2 loop MUST sit in a bindable value-consuming context (`E_DOT_EXPOSED_UNBOUND_BLOCK`).
- In Form 1 or Form 3 (at most one bare (non-assignment) expression, with zero dot-exposed `.x` bindings — bare locals and outer/loop `x' = ...` updates are private by default), each step evaluates to that single bare expression value. The loop's value is that expression at frame `::len - 1`: a bare expression reading only generation variables (`x`, `x'`) and outer values evaluates on the final committed state (`s_0` on `0` steps), while one reading the step index or a step-local (or performing per-step mutation/control at loop depth `0`) has type `T` (or `T | #outOfBounds` if `::len` may be 0, and `| #skippedByBreak` if a `break;` can skip it), exactly as for a Form 2 `.y`. Mixing one or more dot-exposed `.x` bindings with a bare (non-assignment) expression inside a `loop` or `for` body is rejected (`E_BLOCK_BARE_WITH_EXPOSED`, showing both spans), writing `local` inside a loop/block body is rejected (`E_RETIRED_LOCAL_BINDING`), and having multiple bare (non-assignment) expressions in one body is rejected (`E_MULTIPLE_BARE_EXPRESSIONS`, showing both lines).
- `sim::frames` has type `int[max(0, n - l)..<n] -> Frame` (`n = sim::len`,
  `l` retained frame count). Outside the loop body, `sim::frames` has no
  negative keys. Lookups obey Zed's uniform integer-interval rule: keys proved
  inside return `Frame`, keys proved outside are compile errors, and keys that
  may fall outside return `Frame | #outOfBounds`.
- **Demanded history rule:** Reading `sim::frames` in runtime code on a loop
  with no proven upper step bound is a **compile-time error** unless the read
  writes an explicit history bound:
  ```zed
  recent = sim::frames with bound(4);  // retains last min(sim::len, 4) frames
  ```
  `with bound(n)` (`n >= 0` compile-time integer) retains the last `n` frames
  at their absolute step numbers and accepts no `overflow:` argument.
- **Ghost laws are not runtime reads:** References to `::frames` appearing only
  in compile-time verification (`law`, `proof`, `@invariant(p)`) are erased
  from the residual binary, demand no step bound, and retain zero frames at
  run time.

### Presburger Exact Step Counts and Key-Only Parallel Split

**Normative.** When a loop's stop conditions (`while`, `until`, `break` reach
conditions) lie in Presburger arithmetic over `t`, loop-invariant inputs, and
constant-step induction variables (`k' = k + c` with compile-time `c`), the
checker applies quantifier elimination to synthesize an exact closed-form
piecewise-linear step count `::len`:

- Examples: `while t < n` → `max(n, 0)`; `initial k = a; k' = k + 3; while k < b`
  → `max(0, (b - a + 2) div 3)`; `until i' >= n` (`i` from `0`) → `max(n, 1)`.
- Non-Presburger stops (`t * t < n`, `k' = 2 * k`, data-dependent `xs[i] == target`,
  and secret stops in `@cryptosafe`) remain runtime tests.
- **Key-only parallel split:** Bindings in a step that depend only on `t` and
  outer-scope names (and no generation variable) are **key-only**. In any loop
  with a statically counted step bound (or unconditional steps), key-only
  bindings execute concurrently across all steps as a `fam` (Law 15), while
  recurrence bindings step sequentially. Loops with runtime-tested stops never
  speculate future iterations (except `@cryptosafe` secret-stop padding to a
  public bound, where masking discards post-stop results).

### `for` Loops with Stops

**Normative.** A `for k in D { ... }` body may include `while`, `until`, and
`break;` with identical timing and checkpoint semantics, iterating over keys of
`D` in binder level order (`where` runs before stops so dropped keys are never
visited). A `for` with no stops (or Presburger-counted stops) stays parallel
`fam` over its domain (or prefix); a `for` with runtime-tested stops executes
keys sequentially without speculation.

### Transactions Fall Out

All primed updates in a loop step commit atomically at the generation boundary.
Abort-and-retry needs no separate construct: writing
`if ok { x' = attempt; };` commits `attempt` when `ok` holds and carries the
prior snapshot `x` forward automatically otherwise (writing an explicit
`x' = x;` fallback emits `W_REDUNDANT_SELF_NEXT_ASSIGN`).

---

## 4.5 Batch Mutation (`patch`) and Positional Edits (`splice`)

**Normative.** Collections are updated in whole atomic waves using two
complementary edit operations built over a shared edit algebra:

```zed
type Edit(V) = #set(V) | #insert(V) | #delete | #update(V -> V);
```

### Keyed Edits: `m.patch(delta)`

- **Signature:** `patch(m, delta)` where
  `delta : K ->? EditRank ->? Edit(V)` (or `K ->? Edit(V)` for singleton rank).
- **Definition:** Full outer join of `m` and `delta` on `K`, followed by a
  per-key ranked left fold over `EditRank` starting from `m[k]` (or absence):
  - `#set(v)` unconditionally lands `v` (repairing any prior failure in the
    key's edit sequence).
  - `#insert(v)` requires absence, else yields `#exists`.
  - `#delete` requires presence, else yields `#missing`.
  - `#update(f)` requires presence and applies `f`, else yields `#missing`.
- **Failures stay data:** Keys whose final ranked fold ends in `#exists` or
  `#missing` carry that loose atom in `m'` (`V | #exists | #missing`, pruned by
  static bounds; always-failing edits are compile errors).
- **Function values:** `f.patch(delta)` works identically on functions
  `f : K -> V` via a base function plus persistent override map (storing values
  or tombstones, evaluating folds lazily when possibly divergent).
- **Rank-level guard:** Calling `patch` with `#insert` or `#delete` on a rank
  level (`int[0..<n] -> V`) is **rejected** (repair: use `xs.splice(delta)` to
  shift positions, or bind `m: int ->? T = xs;` to edit by key). `#set` and
  `#update` on rank levels obey uniform interval bounds (`[V] | #outOfBounds`
  if keys may fall outside `0..<n`).

### Positional Edits: `xs.splice(delta)`

- **Signature:** `splice(xs, delta)` on rank levels
  (`int[0..<n] -> V`, arrays, strings) with `delta : int ->? EditRank ->? Edit(V)`,
  and on `Seq` with `delta : (K | #end) ->? EditRank ->? Edit(V)`.
- **One atomic wave:** Every key `i` in `delta` names a position in the **old**
  value `xs` — edits never observe shifted indices from other keys in the same
  wave.
- **Gaps vs entries:**
  - `#insert(v)` at key `i` (`0 <= i <= n`, with `i = n` appending) inserts `v`
    into the gap **before** old entry `i` in `EditRank` order. Multiple inserts
    at `i` land sequentially (`xs.splice({ i -> ys.map(v -> #insert(v)) })`).
  - `#set`, `#update`, and `#delete` at key `i` (`0 <= i < n`) fold on old
    entry `i` independently of inserts at `i`. Thus
    `[1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] }) == [1, 7, 5, 3]`.
- **Shift rule (derived, not a new primitive):** After verifying all insert
  keys lie in `0..=n` and all entry-edit keys lie in `0..<n` (else returning
  `[V] | #outOfBounds`, or compile error if proved outside), `splice` is
  definitionally the `.orderedValues` of a triple-keyed `patch` on
  `(old_pos i, kind 0|1, insert_ordinal q)` (`0` for inserts, `1` for old
  entries):
  - Kept old entry `i` moves to `i + I(<= i) - D(< i)`.
  - Insert `(i, q)` moves to `i + I(< i) + q - D(< i)`.
  - Result length is `n + I - D` (where `I` counts all inserts and `D` counts
    entries left absent by the fold).
- **`Seq` splice:** Keys name existing origin keys (plus `#end` for the tail
  gap). Kept entries retain their origin keys; inserted entries take the origin
  keypath of the delta entry that created them (`O(log n)` lookup via origin
  index). On a `Seq`, `patch` with `#insert` is rejected in favor of `splice`,
  while `#set`/`#update`/`#delete` preserve existing entry order.

### DDG Tier-2 Versioned Wave Semantics for Dynamic `patch` and `splice`

**Normative.** Both `m.patch(delta)` and `xs.splice(delta)` accept fully
**runtime-computed dynamic keys, ranks, and edit values** (`delta : K ->?
EditRank ->? Edit(V)`) while preserving compile-time DDG acyclicity under
[Theorem 1a](./01-kernel-calculus.md#17-metatheory):

- **Strict version separation:** Every lookup or value expression computed while
  constructing `delta` reads exclusively from the immutable pre-wave collection
  snapshot `m` / `xs` (version `v`). The batch edit produces a distinct
  immutable post-wave value `m'` / `xs'` (version `v + 1`) — no edit in `delta`
  ever observes the in-flight effect of another key's edit in the same wave.
- **Deterministic intra-key arbitration:** Multiple edits targeting the same
  dynamic key `k` within one wave are totally ordered by `EditRank` (or rejected
  statically as a collision when unordered without an associative/commutative
  reducer). Consequently, arbitrary runtime-keyed scatter/gather updates compile
  to race-free, deadlock-free Tier-2 DAGs with `O(|delta| log |m|)` persistent
  structural sharing (or zero-copy Perceus in-place reuse when `m` is at its last
  use).

---

## 4.6 Two Iteration Orders, Push-Mode State, Retention Windows, and Termination

### Two Orders, Two Loops — No Third

**Normative.** Every stateful or recursive computation is ordered either by
**information** or by **time**:

| Order | Kernel Generator | Mathematical Structure | Execution Freedom |
|---|---|---|---|
| **Information** | `fix` (`Lattice` or `Definedness`) | Monotone inflationary steps on join-semilattice with ACC / `p`-stability, or partial-map definedness lattice | Chaotic / asynchronous / wavefront / coordination-free parallelism; unique least fixed point |
| **Time** | `gen` | Arbitrary step function over explicit clock `Gen -> T` with guards and checkpoints | Sequential across dependent steps; key-only work parallel across counted steps |

A `loop` elaborates to `fix` when its step satisfies the `T-Fix` monotonicity,
totality, and chain premises with no semantically active guard (or a
convergence guard); any active `while`/`until`/`break;` forces `gen`.
Monotonicity checking for `fix(Lattice)` is **fail-closed across the entire
update cone**:

- Every branch condition (`if` / `match` scrutinee) governing a lattice update,
  every payload inserted under an absence guard, and every user function called
  along the update path **MUST** be statically proved monotone with respect to
  the lattice order (non-monotone tests such as `!s.contains(k)` guarding a
  lattice union, or unverified calls `s.union(f(s))`, are rejected from
  `fix(Lattice)` and MUST elaborate to `gen` instead).
- Lattice carriers **MUST** carry a static ACC / finite-height witness (for
  example, finite-domain sets or bounded integer intervals; unbounded `int`
  under `max`/`min` lacks ACC and MUST NOT classify as terminating
  `fix(Lattice)` without explicit finite bounds) and **MUST** be total on the
  carrier (zero loose failure atoms).

### Push-Mode State and One-Writer Disjointness

A generation variable or piecewise indexed family may be written in push style
(`x' <- e` inside a loop; `x[i + 1] <- e` in an indexed definition) or split
across multiple piecewise equations:

```zed
x[i in 0..<warm] = coldStart(i);

x[i in warm..<n] = anneal(x[i - 1]);
```

Inside a `loop`, `x[i + 1] <- e` is rejected (repair: `x'[i + 1] <- e`,
writing entry `i + 1` of the frame being built). Across all writers targeting a
family, target domains **MUST** be **provably pairwise disjoint** — checked in
`O(w log w)` for sorted intervals, residue classes of a common modulus,
distinct waves, and full ancestor branch-path exclusivity across nested
`if`/`match` arms — OR arbitrated by an explicit reducer (`with reducer((+))`).
Disjointness checking is **fail-closed**: whenever two writers are neither
proved disjoint nor provably colliding, the checker **MUST** emit a mandatory
`#assertEmpty` proof obligation (or reject compilation if undischarged) and
**SHALL NEVER** silently accept an unverified overlap. Gaps between pieces are
absences (`#notFound`), never collisions.

### Inferred Retention Windows and Zero-Copy Reuse

**Normative.** Semantically, `x` denotes its entire history `Gen -> T`.
Physically, the compiler computes the maximum **dependence distance** across
all readers of each variable independently:

- `x[i - 1]` → window `1`; `x[i - 2]` → window `2`; bounded dynamic
  `walk::frames[t - k].x` (`k : int[1..=W]`) → window `W`;
  `::frames with bound(n)` → window `n`; full scan compressed to running
  accumulator → window `1`. Unbounded, zero-offset, or forward lookbacks are
  compile-time errors and NEVER collapse to window `0`.
- **Floor = 0 (static in-place overwrite):** Whenever every read of old `x`
  precedes the write `x'` in the dependency partial order, the required window
  is **`0`**: the update overwrites storage in place with zero copy and zero
  runtime reference-count branch (static Perceus reuse; see
  [Part V: ZIR & Memory](../05-compilation-and-runtime/01-zir-and-memory.md)).
- Stored collections (`with store(...)`) lie outside retention inference; their
  durability and history belong to the external store.

### Termination, `total` Mode, `@fuel(n)`, and Negative Recursive Types

**Normative.**

- **Possible divergence is a static facet, never a value:** No expression
  returns `#diverges`.
- **Descent evidence & ZIR-bound `TerminationCert` (DDG Tier 3):** Loops and
  recursions with a strictly decreasing, lower-bounded measure (either inferred
  from guards/structural recursion or declared via `@measure(e)`, including
  multi-variable linear variants such as `hi - lo` and conditional step updates)
  are proven terminating and emit a ZIR-bound **`TerminationCert`** checked
  independently by `zed-verify`. Every `TerminationCert` **MUST** bind directly
  to the ZIR graph:
  - A `BoundedLoop` certificate **MUST** verify the actual ZIR `Theta` loop
    guard, step updates, and finite domain / Farkas variant constraints (never
    merely counting `Theta` regions).
  - A recursive-function certificate (`StructuralDescent`, `NumericDescent`,
    `LexicographicRank`, `ExplicitMeasure`, or `FiniteCombinator`) **MUST**
    jointly verify both recursive call-edge descent AND every embedded `gen` /
    `Theta` or `fix` loop inside the recursive body (a structurally descending
    function containing an unverified infinite inner loop is NOT terminating).
- **`total` compiler mode and `@fuel(n)`:** Under `total` mode, any loop or
  recursion lacking descent evidence is rejected unless bounded explicitly with
  `@fuel(n)` (`n : int[1..]` compile-time constant; no implicit default). Each
  step or recursive call consumes 1 unit of fuel; exhaustion returns
  `#fuelExhausted` (`sim : S | #fuelExhausted` on loops).
- **Negative recursive types:** Zed permits recursive types with negative
  occurrences (such as `type Loop = (Loop) -> int` or
  `type Visitor = (Node, Visitor) -> int`), unlike strict-positivity proof
  assistants. Any call through a value whose unfolded type contains a negative
  recursive occurrence (across records, tuples, atoms, both sides of arrows,
  refinements, facets, unions, intersections, complements, and mutually
  recursive definitions) is classified statically as potentially non-terminating
  (requiring `@fuel(n)` under `total` mode and carrying the non-total facet for
  scheduler demand-honesty).

---

## Cross-References

- Kernel `fix`, `gen`, definedness lattice, and schedule determinism:
  [Chapter 1: Kernel Calculus](./01-kernel-calculus.md)
- Streams, hierarchical waves, and DBSP incremental generations:
  [Chapter 5: Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md)
- Stored collection transactions and carried-state bounded growth:
  [Chapter 6: Ports, Capabilities & Units](./06-ports-capabilities-and-units.md)
- Perceus in-place reuse and memory planning:
  [Part V: ZIR & Memory](../05-compilation-and-runtime/01-zir-and-memory.md)
