# Default-Local Bare Assignments vs. Dot-Exposed Block-Field Assignments (Part 2 (§2–§3))

> **Previous:** [Part 1 (§1)](./05-default-local-and-dot-exposed-blocks.md) · **Next:** [Part 3 (§4–§5)](./05-default-local-and-dot-exposed-blocks-part3.md)

## 2. Unified Four-Form Block Rules & Outer-Scope `x' = f(x)` Exception

### 2.1 The Four Block Forms Under Default-Local Polarity

**Normative.** Every block `{ ... }` in Zed — bare blocks, `if`/`else` and
nested `if..else` trees, `match` arm blocks, `loop` bodies, `for` bodies, and
braced function, method, and lambda bodies — is classified into exactly one of
four uniform forms (preserving exact 1-to-1 correspondence with `BlockForm` in
`crates/zed-check/src/block_check.rs`):

| Form | `BlockForm` Variant | `BranchShape` | Direct Dot-Exposed Bindings (`.x`) | Bare Local Bindings (`y = e`) | Outer-Scope `x' = f(x)` | Bare Return Expr (`e` / `return e;`) | External Result |
|---|---|---|---|---|---|---|---|
| **Form 0** (Effect-only / empty) | `Empty` | `Empty` | `0` | `>= 0` | Permitted (counts as effect) | `0` | None (unassignable; must carry `writesExternal` or loop/stream effect) |
| **Form 1** (Pure bare return) | `BareExpr` | `BareExpr` | `0` | `0` | `0` | Exactly `1` | Value of `e` |
| **Form 2** (Exposed-field record) | `ExposedRecord(F)` (`F != ∅`) | `ExposedRecord` | `>= 1` (field set `F`) | `>= 0` (private helpers) | Permitted | `0` | Closed structural record `{ f_1: T_1, ... }` (canonical sorted `F`) |
| **Form 3** (Local helpers + bare return) | `MaskedBareExpr` | `BareExpr` | `0` | `>= 1` (or `x' = ...` present) | **Explicitly permitted** | Exactly `1` | Value of `e` |

> **Note (Informative — Form 1 and Form 3 Unification):** Form 1 (`BareExpr`)
> is the zero-local-binding special case of Form 3 (`MaskedBareExpr`); both
> project to `BranchShape::BareExpr` and evaluate to their single bare final
> expression. Thus externally every block has one of three observable shapes:
> effect-only (`Empty`), exposed-field record (`ExposedRecord(F)`), or
> single-value return (`BareExpr`).

Normative invariants across all four forms:

1. **Form 0 (`Empty`) — Effect-only / empty block:**
   - Contains **zero** `.x` exposed bindings and **zero** bare
     (non-assignment) expressions (`e` or `return e;`). May contain bare local
     bindings (`y = expr;`), wildcard discards (`_ = expr;`), `x' = f(x);`,
     `break;`, `emit`, and statement-only calls (`writesExternal` or Form 0
     callees).
   - **Unassignable (`E_EMPTY_BLOCK_VALUE`):** MUST NOT appear in any
     value-requiring position (`r = {};`, `r = { x = 1; };`,
     `r = if c { m.stdout <- "hi"; };`), except top-level `main()` with
     `writesExternal` (which defaults to exit status `0`).
   - **Must have an observable effect (`E_DEAD_EFFECTLESS_BLOCK`):** Every
     explicit Form 0 block MUST carry `writesExternal` (directly or
     transitively) or an enclosing loop/stream effect (`break;`, `emit`,
     `x' = ...`, `x' <- ...`, `x*.m()`), unless compile-time `GuardSelect`
     pruned its `writesExternal` arm. Pure `{}` and `{ x = 1; }` are rejected
     (with repair offering `{ .x = 1 }` when a single local binding is present).

2. **Form 2 (`ExposedRecord(F)`) — Exposed-field record / morphism block:**
   - Contains one or more `.x` exposed bindings (or lifts a nested Form 2
     `if..else` / `match` / `{ ... }` per Section 4) and **zero** bare
     expressions.
   - Bare local bindings (`y = ...;`) and outer-scope state updates
     (`x' = f(x);`) freely coexist with `.x = ...;` bindings in Form 2: bare
     locals remain private to the block and are excluded from `F`, while
     `.x = ...;` bindings populate the returned closed structural record in
     canonical ASCII-sorted field order.
   - Inside a `loop`, Form 2 exposes every `initial .x = ...;` generation
     variable and every top-level `.y = ...;` step binding on both the final
     loop value (`r.x`, `r.y`) and retained frames (`r::frames[t].x`,
     `r::frames[t].y`), while bare `initial tmp = ...;` and bare `u = ...;`
     remain hidden.

3. **Form 1 / Form 3 (`BareExpr` / `MaskedBareExpr`) — Single bare final return:**
   - Contains **zero** `.x` exposed bindings and **exactly one** bare
     (non-assignment) expression `e` (or explicit `return e;`).
   - All new value bindings in the block **MUST** be bare local bindings
     (`y = expr;`, `(a, b) = expr;`, `{ a, b } = expr;`).
   - **Multiple bare expressions (`E_MULTIPLE_BARE_EXPRESSIONS`):** Two or
     more bare expressions in one block remain rejected, showing both source
     spans and offering verified `_ = ` discard or removal repairs.
   - **Mixing bare return with dot-exposed bindings (`E_BLOCK_BARE_WITH_EXPOSED`):**
     Any block (including `loop` and `for` bodies) containing **both** at least
     one `.x` exposed binding (including `initial .x = ...;`) **and** a bare
     (non-assignment) expression (or `return e;`) **MUST** fail closed with
     `E_BLOCK_BARE_WITH_EXPOSED`:
     - **Primary label** on the `.x = ...;` binding(s):
       ``dot-exposed binding `.x` is not allowed in a block with a bare return expression``
     - **Secondary label** on the bare expression `e`:
       ``bare (non-assignment) expression returned by this block — makes exposed record fields unreachable``
     - **Verified closed repair menu:**
       1. Strip the leading `.` from every dot-exposed binding in the block
          (`.x` → `x`, `RepairSafety::BehaviorPreserving`), yielding Form 3.
       2. Remove the bare expression (`RepairSafety::ApiChanging`), yielding
          Form 2.

### 2.2 Explicit Outer-Scope `x' = f(x);` Exception (Normative)

**Normative.** A primed next-state update (`x' = f(x);`, `x' <- e;`,
`x'[k] <- e;`, or mutating `x*.m(...);`) mutating a generation variable `x`
declared in an enclosing `loop` scope is a **state transition on an existing
outer binding**, NOT a new exposed block binding. Therefore:

1. `x' = f(x);` **NEVER** adds `x` or `x'` to `Exposed(B)` of any block `B`.
2. `x' = f(x);` is **explicitly PERMITTED** inside **Form 3** bare-return
   blocks, **Form 2** exposed-record blocks, and **Form 0** effect-only blocks
   (where it satisfies the observable loop-effect requirement).
3. In particular, **all** of the following patterns are **VALID**:

<pre><code><i>// (a) Form 3 bare-return `loop`: `initial acc` is loop-local, `acc' = ...` updates it, and the bare final</i>
<i>// expression `acc'` returns the final updated sum (bare `acc` always holds the pre-update value of step `i`</i>
<i>// and would return the penultimate sum!).</i>
sum_positive(xs: [<b>int</b>]) -&gt; <b>int</b> = <b>loop</b> i {
  <b>initial</b> acc = 0;
  <b>while</b> i &lt; xs.len();
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  acc' = <b>if</b> v &gt; 0 { acc + v } <b>else</b> { acc };
  acc'
};

<i>// (b) Form 3 bare-return `if..else` inside a `loop` updating outer `acc'` on one branch only (automatic</i>
<i>// carry-forward: unwritten `acc'` on `else` implicitly carries `acc' = acc`!):</i>
step_sum(xs: [<b>int</b>]) -&gt; <b>int</b> = <b>loop</b> i {
  <b>initial</b> acc = 0;
  <b>while</b> i &lt; xs.len();
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  bonus = <b>if</b> v &gt; 10 {
    acc' = acc + v;  <i>// outer-scope state update permitted in Form 3!</i>
    v - 10  <i>// bare final return value for `bonus`</i>
  } <b>else</b> {
    0  <i>// `acc` carries forward automatically — no `acc' = acc;` needed!</i>
  };
  acc' + bonus
};

<i>// (c) Form 2 exposed-record `if..else` inside a `loop` updating outer `total'` on one branch only:</i>
run_trace(xs: [<b>int</b>]) -&gt; { total: <b>int</b>, last_tag: <b>int</b> } = <b>loop</b> i {
  <b>initial</b> .total = 0;
  <b>while</b> i &lt; xs.len();
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  step = <b>if</b> v &gt;= 0 {
    total' = total + v;  <i>// outer-scope `total'` is NOT an exposed field of `step`</i>
    .tag = 1;
  } <b>else</b> {
    .tag = -1;  <i>// `total` carries forward automatically; only `.tag` must match!</i>
  };
  .last_tag = step.tag;
};

<i>// (d) Form 0 `match` inside a `loop` updating different subsets of loop variables per arm (outer-scope `x'`</i>
<i>// mutations do NOT need to match across arms; unwritten vars carry forward):</i>
<i>// - `#badZip -&gt; { err' = 1; i' = i + 1; },` (`p` and `recs` carry forward implicitly)</i>
<i>// - `#encryptedArchive -&gt; { err' = 2; i' = i + 1; },` (writing `p' = p;` triggers</i>
<i>//   `W_REDUNDANT_SELF_NEXT_ASSIGN`)</i></code></pre>

4. **Mixed multi-target bindings with `x'`:** In `tmp, x' = next_pair(x);`,
   `tmp` is a bare local binding and `x'` is an outer-state update — valid in
   Form 0, Form 2, and Form 3. In `.out, x' = next_pair(x);`, `.out` is an
   exposed field and `x'` is an outer-state update — valid in Form 2, and
   rejected in Form 3 solely because of `.out` (`E_BLOCK_BARE_WITH_EXPOSED`).
5. **Lowering parity requirement (`crates/zed-check/`):**
   Both ZIR lowering (`crates/zed-check/src/elab/lower_gen_branch/deps.rs`,
   `lower_gen_branch.rs`, `lower_gen_tree.rs`) and `zed-kernel` lowering
   (`crates/zed-check/src/elab/kernel_bridge_flow/gen_loop_tree.rs`) traverse
   `Stmt::Bind { value, .. }`, `return` expressions, and nested Form 2/Form 3
   blocks so primed updates inside the RHS of local/exposed bindings (pattern
   **(b)** above: `bonus = if v > 10 { acc' = ...; ... } else { acc' = ...; ... };`)
   carry loop state forward and evaluate identically across all 4 differential
   tiers (`zed-kernel`, Pre-PE JIT, Post-PE JIT, stripped AOT ELF).

---

## 3. Path-Sensitive Single-Mutation-Per-Loop-Iteration Enforcement

### 3.1 Soundness Requirement and Single-Write Invariant

In Zed's generation calculus (`design/03-04 §4.1`), a generation variable `x`
is a pure function `Gen -> T`. Each loop step `t` defines at most one next
value `x'(t)` from committed earlier frames `<= t - 1`. While legacy
`analyze_must_assign` checked only a lower bound (`>= 1` writes unless
`with carryForward`), `DotAssign` enforces exact upper-bound single-mutation
soundness (`<= 1` write per reachable path) paired with automatic carry-forward
in `crates/zed-check/src/gen/single_write.rs`.

**Normative Zero-or-One-Write & Automatic Carry-Forward Invariant:**
For every `loop` `L` and every loop-bound state variable `x` in scope:

1. **At most one write per reachable path (`E_DUPLICATE_NEXT_STATE_ASSIGN`):**
   No statically reachable execution path through a single iteration of `L`
   **SHALL** execute a whole-variable next-state update to `x'` more than once
   (whether written via `x' = expr;`, `x' <- expr;`, unkeyed `x*.m(...);`, or a
   multi-target binding containing `x'`).
2. **Automatic carry-forward on `0`-write paths (universal default):**
   Every loop state variable `x` may have its next value `x'` set **either
   exactly zero times OR exactly one time** (`<= 1`) on every reachable branch
   or path through the loop body. Whenever a reachable path sets `x'` **zero**
   times, the compiler **SHALL** implicitly carry forward `x' = x` (preserving
   the previous iteration's value) along that path — **no `with carryForward`
   annotation is required** (this supersedes the legacy must-assign recurrence
   default in `design/03-04 §4.1(3)`).
3. **Branch independence of `x'` mutations:**
   The equal-exposed-field-set restriction across branches of an `if..else` or
   `match` tree (`E_BRANCH_EXPOSED_MISMATCH`) applies **exclusively** to
   dot-exposed block fields (`.x = expr;`) and **NEVER** to outer-scope
   next-state updates (`x' = expr;`). Distinct branches of an `if..else` or
   `match` inside a loop **MAY** update completely different subsets of loop
   state variables (including an empty subset, e.g., a sibling no-op Form 0 arm
   `_ -> {}` when another arm of the enclosing `if`/`match` updates loop state
   or writes externally, carrying all state variables forward unchanged).
4. **Redundant identity self-assignment warning (`W_REDUNDANT_SELF_NEXT_ASSIGN`):**
   Because unwritten loop state variables carry forward automatically, writing
   `x' = x;` (where the RHS, after stripping redundant parentheses, resolves to
   the **same** loop-carried current-iteration binding `x`, NOT a shadowed inner
   local binding named `x`) has no effect and **SHALL** emit warning
   **`W_REDUNDANT_SELF_NEXT_ASSIGN`** (`Severity::Warning`; promoted to error
   under `--deny-warnings`) with verified repair deleting the redundant
   statement. *(Note: `x' = x;` STILL counts as a write in the single-mutation
   lattice, so `x' = x; x' = expr;` remains `E_DUPLICATE_NEXT_STATE_ASSIGN`.)*
   Writing the legacy suffix `with carryForward` on `initial x = e;` is likewise
   now redundant and emits a migration warning with repair stripping
   `with carryForward`.

### 3.2 Exact Control-Flow Lattice and Transfer Semantics

**Normative.** Define the finite three-element write-count chain
`W = { Unwritten, WrittenOnce, Conflict }` totally ordered by:

```text
Unwritten (0)  <  WrittenOnce (1)  <  Conflict (>= 2)
```

In the compiler implementation, each lattice element carries diagnostic witness
spans without increasing lattice height:

```text
WriteState ::= Unwritten
             | WrittenOnce(first: Span, via_branch: bool)
             | Conflict(first: Span, second: Span, cause: ConflictCause)

ConflictCause ::= Sequential
                | BranchThenAfter
                | NestedExprAndStmt
                | InnerLoopMultiTrip(inner_loop: Span)
```

For a loop `L` with in-scope generation variables `V_gen(L)` (both `L`'s own
generation variables and any unshadowed outer-loop generation variables), the
analysis is a **forward state-transformer** mapping an incoming abstract write
map `sigma_in: Map<SymId, WriteState>` (omitted keys denote `Unwritten`) to an
outgoing fall-through map plus all conflicts detected inside the fragment:

```text
transfer(node, sigma_in) -> (fallthrough: Option<Map<SymId, WriteState>>, conflicts: Vec<ConflictWitness>)
```

where `fallthrough == None` iff every reachable path through `node`
unconditionally terminates via `break;` (of `L`) or `return` (of an enclosing
callable). Evaluating `transfer` in forward dataflow order while accumulating
`conflicts` separately from `fallthrough` guarantees all three path-sensitive
properties simultaneously:
- Duplicate writes *before* an unconditional `break;` or `return` are STILL
  reported (`if bad { x' = 1; x' = 2; break; };` → rejected).
- A write *before* an unconditionally exiting conditional that writes `x'`
  again before `break;` is ALSO caught (`x' = 1; if c { x' = 2; break; } else { return 0; };` → rejected, because `sigma_in = { x |-> WrittenOnce }` flows into both exiting arms!).
- A single write *before* an unconditional `break;` does NOT falsely collide
  with a post-`if` write (`if bad { x' = 1; break; }; x' = 2;` → valid, because
  the breaking arm yields `fallthrough = None`, leaving only the unwritten
  implicit-`else` path to reach `x' = 2;`).

#### Lattice Operations

1. **Single write update (`record_write(sigma, x, span, cause_if_conflict)`):**
   Updates `sigma[x]` via saturated addition `sigma[x] ⊕ WrittenOnce(span)`:

| `sigma[x]` (before) | `sigma'[x]` (after write at `sp2`) | Conflict Emitted? |
|---|---|---|
| `Unwritten` | `WrittenOnce(sp2, via_branch: false)` | No |
| `WrittenOnce(sp1, vb)` | `Conflict(sp1, sp2, cause)` | **Yes:** `E_DUPLICATE_NEXT_STATE_ASSIGN` (`cause = if vb { BranchThenAfter } else { cause_if_conflict }`) |
| `Conflict(c)` | `Conflict(c)` | Already recorded (no duplicate spam) |

2. **Sequential composition (`transfer_seq(A, B, sigma_in)`):**
   - Compute `(fall_A, C_A) = transfer(A, sigma_in)`.
   - If `fall_A == None`, `B` is unreachable after `A`: return `(None, C_A)`.
   - Otherwise let `sigma_mid = fall_A.unwrap()`, compute
     `(fall_B, C_B) = transfer(B, sigma_mid)`, and return
     `(fall_B, C_A ++ C_B)`.
   - *(Note: on pure non-exiting statements in a single block, repeated
     `record_write` is associative and commutative on `{0, 1, >=2}`, matching
     Zed's data-dependency evaluation order.)*

3. **Branch join (`join_arms([(fall_1, C_1), ..., (fall_k, C_k)])` across reachable mutually exclusive arms):**
   - Exclude every arm `B_i` marked statically dead in the
     `DeadBranchTable` (`env.effects.dead_branches.is_branch_dead(B_i)`),
     respecting `@cryptosafe` un-pruning (`unprune_cryptosafe_secret_branches`).
   - Collect `conflicts = concat(C_i)` across all reachable arms.
   - Let `L_arms = [sigma_i | B_i reachable and fall_i == Some(sigma_i)]`.
   - If `L_arms` is empty, return `(None, conflicts)`.
   - Otherwise, compute pointwise `max` (`⊔`) across `L_arms`:

| `s_1` | `s_2` | `s_1 ⊔ s_2` (`max`) |
|---|---|---|
| `Unwritten` | `Unwritten` | `Unwritten` |
| `Unwritten` | `WrittenOnce(sp, _)` | `WrittenOnce(sp, via_branch: true)` |
| `WrittenOnce(sp, _)` | `Unwritten` | `WrittenOnce(sp, via_branch: true)` |
| `WrittenOnce(sp1, _)` | `WrittenOnce(_, _)` | `WrittenOnce(sp1, via_branch: true)` |
| `Conflict(c)` | `_` | `Conflict(c)` |
| `_` | `Conflict(c)` | `Conflict(c)` |

#### Inference & Transfer Rules by AST Construct

Let `Gamma; D |- (e, sigma_in) => (fall, C)` denote `transfer(e, sigma_in)`
under active loop context `Gamma` (mapping each generation variable to its
owner loop) and finalized `DeadBranchTable` `D`:

1. **Single whole-variable primed write (`x' = rhs;`, `x' <- rhs;`, unkeyed `x*.m(args);`):**
   - First evaluate `(fall_rhs, C_rhs) = transfer(rhs, sigma_in)` (or receiver
     and args left-to-right).
   - If `fall_rhs == Some(sigma_1)`, apply
     `record_write(sigma_1, x, stmt_span, cause)` — using
     `NestedExprAndStmt` if `rhs` itself transitioned `x` from `Unwritten` to
     `WrittenOnce` (e.g., `x' = { x' = 1; 2 };` → **Conflict**!) and
     `Sequential` otherwise.
2. **Multi-target binding (`t_1, ..., t_k = rhs;`):**
   - Evaluate `transfer(rhs, sigma_in)`, then apply `record_write` sequentially
     for every primed target `t_i = x'` (catching same-statement duplicates
     such as `x', x' = (1, 2);` → **Conflict**!).
3. **Block `{ s_1; ...; s_m; tail? }`:**
   - Thread `sigma` left-to-right through `s_1, ..., s_m` and optional `tail`
     via `transfer_seq`; stop immediately on `fall == None` (`break;` /
     `return`).
4. **Two-armed `if cond { B_t } else { B_e }`:**
   - First evaluate `(fall_c, C_c) = transfer(cond, sigma_in)`. If
     `fall_c == Some(sigma_c)`, evaluate each reachable arm `B_t`, `B_e` from
     `sigma_c` (skipping any arm dead in `D`) and combine via `join_arms`.
5. **One-armed `if cond { B_t }` (no `else`):**
   - Evaluate `cond` yielding `sigma_c`. Join `{ transfer(B_t, sigma_c) }` (if
     `B_t` is live in `D`) with `{ (Some(sigma_c), []) }` (if the implicit
     `else` is live in `D`, i.e., `cond` is not statically `true`).
6. **`match scrut { p_1 [where g_1] -> B_1, ..., p_k [where g_k] -> B_k }`:**
   - Evaluate `scrut` yielding `sigma_0`; initialize `sigma_guard = sigma_0`.
   - For each arm `i = 1..=k`:
     - If arm `i` has a guard `g_i`, evaluate `(fall_g, C_g) = transfer(g_i, sigma_guard)`.
       Let `sigma_arm = fall_g`.
     - If arm `i` is not marked `MatchArmUnreachable` in `D` and
       `sigma_arm == Some(s_a)`, evaluate `transfer(B_i, s_a)` and append to
       `arm_results`.
     - If arm `i` is not guaranteed to match unconditionally, update
       `sigma_guard = sigma_guard ⊔ sigma_arm` (when `sigma_arm == Some(s_a)`),
       capturing any write performed by a failing guard `g_i` before testing
       arm `i + 1`.
   - Combine `arm_results` with `join_arms`.
7. **Short-circuit logical operators (`a && b`, `a || b`) and `else #atom -> h`:**
   - Evaluate `a` (resp. `e`) yielding `sigma_a`; join `transfer(b, sigma_a)`
     (resp. `transfer(h, sigma_a)`, if live in `D`) with `(Some(sigma_a), [])`.
   - Parallel boolean operators (`a &&& b`, `a ||| b`) evaluate both operands:
     `transfer_seq(a, b, sigma_in)`.
8. **Nested `loop` and `for` (Owner-Loop Isolation & Multi-Trip Rejection):**
   - **Inner-loop own variables:** Any `initial y` declared by an inner loop
     `L_in` (including an inner `initial x` shadowing outer `x`) is checked
     strictly within `L_in`'s own analysis (starting from an empty map) and
     **does NOT affect** `L_out`'s write map.
   - **Outer-loop state variable `x'` written inside an inner `loop` `L_in` or
     non-injective inner `for` `F_in`:**
     Let `K_max` be the statically proved maximum trip count of `L_in` / `F_in`
     (from Presburger exact step count `design/03-04 §4.4`, constant range
     interval, or array literal length; `infinity` if symbolic or unbounded).
     - Run `L_in` / `F_in`'s body from a fresh empty map to determine which
       outer variables `x ∈ V_gen(L_out)` have any reachable write inside one
       inner iteration:
       - If `K_max == 0`: dead loop body (no effect on `sigma_in`).
       - If `K_max > 1` (including unknown/unbounded): **MUST** fail closed
         with `Conflict(sp, sp, InnerLoopMultiTrip(inner_span))` →
         `E_DUPLICATE_NEXT_STATE_ASSIGN`!
       - If `K_max == 1`: execute `transfer(body, sigma_in)` once into
         `L_out`'s state (so a second write to `x'` before or after the
         single-trip inner loop STILL triggers `E_DUPLICATE_NEXT_STATE_ASSIGN`).
   - **Keyed injective parallel wave inside `for` (`design/03-04 §4.1(3)`):**
     A keyed update `x'[k] <- v` or `x[k]*.m(...)` inside a `for` whose key
     expression `k` carries a verified algebraic injectivity witness from the
     Witness Catalog (`design/03-03 §3.2`) writes provably disjoint slots of
     `x` across `for` iterations, contributing a single `record_write(sigma_in, x, for_span, Sequential)`
     in `L_out`. Writing `x' = ...` *both* inside that `for` AND before/after it
     on the same outer path remains a `Conflict`, and any non-injective keyed
     write continues to fail closed with `E_GEN_NON_INJECTIVE_MUT_KEY` /
     `E_GEN_NON_DISJOINT_MUT`.
9. **Nested lambdas, functions, and methods inside a loop:**
   - Capturing or mutating an enclosing loop's `x'` across a closure/function
     boundary remains forbidden (`E_GEN_PRIMED_READ` / `E_GEN_SELF_LOOP_FIELD` / lexical scope error),
     so closures never hide outer `x'` writes.

### 3.3 Concrete Counterexamples and Acceptance Matrix

| # | Pattern Inside `loop` (for `initial x = 0;`) | Lattice Result on `x` | Static Outcome |
|---|---|---|---|
| 1 | `x' = f(x); x' = g(x);` | `WrittenOnce ⊕ WrittenOnce = Conflict(Sequential)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 2 | `if c { x' = a; }; x' = b;` (`c` runtime `bool`) | `(WrittenOnce ⊔ Unwritten) ⊕ WrittenOnce = Conflict(BranchThenAfter)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 3 | `if c { x' = a; } else { x' = b; }; x' = d;` | `(WrittenOnce ⊔ WrittenOnce) ⊕ WrittenOnce = Conflict(BranchThenAfter)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 4 | `if c { x' = a; } else { x' = b; };` | `WrittenOnce ⊔ WrittenOnce = WrittenOnce` | **Accept** |
| 5 | `match k { 0 -> { x' = a; }, 1 -> { x' = b; }, _ -> { x' = c; } };` | `WrittenOnce ⊔ WrittenOnce ⊔ WrittenOnce = WrittenOnce` | **Accept** |
| 6 | `if false { x' = a; }; x' = b;` (`IfConditionPruned` in `D`) | `Unwritten ⊕ WrittenOnce = WrittenOnce` | **Accept** (dead branch excluded via `DeadBranchTable`) |
| 7 | `if bad { x' = a; break; }; x' = b;` | `fallthrough(then) = None`; `Unwritten ⊕ WrittenOnce = WrittenOnce` | **Accept** (disjoint paths) |
| 8 | `if bad { x' = a; x' = b; break; }; x' = c;` | `then` records `Conflict(Sequential)` before `break;` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 9 | `x' = a; if bad { x' = b; break; } else { return 0; };` | `sigma_in = { x \|-> WrittenOnce }` flows into `then` → `Conflict(Sequential)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 10 | `v = if c { x' = a; 1 } else { 0 }; x' = b;` | `WrittenOnce ⊕ WrittenOnce = Conflict(BranchThenAfter)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 11 | `x' = { x' = 1; 2 };` | `WrittenOnce ⊕ WrittenOnce = Conflict(NestedExprAndStmt)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 12 | `loop j { initial y = 0; while j < n; y' = y + 1; }; x' = x + 1;` | `y` belongs to inner loop; `x` has `WrittenOnce` | **Accept** |
| 13 | `loop j { while j < n; x' = x + 1; };` (`n` dynamic or `> 1`) | `Conflict(InnerLoopMultiTrip)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 14 | `for j in 0..<n { grid[j]*.relax(); };` (injective key `j`) | Single wave `WrittenOnce` on `grid` | **Accept** |
| 15 | `for j in 0..<n { grid[j]*.relax(); }; grid' = reset;` | `WrittenOnce ⊕ WrittenOnce = Conflict` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 16 | `if c { x' = a; };` (no trailing `x' = ...`) | `WrittenOnce ⊔ Unwritten = WrittenOnce` (implicit `x' = x` on `else`) | **Accept** (automatic carry-forward, zero warning) |
| 17 | `match k { #a -> { err' = 1; i' = i + 1; }, #b -> { p' = p + 1; i' = i + 1; } };` | `err`: `1`/`0`, `p`: `0`/`1`, `i`: `1`/`1` (disjoint subsets per arm) | **Accept** (unwritten vars carry forward automatically) |
| 18 | `if c { x' = a; } else { x' = x; };` | `x' = x;` resolves to loop-carried `x` | **Accept with Warning** `W_REDUNDANT_SELF_NEXT_ASSIGN` (repair: delete `x' = x;`) |
| 19 | `if c { x = compute(); x' = x; };` | Inner local `x` shadows outer loop `x` | **Accept** (NOT a no-op — RHS is local `x`, zero warning) |
| 20 | `x' = x; x' = a;` | `WrittenOnce ⊕ WrittenOnce = Conflict(Sequential)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` (+ `W_REDUNDANT_SELF_NEXT_ASSIGN`) |

### 3.4 Complexity and Structured `DiagDoc` Contract

- **Complexity:** One strictly iterative post-order pass over each loop body
  with sparse `FastHashMap<SymId, WriteState>` maps; runs in
  `O(|AST_loop| · |V_written|)` time (`O(|AST_loop|)` for constant state count)
  and `O(1)` native call stack, with zero fixpoint iteration required because
  intra-step control flow is acyclic.
- **Structured `DiagDoc` (`E_DUPLICATE_NEXT_STATE_ASSIGN`):**
  - **Code:** `E_DUPLICATE_NEXT_STATE_ASSIGN`
  - **Primary label** (on `second_span`):
    ``next-state variable `x'` may already be assigned on a reachable path in this loop iteration``
  - **Secondary label** (on `first_span`):
    ``earlier reachable assignment to `x'` in the same iteration``
  - **Causal derivation:** Names the exact path witness (sequential statements,
    fall-through from `if`/`match` arm, RHS nested inside `x' = ...`, or
    multi-trip inner loop).
  - **Verified closed repair menu:**
    1. *Sequential (`x' = f(x); x' = g(x);`):* Convert first write into a bare
       local helper `x_step = f(x);` (`RepairSafety::LocalControlOrFallback`)
       so the single generation commit is `x' = g(x_step);`, or remove the
       overwritten assignment.
    2. *Branch-then-after (`if c { x' = a; }; x' = b;`):* Wrap the trailing
       assignment in `else { x' = b; }` (`RepairSafety::LocalControlOrFallback`)
       making the two writes mutually exclusive, or compute a local intermediate
       `next_x = if c { a } else { x };` followed by a single `x' = ...;`.
    3. *Inner loop (`loop j { ... x' = ...; }`):* Accumulate inside an inner
       loop-local `initial acc = x;` returning `acc'` (Form 3; bare `acc`
       returns the penultimate value), and commit once in the outer loop
       (`x' = loop j { initial acc = x; ...; acc' };`).
- **Structured `DiagDoc` (`W_REDUNDANT_SELF_NEXT_ASSIGN`):**
  - **Code:** `W_REDUNDANT_SELF_NEXT_ASSIGN` (`Severity::Warning`; error under `--deny-warnings`)
  - **Primary label** (on `x' = x;` span):
    ``redundant self-assignment `x' = x` has no effect; loop state variables carry forward automatically``
  - **Note:** ``any loop variable not assigned on a reachable branch implicitly carries forward its prior-iteration value; branch field-set equality applies only to dot-exposed `.field` bindings``
  - **Verified closed repair (`RepairSafety::BehaviorPreserving`):**
    delete the `x' = x;` statement.

---
