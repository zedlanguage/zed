# Default-Local Bare Assignments vs. Dot-Exposed Block-Field Assignments (Part 3 (§4–§5))

> **Previous:** [Part 2 (§2–§3)](./05-default-local-and-dot-exposed-blocks-part2.md)

## 4. Nested `if..else` Tree Trichotomy, `.x` Lifting, and Union-of-Return-Types Typing

### 4.1 Implementation Architecture in `crates/zed-check/`

Across `crates/zed-check/src/infer_ctrl.rs`,
`crates/zed-check/src/block_check.rs`,
`crates/zed-check/src/block_check/{analyze,branches,diags,post,prepass,unused_val}.rs`,
`crates/zed-check/src/elab/block_elab.rs`, and
`crates/zed-check/src/elab/block_elab/block_norm.rs`, the checker enforces:

**Core nested `if..else` & block-form invariants:**
- **Inductive set-theoretic union $`\bigcup_{i=1}^k T_i`$ of Form 3 leaf return
  types & diverging-arm `never` synthesis (`infer_ctrl.rs`, `analyze.rs`):**
  `finish_if_else` computes `env.arena.union([then_ty, else_ty, cond_atoms])`
  bottom-up, mapping statically pruned branches (`then_unreachable` /
  `else_unreachable`) and unconditionally diverging arms (`diverging_exprs`)
  to `env.arena.never` (the identity of set-theoretic union). Because `else if`
  desugars to nested `Expr::If` and wrapper blocks propagate `bare_ty`, deep
  `if..else` trees automatically flatten to the exact associative union
  $`\bigcup_{i=1}^k T_i`$ of all reachable non-diverging leaf return types while
  `finish_if_cond` and `finish_if_then` propagate `CheckMode` down to every leaf.
- **Three-form branch trichotomy & uniform-branch validation
  (`branches.rs`, `block_check.rs`):** `check_if_uniform_branches`,
  `check_match_uniform_branches`, and staged `finalize_staged_if_uniform` skip
  statically dead arms (`DeadBranchTable` / `GuardSelect`) and diverging arms
  (`diverging_exprs`), project every arm onto the exact 3-element
  `BranchShape::{Empty, ExposedRecord, BareExpr}` trichotomy, reject any
  cross-form mixing (`E_BRANCH_SHAPE_MISMATCH`), and enforce exact sorted
  `Vec<SymId>` field-set equality across Form 2 arms (`E_BRANCH_EXPOSED_MISMATCH`).
- **One-armed `if` enforcement (`branches.rs`):** Rejects any one-armed `if`
  whose reachable non-diverging `then` branch has `BranchShape != Empty`
  (emitting `E_BRANCH_EXPOSED_MISMATCH` for Form 2 `.x` and
  `E_BRANCH_SHAPE_MISMATCH` for Form 3 bare return; only effect-only one-armed
  `if` is accepted).
- **Bottom-up lifting of both Form 2 (`ExposedRecord`) and Form 1 (`Empty`)
  (`analyze.rs`):** `classify_bare_or_collapsed_block` lifts
  `BlockForm::ExposedRecord(fields)` from a child `Expr::If`, `Expr::Match`, or
  `Expr::Block` directly onto its enclosing wrapper block, and
  `is_statement_only_expr` preserves `BlockForm::Empty` through wrapper blocks
  when the child conditional is effect-only.
- **Canonical Form 2 synthesis (`analyze.rs`, `block_elab.rs`):** Synthesizes
  closed records in canonical ASCII-sorted field order and joins Form 2 branch
  types as the set-theoretic union `{ a: T1, b: U1 } | { a: T2, b: U2 }` so
  per-field types equal the union across branches while cross-field correlations
  survive occurrence narrowing.

**Seven hardened edge cases enforced by `CheckConfig::DOT_ASSIGN`:**
1. **Transparent unwrapping of `Expr::Group` and `Expr::Annotated` across all
   three shape-lookup points (`analyze.rs`, `block_check.rs::expr_branch_form`):**
   `classify_bare_or_collapsed_block`, `is_statement_only_expr`, and
   `BlockTable::expr_branch_form` strip `Expr::Group` and `Expr::Annotated`
   wrappers iteratively so parenthesized or annotated conditionals
   (`(@checked if c { .a = 1; } else { .a = 2; })`,
   `(if c { m.stdout <- "a"; } else { m.stdout <- "b"; })`) preserve their exact
   `ExposedRecord` / `Empty` branch shape.
2. **Direct `Stmt::Decl(Decl::Annotated { decl: Decl::Bind | Decl::IndexedDef })`
   scanning (`analyze.rs`):** `scan_stmt` unwraps `Decl::Annotated` and records
   dot-exposed targets of annotated bindings (`@checked .x = f(a);`) in
   `scan.exposed`.
3. **`Stmt::IndexedDef` exposure flag (`analyze.rs`):** `Stmt::IndexedDef`
   carries `exposed: bool` so `dp[i in 0..<n] = ...;` is block-local and
   `.dp[i in 0..<n] = ...;` is exposed.
4. **Recursive leaf span collection for `E_BRANCH_EXPOSED_MISMATCH` repairs
   (`branches.rs`):** Span collection traverses collapsed Form 2 sub-trees
   iteratively so verified strip-`.` repairs work at arbitrary nesting depth.
5. **Dedicated `E_BRANCH_EXPOSED_MISMATCH` diagnostic (including one-armed `if`
   with `.x`, `branches.rs`):** Emits `E_BRANCH_EXPOSED_MISMATCH` whenever
   reachable paths of an `if`/`else` tree, `else if` chain, `match`, or
   one-armed `if c { .x = 1; }` disagree on their exposed `.x` field set
   (explicitly noting for one-armed `if` that the omitted `else` exposes `{}`
   whereas `then` exposes `{x}`).
6. **Mixed direct `.x` + nested Form 2 `if..else` in the same block:**
   A block containing direct `.a = 1;` *and* a bare nested Form 2 conditional
   `if c { .b = 2; } else { .b = 3; }` is **NOT** merged implicitly — it is
   rejected with `E_BLOCK_BARE_WITH_EXPOSED`, with a clear note explaining
   either to bind the inner conditional locally (`inner = if c { .b = 2; } else { .b = 3; }; .b = inner.b;`)
   or to set `.a` and `.b` in every leaf branch.
7. **Diverging Form 2 block return type & `diverging_exprs` union guard
   (`analyze.rs`, `infer_ctrl.rs`):** `finish_uniform_block` returns
   `env.arena.never` whenever `block_diverges == true` (even when `scan.exposed`
   is non-empty), and `finish_if_else` maps any arm in
   `env.blocks.diverging_exprs` to `env.arena.never` (preserving only its
   failure atoms) so diverging leaves never pollute $`\bigcup_{i=1}^k T_i`$.

### 4.2 Exact Three-Form Branch-Shape Trichotomy & Union-Typing Law

**Normative.** Across every reachable, non-diverging leaf block
$`B_1, \dots, B_k`$ of a nested `if..else` tree (including `else if` chains and
arbitrary nesting depth) — or a `match` expression — the compiler **MUST**
enforce the following exact **three-form branch-shape trichotomy** (corresponding
1-to-1 to `BranchShape::{Empty, ExposedRecord, BareExpr}`):

| Branch-Tree Form | `BranchShape` (Block Form Mapping) | Requirement on ALL Reachable Non-Diverging Leaf Blocks $`B_1, \dots, B_k`$ | One-Armed `if c { B }` Allowed? | Overall Type of the `if`-Tree |
|---|---|---|---|---|
| **Branch Form 1** (Effect-only) | `Empty` (Block Form 0) | Every $`B_i`$ has **zero** `.x` exposed bindings and **zero** bare return expressions (bare locals `y = ...;` and outer-scope `x' = ...;` permitted; must carry `writesExternal` or loop/stream effect). | **YES** (ONLY form where one-armed `if` is valid) | Unassignable effect-only (`E_EMPTY_BLOCK_VALUE` in value position) |
| **Branch Form 2** (Dot-exposed `.x` record / morphism) | `ExposedRecord` (Block Form 2) | Every $`B_i`$ is Form 2 AND exposes the **EXACT SAME field set** $`F_1 = F_2 = \dots = F_k = F \neq \emptyset`$ (bare locals and outer-scope `x' = ...;` permitted in any subset of $`B_i`$ — outer-scope `x'` mutations are **NOT** part of $`F_i`$ and unwritten loop variables carry forward automatically). | **NO** — fails closed (`E_BRANCH_EXPOSED_MISMATCH`, implicit `else {}` exposes $`\emptyset \neq F`$) | Set-theoretic union of closed records $`\bigcup_{i=1}^k \lbrace f: T_{i,f} \mid f \in F \rbrace`$ (each field `f` has projected type $`\bigcup_{i=1}^k T_{i,f}`$, preserving cross-field correlations) |
| **Branch Form 3** (Bare-expression return) | `BareExpr` (Block Forms 1 & 3) | If **ANY** reachable leaf block has a bare-expression return value, **ALL** reachable leaf blocks $`B_1, \dots, B_k`$ **MUST** have a bare-expression return value (zero `.x` exposed bindings; bare locals `y = ...;` and outer-scope `x' = f(x);` next-state mutations are explicitly permitted alongside the bare return expression!). | **NO** — fails closed (`E_BRANCH_SHAPE_MISMATCH`, implicit `else {}` returns no value) | **Set-theoretic union $`\bigcup_{i=1}^k T_i`$** of the return types $`T_1, \dots, T_k`$ of all reachable leaf blocks (plus any condition failure atoms; pruned `DeadBranchTable` / diverging arms contribute `never`) |

**Strict non-mixing rule:** Mixing Branch Form 1 (effect-only), Branch Form 2
(dot-exposed `.x`), or Branch Form 3 (bare-expression return) across reachable
leaf blocks of the same `if`-tree **MUST** fail closed with
`E_BRANCH_SHAPE_MISMATCH`.

### 4.3 Formal Inductive Lifting & Agreement Judgment (`D |- e ~> (Shape, Type)`)

**Normative.** Define the joint structural shape and type judgment
`D |- e ~> (Shape, T)` recursively over expressions `e` under `DeadBranchTable`
`D`, where `Shape ::= Empty | Bare | Exposed(F) | Diverges` (with finite
non-empty field set `F ⊆ SymId`):

1. **Wrapper unwrapping (`Group` / `Annotated`):**
   - If `e` is `(e')` or `@annot e'`, then `(Shape(e), T(e)) = (Shape(e'), T(e'))`.
2. **Direct block `B = { s_1; ...; s_m; tail? }`:**
   - Let `E_dir(B)` be the set of all dot-exposed names declared directly by
     top-level statements of `B` (including `.x = ...`, `.x: T = ...`,
     `.a, b = ...`, `(.a, .b) = ...`, `.{ a, b } = ...`, `.dp[i] = ...`,
     `.ack = p <- v;`, and annotated forms thereof, and excluding all bare
     locals and all primed updates `x' = ...`).
   - Let `R_bare(B)` be the list of bare (non-assignment) expressions in `B`
     (excluding statement-only expressions per `is_statement_only_expr` after
     unwrapping `Group`/`Annotated`).
   - If `B` unconditionally diverges (`break;` / `return` / diverging child):
     `Shape(B) = Diverges`, `T(B) = never` (all internal well-formedness errors
     in `B` are still checked!).
   - Else if `|R_bare(B)| >= 2`: error `E_MULTIPLE_BARE_EXPRESSIONS`.
   - Else if `E_dir(B) != ∅` and `|R_bare(B)| == 1`: error
     `E_BLOCK_BARE_WITH_EXPOSED`.
   - Else if `E_dir(B) != ∅` and `|R_bare(B)| == 0`:
     `Shape(B) = Exposed(E_dir(B))`, and `B` evaluates to the closed structural
     record `{ f: val(f) | f ∈ E_dir(B) }` of type `{ f: T_f | f ∈ E_dir(B) }`.
   - Else if `E_dir(B) == ∅` and `|R_bare(B)| == 0`:
     `Shape(B) = Empty`.
   - Else (`E_dir(B) == ∅` and `R_bare(B) = [e_0]` — **Lifting Rule**):
     - If `Shape(e_0) = Exposed(F)`:
       **`Shape(B) = Exposed(F)`**, `T(B) = T(e_0)` (lifted transparently! Local
       helpers `y = ...;` and outer-state updates `x' = ...;` in `B` remain
       private and execute before/alongside `e_0`; `B` evaluates directly to
       `e_0`'s flat record!).
     - Otherwise: `Shape(B) = Bare`, `T(B) = T(e_0)` (Branch Form 3; Block
       Form 1 or Form 3).
3. **Two-armed `if c { B_t } else { B_e }` and `else if` chains:**
   - Because `else if c2 { B_2 } else { B_3 }` desugars to
     `else (if c2 { B_2 } else { B_3 })`, every `else if` chain and arbitrary
     nested `if..else` tree obeys one single inductive rule!
   - Let `cond_atoms = extract_atoms(T(c))` and
     `S = [(Shape(b), T(b)) | b ∈ {B_t, B_e}, b not dead in D, Shape(b) != Diverges]`.
   - If `S` is empty: `Shape(if) = Diverges`, `T(if) = cond_atoms` (i.e. `never`
     when `c` cannot fail).
   - Else all shapes in `S` **MUST** match:
     - All `Empty` → `Shape(if) = Empty` (Branch Form 1).
     - All `Bare` → **`Shape(if) = Bare`**, **`T(if) = (⋃_{(Bare, T_i) ∈ S} T_i) ∪ cond_atoms`**
       (Branch Form 3 — exact flattened set-theoretic union $`\bigcup_{i=1}^k T_i`$
       across all reachable leaves!).
     - All `Exposed(F_i)` with **`F_1 == F_2 == ... == F_k = F`** →
       **`Shape(if) = Exposed(F)`**,
       **`T(if) = (⋃_{(Exposed(F), R_i) ∈ S} R_i) ∪ cond_atoms`** (Branch Form 2)!
     - `Exposed(F_1)` vs `Exposed(F_2)` with `F_1 != F_2` → **fail closed**
       `E_BRANCH_EXPOSED_MISMATCH` reporting `missing = F_1 \ F_2` and
       `extra = F_2 \ F_1` with verified strip-`.` repairs when `missing == ∅`.
     - Any other shape disagreement (`Empty` vs `Bare`, `Bare` vs `Exposed(F)`,
       `Empty` vs `Exposed(F)`) → **fail closed** `E_BRANCH_SHAPE_MISMATCH`.
4. **One-armed `if c { B_t }` (no `else`):**
   - Models the omitted `else` as implicit `{}` (`Shape = Empty`, exposed set
     `∅`).
   - If `B_t` is reachable and non-diverging:
     - If `Shape(B_t) = Exposed(F)` (`F != ∅`) → **fail closed**
       `E_BRANCH_EXPOSED_MISMATCH` (implicit `else` exposes `{}` `!=` `F`;
       repair menu: add `else { .f = ...; }` or strip `.` on exposed bindings).
     - If `Shape(B_t) = Bare` → **fail closed** `E_BRANCH_SHAPE_MISMATCH`
       (implicit `else` has no bare return value; repair menu: add `else { ... }`
       or discard with `_ = ...;`).
     - If `Shape(B_t) = Empty` → `Shape(if) = Empty` (Branch Form 1; valid iff
       `B_t` carries `writesExternal` or loop/stream effect).
5. **`match scrut { p_1 -> B_1, ..., p_k -> B_k }`:**
   - Identical inductive trichotomy and union-typing rule over all reachable
     non-diverging arms `B_i` not marked `MatchArmUnreachable` in `D`.

#### Worked Deep-Nesting Examples (Form 2 `.x` Lifting & Form 3 $`\bigcup_{i=1}^k T_i`$ Union Typing)

<pre><code><i>// Example A — Branch Form 2: 3-level nested `if..else` lifting exact field set {a, b}</i>
res = <b>if</b> c1 {
  scale = 2;  <i>// bare local at outer `then` — private!</i>
  <b>if</b> c2 {
    tmp = scale + 1;  <i>// bare local at inner `then` — private!</i>
    .a = tmp;  <i>// exposed</i>
    .b = tmp * 2;  <i>// exposed</i>
  } <b>else</b> {
    .a = scale * 3;  <i>// exposed</i>
    .b = 4;  <i>// exposed</i>
  }
} <b>else</b> <b>if</b> c3 {
  .a = 5;  <i>// exposed</i>
  .b = 6;  <i>// exposed</i>
} <b>else</b> {
  .a = 7;  <i>// exposed</i>
  .b = 8;  <i>// exposed</i>
};

<i>// Every reachable leaf exposes the exact set {a, b}. Inner `if c2` lifts Exposed({a, b}) -&gt; outer `then`</i>
<i>// block lifts Exposed({a, b}) -&gt; outer `if c1` lifts Exposed({a, b}) directly into `res`! `res.a` and `res.b`</i>
<i>// are flat fields; `scale` and `tmp` are completely private.</i>

<i>// Example B — Branch Form 3: deep nested `if..else` returning union `int | Utf8String | bool` with bare</i>
<i>// locals AND outer-scope `acc' = ...` mutation inside a leaf!</i>
classify_step(xs: [<b>int</b>]) -&gt; <b>int</b> | <b>Utf8String</b> | <b>bool</b> = <b>loop</b> i {
  <b>initial</b> acc = 0;
  <b>while</b> i &lt; xs.len();
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  out = <b>if</b> v &lt; 0 {
    <b>if</b> v &lt; -10 {
      acc' = acc - 1;  <i>// outer-scope state update permitted in Form 3!</i>
      "severe"  <i>// leaf B_1 : Utf8String</i>
    } <b>else</b> {
      <b>false</b>  <i>// leaf B_2 : bool (`acc` carries forward automatically!)</i>
    }
  } <b>else</b> <b>if</b> v == 0 {
    <b>true</b>  <i>// leaf B_3 : bool (`acc` carries forward automatically!)</i>
  } <b>else</b> {
    delta = v * 2;  <i>// bare local permitted in Form 3!</i>
    acc' = acc + delta;
    delta  <i>// leaf B_4 : int</i>
  };
  <i>// Type of `out` is the exact set-theoretic union `Utf8String | bool | int`!</i>
  out
};</code></pre>

#### Deep Nested `if..else` Tree Verification Matrix

| # | Nested `if..else` Tree Pattern | Branch Form | Static Outcome & Verified Type |
|---|---|---|---|
| 1 | `if c1 { if c2 { m.stdout <- "a"; } else { m.stdout <- "b"; } } else { m.stdout <- "c"; };` | Branch Form 1 | **Accept** (`Empty`, effect-only) |
| 2 | `if c { m.stdout <- "hi"; };` | Branch Form 1 | **Accept** (one-armed `if` valid ONLY in Form 1) |
| 3 | `if c1 { x = 1; if c2 { .a = x; .b = "ok"; } else { .a = 2; .b = 3; } } else { .a = 4; .b = true; };` | Branch Form 2 | **Accept** (`Exposed({a, b})`, type `{ a: int, b: Utf8String } \| { a: int, b: int } \| { a: int, b: bool }`) |
| 4 | `if c1 { if c2 { 1 } else { "two" } } else if c3 { acc' = acc + 1; true } else { y = 4; y };` | Branch Form 3 | **Accept** (`BareExpr`, type `int \| Utf8String \| bool`) |
| 5 | `if c1 { if c2 { return 0; } else { "ok" } } else { 42 };` | Branch Form 3 | **Accept** (`return 0;` diverges → `never`; type `Utf8String \| int`) |
| 6 | `if c1 { (@checked if c2 { .a = 1; } else { .a = 2; }) } else { .a = 3; };` | Branch Form 2 | **Accept** (`Group`/`Annotated` unwrapped → `Exposed({a})`) |
| 7 | `if c { 42 };` | One-armed Form 3 | **Reject** `E_BRANCH_SHAPE_MISMATCH` (implicit `else` has no bare return) |
| 8 | `if c { .x = 1; };` | One-armed Form 2 | **Reject** `E_BRANCH_EXPOSED_MISMATCH` (implicit `else` exposes `{}` `!=` `{x}`) |
| 9 | `if c1 { if c2 { .a = 1; .b = 2; } else { .a = 3; .c = 4; } } else { .a = 5; .b = 6; };` | Mismatched Form 2 | **Reject** `E_BRANCH_EXPOSED_MISMATCH` (depth-2 leaf missing `.b`, extra `.c`) |
| 10 | `if c1 { if c2 { 1 } else { m.stdout <- "bad"; } } else { 2 };` | Mixed Form 3 / Form 1 | **Reject** `E_BRANCH_SHAPE_MISMATCH` (all reachable leaves must return bare expr) |
| 11 | `if c1 { if c2 { .a = 1; } else { .a = 2; } } else { 0 };` | Mixed Form 2 / Form 3 | **Reject** `E_BRANCH_SHAPE_MISMATCH` (`Exposed({a})` vs `BareExpr`) |
| 12 | `{ .a = 1; if c { .b = 2; } else { .b = 3; } };` | Direct `.a` + nested Form 2 | **Reject** `E_BLOCK_BARE_WITH_EXPOSED` (no implicit field merging) |

---

### 4.4 Unused Computed-Value Warning (`W_UNUSED_VALUE`)

**Normative.** Because bare `x = expr;` is block-local by default, omitting a
leading `.` on an intended exposed field (`.x = expr;`) or leaving behind a
pure/value-producing expression whose result is discarded silently produces a
value with zero downstream consumers. The compiler **SHALL** run an iterative
`O(V + E)` downstream-use check across both `zed-resolve` (for named binders)
and `zed-check` (for typed value-producing statements and dead-branch-aware
reachability) and emit warning **`W_UNUSED_VALUE`** (`Severity::Warning`;
promoted to error under `--deny-warnings`) whenever **any computed value has
zero downstream consumers**:

1. **What counts as a downstream consumer (conditional use counts as use):**
   - A produced value or binding `v` is **used** if **at least one** reachable
     downstream site consumes `v` — including:
     - a read on **any single branch** of an `if`/`else`, `match` arm,
       `else #atom ->` handler, short-circuit `&&`/`||`, or parallel
       `&&&`/`|||` (conditional use counts as use — a value does NOT need to
       be used on all branches);
     - exposure as a dot-prefixed block field (`.x = expr;` or `initial .x = expr;`);
     - return as the enclosing block's bare return expression, `return expr;`,
       `emit expr;`, `break`, or next-state update `x' = expr;`;
     - capture by a closure, nested function, or indexed family that is itself
       used; or
     - read in a subsequent iteration of its enclosing `loop` (including via
       `::frames[-k]` or `while`/`until` guards).
   - A consumer appearing **only** inside a statically unreachable dead branch
     (marked unreachable by `DeadBranchTable`, e.g., `if false { x }`)
     does **not** count as a reachable downstream consumer.
2. **Forms that trigger `W_UNUSED_VALUE` (zero downstream consumers):**
   - **Unused bare local bindings:** `x = compute(a);`, `x: T = e;`,
     destructuring elements (`a, b = pair();` where `b` has zero consumers),
     unused private `initial x = e;` loop state (never read, never exposed,
     and never referenced by a live `while`/`until` guard), unused local
     indexed families `dp[i in 0..<n] = e;`, and unused local helper functions
     inside a block.
   - **Unused value-producing expression statements:** Any semicolon-terminated
     expression statement `expr;` whose inferred type is non-`Empty` (including
     pure computations `a + b;`, value-returning calls `parse(s);`, and
     effectful calls `write_chunk(fd, buf);` that return a non-empty result or
     failure-atom union `#ioError | int` without being bound or discarded via
     `_ = ...;`).
3. **Forms that SHALL NOT trigger `W_UNUSED_VALUE`:**
   - Explicit wildcard discards (`_ = expr;`, `a, _ = pair();`, `{ a, b: _ } = r;`)
     and `_`-prefixed local binders (`_debug_tmp = expr;`).
   - Dot-exposed bindings (`.x = expr;`, `initial .x = expr;`, `.{ a, b } = r;`),
     which are externally consumed as fields of the enclosing block's Form 2
     record.
   - Form 0 / `Empty`-typed effect statements (`m.stdout <- "hi";`,
     `if c { m.stdout <- "hi"; };`, `x' = f(x);`, `while cond;`, `until cond;`,
     `break;`, `return e;`, `emit e;`) that do not produce a value.
   - Non-local unit top-level exported declarations (`pub`/default-exported
     functions, constants, structs, types) and unit-level `@ensure`/`@invariant`
     obligation declarations.
4. **Verified closed repair menu for `W_UNUSED_VALUE`:**
   - For an unused bare local `x = expr;` inside a block without a bare return
     expression: offer **(a)** expose as block field `.x = expr;` (catches
     forgotten leading `.` immediately!), **(b)** rename to `_x = expr;`, or
     **(c)** remove the unused binding (when `expr` has no `writesExternal`
     effect).
   - For an unused non-`Empty` expression statement `expr;`: offer **(a)**
     explicit discard `_ = expr;`, or **(b)** bind `res = expr;` / remove if
     pure.
   - Self-hosted parity: `zed/selfhost/{resolve,check}/` (and `zed/compiler/{resolve,check}.zed`)
     **MUST** emit the identical `W_UNUSED_VALUE` diagnostic and conditional-use
     semantics as Rust `zed-resolve` / `zed-check`.

---

## 5. Compiler Architecture, Formatter Rules, and Verification Matrix

### 5.1 Rust Crate Implementation Mapping

| Crate | Exact Files / Components | Implemented Responsibilities |
|---|---|---|
| — (PEG spec) | `zed/grammar/syntax.peg` | PEG productions from Section 1.4 (`UnitItem`/`UnitDecl`/`UnitLocal` vs `BlockItem`/`RetiredLocal`, `.` targets on `Binding`, `SingleBind`, `IndexedDef`, `Initial`, tuple/record destructuring, and `IfThenElse`/`IfBlock` + `'then'` in `AnnotEnd`). |
| `zed-syntax` | `ast/{decl,expr,gen,gen_walk,gen_walk_expr}.rs`, `parser/{stmt,decl,expr_primary,display,display_lookahead,recover}.rs`, `format/{canon_decl,canon_items,decl,expr,gen}.rs` | Per-target `BindTarget::{LocalName, ExposedName, Wild}`, tuple/record destructuring AST nodes (`Stmt::DestructBind`), `exposed: bool` on `Stmt::IndexedDef` & `InitTarget`, `style: IfStyle` (`Block`/`ThenElse`) on `Expr::If`, position-sensitive `if cond then expr1 else expr2` (`Or` branch precedence, fail-closed `E_MIXED_IF_BRANCH_FORM` & `E_IF_THEN_MISSING_ELSE`, `'then'` in `AnnotEnd`), `RetiredLocal` (`E_RETIRED_LOCAL_BINDING`), forbidden top-level `.` (`E_TOP_LEVEL_DOT_BINDING`), `analyze_loop_syntax` tracking `exposed_gen_vars`, and idempotent `CanonFmt(DotAssign)` canonical formatting (`format(parse(format(ast))) == format(ast)`). |
| `zed-resolve` | `walk.rs`, `walk_expr.rs`, `walk_gen.rs`, `walk_unused.rs`, `export_hash*.rs`, `imports.rs` | Binds both bare and dot-exposed targets under their un-dotted `SymId` in block scope; enforces `E_RES_DUPLICATE` across bare/exposed collisions in the same block; exempts dot-exposed bindings from `W_UNUSED_VALUE` while warning on unused bare locals; retains `UnitLocal` and `StructField::Typed { local: true }` unit-encapsulation semantics unchanged. |
| `zed-diag` | `diag_catalog*.rs` & `dot_assign_repairs.rs` | Permanent catalog entries and verified closed repair menus for `E_RETIRED_LOCAL_BINDING`, `E_TOP_LEVEL_DOT_BINDING`, `E_DOT_EXPOSED_UNBOUND_BLOCK`, `E_DOT_WILDCARD`, `E_REDUNDANT_DOT_EXPOSURE`, `E_EMPTY_DOT_EXPOSURE`, `E_LEADING_DOT_EXPR`, `E_DOT_ON_STATE_UPDATE`, `E_BLOCK_BARE_WITH_EXPOSED`, `E_BRANCH_EXPOSED_MISMATCH`, `E_DUPLICATE_NEXT_STATE_ASSIGN`, `E_MIXED_IF_BRANCH_FORM`, `E_IF_THEN_MISSING_ELSE`, and warnings `W_UNUSED_VALUE` & `W_REDUNDANT_SELF_NEXT_ASSIGN`. |
| `zed-check` | `infer_ctrl.rs`, `block_check.rs`, `block_check/{analyze,branches,diags,post,prepass,unused_val}.rs`, `gen/{loop_check,must_assign,single_write}.rs`, `elab/block_elab.rs`, `elab/block_elab/block_norm.rs`, `elab/lower_gen_branch{,.rs,/deps.rs}`, `elab/kernel_bridge_flow/gen_loop_tree.rs` | Enforces default-local polarity (`CheckConfig::DOT_ASSIGN`); rejects `.x` / `initial .x` in non-bindable statement-position blocks, `if`, `match`, `for`, `loop`, or `return`-diverging blocks (`E_DOT_EXPOSED_UNBOUND_BLOCK`); enforces all 7 edge cases in Section 4.1, exact 3-form `if`-tree trichotomy & Form 3 $`\bigcup_{i=1}^k T_i`$ union typing, iterative `O(V + E)` `W_UNUSED_VALUE` downstream-consumer warnings, universal automatic loop carry-forward (`0` or `1` writes per reachable branch in both ZIR and `zed-kernel` lowering), iterative 3-point single-mutation checking (`E_DUPLICATE_NEXT_STATE_ASSIGN`, `W_REDUNDANT_SELF_NEXT_ASSIGN`), and RHS-nested `x' = ...` lowering in Form 2/Form 3 bindings. |
| `zed-zir` / `zed-kernel` / `zed-driver` | Differential oracle, ZIR & kernel lowering | Enforces 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`) for Form 0–3 dot-exposed blocks, destructuring, Form 3 bare-return blocks with `x' = f(x)`, and deep nested `if..else` `.x` lifting. |

### 5.2 Self-Hosted Pure-Zed Compiler Parity

The self-hosted pure-Zed compiler (`zed/selfhost/` and `zed/compiler/`)
implements the identical `DotAssign` specification:

- `syntax/`: rejects block-level `local` (`E_RETIRED_LOCAL_BINDING`), parses
  leading-dot `.x`, `.a, .b`, `(.a, .b)`, `.(a, b)`, `.{ a, b }`, `{ .a, b }`,
  `initial .x`, `.a[i] = ...`, and position-sensitive brace-less
  `if cond then expr1 else expr2` (`E_MIXED_IF_BRANCH_FORM`,
  `E_IF_THEN_MISSING_ELSE`).
- `resolve/`: lexical binding of un-dotted names for `.x`, duplicate-definition
  checking across bare/exposed targets, and unused-local exemption for `.x`.
- `check/`: four-form block classifier, `E_DOT_EXPOSED_UNBOUND_BLOCK`,
  `E_BLOCK_BARE_WITH_EXPOSED`, `E_BRANCH_EXPOSED_MISMATCH`, `Group`/`Annotated`
  lifting unwrapping, universal automatic loop carry-forward (`0` or `1` writes
  per branch), path-sensitive 3-point lattice pass
  (`E_DUPLICATE_NEXT_STATE_ASSIGN`), `W_UNUSED_VALUE`, and
  `W_REDUNDANT_SELF_NEXT_ASSIGN`.
- `zir/` / `kernel/` / `stage/` / `driver/`: matching Form 2 record emission
  and RHS-nested `x' = ...` lowering so stage-2 and stage-3 self-hosted binaries
  remain byte-for-byte identical.

### 5.3 Canonical Formatter Rules (`zedc --format`)

**Normative.** `format_module` (`crates/zed-syntax/src/format/` and
`zed/selfhost/syntax/format/`) **MUST** obey idempotence
(`format(parse(format(src))) == format(src)`) with these exact canonical rules:

1. Never emit `local ` inside any block body.
2. Emit bare local bindings without prefix (`x = e;`, `x: T = e;`,
   `a, b = e;`, `(a, b) = e;`, `{ a, b } = e;`).
3. Emit dot-exposed bindings with `.` flush against the binder/opener — ZERO
   whitespace between `.` and the following token: `.x = e;`, `.x: T = e;`,
   `.a, .b = e;`, `(.a, .b) = e;`, `.(a, b) = e;`, `.{ a, b } = e;`,
   `{ .a, b } = e;`, `initial .x = e;`, `.dp[i in 0..<n] = e;`.
4. Preserve whole-group shorthand (`.(a, b)` / `.{ a, b }`) when all named
   elements are exposed, and per-element `.` (`(.a, b)` / `{ .a, b }`) when
   mixed.
5. Keep `local ` exclusively on unit-top-level private declarations
   (`local helper(...) = ...;`) and private `struct` fields
   (`local inner: Bytes`).
6. Canonicalize redundant same-name named arguments (`pl: pl` → `pl:`) in call
   and constructor argument lists (e.g.,
   `EgRebuildStep(uf: uf, sl: slots, pl: pl, pr: pr, pk: pk, ch: false)` →
   `EgRebuildStep(uf:, sl: slots, pl:, pr:, pk:, ch: false)` whenever the value
   is the bare identifier matching the label with no intervening trivia), and
   omit redundant no-op loop self-assignments (`x' = x;`).
7. Use a canonical wrap width of **110 columns** (`CANON_LINE_WIDTH = 110`,
   2-space indent `CANON_INDENT_WIDTH = 2`, across both Rust
   `crates/zed-syntax/src/format/` and pure-Zed `zed/selfhost/syntax/format/`),
   and preserve valid `IfStyle` (`if cond then e1 else e2` vs
   `if cond { ... } else { ... }`).

### 5.4 Pre-`DotAssign` Semantics-Preserving Migration Rules (Informative)

Pre-`DotAssign` `.zed` sources convert mechanically to canonical `DotAssign`
by one semantics-preserving AST transform:

1. **Inside every block body (excluding unit top-level and `struct` fields):**
   - `local x = e;` → `x = e;` (and typed / multi-bind / indexed / nested decl forms).
   - Bare exposed `x = e;` (non-primed, non-wildcard, previously `local == false`) → `.x = e;`.
   - `local x' = e;` inside a `loop` → `x' = e;` (keeping `initial x = ...;` bare).
   - `initial x = e;` whose variable `x` was NOT hidden → `initial .x = e;`.
   - `initial x = e;` whose variable `x` WAS hidden → `initial x = e;` (bare).
   - Remove redundant no-op `x' = x;` loop self-assignments and redundant
     `with carryForward` suffixes so migrated sources compile with zero
     `W_REDUNDANT_SELF_NEXT_ASSIGN` and zero `W_UNUSED_VALUE` warnings.
   - Rewrite verbose same-name named arguments to canonical punned form
     (`name: name` → `name:`), matching `zedc fmt`.
2. **At unit top-level and inside `struct` definitions:**
   - Unchanged (`local helper(...)` and `struct S { local f: T }` stay intact).
3. **AST-equivalence invariant:** Migrated sources preserve exact normalized
   AST equivalence (`exposed: bool` vs legacy `!local: bool`) and format at
   0-drift under `CanonFmt(DotAssign)`.

### 5.5 Positive & Negative Conformance Matrix

The compiler test suite enforces unit, integration, 4-way differential, and
hardware-PMU scaling coverage across every cell below:

| Category | Required Positive Tests | Required Negative Tests (Fail-Closed + Verified Repair) |
|---|---|---|
| **Syntax & Grammar** | Bare `x = e;`, `x: T = e;`, `.x = e;`, `.x: T = e;`, `.a, b = p;`, `(.a, .b) = p;`, `.(a, b) = p;`, `{ a, b } = r;`, `.{ a, b } = r;`, `{ .a, b } = r;`, `{ a: .x, b: y } = r;`, `{ .x = 1 }`, `initial .x = 0;`, `initial .x = 0; .x' = x + 1;`, `.dp[i in 0..<n] = ...;`, `if c then a else b`, `if c1 then e1 else if c2 then e2 else e3`, `if c1 then if c2 then a else b else c`, `if c then { a: 1 } else { a: 2 }`, `if c { a } else { b }`, `if c then f() else g() else #e -> 0`, `outer.then(inner)` (contextual `then`), `format_module` idempotence | `local x = 1;` in block (`E_RETIRED_LOCAL_BINDING`), `local f() = 1;` in block, `.CONST = 1;` at unit top-level (`E_TOP_LEVEL_DOT_BINDING`), `._ = 1;` (`E_DOT_WILDCARD`), `.(.a, b) = p;` (`E_REDUNDANT_DOT_EXPOSURE`), `.(_, _) = p;` (`E_EMPTY_DOT_EXPOSURE`), `y = .x;` (`E_LEADING_DOT_EXPR`), `if c { .x' = x + 1; };` (`E_DOT_ON_STATE_UPDATE`), missing `;` before `.x = 1;`, `if c then e1;` (`E_IF_THEN_MISSING_ELSE`), `if c then e1 else { x = 1; x }`, `if c { e1 } else e2`, `if c then { x = 1; x } else e2`, `if c1 then e1 else if c2 { e2 } else { e3 }`, `if c1 { e1 } else if c2 then e2 else e3` (`E_MIXED_IF_BRANCH_FORM`) |
| **Four-Form Blocks & `x'` Exception** | Form 0 with `writesExternal`/`x' =`, Form 1 pure return, Form 2 with mixed `.x` + bare local + `x' =`, Form 3 bare-return `loop` (`initial acc = 0; acc' = ...; acc'`), Form 3 `if..else` RHS inside `loop` updating `acc'`, multi-target `tmp, x' = step(x);`, annotated `@checked .x = ...;`, value-bound `r = { .x = 1; };`, `r = loop i { initial .x = 0; if stop { break; }; x' = x + 1; };` | `.x = 1; x` (`E_BLOCK_BARE_WITH_EXPOSED`), `initial .x = 0; x' = x + 1; x` (`E_BLOCK_BARE_WITH_EXPOSED`), statement-position `{ .x = 1; };` / `if c { .x = 1; } else { .x = 2; };` / `match k { 0 -> { .x = 1; }, _ -> { .x = 2; } };` / `for i in 0..<n { .x = i; };` / unbound statement `loop i { initial .x = 0; while i < n; x' = x + 1; };` / `{ .x = 1; return 0; }` (`E_DOT_EXPOSED_UNBOUND_BLOCK`), `{ x = 1 }` (`E_DEAD_EFFECTLESS_BLOCK`), `r = { x = 1; };` (`E_EMPTY_BLOCK_VALUE`), `.x = 1; x = 2;` (`E_RES_DUPLICATE`), two bare expressions (`E_MULTIPLE_BARE_EXPRESSIONS`) |
| **Single-Mutation Lattice (`x'`) & Auto Carry-Forward** | `if c { x' = a; } else { x' = b; }`, partial-branch `if c { x' = a; };` (implicit `x' = x` on `else`), disjoint-subset `match` arms (`#a -> { err' = 1; i' = i + 1; }, #b -> { p' = p + 1; i' = i + 1; }`), shadowed local `x = f(); x' = x;` (zero warning), dead-branch `if false { x' = a; }; x' = b;`, `if bad { x' = a; break; }; x' = b;`, inner `loop` with own `y'`, inner `loop` shadowing `initial x`, injective `for j in 0..<n { grid[j]*.relax(); }` | `x' = a; x' = b;`, `if c { x' = a; }; x' = b;`, `if c { x' = a; } else { x' = b; }; x' = d;`, `v = if c { x' = a; 1 } else { 0 }; x' = b;`, `x' = { x' = 1; 2 };`, `x', x' = (1, 2);`, `if bad { x' = a; x' = b; break; };`, inner `loop j { while j < n; x' = x + 1; }` (`E_DUPLICATE_NEXT_STATE_ASSIGN`), `for` + trailing `grid' = ...;`; AND redundant `x' = x;` / `x' = (x);` emitting **`W_REDUNDANT_SELF_NEXT_ASSIGN`** (error under `--deny-warnings`) |
| **Nested `if..else` Trichotomy, Lifting & Unions** | 3-level nested Form 1 effect-only `if..else` & one-armed `if c { effect(); }`; 3-level Form 2 `if..else` lifting `.a, .b` with union record type; 3-level Form 3 `if..else` returning heterogeneous union `int \| Utf8String \| bool` with bare locals & outer `acc' = ...` updates; diverging `return` arm contributing `never`; parenthesized/annotated `(@checked if c { .a = 1; } else { .a = 2; })`; `match` arm lifting; dead-branch exclusion on mismatched dead arm; occurrence narrowing on `{ a: 1, b: int } \| { a: 2, b: Utf8String }` | One-armed Form 3 `if c { 42 };` (`E_BRANCH_SHAPE_MISMATCH`), one-armed Form 2 `if c { .x = 1; };` (`E_BRANCH_EXPOSED_MISMATCH`), leaf extra `.c` or missing `.b` at depth 3 (`E_BRANCH_EXPOSED_MISMATCH` + verified strip-`.` repair), mixed Form 3 + Form 1 (`if c1 { if c2 { 1 } else { effect(); } } else { 2 }`, `E_BRANCH_SHAPE_MISMATCH`), mixed Form 2 + Form 3 (`if c { .a = 1; } else { 0 }`, `E_BRANCH_SHAPE_MISMATCH`), outer `.a = 1;` + nested Form 2 `if` (`E_BLOCK_BARE_WITH_EXPOSED`) |
| **Unused Computed-Value Warning (`W_UNUSED_VALUE`)** | Value read on only one branch of `if`/`match`/`&&`/`\|\|`/`&&&`/`\|\|\|` (conditional use -> zero warning); `.x = compute();` exposed field (zero warning); `_ = compute();` & `_tmp = compute();` explicit discard (zero warning); `Empty`-typed `m.stdout <- "hi";` (zero warning); value read only in next loop iteration or guard (zero warning) | Unused bare local `x = compute();` (`W_UNUSED_VALUE` + `.x`/remove/`_x` repair); unused destructured element `a, b = pair(); a` (`W_UNUSED_VALUE` on `b`); unused `initial acc = 0;` never read/exposed; discarded non-`Empty` expression stmt `compute(x);` & value-returning effect call `write_res();` without `_ = ...;` (`W_UNUSED_VALUE`); value referenced ONLY inside statically dead `if false { x }` branch (`W_UNUSED_VALUE`); `--deny-warnings` promotes `W_UNUSED_VALUE` to hard error |
| **PMU Scaling (`1x -> 8x`)** | Linear `O(N)` parsing/formatting/checking of `N`-statement dot-exposed blocks, `N`-branch `if..else` trees, `N`-variable single-mutation lattice loops, and `N`-binding downstream-consumer `W_UNUSED_VALUE` analysis (`RetiredInstructions` & heap bytes `<= 9.0x` preferred / `< 10.5x` hard cap, plus negative controls) | Quadratic regression negative control (`WorkLimitExceeded`) + allocation negative controls |
