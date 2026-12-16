# 5b. Default-Local Bindings, Dot-Exposed Block Fields, and Single-Mutation Loop Soundness

[Specification Index](../README.md) › [Part III: Core Calculus & Operational Semantics](./README.md) › Default-Local Bindings & Dot-Exposed Blocks

This chapter specifies Zed's canonical `DotAssign` block-binding syntax and
static control-flow semantics:

1. **Default-local bare assignments** (`x = expr;`) versus **dot-exposed
   block-field assignments** (`.x = expr;`), replacing block-level `local`
   clutter with an explicit opt-in exposure marker.
2. **Unified four-form block rules** (`Form 0`–`Form 3`) under default-local
   polarity, including the explicit **outer-scope state-update (`x' = f(x);`)
   exception** permitting loop next-state mutations inside bare-return blocks.
3. **Automatic loop state carry-forward (`0` or `1` writes per reachable branch),
   path-sensitive single-mutation enforcement (`E_DUPLICATE_NEXT_STATE_ASSIGN`),
   and redundant self-assignment warning (`W_REDUNDANT_SELF_NEXT_ASSIGN`)** via
   a finite three-point control-flow lattice integrated with static
   `DeadBranchTable` exclusion: any loop variable not assigned on a reachable
   branch implicitly carries forward (`x' = x`), outer-scope `x'` mutations
   NEVER participate in `if`/`match` branch-field-set agreement, and writing an
   explicit no-op `x' = x;` emits `W_REDUNDANT_SELF_NEXT_ASSIGN`.
4. **Nested `if..else` tree branch-shape trichotomy, `.x` lifting, exact
   exposed-field-set agreement, and Form 3 union-of-return-types typing**
   ($`\bigcup_{i=1}^k T_i`$, `E_BRANCH_SHAPE_MISMATCH`,
   `E_BRANCH_EXPOSED_MISMATCH`) enforced across `crates/zed-check/` and
   `zed/selfhost/check/`.
5. **Unused computed-value warning (`W_UNUSED_VALUE`)** whenever a computed
   binding or value-producing expression has **zero downstream consumers**
   (conditional use on at least one reachable branch counts as a use), catching
   both forgotten leading `.` prefixes and dead computations.
6. **Brace-less expression-`if` syntax (`if cond then expr1 else expr2`)**
   alongside braced block-`if` (`if cond { ... } else { ... }`), with strict
   branch-form symmetry (either both branches are blocks or both are single
   expressions — never mixed; `if cond { expr1 } else { expr2 }` remains valid).
7. **Compiler, canonical formatter, and verification contracts** across the
   Rust bootstrap compiler (`crates/`) and self-hosted compiler (`zed/selfhost/`).

> **Normative Status:** Ratified and implemented across `zed/grammar/syntax.peg`,
> `zed-syntax` (`SyntaxMode::DotAssign`), `zed-resolve`, `zed-check`
> (`CheckConfig::DOT_ASSIGN`), `zed-driver`, `zedc --dot-assign`, and
> `zed/selfhost/`. This
> chapter amends the block-binding surface syntax and diagnostic contracts of
> [Part II.2 — Surface Grammar & Desugaring](../02-lexical-and-syntax/02-grammar-and-surface.md),
> [Part II.3 — Canonical Formatting](../02-lexical-and-syntax/03-canonical-formatting.md),
> [Part III.2 §2.1 — Blocks, Exposed Bindings, and `return`](./02-values-and-equality.md#blocks-exposed-bindings-local-masking-and-return),
> and [Part III.4 §4.1–§4.4 — Generations and Loops](./04-generations-and-recursion.md).

---

## 1. Default-Local Bare Assignments vs. Dot-Exposed Block-Field Assignments

### 1.1 Motivation and Empirical Signal (Informative)

Under the bootstrap syntax, every bare binding inside a block (`x = expr;`)
exported a field on the enclosing block's Form 2 record unless masked with
`local x = expr;`. Because the vast majority of bindings inside functions,
loops, and expressions are private intermediate helpers, large pure-Zed
modules — such as `zed/lib/crypto/*.zed`, `zed/lib/formats/*.zed`,
`zed/lib/dataframe/*.zed`, `zed/backend/*.zed`, and `zed/selfhost/` —
accumulated thousands of repetitive `local ` prefixes (roughly 89% of all
`local` occurrences across `zed/` are block-local helpers, while unit-top-level
private declarations and private struct fields account for the remainder).

Inverting the default inside blocks aligns syntactic weight with programmer
intent:

- **Common case (private block-local helper):** bare `x = expr;` — zero prefix.
- **Explicit case (block record/morphism output field):** leading-dot
  `.x = expr;` — visually mirrors the field projection `res.x` that callers
  will read from the enclosing block's result.

<pre><code><i>// Form 3 bare-return function: zero `local` clutter</i>
hypot_scaled(x: <b>f64</b>, y: <b>f64</b>) -&gt; <b>f64</b> {
  ax = abs(x);
  ay = abs(y);
  hi = max(ax, ay);
  lo = min(ax, ay);
  <b>if</b> hi == 0.0 { 0.0 } <b>else</b> {
    r = lo / hi;
    hi * sqrt(1.0 + r * r)
  }
}

<i>// Form 2 exposed-record conditional: `.field` visibly marks exported fields</i>
stats = <b>if</b> xs.len() &gt; 0 {
  n = xs.len();  <i>// block-local helper (private)</i>
  s = xs &gt;&lt; (+);  <i>// block-local helper (private)</i>
  .count = n;  <i>// exposed field -&gt; stats.count</i>
  .mean = s / n;  <i>// exposed field -&gt; stats.mean</i>
} <b>else</b> {
  .count = 0;  <i>// exposed field -&gt; stats.count</i>
  .mean = 0.0;  <i>// exposed field -&gt; stats.mean</i>
};</code></pre>

### 1.2 Normative Binding Semantics Inside Blocks

**Normative.** Inside any block `{ ... }` — including bare blocks, `if`/`else`
and `else if` branches, `match` arm bodies, `loop` bodies, `for` bodies, and
braced function, method, or lambda bodies:

1. **Bare assignments are block-local by default:**
   - Single plain binding: `x = expr;`
   - Single typed binding: `x: T = expr;`
   - Comma multi-bind (tuple destructuring): `a, b = expr;`
   - Parenthesized tuple destructuring: `(a, b) = expr;` and `(a, b): (T1, T2) = expr;`
   - Record destructuring: `{ a, b } = expr;` and `{ a: x, b: y } = expr;`
   - Indexed family binding: `dp[i in 0..<n] = expr [with ...];`
   - Acknowledged port push: `ack = port <- msg;`
   - Wildcard discard: `_ = expr;`

   Every named binder introduced without a `.` prefix enters the lexical scope
   of the enclosing block and **SHALL NOT** be added to the enclosing block's
   exposed output record (`exposed = false`).

2. **Dot-prefixed assignments are exposed block fields:**
   - Single exposed binding: `.x = expr;`
   - Single typed exposed binding: `.x: T = expr;`
   - Exposed indexed family binding: `.dp[i in 0..<n] = expr [with ...];`
   - Exposed acknowledged port push: `.ack = port <- msg;`
   - Per-target comma multi-bind: `.a, .b = expr;` (both exposed),
     `.a, b = expr;` (`a` exposed, `b` block-local), `.a, _ = expr;`
     (`a` exposed, second element discarded).
   - Parenthesized tuple destructuring:
     - Per-element exposure: `(.a, .b) = expr;`, `(.a, b) = expr;`,
       `(.a, _) = expr;`, optionally typed `(.a, .b): (T1, T2) = expr;`.
     - Whole-tuple shorthand: `.(a, b) = expr;` is syntactically sugar for
       `(.a, .b) = expr;` (any `_` inside remains a discard and is never
       exposed).
   - Record destructuring:
     - Whole-record shorthand: `.{ a, b } = expr;` exposes `a` and `b`;
       `.{ a: x, b: y } = expr;` reads fields `a`, `b` and exposes `x`, `y`.
     - Per-field selective exposure: `{ .a, b } = expr;` exposes `a` while
       keeping `b` block-local; `{ a: .x, b: y } = expr;` reads `a`, `b`,
       exposes `x`, and keeps `y` block-local.

3. **Forbidden dot forms (fail-closed):**
   - `._` (dot on wildcard) **MUST** be rejected (`E_DOT_WILDCARD`) with
     verified repair stripping `.` (`_`).
   - Nested/redundant whole-group dot such as `.(.a, b) = expr;` or
     `.{ .a, b } = expr;` **MUST** be rejected (`E_REDUNDANT_DOT_EXPOSURE`)
     with verified repairs removing either the outer `.` or the inner `.`.
   - Whole-group shorthand containing only wildcards (`.(_, _) = expr;` or
     `.{ a: _ } = expr;`) **MUST** be rejected (`E_EMPTY_DOT_EXPOSURE`) with
     repair stripping the leading `.`.
   - Reading `.x` in expression position (`y = .x + 1;`) **MUST** be rejected
     (`E_LEADING_DOT_EXPR`) with verified repair `x`: `.x` is strictly an
     LHS exposure marker; reads inside the same block use the un-dotted name
     `x`.
   - **Unbound / non-bindable block context (`E_DOT_EXPOSED_UNBOUND_BLOCK`):**
     A dot-exposed binding (`.x = expr;`, `.x: T = expr;`, `(.a, .b) = expr;`,
     `.(a, b) = expr;`, `.{ a, b } = expr;`, `{ .a, b } = expr;`,
     `.dp[i] = expr;`, `.ack = p <- v;`, or `initial .x = expr;`) is permitted
     **EXCLUSIVELY** inside a **bindable Form 2 block** whose resulting record
     value is actually bound to or consumed by a receiving context (e.g., RHS of
     a binding `r = { .x = 1; };`, function/method/lambda/arm/loop/`for` value
     result in value position, `return`/`emit`/argument/field/projection
     operand, or a Form 2 `if..else`/`match` lifted into a value-consuming
     context). Using `.x` anywhere outside a block it can be bound to **MUST**
     fail closed as a compile-time **error** (never merely a warning):
     - unit top-level (`.CONST = 1;`) → `E_TOP_LEVEL_DOT_BINDING`,
     - expression / brace-less `if ... then` / non-binding positions → `E_LEADING_DOT_EXPR`,
     - statement-position (discarded) blocks, `if..else`, `match`, `for`, or
       `loop` (`{ .x = 1; };`, `if c { .x = 1; } else { .x = 2; };`,
       `match k { 0 -> { .x = 1; }, _ -> { .x = 2; } };`,
       `for i in 0..<n { .x = i; };`,
       `loop i { initial .x = 0; while i < n; x' = x + 1; };` when the
       construct itself is an unbound statement inside an enclosing block) →
       **`E_DOT_EXPOSED_UNBOUND_BLOCK`**,
     - unconditionally `return`-diverging blocks or non-loop `break`-diverging
       branches (`{ .x = 1; return 0; }`, `if bad { .x = 1; break; }` inside a
       Form 3 or Form 0 loop where `.x` is never part of a returned Form 2
       record) → **`E_DOT_EXPOSED_UNBOUND_BLOCK`**,
     - blocks mixed with a bare return (`{ .x = 1; 42 }`) → `E_BLOCK_BARE_WITH_EXPOSED`,
     - one-armed `if` (`if c { .x = 1; }`) → `E_BRANCH_EXPOSED_MISMATCH`.
     `E_DOT_EXPOSED_UNBOUND_BLOCK` provides verified closed repairs offering
     **(a)** stripping the leading `.` to a bare local (`x = expr;`) or
     **(b)** binding the enclosing block (`res = { ... };`).
   - Trailing-semicolon omission: as in `design/02-02 §3.1`, a block
     containing exactly one binding may omit its trailing `;`
     (`{ .x = 1 }` evaluates to `{ x: 1 }`). A single local binding `{ x = 1 }`
     parses as a Form 0 block and is rejected by `E_DEAD_EFFECTLESS_BLOCK`
     with a repair offering `{ .x = 1 }`.

4. **Loop `initial` declarations (`loop` scope):**
   - Bare `initial x = e;`, `initial x: T = e;`, and `initial a, b = e;`
     declare **loop-local** generation state variables (`exposed = false`):
     they carry state across iterations and are readable inside the loop body,
     but are **NOT** exported as fields of the loop result or `::frames[t]`.
   - Dot-prefixed `initial .x = e;`, `initial .x: T = e;`,
     `initial .a, .b = e;`, and mixed `initial .a, b = e;` declare
     **exposed** generation state variables (`exposed = true`), exported on
     both the final loop result (`r.a`) and retained frames (`r::frames[t].a`).
   - Deeper frame boundaries (`initial walk::frames[-2].p = -1;`) inherit the
     exposure bit of `p`'s primary `initial` declaration (writing `.` on a
     `::frames[-k]` boundary target is redundant and rejected with repair
     moving `.` to `initial .p = ...;`).
   - A top-level next-state update `.x' = f(x);` in a Form 2 loop exposes the
     final post-update field `r.x'` alongside any `initial .x = e0;` final
     committed field `r.x` (while a Form 3 bare tail `x` returns the penultimate
     value `s_{N-1}`, and sentinel-free `until` loops with no `initial x`
     expose `.x'`). Putting `.` on a next-state update `.x' = expr;` inside
     nested `if`/`match`/sub-blocks is unconditionally rejected
     (`E_DOT_ON_STATE_UPDATE`) with repair stripping `.`.

5. **Lexical visibility, same-block reading, and shadowing:**
   - Executing `.x = expr;` binds the un-dotted symbol `x` in the enclosing
     block's lexical environment AND inserts `x` into the block's exposed
     field set `Exposed(B)`. Every expression inside `B` (ordered by data
     dependency) reads `x` as an ordinary binding.
   - Defining the same name twice in the same block scope — whether
     `x = 1; x = 2;`, `.x = 1; .x = 2;`, `x = 1; .x = 2;`, or `.x = 1; x = 2;`
     — **MUST** be rejected as a duplicate definition (`E_RES_DUPLICATE` in
     `zed-resolve`).
   - An inner nested block `B_inner` **MAY** shadow an outer binding `x` with
     its own bare local `x = e2;` (or its own Form 2 record field `.x = e2;`
     bound to a local `r = { .x = e2; };`) without altering the outer block's
     binding `x` or the outer block's exposed field set.
   - Unused-binding analysis (`zed-resolve`, Invariant 18) **MUST** treat
     dot-exposed bindings `.x = expr;` as externally consumed (never emitting
     `W_UNUSED_VALUE`), while continuing to report unused bare local
     bindings `y = expr;`.

### 1.3 Scope Boundary & Exact Retirement of the `local` Keyword

**Normative.** The `local` keyword is **completely retired inside all blocks
and loop bodies** (`BlockItem`, `SingleBind`, `Loop`, `For`, `If`, `Match`,
and braced function/method/lambda bodies).

| Syntactic Position | Legacy Syntax | Canonical `DotAssign` Syntax | Legacy `local` Status |
|---|---|---|---|
| Block helper binding | `local x = e;` | `x = e;` (default-local) | **Retired** (`E_RETIRED_LOCAL_BINDING`) |
| Block exposed field | `x = e;` | `.x = e;` (dot-exposed) | N/A |
| Block destructuring (local) | `local a, b = e;` | `a, b = e;` / `(a, b) = e;` / `{ a, b } = e;` | **Retired** (`E_RETIRED_LOCAL_BINDING`) |
| Block destructuring (exposed) | `a, b = e;` | `.a, .b = e;` / `(.a, .b) = e;` / `.{ a, b } = e;` | N/A |
| Block indexed family | `local a[i] = e;` / `a[i] = e;` | `a[i] = e;` (local) / `.a[i] = e;` (exposed) | **Retired** (`E_RETIRED_LOCAL_BINDING`) |
| Nested fn/struct/type inside block | `local f(x) = e;` | `f(x) = e;` (always block-local) | **Retired** (`E_RETIRED_LOCAL_BINDING`) |
| Loop state variable (private) | `initial x = e; local x' = f(x);` | `initial x = e; x' = f(x);` | **Retired** (`E_RETIRED_LOCAL_BINDING`) |
| Loop state variable (exposed) | `initial x = e; x' = f(x);` | `initial .x = e; x' = f(x);` | **Retired** (`E_RETIRED_LOCAL_BINDING`) |
| Unit top-level private item | `local f(x) = e;` / `local struct S { ... }` | `local f(x) = e;` / `local struct S { ... }` | **Retained exclusively** for unit-level export privacy (`design/03-06 §6.11`) |
| Struct private ADT field | `struct S { local k: Bytes }` | `struct S { local k: Bytes }` | **Retained exclusively** for ADT field privacy (`design/03-06 §6.11`) |
| Unit top-level dot binding | *(none)* | **Forbidden** (`E_TOP_LEVEL_DOT_BINDING`) | Top-level items are exported by default (`main()`, `sin(x)`) |

**Rationale (Unit Top-Level vs. Block Scope).** Compilation units are public-by-default
namespaces (`main()`, standard-library APIs, structs, and types carry no leading
`.`), and `design/03-06 §6.11` uses `local` on top-level unit declarations and
`struct` fields to provide ML-style abstract data types with zero extra
visibility keywords. Keeping `local` strictly for unit-level and `struct`-field
encapsulation while retiring `local` completely from all block statements
eliminates 89.4% of all `local` occurrences across the language without
inventing a `private` keyword or forcing `.main()`.

**Fail-Closed Parse & Migration Diagnostic (`E_RETIRED_LOCAL_BINDING`).**
Whenever the parser encounters `local` at the start of any statement or nested
declaration inside a block `{ ... }` (including `local x = e;`, `local x' = e;`,
`local initial x = e;`, `local f(x) = e;`, or `{ local x = 1 }`), the parser
**MUST** recover cleanly (parsing the inner statement/binding so downstream
checking does not cascade) and emit the fail-closed error
`E_RETIRED_LOCAL_BINDING`:

- **Headline:** `` `local` is retired inside blocks; bindings are block-local by default ``
- **Primary label** (on the `local` token span):
  ``remove `local` — bare `x = ...` is already block-local; use `.x = ...` to expose a block field``
- **Note:** ``inside blocks, write `x = expr;` (or `initial x = expr;`) for private bindings and `.x = expr;` (or `initial .x = expr;`) to expose a field on the block's returned record``
- **Verified closed repair (`RepairSafety::BehaviorPreserving`):**
  delete the span covering `local` plus its trailing horizontal space
  (`local ` → `""`).

Similarly, writing a dot-exposed binding at compilation-unit top level
(`.CONST = 1;` or `.f(x) = x;`) **MUST** fail closed with
`E_TOP_LEVEL_DOT_BINDING` and a verified single-edit repair deleting the
leading `.`.

### 1.4 Exact PEG Grammar Productions (`zed/grammar/syntax.peg`)

**Normative.** `zed/grammar/syntax.peg` implements the following exact
grammar productions (requiring zero changes in
`zed/grammar/lexical.peg`, because `TokenKind::Dot` already exists, multi-dot
operators `...`, `..<`, `..=`, `..` match ahead of `.`, and float literals
strictly require a leading digit `0.5` per `design/02-01 §4(4)`):

```peg
# --- 1. Separate unit top-level items from block items ---
Unit          = UnitItem* END                                                       L1
UnitItem      = !(Annot ';') UnitAnnotated                                          L2
              | UnitAnnot                                                           L7
              | UnitDecl                                                            L1
UnitAnnotated = Annot+ UnitDecl                                                     L2
              | ANNOT+ UnitDecl                                                     L2
              | (Annot &ANNOT)* ANNOT UnitDecl                                      L2
UnitDecl      = ~UnitLocal                                                          L2
              | ~Import                                                             L2
              | ~Struct                                                             L2
              | ~TypeDecl                                                           L2
              | ~Interface                                                          L10
              | ~Law                                                                L15
              | ~Function                                                           L1
              | ~Method                                                             L2
              | ~IndexedDef                                                         L6
              | ~Push                                                               L1
              | ~UnitBinding                                                        L1
              | ~Signature                                                          L7
              | ~ExprStmt                                                           L1
UnitLocal     = 'local' UnitDecl                                                    L2
UnitBinding   = Name ':' Type '=' Expr ';'                                          L1
              | '(' nest(Target (',' Target)+ ','?) ')' (':' Type)? '=' !'=' Expr ';' L2
              | '{' nest(UnitRecField % ',' ','?) '}' (':' Type)? '=' !'=' Expr ';' L2
              | Target % ',' '=' !'=' Expr ';'                                      L1
UnitRecField  = Name ':' Target | Name                                              L2
# Note: `Target = Name | WILD` is retained unchanged for `TupleParam` and `UnitBinding`.

# --- 2. Block items: NO `local`; bare = local, leading `.` = exposed ---
Item          = !(Annot ';') Annotated                                              L2
              | UnitAnnot                                                           L7
              | Decl                                                                L1
Annotated     = Annot+ Decl                                                         L2
              | ANNOT+ Decl                                                         L2
              | (Annot &ANNOT)* ANNOT Decl                                          L2
Decl          = ~RetiredLocal                                                       L2  # diagnostic recovery -> E_RETIRED_LOCAL_BINDING
              | ~Initial                                                            L6
              | ~Import                                                             L2
              | ~Struct                                                             L2
              | ~TypeDecl                                                           L2
              | ~Interface                                                          L10
              | ~Law                                                                L15
              | ~Return                                                             L1
              | ~Emit                                                               L4
              | ~While                                                              L6
              | ~Until                                                              L6
              | ~Break                                                              L6
              | ~Function                                                           L1
              | ~Method                                                             L2
              | ~IndexedDef                                                         L6
              | ~Push                                                               L1
              | ~Binding                                                            L1
              | ~Signature                                                          L7
              | ~IfStmt                                                             L1
              | ~ExprStmt                                                           L1
RetiredLocal  = 'local' Decl                                                        L2  # always emits E_RETIRED_LOCAL_BINDING

# --- 3. Loop `initial` with opt-in `.` exposure ---
Initial       = 'initial' InitTarget '=' Expr Carry? ';'                            L6
InitTarget    = '.'? Name ':' Type                                                  L6
              | '.'? Name ('[' nest(IndexKey) ']')+                                 L6
              | InitBindElem % ','                                                  L6
InitBindElem  = '.'? Name                                                           L6

# --- 4. Block bindings, destructuring, ack-push, and indexed defs with leading `.` ---
IndexedDef    = '.'? Name ('[' nest(IndexKey) ']')+ '=' Expr Boundary? ';'          L6
AckPush       = '.'? Name '=' PushTarget ('[' nest(Expr) ']')* '<-' Expr ';'        L7
Binding       = ~TypedBinding                                                       L1
              | ~RecordDestructBind                                                 L2
              | ~TupleDestructBind                                                  L2
              | ~PlainBinding                                                       L1
TypedBinding  = '.'? Name ':' Type '=' Expr ';'                                     L1
TupleDestructBind  = '.'? '(' nest(BindTarget (',' BindTarget)+ ','?) ')' (':' Type)? '=' !'=' Expr ';'   L2
RecordDestructBind = '.'? '{' nest(RecBindField % ',' ','?) '}' (':' Type)? '=' !'=' Expr ';'             L2
PlainBinding  = BindTarget % ',' '=' !'=' Expr ';'                                  L1
SingleBind    = '.'? Name ':' Type '=' !'=' Expr                                    L1
              | '.'? '(' nest(BindTarget (',' BindTarget)+ ','?) ')' (':' Type)? '=' !'=' Expr            L2
              | '.'? '{' nest(RecBindField % ',' ','?) '}' (':' Type)? '=' !'=' Expr                      L2
              | BindTarget % ',' '=' !'=' Expr                                      L1
BindTarget    = '.' Name | Name | WILD                                              L1
RecBindField  = Name ':' BindTarget                                                 L2
              | '.'? Name                                                           L2

# --- 5. Brace-less expression-`if` (`if cond then expr1 else expr2`) + `AnnotEnd` ---
# `then` is a position-sensitive word (design/02-01 §3.3), not a globally reserved keyword.
AnnotEnd      = ')' | ']' | '}' | ',' | ';' | 'then' | 'else' | '{' | END           L7
If            = ~IfThenElse                                                         L1
              | ~IfBlock                                                            L1
IfThenElse    = 'if' head(Expr12) 'then' IfExprArm ('else' 'if' head(Expr12) 'then' IfExprArm)* 'else' IfExprArm  L1
IfExprArm     = !(&('{' (Item | SingleBind))) Or                                    L1
IfBlock       = 'if' head(Expr12) Block ('else' 'if' head(Expr12) Block)* 'else' Block  L1
```

### 1.5 PEG Disambiguation & `O(1)` Lookahead Proofs (Normative)

Every potential syntactic interaction introduced by leading `.` and
destructuring LHS forms is resolved unambiguously in `O(1)` per token (using
the parser's precomputed bracket-match jump table `find_matching_paren`):

1. **Leading `.` vs. Member Access (`Postfix '.' Name`) and Float Literals:**
   - Float literals (`design/02-01 §4(4)`) strictly require a leading ASCII
     digit (`0.5`; `.5` is never a float token).
   - Multi-dot operators (`...`, `..<`, `..=`, `..`) have longest-match
     priority in `lexical.peg` over single `.`.
   - `MemberSuffix = '.' Name` is valid **only** immediately following a
     completed `Primary` inside an expression. At statement start (after `{`
     or `;`), no preceding `Primary` exists, so `'.' Name`, `'.' '('`, and
     `'.' '{'` unambiguously initiate a dot-exposed binding.
   - If a semicolon is omitted before `.x = 1;` after an expression `f()`, the
     expression parser consumes `f().x`, then encounters unexpected `=` (not
     `==`), and emits a targeted syntax repair suggesting either inserting `;`
     before `.x = 1;` or replacing `=` with `==`.
2. **Record Destructuring `{ a, b } = expr;` vs. Nested `Block` / `Display`:**
   - At statement start inside `Block`, when `peek() == TokenKind::LBrace`:
     jump in `O(1)` to `close = find_matching_paren(pos)`. If
     `peek_at(close + 1) == TokenKind::Eq` (or `Colon` followed by a type and
     `Eq`), the statement **MUST** parse as `RecordDestructBind`; otherwise it
     parses as `ExprStmt` / tail `Block` or `Display`.
   - When `peek() == TokenKind::Dot && peek_at(1) == TokenKind::LBrace`,
     `'.' '{'` **ALWAYS** parses as `RecordDestructBind` (whole-record
     dot-exposed destructuring `.{ a, b } = expr;`).
3. **Tuple Destructuring `(a, b) = expr;` / `(.a, .b) = expr;` vs. `TupleExpr` / `Group`:**
   - When `peek() == TokenKind::LParen`, jump in `O(1)` to
     `close = find_matching_paren(pos)`. If `peek_at(close + 1)` is `Eq` (or
     `Colon`, type, `Eq`), parse as `TupleDestructBind`; otherwise parse as an
     expression (`TupleExpr` / `Group` / `OpFunction`).
   - When `peek() == TokenKind::Dot && peek_at(1) == TokenKind::LParen`,
     `'.' '('` **ALWAYS** parses as `TupleDestructBind` (`.(a, b) = expr;`).
4. **Expression-Position Brace Classification (`looks_like_block_in_expr`):**
   - Because `looks_like_block_in_expr` (`crates/zed-syntax/src/parser/display.rs`)
     jumps over nested `(...)`, `[...]`, and `{...}` in `O(1)` and returns
     `true` on any depth-0 `;`, `=`, or `<-`:
     - `{ .x = 1 }` hits depth-0 `=` → `Block` (Form 2 `{ x: 1 }`).
     - `{ .x: int = 1 }` hits depth-0 `=` → `Block` (Form 2 `{ x: int }`).
     - `{ x: 1 }` has no depth-0 `=` or `;` → `Display` (record literal `{ x: 1 }`).
     - `{ .{ a, b } = r }` skips `{ a, b }`, hits depth-0 `=` → `Block` (Form 2).
     - `{ (.a, b) = p }` skips `(.a, b)`, hits depth-0 `=` → `Block` (Form 2).
     - `{ a, b }` has no depth-0 `=` or `;` → `Display` (set literal `{ a, b }`).
   - Total parsing complexity remains strictly `O(N)` with `O(1)` stack depth
     via precomputed jumps.

### 1.6 Brace-Less Expression-`if` (`if cond then expr1 else expr2`) (Normative)

In addition to braced block-form conditionals (`if cond { ... } else { ... }`),
whenever both branches are single expressions, an `if` expression **MAY** be
written without braces using the position-sensitive word `then`:

<pre><code><i>// Equivalent single-expression forms (both valid; brace-less is cleaner for expression-ifs):</i>
sign_a = <b>if</b> x &lt; 0 <b>then</b> -1 <b>else</b> <b>if</b> x &gt; 0 <b>then</b> 1 <b>else</b> 0;

sign_b = <b>if</b> x &lt; 0 { -1 } <b>else</b> <b>if</b> x &gt; 0 { 1 } <b>else</b> { 0 };</code></pre>

Normative rules:

1. **Position-sensitive `then`:** `then` is recognized solely directly after
   `'if' head(Expr12)` (and in `AnnotEnd`); it remains an ordinary identifier
   and method/field name everywhere else (e.g. `outer.then(inner)`).
2. **Strict branch-form symmetry (`E_MIXED_IF_BRANCH_FORM`):** Within any `if`
   expression or `else if` chain, either **all** branches are braced `Block`s
   (`IfStyle::Block`), or **all** branches are single non-block `Or`
   expressions (`IfStyle::ThenElse`). Every mixed form — `if c then e1 else { ... }`,
   `if c { e1 } else e2`, `if c then { x = 1; x } else e2`,
   `if c1 then e1 else if c2 { ... } else { ... }`, or
   `if c1 { ... } else if c2 then e2 else e3` — **MUST** fail closed with
   `E_MIXED_IF_BRANCH_FORM` and verified repairs offering both-expression or
   both-block syntax. Display expressions (`{ a: 1 }`, `{}`) are valid inside
   `IfExprArm` because they are expressions rather than statement `Block`s.
3. **Mandatory `else` (`E_IF_THEN_MISSING_ELSE`):** Expression-form `if` always
   produces a value and **MUST** have an `else` branch. Writing `if c then e1;`
   without `else` fails closed with `E_IF_THEN_MISSING_ELSE` (offering either
   adding `else <expr>` or switching to one-armed block form `if c { ... };`).
4. **`Or`-level branch precedence:** Each `IfExprArm` parses at `Or` (below
   `ElseTail`), so `if c then a + b else c + d`, nested
   `if c1 then if c2 then a else b else c`, and outer fallback
   `if c then f() else g() else #err -> 0` parse unambiguously without stealing
   `else`. Error fallbacks inside a branch are written parenthesized:
   `if c then (f() else #err -> 0) else 1`.
5. **Identical semantics & AST style preservation:** `if c then e1 else e2`
   has identical type-checking, narrowing, dead-branch exclusion, union return
   typing ($`\bigcup_i T_i`$), `W_UNUSED_VALUE`, and ZIR/kernel lowering semantics
   to `if c { e1 } else { e2 }`. `Expr::If` records `style: IfStyle`
   (`Block` vs `ThenElse`) so `zedc --format` preserves the author's chosen
   valid form idempotently (`format(parse(format(src))) == format(src)`).

---

> **Continued in:** [Part 2 (§2–§3)](./05-default-local-and-dot-exposed-blocks-part2.md) · [Part 3 (§4–§5)](./05-default-local-and-dot-exposed-blocks-part3.md)
