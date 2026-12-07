# 5b. Default-Local Bindings, Dot-Exposed Block Fields, and Single-Mutation Loop Soundness

[Specification Index](../README.md) › [Part III: Core Calculus & Operational Semantics](./README.md) › Default-Local Bindings & Dot-Exposed Blocks

This chapter specifies Zed's post-bootstrap block-binding syntax and static
control-flow semantics (`R9-04`):

1. **Default-local bare assignments** (`x = expr;`) versus **dot-exposed
   block-field assignments** (`.x = expr;`), replacing block-level `local`
   clutter with an explicit opt-in exposure marker.
2. **Unified four-form block rules** (`Form 0`–`Form 3`) under default-local
   polarity, including the explicit **outer-scope state-update (`x' = f(x);`)
   exception** permitting loop next-state mutations inside bare-return blocks.
3. **Automatic loop state carry-forward (`0` or `1` writes per reachable branch),
   path-sensitive single-mutation enforcement (`E_DUPLICATE_NEXT_STATE_ASSIGN`),
   and redundant self-assignment warning (`W_REDUNDANT_SELF_NEXT_ASSIGN`)** via
   a finite three-point control-flow lattice integrated with `R6-00b`
   dead-branch exclusion: any loop variable not assigned on a reachable branch
   implicitly carries forward (`x' = x`), outer-scope `x'` mutations NEVER
   participate in `if`/`match` branch-field-set agreement, and writing an
   explicit no-op `x' = x;` emits `W_REDUNDANT_SELF_NEXT_ASSIGN`.
4. **Nested `if..else` tree branch-shape trichotomy, `.x` lifting, exact
   exposed-field-set agreement, and Form 3 union-of-return-types typing**
   ($\bigcup_{i=1}^k T_i$, `E_BRANCH_SHAPE_MISMATCH`,
   `E_BRANCH_EXPOSED_MISMATCH`), grounded in a live audit of
   `crates/zed-check/`.
5. **Unused computed-value warning (`W_UNUSED_VALUE`)** whenever a computed
   binding or value-producing expression has **zero downstream consumers**
   (conditional use on at least one reachable branch counts as a use), catching
   both forgotten leading `.` prefixes and dead computations.
6. **Brace-less expression-`if` syntax (`if cond then expr1 else expr2`)**
   alongside braced block-`if` (`if cond { ... } else { ... }`), with strict
   branch-form symmetry (either both branches are blocks or both are single
   expressions — never mixed; `if cond { expr1 } else { expr2 }` remains valid).
7. **End-to-end compiler, formatter, migration, and verification blueprint**
   for `R9-04/dot-assign-compiler` and `R9-04/dot-assign-migrate-tree`.

> **Normative Status:** Upon ratification and activation in `R9-04`, this
> chapter amends the block-binding surface syntax and diagnostic contracts of
> [Part II.2 — Surface Grammar & Desugaring](../02-lexical-and-syntax/02-grammar-and-surface.md),
> [Part II.3 — Canonical Formatting](../02-lexical-and-syntax/03-canonical-formatting.md),
> [Part III.2 §2.1 — Blocks, Exposed Bindings, and `return`](./02-values-and-equality.md#blocks-exposed-bindings-local-masking-and-return),
> and [Part III.4 §4.1–§4.4 — Generations and Loops](./04-generations-and-recursion.md).
> The live grammar file `zed/grammar/syntax.peg` remains untouched until
> `R9-04/dot-assign-compiler` flips the Rust and self-hosted parsers together.

---

## 1. Default-Local Bare Assignments vs. Dot-Exposed Block-Field Assignments

### 1.1 Motivation and Empirical Signal (Informative)

Under the bootstrap syntax, every bare binding inside a block (`x = expr;`)
exported a field on the enclosing block's Form 2 record unless masked with
`local x = expr;`. Because the vast majority of bindings inside functions,
loops, and expressions are private intermediate helpers, large pure-Zed
modules — such as `zed/lib/crypto/*.zed`, `zed/lib/formats/*.zed`,
`zed/lib/dataframe/*.zed`, `zed/backend/*.zed`, and `zed/compiler/*.zed` —
accumulated thousands of repetitive `local ` prefixes (roughly 89% of all
`local` occurrences across `zed/` are block-local helpers, while unit-top-level
private declarations and private struct fields account for the remainder).

Inverting the default inside blocks aligns syntactic weight with programmer
intent:

- **Common case (private block-local helper):** bare `x = expr;` — zero prefix.
- **Explicit case (block record/morphism output field):** leading-dot
  `.x = expr;` — visually mirrors the field projection `res.x` that callers
  will read from the enclosing block's result.

```zed
// Form 3 bare-return function: zero `local` clutter
hypot_scaled(x: f64, y: f64) -> f64 {
    ax = abs(x);
    ay = abs(y);
    hi = max(ax, ay);
    lo = min(ax, ay);
    if hi == 0.0 { 0.0 } else {
        r = lo / hi;
        hi * sqrt(1.0 + r * r)
    }
}

// Form 2 exposed-record conditional: `.field` visibly marks exported fields
stats = if xs.len() > 0 {
    n = xs.len();              // block-local helper (private)
    s = xs >< (+);             // block-local helper (private)
    .count = n;                // exposed field -> stats.count
    .mean = s / n;             // exposed field -> stats.mean
} else {
    .count = 0;                // exposed field -> stats.count
    .mean = 0.0;               // exposed field -> stats.mean
};
```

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
   - Putting `.` on a next-state update (`.x' = f(x);`) when `x` has an
     `initial` declaration **MUST** be rejected (`E_DOT_ON_STATE_UPDATE`) with
     repair moving `.` onto `initial .x = ...;` (or stripping `.`). Only a
     top-level sentinel-free `until` loop variable with no `initial x`
     declaration **MAY** declare exposure via top-level `.x' = expr;`;
     `.x' = expr;` inside nested `if`/`match`/sub-blocks is unconditionally
     rejected (`E_DOT_ON_STATE_UPDATE`).

5. **Lexical visibility, same-block reading, and shadowing:**
   - Executing `.x = expr;` binds the un-dotted symbol `x` in the enclosing
     block's lexical environment AND inserts `x` into the block's exposed
     field set `Exposed(B)`. Every expression inside `B` (ordered by data
     dependency) reads `x` as an ordinary binding.
   - Defining the same name twice in the same block scope — whether
     `x = 1; x = 2;`, `.x = 1; .x = 2;`, `x = 1; .x = 2;`, or `.x = 1; x = 2;`
     — **MUST** be rejected as a duplicate definition (`E_DUPLICATE_DEF` in
     `zed-resolve`).
   - An inner nested block `B_inner` **MAY** shadow an outer binding `x` with
     its own bare local `x = e2;` (or its own Form 2 record field `.x = e2;`
     bound to a local `r = { .x = e2; };`) without altering the outer block's
     binding `x` or the outer block's exposed field set.
   - Unused-binding analysis (`zed-resolve`, Invariant 18) **MUST** treat
     dot-exposed bindings `.x = expr;` as externally consumed (never emitting
     `W_UNUSED_BINDING`), while continuing to report unused bare local
     bindings `y = expr;`.

### 1.3 Scope Boundary & Exact Retirement of the `local` Keyword

**Normative.** The `local` keyword is **completely retired inside all blocks
and loop bodies** (`BlockItem`, `SingleBind`, `Loop`, `For`, `If`, `Match`,
and braced function/method/lambda bodies).

| Syntactic Position | Legacy Syntax | Post-`R9-04` Normative Syntax | Legacy `local` Status |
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

### 1.4 Exact PEG Grammar Delta (`zed/grammar/syntax.peg`)

**Normative.** `R9-04/dot-assign-compiler` **SHALL** apply the following exact
grammar changes to `zed/grammar/syntax.peg` (zero changes required in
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

### 1.6 Brace-Less Expression-`if` (`if cond then expr1 else expr2`) (Normative)

In addition to braced block-form conditionals (`if cond { ... } else { ... }`),
whenever both branches are single expressions, an `if` expression **MAY** be
written without braces using the position-sensitive word `then`:

```zed
// Equivalent single-expression forms (both valid; brace-less is cleaner for expression-ifs):
sign_a = if x < 0 then -1 else if x > 0 then 1 else 0;
sign_b = if x < 0 { -1 } else if x > 0 { 1 } else { 0 };
```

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
   typing ($\bigcup_i T_i$), `W_UNUSED_VALUE`, and ZIR/kernel lowering semantics
   to `if c { e1 } else { e2 }`. `Expr::If` records `style: IfStyle`
   (`Block` vs `ThenElse`) so `zedc --format` preserves the author's chosen
   valid form idempotently (`format(parse(format(src))) == format(src)`).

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

---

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

```zed
// (a) Form 3 bare-return `loop`: `initial acc` is loop-local, `acc' = ...` updates it,
//     and the bare final expression `acc` is the loop's return value (no `.acc` field!).
sum_positive(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    acc' = if v > 0 { acc + v } else { acc };
    acc
};

// (b) Form 3 bare-return `if..else` inside a `loop` updating outer `acc'` on one branch only
//     (automatic carry-forward: unwritten `acc'` on `else` implicitly carries `acc' = acc`!):
step_sum(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    bonus = if v > 10 {
        acc' = acc + v;        // outer-scope state update permitted in Form 3!
        v - 10                 // bare final return value for `bonus`
    } else {
        0                      // `acc` carries forward automatically — no `acc' = acc;` needed!
    };
    acc + bonus
};

// (c) Form 2 exposed-record `if..else` inside a `loop` updating outer `total'` on one branch only:
run_trace(xs: [int]) -> { total: int, last_tag: int } = loop i {
    initial .total = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    step = if v >= 0 {
        total' = total + v;    // outer-scope `total'` is NOT an exposed field of `step`
        .tag = 1;
    } else {
        .tag = -1;             // `total` carries forward automatically; only `.tag` must match!
    };
    .last_tag = step.tag;
};

// (d) Form 0 `match` inside a `loop` updating different subsets of loop variables per arm:
//     outer-scope `x'` mutations do NOT need to match across arms; unwritten vars carry forward!
//     #badZip -> { err' = 1; i' = i + 1; },            // `p` and `recs` carry forward implicitly
//     #encryptedArchive -> { err' = 2; i' = i + 1; },  // writing `p' = p;` triggers W_REDUNDANT_SELF_NEXT_ASSIGN
```

4. **Mixed multi-target bindings with `x'`:** In `tmp, x' = next_pair(x);`,
   `tmp` is a bare local binding and `x'` is an outer-state update — valid in
   Form 0, Form 2, and Form 3. In `.out, x' = next_pair(x);`, `.out` is an
   exposed field and `x'` is an outer-state update — valid in Form 2, and
   rejected in Form 3 solely because of `.out` (`E_BLOCK_BARE_WITH_EXPOSED`).
5. **Lowering parity requirement (audit finding from `crates/zed-check/`):**
   In the pre-`R9-04` compiler baseline, `TreeDepCache` (`crates/zed-check/src/elab/lower_gen_branch/deps.rs`)
   only traverses `Stmt::Expr(e)` and `tail`, skipping `Stmt::Bind { value, .. }`.
   Because pattern **(b)** above (`bonus = if v > 10 { acc' = ...; ... } else { acc' = ...; ... };`)
   is normatively valid, `R9-04/dot-assign-compiler` **MUST** extend BOTH ZIR
   lowering (`lower_gen_branch` / `deps.rs`) and `zed-kernel` lowering
   (`gen_loop_tree.rs`) so primed updates inside the RHS of local/exposed
   bindings, `return` expressions, and nested Form 2/Form 3 blocks evaluate
   identically across all 4 differential tiers (`zed-kernel`, Pre-PE JIT,
   Post-PE JIT, stripped AOT ELF).

---

## 3. Path-Sensitive Single-Mutation-Per-Loop-Iteration Enforcement

### 3.1 Soundness Requirement and Audit Finding

In Zed's generation calculus (`design/03-04 §4.1`), a generation variable `x`
is a pure function `Gen -> T`. Each loop step `t` defines at most one next
value `x'(t)` from committed earlier frames `<= t - 1`.

**Audit finding on the pre-`R9-04` baseline:** `analyze_must_assign` in
`crates/zed-check/src/gen/must_assign.rs` proves only the **lower bound**
(`>= 1` writes on every non-breaking path unless `with carryForward`, raising
`E_GEN_UNUPDATED_RECURRENCE`). Its sequential merge
(`merged.definitely_updated.extend(item.definitely_updated)` at line 302)
silently accepts multiple writes along one path, and `lower_gen_branch.rs:163`
silently overwrites `st.cur_val = val`.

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
   - Exclude every arm `B_i` marked statically dead in `R6-00b`'s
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
     boundary remains forbidden (`E_GEN_PRIMED_ESCAPE` / lexical scope error),
     so closures never hide outer `x'` writes.

### 3.3 Concrete Counterexamples and Acceptance Matrix

| # | Pattern Inside `loop` (for `initial x = 0;`) | Lattice Result on `x` | Static Outcome |
|---|---|---|---|
| 1 | `x' = f(x); x' = g(x);` | `WrittenOnce ⊕ WrittenOnce = Conflict(Sequential)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 2 | `if c { x' = a; }; x' = b;` (`c` runtime `bool`) | `(WrittenOnce ⊔ Unwritten) ⊕ WrittenOnce = Conflict(BranchThenAfter)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 3 | `if c { x' = a; } else { x' = b; }; x' = d;` | `(WrittenOnce ⊔ WrittenOnce) ⊕ WrittenOnce = Conflict(BranchThenAfter)` | **Reject** `E_DUPLICATE_NEXT_STATE_ASSIGN` |
| 4 | `if c { x' = a; } else { x' = b; };` | `WrittenOnce ⊔ WrittenOnce = WrittenOnce` | **Accept** |
| 5 | `match k { 0 -> { x' = a; }, 1 -> { x' = b; }, _ -> { x' = c; } };` | `WrittenOnce ⊔ WrittenOnce ⊔ WrittenOnce = WrittenOnce` | **Accept** |
| 6 | `if false { x' = a; }; x' = b;` (`IfConditionPruned` in `D`) | `Unwritten ⊕ WrittenOnce = WrittenOnce` | **Accept** (`R6-00b` dead branch excluded) |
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
       loop-local `initial acc = x;` returning `acc` (Form 3), and commit once
       in the outer loop (`x' = loop j { initial acc = x; ...; acc };`).
- **Structured `DiagDoc` (`W_REDUNDANT_SELF_NEXT_ASSIGN`):**
  - **Code:** `W_REDUNDANT_SELF_NEXT_ASSIGN` (`Severity::Warning`; error under `--deny-warnings`)
  - **Primary label** (on `x' = x;` span):
    ``redundant self-assignment `x' = x` has no effect; loop state variables carry forward automatically``
  - **Note:** ``any loop variable not assigned on a reachable branch implicitly carries forward its prior-iteration value; branch field-set equality applies only to dot-exposed `.field` bindings``
  - **Verified closed repair (`RepairSafety::BehaviorPreserving`):**
    delete the `x' = x;` statement.

---

## 4. Nested `if..else` Tree Trichotomy, `.x` Lifting, and Union-of-Return-Types Typing

### 4.1 Live Audit of `crates/zed-check/` (Pre-`R9-04` Baseline)

Auditing `crates/zed-check/src/infer_ctrl.rs`,
`crates/zed-check/src/block_check.rs`,
`crates/zed-check/src/block_check/{analyze,branches,diags,post,prepass}.rs`,
`crates/zed-check/src/elab/block_elab.rs`, and
`crates/zed-check/src/elab/block_elab/block_norm.rs` confirms:

**Already implemented and sound across deep nested `if..else` trees:**
- **Inductive set-theoretic union $\bigcup_{i=1}^k T_i$ of Form 3 leaf return
  types & diverging-arm `never` synthesis (`infer_ctrl.rs:57-61, 263-291, 359-419`,
  `analyze.rs:49-52, 122-126, 137`):** `finish_if_else` computes
  `env.arena.union([then_ty, else_ty, cond_atoms])` bottom-up, replacing any
  statically pruned branch (`then_unreachable` / `else_unreachable`) with
  `env.arena.never` (the identity of set-theoretic union). For Form 0, Form 1,
  and Form 3 blocks, direct `Stmt::Return(_) | Stmt::Break` (`infer_ctrl.rs:57-61`)
  and transitively diverging children (`block_always_diverges`,
  `branches.rs:27-46`) ALREADY synthesize `env.arena.never` (`analyze.rs:122-126, 137`)
  and record the block in `diverging_exprs`. Because `else if` desugars to
  nested `Expr::If` and wrapper blocks propagate `bare_ty`, deep `if..else`
  trees automatically flatten to the exact associative union
  $\bigcup_{i=1}^k T_i$ of all reachable non-diverging leaf return types, while
  `finish_if_cond` (`L361`) and `finish_if_then` (`L414`) propagate `CheckMode`
  down to every leaf.
- **Three-form branch trichotomy & uniform-branch validation
  (`branches.rs:49-160`, `block_check.rs:45-93`):** `check_if_uniform_branches`,
  `check_match_uniform_branches`, and staged `finalize_staged_if_uniform` skip
  statically dead arms (`DeadBranchTable` / `GuardSelect`) and diverging arms
  (`diverging_exprs`), project every arm onto the exact 3-element
  `BranchShape::{Empty, ExposedRecord, BareExpr}` trichotomy, reject any
  cross-form mixing (`E_BRANCH_SHAPE_MISMATCH`), and enforce exact sorted
  `Vec<SymId>` field-set equality across Form 2 arms.
- **One-armed `if` enforcement (`branches.rs:60-70`):** Already rejects any
  one-armed `if` whose reachable non-diverging `then` branch has
  `BranchShape != Empty` (so one-armed `if c { expr }` and one-armed
  `if c { .x = 1; }` both fail closed; only effect-only one-armed `if` is
  accepted).
- **Bottom-up lifting of both Form 2 (`ExposedRecord`) and Form 1 (`Empty`)
  (`analyze.rs:138-149, 206-209, 366-369`):** `classify_bare_or_collapsed_block`
  lifts `BlockForm::ExposedRecord(fields)` from a child `Expr::If`,
  `Expr::Match`, or `Expr::Block` directly onto its enclosing wrapper block,
  and `is_statement_only_expr` preserves `BlockForm::Empty` through wrapper
  blocks when the child conditional is effect-only.
- **Canonical Form 2 synthesis (`analyze.rs:159-186`, `block_elab.rs:186-214`):**
  Synthesizes closed records in canonical ASCII-sorted field order and joins
  Form 2 branch types as the set-theoretic union
  `{ a: T1, b: U1 } | { a: T2, b: U2 }` so per-field types equal the union
  across branches while cross-field correlations survive occurrence narrowing.

**Seven concrete edge cases that `R9-04/dot-assign-compiler` MUST reinforce:**
1. **Transparent unwrapping of `Expr::Group` and `Expr::Annotated` across all
   three shape-lookup points (`analyze.rs:138-149`, `analyze.rs:366-369`,
   `block_check.rs:248-253`):** Currently, `classify_bare_or_collapsed_block`
   only checks bare `Expr::If | Expr::Match | Expr::Block`, and neither
   `is_statement_only_expr` nor `BlockTable::expr_branch_form` unwraps
   `Expr::Group` / `Expr::Annotated`. Wrapping a Form 1 effect-only or Form 2
   exposed-record conditional in parentheses or an annotation
   (`(@checked if c { .a = 1; } else { .a = 2; })` or
   `(if c { m.stdout <- "a"; } else { m.stdout <- "b"; })`) silently downgrades
   the branch to `BlockForm::BareExpr`, triggering a spurious
   `E_BRANCH_SHAPE_MISMATCH`. All three functions **MUST** strip `Expr::Group`
   and `Expr::Annotated` wrappers iteratively.
2. **Direct `Stmt::Decl(Decl::Annotated { decl: Decl::Bind | Decl::IndexedDef })`
   scanning (`analyze.rs:275`):** Currently `scan_stmt` ignores `Stmt::Decl(_)`.
   An annotated dot-exposed binding inside a block (`@checked .x = f(a);`)
   **MUST** unwrap `Decl::Annotated` and record its dot-exposed targets in
   `scan.exposed` (matching `prepass.rs:458-472`).
3. **`Stmt::IndexedDef` exposure flag (`analyze.rs:246-249`):** Currently
   `Stmt::IndexedDef` unconditionally pushes into `scan.exposed`. Under
   default-local polarity, `Stmt::IndexedDef` **MUST** carry `exposed: bool` so
   `dp[i in 0..<n] = ...;` is block-local and `.dp[i in 0..<n] = ...;` is
   exposed.
4. **Recursive leaf span collection for `E_BRANCH_EXPOSED_MISMATCH` repairs
   (`branches.rs:202-223`):** Currently `collect_direct_binding_spans` inspects
   only direct `Stmt::Bind` children at depth 1, failing to collect extra
   exposed binding spans inside nested `if..else` / `else if` / `match` leaves.
   Under `R9-04`, span collection **MUST** traverse collapsed Form 2 sub-trees
   iteratively so verified strip-`.` repairs work at arbitrary nesting depth.
5. **Dedicated `E_BRANCH_EXPOSED_MISMATCH` diagnostic (including one-armed `if`
   with `.x`, `branches.rs:60-70`):** Rename/upgrade
   `E_BRANCH_BINDING_MISMATCH` → `E_BRANCH_EXPOSED_MISMATCH`, and emit
   `E_BRANCH_EXPOSED_MISMATCH` whenever reachable paths of an `if`/`else` tree,
   `else if` chain, `match`, or one-armed `if c { .x = 1; }` disagree on their
   exposed `.x` field set (explicitly explaining for one-armed `if` that the
   omitted `else` exposes `{}` whereas `then` exposes `{x}`).
6. **Mixed direct `.x` + nested Form 2 `if..else` in the same block:**
   Normatively clarify and enforce that a block containing direct `.a = 1;`
   *and* a bare nested Form 2 conditional `if c { .b = 2; } else { .b = 3; }`
   is **NOT** merged implicitly — it is rejected with
   `E_BLOCK_BARE_WITH_EXPOSED`, with a clear note explaining either to bind the
   inner conditional locally (`inner = if c { .b = 2; } else { .b = 3; }; .b = inner.b;`)
   or to set `.a` and `.b` in every leaf branch.
7. **Diverging Form 2 block return type & `diverging_exprs` union guard
   (`analyze.rs:65-67`, `infer_ctrl.rs:270-290`):** While Form 0/1/3 diverging
   blocks (`break;` / `return`) already synthesize `env.arena.never`
   (`analyze.rs:122-126, 137`), a diverging Form 2 block (e.g., `.x = 1; break;`)
   currently returns the synthesized record `{ x: T }` at `analyze.rs:65-67`,
   and `finish_if_else` (`infer_ctrl.rs:270-290`) only replaces statically
   unreachable arms with `never`. In `R9-04/dot-assign-compiler`,
   `finish_uniform_block` **MUST** return `env.arena.never` whenever
   `block_diverges == true` (even when `scan.exposed` is non-empty), and
   `finish_if_else` **MUST** also map any arm in `env.blocks.diverging_exprs`
   to `env.arena.never` (preserving only its failure atoms) so diverging leaves
   can never pollute $\bigcup_{i=1}^k T_i$.

### 4.2 Exact Three-Form Branch-Shape Trichotomy & Union-Typing Law

**Normative.** Across every reachable, non-diverging leaf block
$B_1, \dots, B_k$ of a nested `if..else` tree (including `else if` chains and
arbitrary nesting depth) — or a `match` expression — the compiler **MUST**
enforce the following exact **three-form branch-shape trichotomy** (corresponding
1-to-1 to `BranchShape::{Empty, ExposedRecord, BareExpr}`):

| Branch-Tree Form | `BranchShape` (Block Form Mapping) | Requirement on ALL Reachable Non-Diverging Leaf Blocks $B_1, \dots, B_k$ | One-Armed `if c { B }` Allowed? | Overall Type of the `if`-Tree |
|---|---|---|---|---|
| **Branch Form 1** (Effect-only) | `Empty` (Block Form 0) | Every $B_i$ has **zero** `.x` exposed bindings and **zero** bare return expressions (bare locals `y = ...;` and outer-scope `x' = ...;` permitted; must carry `writesExternal` or loop/stream effect). | **YES** (ONLY form where one-armed `if` is valid) | Unassignable effect-only (`E_EMPTY_BLOCK_VALUE` in value position) |
| **Branch Form 2** (Dot-exposed `.x` record / morphism) | `ExposedRecord` (Block Form 2) | Every $B_i$ is Form 2 AND exposes the **EXACT SAME field set** $F_1 = F_2 = \dots = F_k = F \neq \emptyset$ (bare locals and outer-scope `x' = ...;` permitted in any subset of $B_i$ — outer-scope `x'` mutations are **NOT** part of $F_i$ and unwritten loop variables carry forward automatically). | **NO** — fails closed (`E_BRANCH_EXPOSED_MISMATCH`, implicit `else {}` exposes $\emptyset \neq F$) | Set-theoretic union of closed records $\bigcup_{i=1}^k \{ f: T_{i,f} \mid f \in F \}$ (each field `f` has projected type $\bigcup_{i=1}^k T_{i,f}$, preserving cross-field correlations) |
| **Branch Form 3** (Bare-expression return) | `BareExpr` (Block Forms 1 & 3) | If **ANY** reachable leaf block has a bare-expression return value, **ALL** reachable leaf blocks $B_1, \dots, B_k$ **MUST** have a bare-expression return value (zero `.x` exposed bindings; bare locals `y = ...;` and outer-scope `x' = f(x);` next-state mutations are explicitly permitted alongside the bare return expression!). | **NO** — fails closed (`E_BRANCH_SHAPE_MISMATCH`, implicit `else {}` returns no value) | **Set-theoretic union $\bigcup_{i=1}^k T_i$** of the return types $T_1, \dots, T_k$ of all reachable leaf blocks (plus any condition failure atoms; pruned `R6-00b` / diverging arms contribute `never`) |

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
       (Branch Form 3 — exact flattened set-theoretic union $\bigcup_{i=1}^k T_i$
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

#### Worked Deep-Nesting Examples (Form 2 `.x` Lifting & Form 3 $\bigcup_{i=1}^k T_i$ Union Typing)

```zed
// Example A — Branch Form 2: 3-level nested `if..else` lifting exact field set {a, b}
res = if c1 {
    scale = 2;                     // bare local at outer `then` — private!
    if c2 {
        tmp = scale + 1;           // bare local at inner `then` — private!
        .a = tmp;                  // exposed
        .b = tmp * 2;              // exposed
    } else {
        .a = scale * 3;            // exposed
        .b = 4;                    // exposed
    }
} else if c3 {
    .a = 5;                        // exposed
    .b = 6;                        // exposed
} else {
    .a = 7;                        // exposed
    .b = 8;                        // exposed
};
// Every reachable leaf exposes the exact set {a, b}.
// Inner `if c2` lifts Exposed({a, b}) -> outer `then` block lifts Exposed({a, b})
// -> outer `if c1` lifts Exposed({a, b}) directly into `res`!
// `res.a` and `res.b` are flat fields; `scale` and `tmp` are completely private.

// Example B — Branch Form 3: deep nested `if..else` returning union `int | Utf8String | bool`
//             with bare locals AND outer-scope `acc' = ...` mutation inside a leaf!
classify_step(xs: [int]) -> int | Utf8String | bool = loop i {
    initial acc = 0;
    while i < xs.len();
    v = xs[i] else #outOfBounds -> 0;
    out = if v < 0 {
        if v < -10 {
            acc' = acc - 1;        // outer-scope state update permitted in Form 3!
            "severe"               // leaf B_1 : Utf8String
        } else {
            false                  // leaf B_2 : bool (`acc` carries forward automatically!)
        }
    } else if v == 0 {
        true                       // leaf B_3 : bool (`acc` carries forward automatically!)
    } else {
        delta = v * 2;             // bare local permitted in Form 3!
        acc' = acc + delta;
        delta                      // leaf B_4 : int
    };
    // Type of `out` is the exact set-theoretic union `Utf8String | bool | int`!
    out
};
```

#### Deep Nested `if..else` Tree Verification Matrix (`R9-04/dot-assign-compiler`)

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
     (marked unreachable by `R6-00b` `DeadBranchTable`, e.g., `if false { x }`)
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
   - Self-hosted parity: `zed/compiler/{resolve,check}.zed` **MUST** emit the
     identical `W_UNUSED_VALUE` diagnostic and conditional-use semantics as
     Rust `zed-resolve` / `zed-check`.

---

## 5. Migration & Verification Blueprint (`R9-04`)

### 5.1 Rust Crate Implementation Checklist (`R9-04/dot-assign-compiler`)

| Crate | Exact Files / Components | Required Changes |
|---|---|---|
| `zed-grammar` | `zed/grammar/syntax.peg` | Apply exact PEG delta from Section 1.4 (`UnitItem`/`UnitDecl`/`UnitLocal` vs `BlockItem`/`RetiredLocal`, `.` targets on `Binding`, `SingleBind`, `IndexedDef`, `Initial`, tuple/record destructuring, and `IfThenElse`/`IfBlock` + `'then'` in `AnnotEnd`). |
| `zed-syntax` | `ast/{decl,expr,gen,gen_walk,gen_walk_expr}.rs`, `parser/{stmt,decl,expr_primary,display,display_lookahead,recover}.rs`, `format/{canon_decl,canon_items,decl,expr,gen}.rs` | Replace `local: bool` on `Stmt::Bind` / `Stmt::IndexedDef` / `Stmt::Push` ack-target with per-target `BindTarget::{LocalName, ExposedName, Wild}` + tuple/record destructuring AST nodes (`Stmt::DestructBind` or generalized `BindPattern`) + `exposed: bool` on `Stmt::IndexedDef` & `InitTarget`; add `style: IfStyle` (`Block`/`ThenElse`) on `Expr::If`, parse position-sensitive `if cond then expr1 else expr2` (and `else if ... then ...`) at `Or` branch precedence with fail-closed `E_MIXED_IF_BRANCH_FORM` & `E_IF_THEN_MISSING_ELSE`, and add `'then'` to `AnnotEnd`; parse `RetiredLocal` with `E_RETIRED_LOCAL_BINDING`; forbid top-level `.` with `E_TOP_LEVEL_DOT_BINDING`; update `analyze_loop_syntax` to track `exposed_gen_vars` and descend into nested `Expr::Loop` for outer-state conflict checks; update canonical formatter (`format_module`) so `format(parse(format(ast))) == format(ast)` emits bare `x = e;` for locals, `.x = e;` for exposed fields, `initial .x = e;` for exposed loop vars, canonical `name: name` → `name:` named-argument puns, and preserves `IfStyle::{Block, ThenElse}`. |
| `zed-resolve` | `walk.rs`, `walk_expr.rs`, `walk_gen.rs`, `walk_unused.rs`, `export_hash*.rs`, `imports.rs` | Bind both bare and dot-exposed targets under their un-dotted `SymId` in block scope; enforce `E_DUPLICATE_DEF` across bare/exposed collisions in the same block; exempt dot-exposed bindings from `W_UNUSED_BINDING` while warning on unused bare locals; keep `UnitLocal` and `StructField::Typed { local: true }` unit-encapsulation semantics unchanged. |
| `zed-diag` | Diagnostic catalog & repair helpers | Register `E_RETIRED_LOCAL_BINDING`, `E_TOP_LEVEL_DOT_BINDING`, `E_DOT_EXPOSED_UNBOUND_BLOCK`, `E_DOT_WILDCARD`, `E_REDUNDANT_DOT_EXPOSURE`, `E_EMPTY_DOT_EXPOSURE`, `E_LEADING_DOT_EXPR`, `E_DOT_ON_STATE_UPDATE`, `E_BLOCK_BARE_WITH_EXPOSED`, `E_BRANCH_EXPOSED_MISMATCH`, `E_DUPLICATE_NEXT_STATE_ASSIGN`, `E_MIXED_IF_BRANCH_FORM`, `E_IF_THEN_MISSING_ELSE`, and warnings `W_UNUSED_VALUE` & `W_REDUNDANT_SELF_NEXT_ASSIGN` with verified closed repair menus. |
| `zed-check` | `infer_ctrl.rs`, `block_check.rs`, `block_check/{analyze,branches,diags,post,prepass,unused_val}.rs`, `gen/{loop_check,must_assign,single_write}.rs`, `elab/block_elab.rs`, `elab/block_elab/block_norm.rs`, `elab/lower_gen_branch{,.rs,/deps.rs}`, `elab/kernel_bridge_flow/gen_loop_tree.rs` | Flip block polarity (`exposed` opt-in); reject any `.x` / `initial .x` inside a non-bindable / discarded statement-position block, `if`, `match`, `for`, `loop`, or `return`-diverging block with hard error `E_DOT_EXPOSED_UNBOUND_BLOCK`; close all 7 audit gaps from Section 4.1 (`Group`/`Annotated` unwrapping across `analyze.rs` & `block_check.rs::expr_branch_form`, `Stmt::Decl` annotated bindings, `Stmt::IndexedDef.exposed`, recursive leaf repair spans, `E_BRANCH_EXPOSED_MISMATCH` on one-armed `if`, `E_BLOCK_BARE_WITH_EXPOSED`, diverging Form 2 block `never` type); enforce the exact 3-form `if`-tree trichotomy & Form 3 $\bigcup_{i=1}^k T_i$ union typing; add iterative `O(V + E)` `W_UNUSED_VALUE` downstream-consumer warning pass (`block_check/unused_val.rs`: conditional use on any reachable branch counts as use, dead-branch-aware, warns on unused local bindings & discarded non-`Empty` expression statements, silent on `.x`, `_`, `_name`, and `Empty` effect statements); enable **universal automatic carry-forward** for all loop variables (`0` or `1` writes per reachable branch; unwritten vars implicitly carry `x' = x` in both ZIR and `zed-kernel` lowering, retiring per-branch must-assign failures; `x'` mutations excluded from `if`/`match` field-set agreement); add iterative 3-point single-mutation pass (`gen/single_write.rs`) integrated with `DeadBranchTable` emitting `E_DUPLICATE_NEXT_STATE_ASSIGN` AND `W_REDUNDANT_SELF_NEXT_ASSIGN` whenever `x' = x` (or `x' = (x)`) targets the same unshadowed loop-carried binding; extend `lower_gen_branch` and `gen_loop_tree` to lower `x' = ...` inside RHS of Form 2/Form 3 bindings cleanly. |
| `zed-zir` / `zed-kernel` / `zed-driver` | Differential oracle, ZIR & kernel lowering | Prove 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`) for Form 0–3 dot-exposed blocks, destructuring, Form 3 bare-return blocks with `x' = f(x)`, and deep nested `if..else` `.x` lifting. |

### 5.2 Self-Hosted Pure-Zed Compiler Checklist (`R9-04/dot-assign-compiler`)

The self-hosted pure-Zed compiler in `zed/compiler/` **MUST** implement the
identical specification before `R9-04/dot-assign-compiler` seals:

- `syntax.zed`: remove block-level `tok_kw_local()` acceptance (emit
  `E_RETIRED_LOCAL_BINDING`), parse leading-dot `.x`, `.a, .b`, `(.a, .b)`,
  `.(a, b)`, `.{ a, b }`, `{ .a, b }`, `initial .x`, `.a[i] = ...`, and
  position-sensitive brace-less `if cond then expr1 else expr2` (rejecting mixed
  forms `E_MIXED_IF_BRANCH_FORM` and missing `else` `E_IF_THEN_MISSING_ELSE`).
- `resolve.zed`: lexical binding of un-dotted names for `.x`, duplicate-def
  check across bare/exposed, unused-local exemption for `.x`.
- `check.zed`: four-form block classifier, `E_DOT_EXPOSED_UNBOUND_BLOCK`, `E_BLOCK_BARE_WITH_EXPOSED`,
  `E_BRANCH_EXPOSED_MISMATCH`, `Group`/`Annotated` lifting unwrapping, universal
  automatic loop carry-forward (`0` or `1` writes per branch), path-sensitive
  3-point lattice pass (`E_DUPLICATE_NEXT_STATE_ASSIGN`), `W_UNUSED_VALUE`, and
  `W_REDUNDANT_SELF_NEXT_ASSIGN`.
- `zir.zed` / `kernel.zed` / `stage.zed` / `driver.zed`: matching Form 2
  record emission and RHS-nested `x' = ...` lowering so stage-2 and stage-3
  self-hosted binaries remain byte-for-byte identical.

### 5.3 Canonical Formatter Rules (`zedc --format`)

**Normative.** `format_module` (`crates/zed-syntax/src/format/` and
`zed/compiler/syntax.zed`) **MUST** obey idempotence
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
7. Use a canonical wrap width of **110 columns** (fitting GitHub's 114-column
   Markdown viewport with 4 characters of leeway, updated across both Rust
   `crates/zed-syntax/src/format/` and pure-Zed `zed/compiler/` +
   `zed/bootstrap_full/compiler/format.zed`), and preserve valid `IfStyle`
   (`if cond then e1 else e2` vs `if cond { ... } else { ... }`).

### 5.4 Mechanical Tree Migration Rules (`R9-04/dot-assign-migrate-tree`)

Every `.zed` file across `zed/` (`corpus`, `prelude`, `compiler`, `rt`,
`tooling`, `backend`, `lib`, `apps`, `verify`), embedded code snippets inside
`docs/site/pages/*.json` and `docs/site/` test suites, and inline Rust test
fixtures is migrated by one exact semantics-preserving AST transform:

1. **Inside every block body (excluding unit top-level and `struct` fields):**
   - `local x = e;` → `x = e;` (and typed / multi-bind / indexed / nested decl forms).
   - Bare exposed `x = e;` (non-primed, non-wildcard, previously `local == false`) → `.x = e;`.
   - `local x' = e;` inside a `loop` → `x' = e;` (keeping `initial x = ...;` bare).
   - `initial x = e;` whose variable `x` was NOT in `local_hidden` → `initial .x = e;`.
   - `initial x = e;` whose variable `x` WAS in `local_hidden` → `initial x = e;` (bare).
   - **Remove redundant no-op `x' = x;` loop self-assignments** (such as `p' = p; recs' = recs;` in `libzed/src/vfs/zip_view.zed` and across `zed/` / `libzed/src/` / `docs/site/`) and redundant `with carryForward` suffixes so the entire migrated codebase compiles with **zero `W_REDUNDANT_SELF_NEXT_ASSIGN` warnings AND zero `W_UNUSED_VALUE` warnings**!
   - **Rewrite verbose same-name named arguments to idiomatic punned form (`pl: pl` → `pl:`):** e.g. `EgRebuildStep(uf: uf, sl: slots, pl: pl, pr: pr, pk: pk, ch: false)` → `EgRebuildStep(uf:, sl: slots, pl:, pr:, pk:, ch: false)` across `zed/`, `libzed/src/` (including `libzed/src/egraph.zed`), and `docs/site/` (and ensure `zedc --format` canonicalizes `name: name` → `name:` in argument lists!).
2. **At unit top-level and inside `struct` definitions:**
   - Unchanged (`local helper(...)` and `struct S { local f: T }` stay intact).
3. **AST-equivalence proof:** Every migrated file **MUST** pass a round-trip
   check confirming that the post-migration AST (normalized to `(exposed: bool)`)
   matches the pre-migration AST (normalized to `(!local: bool)`) node-for-node,
   and passes `zedc --format` idempotence with zero diff!

### 5.5 Positive & Negative Test Matrix

`R9-04/dot-assign-compiler` **MUST** include unit, integration, 4-way
differential, and PMU scaling tests covering every cell below:

| Category | Required Positive Tests | Required Negative Tests (Fail-Closed + Verified Repair) |
|---|---|---|
| **Syntax & Grammar** | Bare `x = e;`, `x: T = e;`, `.x = e;`, `.x: T = e;`, `.a, b = p;`, `(.a, .b) = p;`, `.(a, b) = p;`, `{ a, b } = r;`, `.{ a, b } = r;`, `{ .a, b } = r;`, `{ a: .x, b: y } = r;`, `{ .x = 1 }`, `initial .x = 0;`, `.dp[i in 0..<n] = ...;`, `if c then a else b`, `if c1 then e1 else if c2 then e2 else e3`, `if c1 then if c2 then a else b else c`, `if c then { a: 1 } else { a: 2 }`, `if c { a } else { b }`, `if c then f() else g() else #e -> 0`, `outer.then(inner)` (contextual `then`), `format_module` idempotence | `local x = 1;` in block (`E_RETIRED_LOCAL_BINDING`), `local f() = 1;` in block, `.CONST = 1;` at unit top-level (`E_TOP_LEVEL_DOT_BINDING`), `._ = 1;` (`E_DOT_WILDCARD`), `.(.a, b) = p;` (`E_REDUNDANT_DOT_EXPOSURE`), `.(_, _) = p;` (`E_EMPTY_DOT_EXPOSURE`), `y = .x;` (`E_LEADING_DOT_EXPR`), `initial x = 0; .x' = x + 1;` (`E_DOT_ON_STATE_UPDATE`), missing `;` before `.x = 1;`, `if c then e1;` (`E_IF_THEN_MISSING_ELSE`), `if c then e1 else { x = 1; x }`, `if c { e1 } else e2`, `if c then { x = 1; x } else e2`, `if c1 then e1 else if c2 { e2 } else { e3 }`, `if c1 { e1 } else if c2 then e2 else e3` (`E_MIXED_IF_BRANCH_FORM`) |
| **Four-Form Blocks & `x'` Exception** | Form 0 with `writesExternal`/`x' =`, Form 1 pure return, Form 2 with mixed `.x` + bare local + `x' =`, Form 3 bare-return `loop` (`initial acc = 0; acc' = ...; acc`), Form 3 `if..else` RHS inside `loop` updating `acc'`, multi-target `tmp, x' = step(x);`, annotated `@checked .x = ...;`, value-bound `r = { .x = 1; };`, `r = loop i { initial .x = 0; if stop { break; }; x' = x + 1; };` | `.x = 1; x` (`E_BLOCK_BARE_WITH_EXPOSED`), `initial .x = 0; x' = x + 1; x` (`E_BLOCK_BARE_WITH_EXPOSED`), statement-position `{ .x = 1; };` / `if c { .x = 1; } else { .x = 2; };` / `match k { 0 -> { .x = 1; }, _ -> { .x = 2; } };` / `for i in 0..<n { .x = i; };` / unbound statement `loop i { initial .x = 0; while i < n; x' = x + 1; };` / `{ .x = 1; return 0; }` (`E_DOT_EXPOSED_UNBOUND_BLOCK`), `{ x = 1 }` (`E_DEAD_EFFECTLESS_BLOCK`), `r = { x = 1; };` (`E_EMPTY_BLOCK_VALUE`), `.x = 1; x = 2;` (`E_DUPLICATE_DEF`), two bare expressions (`E_MULTIPLE_BARE_EXPRESSIONS`) |
| **Single-Mutation Lattice (`x'`) & Auto Carry-Forward** | `if c { x' = a; } else { x' = b; }`, partial-branch `if c { x' = a; };` (implicit `x' = x` on `else`), disjoint-subset `match` arms (`#a -> { err' = 1; i' = i + 1; }, #b -> { p' = p + 1; i' = i + 1; }`), shadowed local `x = f(); x' = x;` (zero warning), dead-branch `if false { x' = a; }; x' = b;`, `if bad { x' = a; break; }; x' = b;`, inner `loop` with own `y'`, inner `loop` shadowing `initial x`, injective `for j in 0..<n { grid[j]*.relax(); }` | `x' = a; x' = b;`, `if c { x' = a; }; x' = b;`, `if c { x' = a; } else { x' = b; }; x' = d;`, `v = if c { x' = a; 1 } else { 0 }; x' = b;`, `x' = { x' = 1; 2 };`, `x', x' = (1, 2);`, `if bad { x' = a; x' = b; break; };`, inner `loop j { while j < n; x' = x + 1; }` (`E_DUPLICATE_NEXT_STATE_ASSIGN`), `for` + trailing `grid' = ...;`; AND redundant `x' = x;` / `x' = (x);` emitting **`W_REDUNDANT_SELF_NEXT_ASSIGN`** (error under `--deny-warnings`) |
| **Nested `if..else` Trichotomy, Lifting & Unions** | 3-level nested Form 1 effect-only `if..else` & one-armed `if c { effect(); }`; 3-level Form 2 `if..else` lifting `.a, .b` with union record type; 3-level Form 3 `if..else` returning heterogeneous union `int \| Utf8String \| bool` with bare locals & outer `acc' = ...` updates; diverging `return` arm contributing `never`; parenthesized/annotated `(@checked if c { .a = 1; } else { .a = 2; })`; `match` arm lifting; dead-branch exclusion on mismatched dead arm; occurrence narrowing on `{ a: 1, b: int } \| { a: 2, b: Utf8String }` | One-armed Form 3 `if c { 42 };` (`E_BRANCH_SHAPE_MISMATCH`), one-armed Form 2 `if c { .x = 1; };` (`E_BRANCH_EXPOSED_MISMATCH`), leaf extra `.c` or missing `.b` at depth 3 (`E_BRANCH_EXPOSED_MISMATCH` + verified strip-`.` repair), mixed Form 3 + Form 1 (`if c1 { if c2 { 1 } else { effect(); } } else { 2 }`, `E_BRANCH_SHAPE_MISMATCH`), mixed Form 2 + Form 3 (`if c { .a = 1; } else { 0 }`, `E_BRANCH_SHAPE_MISMATCH`), outer `.a = 1;` + nested Form 2 `if` (`E_BLOCK_BARE_WITH_EXPOSED`) |
| **Unused Computed-Value Warning (`W_UNUSED_VALUE`)** | Value read on only one branch of `if`/`match`/`&&`/`\|\|`/`&&&`/`\|\|\|` (conditional use -> zero warning); `.x = compute();` exposed field (zero warning); `_ = compute();` & `_tmp = compute();` explicit discard (zero warning); `Empty`-typed `m.stdout <- "hi";` (zero warning); value read only in next loop iteration or guard (zero warning) | Unused bare local `x = compute();` (`W_UNUSED_VALUE` + `.x`/remove/`_x` repair); unused destructured element `a, b = pair(); a` (`W_UNUSED_VALUE` on `b`); unused `initial acc = 0;` never read/exposed; discarded non-`Empty` expression stmt `compute(x);` & value-returning effect call `write_res();` without `_ = ...;` (`W_UNUSED_VALUE`); value referenced ONLY inside statically dead `if false { x }` branch (`W_UNUSED_VALUE`); `--deny-warnings` promotes `W_UNUSED_VALUE` to hard error |
| **PMU Scaling (`1x -> 8x`)** | Linear `O(N)` parsing/formatting/checking of `N`-statement dot-exposed blocks, `N`-branch `if..else` trees, `N`-variable single-mutation lattice loops, and `N`-binding downstream-consumer `W_UNUSED_VALUE` analysis (`RetiredInstructions` & heap bytes `<= 9.0x` preferred / `< 10.5x` hard cap, plus negative controls) | Quadratic regression negative control (`WorkLimitExceeded`) + allocation negative controls |

### 5.6 Mandatory Testing, Benchmarking, Coverage & Hygiene Requirements (Downstream `R9-04`)

Every downstream implementation and migration wave in
`R9-04/{dot-assign-compiler, dot-assign-migrate-tree}` **MUST** satisfy all of
the following requirements verbatim before sealing:

- Static/build checks (`fmt`, `xtask check-dag`, `clippy --all-targets --all-features -D warnings`, `doc -D warnings`, `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean`),
- zero failed/ignored unit+integration+doc tests,
- `>= 95.0%` per-file R/F/L consolidated `--all-features` `llvm-cov`,
- 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`), and
- `zed-benchkit` hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`, `RetiredInstructions` & heap bytes `<= 9.0x` preferred / `< 10.5x` hard cap / `<= 1.5x` `O(1)` / `<= 2.0x` `O(log n)`, `BytesExpectation::{MustAllocate, ExpectZero}`, zero setup/teardown noise inside measured closures, and negative controls proving every check can fail).
- Plus, for `R9-04/dot-assign-migrate-tree`: 31/31 falsification corpus pass,
  full `zed/lib/` and `docs/site/` validation, AST-equivalence verification, and
  hermetic stage-2 == stage-3 self-hosting bootstrap byte identity.
