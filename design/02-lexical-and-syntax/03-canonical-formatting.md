# II.3 — Canonical Minimal-Parentheses Formatting

[Specification Index](../README.md) › [Part II](README.md) › Canonical Minimal-Parentheses Formatting

Zed defines a single canonical surface representation for every AST node. Because Zed's grammar is completely layout-independent ([II.1 §1](01-lexical-structure.md)), formatting never changes program semantics, and compiler diagnostics, repair menus, type printers, and `zedc fmt` all emit the same canonical style.

This chapter is strictly synchronized with [`../../crates/zed-syntax/src/format/mod.rs`](../../crates/zed-syntax/src/format/mod.rs), [`../../crates/zed-syntax/src/format/expr.rs`](../../crates/zed-syntax/src/format/expr.rs), and [`../../crates/zed-syntax/src/format/ty_pat.rs`](../../crates/zed-syntax/src/format/ty_pat.rs).

---

## 1. Normative Formatter Invariants

Every conforming Zed canonical AST formatter (`format_module`, `format_expr`, `format_type`, `format_pat`, `format_stmt`) **MUST** satisfy four laws:

1. **Lossless AST Round-Trip:** For every valid AST `A`,
   ```text
   parse(format(A)) == A   (modulo recalculated byte spans)
   ```
2. **Idempotent Fixed Point:** Formatting an already-formatted program **MUST** produce byte-for-byte identical output:
   ```text
   format(parse(format(A))) == format(A)
   ```
3. **Minimal Parentheses:** Grouping parentheses `(...)` **SHALL** be emitted if and only if required by:
   - operator precedence or associativity (§2),
   - `starts_with_block` protection on expression statements (§3.1),
   - `head_unsafe` protection inside `if`/`match`/`for` heads (§3.2),
   - `ends_with_open_if` protection before an `else` fallback tail (§3.3), or
   - mandatory syntactic grouping (`(op)` sections, `OrPat`/`RangePat`/`IsPat`, `((A, B)) -> C` tuple-key arrows, `(A | B) \ C` type differences, join sub-groups, or displaying `{ ... }` in body position).
4. **Zero Raw-Source Slicing:** The AST formatter **MUST** operate solely on `(AstArena, Interner)` and **SHALL NEVER** slice raw source strings by byte span — making span-slicing panics impossible by construction and ensuring compiler-synthesized ASTs (such as verified repair suggestions and residual `mix` outputs) format identically to user code.

---

## 2. Numeric Precedence Tables

### 2.1 Expression Precedence (`crates/zed-syntax/src/format/mod.rs`)

| Constant | Value | AST Nodes | Child Minimum Precedence `(left, right)` |
|---|---:|---|---|
| `PREC_LAMBDA` | `0` | `Expr::Lambda` | Body: `PREC_LAMBDA` |
| `PREC_ELSE` | `1` | `Expr::Else` | Base: `PREC_OR` (wrapped if `ends_with_open_if`); each arm body: `PREC_OR` |
| `PREC_OR` | `2` | `BinOp::Or` (`\|\|`), `ParBoolOp::Or` (`\|\|\|`), `Expr::Annotated`, `IfStyle::ThenElse` | `Or`: `(PREC_OR, PREC_OR + 1)`; `ParOr` operands: `PREC_OR + 1` (mixed `\|\|`/`\|\|\|` parenthesized) |
| `PREC_AND` | `4` | `BinOp::And` (`&&`), `ParBoolOp::And` (`&&&`) | `And`: `(PREC_AND, PREC_AND + 1)`; `ParAnd` operands: `PREC_AND + 1` (mixed `&&`/`&&&` parenthesized) |
| `PREC_EQ` | `6` | `BinOp::Eq`, `BinOp::Ne` | `(PREC_EQ, PREC_EQ + 1)` |
| `PREC_REL` | `8` | `Lt`, `Le`, `Gt`, `Ge`, `In`, `NotIn`, `Expr::Is` | Binary: `(PREC_REL, PREC_REL + 1)`; `Is`: expr at `PREC_REL + 1`, type at `TPREC_UNION` |
| `PREC_REDUCE` | `10` | `BinOp::Reduce` (`><`), `Expr::With` | `Reduce`: `(PREC_REDUCE, PREC_REDUCE + 1)`; `With`: base at `PREC_REDUCE`, update values at `PREC_LAMBDA` |
| `PREC_RANGE` | `12` | `Expr::Range` (`..<`, `..=`, `..`) | `(PREC_RANGE + 1, PREC_RANGE + 1)` |
| `PREC_INFIX` | `14` | `Expr::InfixCall` (`~f~`) | `(PREC_INFIX, PREC_INFIX + 1)` |
| `PREC_ADD` | `16` | `Add`, `Sub`, `Concat` (`+`, `-`, `++`) | `(PREC_ADD, PREC_ADD + 1)` |
| `PREC_MUL` | `18` | `Mul`, `Div`, `IntDiv`, `Mod` | `(PREC_MUL, PREC_MUL + 1)` |
| `PREC_PREFIX` | `20` | `Expr::Unary` (`-`, `!`) | Operand: `PREC_PREFIX` |
| `PREC_POW` | `22` | `BinOp::Pow` (`^`) | **`(PREC_POSTFIX, PREC_PREFIX)`** (right-assoc; tighter than `-` on LHS; allows prefix on RHS) |
| `PREC_POSTFIX` | `24` | `Call`, `MethodCall`, `Field`, `SafeField`, `ReadFacet`, `Index` | Receiver/callee: `PREC_POSTFIX`; index/args reset to `PREC_LAMBDA` |
| `PREC_ATOM` | `26` | Literals, names, atoms, `this`, tuples, arrays, records, blocks, `if`, `match`, `for`, `(op)` | Self-delimited primaries |

An expression node with precedence `prec` printed under required minimum precedence `min_prec` and head flag `in_head` emits outer parentheses if and only if:

```text
needs_parens = (prec < min_prec) || (in_head && head_unsafe(id))
```

Whenever `needs_parens` is `true`, `child_head` resets to `false` inside the parentheses, avoiding redundant nested parentheses.

### 2.2 Type Precedence (`crates/zed-syntax/src/format/ty_pat.rs`)

| Constant | Value | AST Nodes | Child Minimum Precedence Rules |
|---|---:|---|---|
| `TPREC_ARROW` | `1` | `Type::Arrow` (`->`, `->?`) | Single unnamed non-tuple param: `TPREC_NOT`; parenthesized params: `TPREC_ARROW`; return type: `TPREC_ARROW` |
| `TPREC_UNION` | `2` | `Type::Or` (`\|`), `Type::Diff` (`\`) | `Or` items: `TPREC_AND`; `Diff`: left at `TPREC_UNION` if itself `Type::Diff` else `TPREC_NOT`, right at `TPREC_NOT` |
| `TPREC_AND` | `3` | `Type::And` (`&`) | Each item: `TPREC_NOT` |
| `TPREC_NOT` | `4` | `Type::Not` (`!`) | Inner: `TPREC_NOT` |
| `TPREC_POSTFIX` | `5` | `Type::Range` (`T[lo..hi]`) | Base: `TPREC_POSTFIX`; bound expressions at `PREC_ADD` |
| `TPREC_ATOM` | `6` | Names, `Type::Apply`, atoms, arrays, tuples, records, literals, `_` | Self-delimited primaries |

---

## 3. Syntactic Protection Predicates

Three structural predicates preserve exact parse round-trip across context boundaries:

### 3.1 `starts_with_block(id)` (Expression Statements)

An expression statement (`ExprStmt`) whose leftmost token is `{` (either `Expr::Block`, `Expr::Record`, or any left-recursive binary, infix, `is`, range, postfix, `else`, or `with` expression whose leftmost operand begins with `{`, such as `{ a: 1 } ~f~ k`) **MUST** be wrapped in `(...);` so the parser does not misread the statement as a standalone block.

### 3.2 `head_unsafe(id)` (`if`, `match`, and `for` Heads)

When formatting an expression inside a head context (`in_head = true`: `if` condition, `match` scrutinee, `for` generator iterable, or `for` `where` guard — all formatted at `min_prec = PREC_ELSE` with `in_head = true`), any expression containing an unparenthesized `Expr::Block` or `Expr::Record` along an exposed branch **MUST** be wrapped in `(...)`. Crucially, `head_unsafe` inspects:
- both `lhs` and `rhs` of `Expr::Binary` and `Expr::InfixCall`,
- `operand` of `Expr::Unary`,
- base/receiver of `Expr::Is`, `Expr::With`, and all postfix chains,
- `start` and optional `end` of `Expr::Range`, and
- `expr` and every arm `body` of `Expr::Else` (and any multi-arm `Expr::Else` with `arms.len() >= 2` is itself head-unsafe so `,` never collides with `for` generators).

Once wrapped in `(...)`, `child_head` becomes `false` inside the parentheses.

### 3.3 `ends_with_open_if(id)` (`else` Fallback Base)

If the base expression of `Expr::Else` (`e else #atom -> d`) ends in an `Expr::If` lacking an `else` branch (recursively through `else if` chains), the formatter **MUST** wrap the base in `(...)` so the fallback `else` does not attach to the inner `if`.

---

## 4. Canonical Layout, Spacing, and Punctuation Rules

Every canonical printer (formatter, type printer, diagnostic renderer) obeys these exact layout rules:

| Element | Canonical Output | Notes |
|---|---|---|
| **Indentation** | 2 ASCII spaces (`"  "`) per block level | Zero tabs in formatted output. |
| **Top-level separation** | Consecutive top-level `import` declarations are packed on adjacent lines (`\n`, no blank line between them); one blank line (`\n\n`) separates the import block from following declarations and separates all other top-level declarations; trailing `\n` at EOF | Unit annotations print `@name;`; declaration annotations print one per line directly above the declaration. |
| **Colons (`:`) & Punning** | Flush to name, one space after: `x: int = 1;`, `Point(x: 1, y: 2)`, `Point(x:, y:)` | Never `x : int` in source text (`:` spaced on both sides is prose typing-judgment notation only). Under `DotAssign`, matching `name: name` canonically puns to `name:` in calls, struct constructors, record displays, and record/struct patterns. |
| **Dot-Exposed Bindings** | Tight leading dot on exposed targets: `.x = e;`, `.a, b = e;`, `.{ a, b } = e;`, `initial .acc = 0;` | Bare `x = e;` is private block-local; no space between `.` and target identifier/destructuring head. |
| **Binary operators** | Single space on each side: `a + b`, `a == b`, `a ~f~ b`, `a -> b`, `p <- v` | **Power exception:** `^` is canonically printed tight without spaces (`2^48`, `x^2`, `(x + 1r)^2`) in source, types, and diagnostics (`2 ^ 48` parses identically). |
| **Unary operators** | Tight to operand: `-x`, `!ok`, `!T` | |
| **Ranges** | Tight endpoints: `0..<n`, `1..=10`, `0..`, `int[0..=255]` | Open type-range bounds print `_` (`int[_..<0]`). |
| **Tuples** | `()`, `(a,)`, `(a, b)` | One-tuples always retain the trailing comma across expressions, types, and patterns. |
| **Arrays & Displays** | `[a, b, c]`, `{ x: 1, y: 2 }`, `{}` | Non-empty inline braces carry one space inside `{ ... }`; empty block/display is `{}`; empty open record type is `{..}`. |
| **Conditionals (`if`)** | Block form: `if cond { ... } else { ... }`; expression form: `if cond then e1 else e2` | Preserves the author's chosen valid form (`Block` vs `ThenElse`); wraps long expression-`if` cleanly across lines. |
| **Failure recovery (`else`)** | Single arm: `e else P -> d`; multi-arm: `e else P1 -> d1, P2 -> d2` (or braced `e else { P1 -> d1, P2 -> d2 }` directly inside an unparenthesized `match` arm) | Strictly one `else` keyword per expression; `#_` atom wildcard prints `#_` (and `#tag(#_)` retains payload parens). |
| **Lambdas** | Single simple param: `x -> x + 1`; otherwise: `(x: int) -> x + 1`, `(a, b) -> a + b`, `() -> 0` | Single parameter omits parens iff `ty.is_none() && default.is_none()`. |
| **Function / Method bodies** | Block body: `f(x) {\n  ...\n}` (no `=`, no `;`); expr body: `f(x) = x + 1;` | If a `test { a -> b, ... }` trailer follows an expr body, the `;` before `test` is omitted. |
| **Method with 0 extra params** | `T.m = e;` or `T.m { ... }` | Empty `()` parameter list omitted on zero-extra-argument methods. |
| **Patterns** | Operator patterns always parenthesized: `(a \| b)`, `(0..=9)`, `(n is T)`, `(is T)` | Matches `syntax.peg` directly; `pat_list` prints `[a, ..rest]`; `pat_record` prints `{ x:, y: 1 }`. |
| **Shared diagnostic types** | `T -> (Part1, Part1) with type Part1 = (T, T)` | Large repeated sub-types factor into `with type PartN = ...` rather than expanding exponentially. |

---

## 5. Trivia and Comment Preservation Contract (`zedc fmt`)

While `zed-syntax::format` defines the lossless, trivia-free AST canonical form used for AST round-tripping, verification, and synthesized repairs, source-level `zedc fmt` preserves all user comments (`//`, nested `/* ... */`, and `///` doc comments) as attached trivia:

1. **Leading comments and `///` doc blocks** stay attached directly above their target declaration, statement, or match arm at the target's canonical indentation level.
2. **Trailing end-of-line comments** (`// note`) stay on the same line as the statement or comma-separated item they follow, separated by two spaces when inline.
3. **Markdown-aware auto-wrap and auto-unwrap of line comments (`//`, `///`, `//!`):** Contiguous leading line comments that share the same prefix kind (`//`, `///`, or `//!`) with no intervening blank source line are reflowed (both wrapped and unwrapped) to fit the 110-column target width accounting for the target's rendered indentation (`avail = max(20, 110 - indent - prefix_len - 1)`), while respecting hard Markdown block boundaries:
   - Distinct prefixes (`//` vs `///` vs `//!`), blank source lines, and trailing end-of-line comments are **never** merged across boundaries.
   - Blank comment lines (`//`, `///`, `//!` with no trailing spaces) terminate prose paragraphs and are preserved verbatim.
   - Fenced code blocks (```` ``` ```` or `~~~`, with optional language tag), display LaTeX math blocks (`$$ ... $$`, single-line or multi-line), ATX headings (`# `..`###### `), thematic/banner breaks (`---`, `***`, `___`, `===`), Markdown table rows (`| ...`), and indented code blocks (`>= 4` spaces following a blank line) are preserved **verbatim** with zero internal whitespace modification.
   - Blockquotes (`> `) reflow strictly within their matching quote depth; ordered and unordered list items (`- `, `* `, `+ `, `1. `, including structured entries such as `- [param]: ...` and `- [#atom]: ...`) unwrap and rewrap each item independently with hanging indentation aligned to the item text.
   - Inline code spans (`` `...` ``), inline LaTeX math (`$...$`), and Markdown/doc cross-links (`[sym]`, `[label][target]`, `[label](url)`) stay atomic; single overlong tokens/URLs are placed on their own line rather than split mid-token; reflow is strictly `O(n)` and idempotent (`reflow(reflow(x)) == reflow(x)`).
   - Block comments (`/* ... */`) and `////...` separator banners are preserved verbatim.
4. **Fixed-point guarantee:** Running `zedc --format` / `zedc fmt` twice on any syntactically valid Zed source file with comments **MUST** produce byte-for-byte identical output on the second pass (`fmt(fmt(src)) == fmt(src)`).

---

## 6. Opinionated Non-Configurable Layout (`zedc --format` / `zedc fmt`)

Zed's formatter is **strictly non-configurable** (zero style knobs, `.fmt.toml` files, or per-project formatting dialects, following `gofmt`, `elm-format`, `gleam format`, and `zig fmt`). Every layout rule synthesizes cross-language readability and minimal-diff best practices (`rustfmt`, `gofmt`, `Prettier`, `Black`, `Gleam`, `Elm`):

1. **110-column Wadler–Lindig optimal line breaking:** Every group (parameter list, argument list, tuple, array, record, struct fields, match arms, method chain, binary chain) measures its flattened single-line width; if the group fits within **110 columns** (chosen so formatted code always fits cleanly inside GitHub's 114-column Markdown viewport with 4 characters of leeway and zero horizontal scrollbars) and contains no embedded comment or hard newline, it stays on one line; otherwise it breaks consistently across all items in that group.
2. **Diff-clean trailing commas:** Multi-line comma-separated lists (parameters, arguments, tuples, arrays, records, struct fields, match arms, `test` rows) **always** include a trailing comma on the final item so adding or reordering lines produces a 1-line diff; single-line lists **never** emit a trailing comma (except mandatory 1-tuples `(a,)`).
3. **Blank-line & whitespace hygiene:** Strictly 2-space indentation, LF (`\n`) endings, single trailing `\n` at EOF, zero trailing horizontal whitespace; top-level declarations are separated by one blank line; inside blocks, an author's single blank line separating logical paragraphs is preserved, while `>= 2` consecutive blank lines collapse to 1.
4. **Fluent method chains:** Method/pipeline chains (`xs.where(p).map(f).fold(0, g)`) stay inline when `<= 110` columns; when broken, each `.method(...)` aligns on its own line indented `+2` spaces from the receiver.
5. **Leading-operator alignment on wrapped chains:** Multi-line binary/boolean chains (`&&`, `||`, `&&&`, `|||`, `+`, `++`, `|`) place the operator at the start of each continuation line indented `+2` spaces so the connective structure is immediately scannable without chasing ragged line endings.
6. **No fragile vertical column alignment:** Assignment `=`, type `:`, and match `->` are never padded to align vertically across sibling lines (avoiding unrelated multi-line diff churn when one identifier changes length).

---

## 7. Source-Tree Traversal, Fail-Closed AST-Equality Verification & Atomic Overwrite

`zedc --format <path>` (and its equivalent subcommand `zedc fmt <path>`) accepts either a **single `.zed` file** or a **directory (source tree)**:

1. **Deterministic tree walk (per-file failure isolation):** When `<path>` is a directory, `zedc --format` recursively discovers all `*.zed` files in canonical lexicographic path order, skipping hidden directories (e.g. `.git/`) and build artifact directories (`build/`, `target/`). Each file is processed independently: a parse error or AST-equality failure in one file skips only that file (leaving it untouched on disk) and **continues** formatting all remaining files in the tree, printing every per-file diagnostic and exiting non-zero after the tree walk finishes if any file failed. Passing `--check` verifies formatting without writing and exits non-zero if any file would change or failed.
2. **Fail-closed structural AST equality check (normative safety invariant):** Before modifying any file on disk, the formatter **MUST** re-parse the formatted output into a fresh `(AstArena, Interner)` and prove **exact structural AST equality** against the original parsed AST (`ast_eq_ignoring_spans_and_trivia(orig_ast, new_ast) == true`):
   - Compares every declaration, statement, expression, pattern, type, annotation, operator, binder, literal value, and interned symbol spelling across the entire module.
   - Ignores solely whitespace, recalculated byte/line spans, and comment trivia.
   - If re-parsing produces any syntax error or any structural AST difference, formatting **aborts that file only** (never touching that file on disk), reports the per-file error, continues the rest of a directory walk, and returns a non-zero exit code once all files have been visited.
3. **Atomic temp-file move replacement:** Only after AST equality succeeds (and the formatted bytes differ from disk) does `zedc --format` write the verified output to a unique sibling temporary file in the same directory, flush/sync it, and atomically replace the target via OS `rename(2)` (`atomic_write_file`) — preserving file mode and guaranteeing zero truncated or half-written files on crash or interruption.

