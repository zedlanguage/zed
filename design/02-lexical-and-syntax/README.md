# Part II — Lexical and Syntactic Structure

[Specification Index](../README.md) › Part II

Part II defines the exact lexical grammar, surface syntax, syntactic disambiguation rules, kernel desugaring contract, and canonical minimal-parentheses formatting for Zed.

Every rule in this part is strictly synchronized with the executable grammar files and parser/formatter crates in this repository:

- **Lexical PEG:** [`../../zed/grammar/lexical.peg`](../../zed/grammar/lexical.peg)
- **Syntactic PEG:** [`../../zed/grammar/syntax.peg`](../../zed/grammar/syntax.peg)
- **Documentation Fence PEG:** [`../../zed/grammar/notation.peg`](../../zed/grammar/notation.peg)
- **Lexer Implementation:** [`../../crates/zed-syntax/src/lexer/mod.rs`](../../crates/zed-syntax/src/lexer/mod.rs) and [`../../crates/zed-syntax/src/lexer/literal.rs`](../../crates/zed-syntax/src/lexer/literal.rs)
- **Formatter Implementation:** [`../../crates/zed-syntax/src/format/mod.rs`](../../crates/zed-syntax/src/format/mod.rs), [`../../crates/zed-syntax/src/format/expr.rs`](../../crates/zed-syntax/src/format/expr.rs), and [`../../crates/zed-syntax/src/format/ty_pat.rs`](../../crates/zed-syntax/src/format/ty_pat.rs)

## Chapters

1. **[Lexical Structure](01-lexical-structure.md)** — Source encoding (UTF-8 NFC, BOM ban), `Bidi_Control` rejection, ASCII identifiers, 37 reserved keywords, numeric and string literals, interpolation, atoms, annotations, infix tokens, comments, and lexical errors.
2. **[Surface Grammar & Desugaring](02-grammar-and-surface.md)** — PEG notation, the `HEAD` flag, 15-tier expression precedence ladder, type and pattern ladders, remap and join-pattern calculus, embedded `grammar` blocks, `DocFence` notation, static-rejection recovery rules, kernel desugaring, and layer enablement (`R0`–`R9`).
3. **[Canonical Minimal-Parentheses Formatting](03-canonical-formatting.md)** — Round-trip AST preservation, fixed-point idempotency, exact expression and type precedence tables, block-start and head-safety guards, canonical spacing rules, and comment/trivia preservation.

## Layer Monotonicity Guarantee (Normative)

Per Pillar `P13(3)` ([I.1](../01-philosophy-and-overview/01-design-philosophy.md)), Zed's grammar **SHALL** satisfy strict syntactic monotonicity across all ten architectural layers (`R0`–`R9`):

1. **No later layer alters an earlier parse:** Any source text accepted at layer `R(k)` **MUST** be accepted at every higher layer `R(m)` (`m > k`) with the exact same parse tree.
2. **No production requires an unintroduced rule:** Every rule introduced at layer `R(k)` **MAY** reference a higher-layer rule only inside an optional (`?`) or zero-or-more (`*`) sub-expression that never matches at `R(k)`.

This monotonicity invariant is mechanically verified across the 31-program reference corpus ([`../../zed/corpus/`](../../zed/corpus/)) and grammar test suite by `zed-syntax`.
