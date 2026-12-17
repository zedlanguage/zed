# Zed TextMate Grammar & Editor Package

This directory contains the GitHub-Linguist-compliant TextMate grammar and
editor configuration package for the Zed programming language (`*.zed`, `*.znb`,
`*.zmd`, `scopeName: "source.zed"`).

## Files

- `zed.tmLanguage.json` — Oniguruma-compatible TextMate grammar synchronized
  with `zed/grammar/lexical.peg`, `zed/grammar/syntax.peg`,
  `design/02-lexical-and-syntax/01-lexical-structure.md`,
  `design/02-lexical-and-syntax/02-grammar-and-surface.md`, and
  `design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md`.
- `language-configuration.json` — Comment delimiters, bracket matching,
  auto-closing/surrounding pairs, folding markers, indentation rules, and a
  `wordPattern` supporting trailing generation primes (`x'`) and atoms (`#ok`).
- `package.json` — Minimal VS Code grammar contribution manifest (also required
  for GitHub Linguist grammar validation).
- `verify_grammar.mjs` — Zero-dependency Node.js TextMate state-stack tokenizer
  verifying every lexical and canonical `DotAssign` syntactic construct and the
  entire `zed/corpus/` suite.

## Editor & Highlighter Integration

### VS Code

Copy or symlink `editors/textmate` into your VS Code extensions directory
(`~/.vscode/extensions/zed-language-0.1.0`) and reload the window, or package
it directly with `vsce package`.

For full semantic tokens, diagnostics, hover, and live-evolution support, pair
this grammar with the Zed Language Server (`zed/tooling/lsp_core/`). The offline
VS Code extension at `zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json` keeps
identical `fileTypes`, `patterns`, and `repository` rules while omitting the
external `$schema` URL to preserve its zero-network offline contract.

### Shiki (Web / Docs)

Load `zed.tmLanguage.json` directly as a custom language grammar:

```js
import { createHighlighter } from "shiki";
import zedGrammar from "./zed.tmLanguage.json" with { type: "json" };

const highlighter = await createHighlighter({
  themes: ["github-dark"],
  langs: [zedGrammar],
});
```

### Sublime Text / TextMate

Install `zed.tmLanguage.json` into your TextMate bundle (`Syntaxes/`) or
convert via Sublime's TextMate grammar importer; all regular expressions are
strictly Oniguruma-compatible with fixed-length lookbehinds and linear runtime.

### GitHub Linguist Readiness

The package adheres to GitHub Linguist's grammar guidelines:

- `scopeName: "source.zed"`, `name: "Zed"`, `fileTypes: ["zed", "znb", "zmd"]`
- Valid `package.json` grammar contribution manifest referencing
  `./zed.tmLanguage.json` and `./language-configuration.json`
- Strictly Oniguruma-compatible regular expressions (no PCRE/Python extensions,
  fixed-length lookbehinds only, no nested-quantifier backtracking)
- Ready for upstream `github-linguist/linguist` submission once the 200 public
  repository threshold is met.

## Scope Taxonomy Overview

| Construct | Example | Scope |
|---|---|---|
| Doc / line / nested block comments | `///`, `//`, `/* /* */ */` | `comment.line.documentation.zed`, `comment.line.double-slash.zed`, `comment.block.zed` |
| Single / triple strings & escapes | `"a\n\u{202E}"`, `"""..."""`, `${e}` | `string.quoted.{double,triple}.zed`, `constant.character.escape.*`, `invalid.illegal.escape.zed`, `meta.interpolation.zed` |
| Numbers | `0xFF`, `0o75`, `0b10`, `0.1r`, `1.0f64`, `1_000` | `constant.numeric.{integer.*,rational,float}.zed` |
| Atoms & annotations | `#ok`, `#_`, `@checked` | `constant.other.symbol.atom.*`, `storage.modifier.annotation.zed` / `entity.name.tag.annotation.zed` |
| Reserved keywords (36) | `if`, `else`, `match`, `loop`, `struct`, `initial`, `div`, `mod`, `true` | `keyword.control.*`, `keyword.declaration.*`, `keyword.operator.word.zed`, `keyword.other.zed`, `storage.modifier.zed`, `constant.language.boolean.zed`, `variable.language.this.zed` |
| Position-sensitive words (6) | `if c then a else b`, `where`, `with carryForward`, `>< (+) tree`, `grammar { a sep "," }` | Context-scoped keywords without clobbering `outer.then(inner)` or `xs.where(p)` |
| Dot-exposed bindings | `.x = e;`, `.x: T = e;`, `.(a, b) = e;`, `.{ a } = e;`, `initial .x = 0;` | `punctuation.accessor.expose.zed`, `variable.other.exposed.zed` |
| Primed state variables | `x'`, `pos'.x` | `variable.other.primed.zed`, `punctuation.accessor.prime.zed` |
| Infix calls & meta-reads | `a ~plus~ b`, `xs::len`, `main::files` | `entity.name.function.infix.zed`, `support.variable.property.meta.zed` |
| Operators | `<-`, `><`, `*.`, `?.`, `&&&`, `\|\|\|`, `..<`, `..=`, `..`, `->`, `->?`, `\`, `?`, `_` | `keyword.operator.*.zed`, `constant.language.{hole,wildcard}.zed` |
| Types & type variables | `int`, `f64`, `Utf8String`, `Point`, `T`, `T1` | `support.type.{primitive,builtin}.zed`, `entity.name.type.zed`, `entity.name.type.parameter.zed` |
| Declarations, calls & labels | `struct Point`, `law assoc`, `Point.origin`, `f(x)`, `label:`, `pl:` | `entity.name.type.*`, `entity.name.function.*`, `variable.parameter.label.zed` |

## Verification

Run the automated Rust + Node.js validation, corpus tokenization, and
hardware-PMU scaling suites from the workspace root:

```bash
cargo test -p zed-driver --test r9_textmate_grammar
ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-driver \
  --test r9_textmate_grammar_scaling -- --test-threads=1
node editors/textmate/verify_grammar.mjs
```
