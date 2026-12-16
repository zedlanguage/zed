# II.1 — Lexical Structure

[Specification Index](../README.md) › [Part II](README.md) › Lexical Structure

This chapter specifies the exact transformation from a UTF-8 byte sequence to a token stream. It is synchronized with [`../../zed/grammar/lexical.peg`](../../zed/grammar/lexical.peg), [`../../crates/zed-syntax/src/token.rs`](../../crates/zed-syntax/src/token.rs), [`../../crates/zed-syntax/src/error.rs`](../../crates/zed-syntax/src/error.rs), and [`../../crates/zed-syntax/src/lexer/`](../../crates/zed-syntax/src/lexer/mod.rs).

---

## 1. Source Encoding, Normalization, and Security Checks

1. **UTF-8 and NFC (Normative):** A Zed source file **MUST** be valid UTF-8 in Unicode Normalization Form C (NFC). A file that is not in NFC **MUST** be rejected at the first sequence NFC would alter rather than normalized silently, because top-level definitions are BLAKE3-256 content-addressed and visually identical spellings **MUST NOT** produce distinct content digests.
2. **Byte Order Mark (Normative):** A leading UTF-8 BOM (`U+FEFF`, bytes `0xEF 0xBB 0xBF`) **MUST** be rejected for the same content-addressing reason.
3. **Line Endings (Normative):** Line endings normalize logically to `\n` (`\r\n` and bare `\r` each act as one line break). Diagnostic spans **SHALL** remain exact byte offsets into the original file bytes as read.
4. **Bidirectional Control Ban (Normative):** All twelve Unicode `Bidi_Control` scalar values **MUST** be rejected as `ForbiddenBidiChar` lexical errors everywhere in source — in code, comments, string literal text, and interpolation holes — with no compiler flag to suppress the error:

| Code Points | Unicode Names |
|---|---|
| `U+061C` | ARABIC LETTER MARK |
| `U+200E`, `U+200F` | LEFT-TO-RIGHT MARK, RIGHT-TO-LEFT MARK |
| `U+202A`–`U+202E` | LRE, RLE, PDF, LRO, RLO |
| `U+2066`–`U+2069` | LRI, RLI, FSI, PDI |

   To place a `Bidi_Control` character inside a runtime string value, source code **MUST** write an explicit Unicode escape such as `"\u{202E}"`. Right-to-left script letters (Arabic, Hebrew, etc.) are not `Bidi_Control` characters and remain permitted in comments and string text.
5. **Noncharacters and Invisible Code Points (Normative):** The 66 Unicode noncharacters (`U+FDD0`–`U+FDEF` and `U+xxFFFE` / `U+xxFFFF` for every plane) are valid Unicode scalar values permitted inside comments and string literals (`TextChar`), and rejected as `UnexpectedChar` outside comments and string literals. Diagnostics quoting strings containing noncharacters or control/invisible code points **SHALL** render them escaped.
6. **Layout Independence (Normative):** Outside triple-quoted string indentation stripping (§6.2), whitespace characters are strictly ASCII space (`U+0020`), tab (`\t`), carriage return (`\r`), and line feed (`\n`) (`Space = [ \t\r\n]+`). Non-ASCII whitespace (`U+00A0`, `U+3000`, etc.) outside comments and string literals is a lexical error. Newlines and spaces are completely interchangeable; column position never affects parsing.

---

## 2. Tokenization Order and Longest Match

Tokens are recognized in a single `O(n)` left-to-right pass matching `lexical.peg`:

```peg
Source        = (Space | Comment | Token)* !ANY
Space         = [ \t\r\n]+
Comment       = '//' (![\r\n] TextChar)* | BlockComment
BlockComment  = '/*' (BlockComment | !'*/' TextChar)* '*/'
TextChar      = !BidiControl ANY
BidiControl   = [\u{61C}\u{200E}\u{200F}\u{202A}-\u{202E}\u{2066}-\u{2069}]
Token         = Number | String | AtomLit | AnnotLit | InfixName | Keyword | Wildcard | Ident | Operator
```

Ordered choice enforces longest-match priority:
- Numbers match before identifiers, and `!NameChar` prevents a number from running into an identifier (`200ms` is a lexical error).
- Keywords require `!NameChar` so `format` or `interior` lex as identifiers rather than keyword prefixes.
- Multi-character operators match 3-character sequences before 2-character sequences before 1-character tokens.

---

## 3. Identifiers, Type Variables, Wildcards, and Keywords

### 3.1 ASCII-Only Identifiers (Normative)

Every identifier, keyword, field name, atom name, annotation name, infix name, and standard-library export **MUST** be strictly ASCII:

```peg
Wildcard      = '_' !NameChar
Ident         = Name
Name          = ([A-Za-z] | '_' &NameChar) NameChar* "'"?
TypeVarName   = [A-Z] [0-9]* !NameChar !"'"
NameChar      = [A-Za-z0-9_]
```

- **Bare `_`** is the `Underscore` wildcard token and never an identifier. Names starting with `_` **MUST** contain at least one following `NameChar` (e.g. `_tmp`, `_1`).
- **Trailing prime `'`:** An identifier **MAY** end with at most one trailing ASCII apostrophe `'` (e.g. `x'`, `pos'`), denoting a next-generation state binding inside `loop` and generational definitions. A keyword with a trailing prime (such as `in'`) is lexed as an `Ident`, though generation priming rules govern where primed names are valid.
- **Type variables:** Inside type expressions, a single-segment name matching `[A-Z][0-9]*` (with no trailing `'`) — such as `T`, `K`, `V`, `T1` — is a type variable and names nothing else. Any other capitalized name in a type (such as `Point`, `Utf8String`, `Result`) **MUST** resolve to a declared type.
- **No Unicode confusables:** Non-ASCII letters or symbols in identifier position are rejected immediately as `UnexpectedChar` (or `ForbiddenBidiChar`) without requiring Unicode confusable or transliteration tables in the compiler. Non-ASCII text belongs in comments, string literals, and unit text.

### 3.2 Reserved Keywords (36 Exact Words)

The following 36 ASCII words are reserved outright and **MUST NOT** be used as identifiers:

| Group | Keywords |
|---|---|
| Declarations | `struct`, `type`, `interface`, `grammar`, `import`, `local`, `law`, `proof`, `test` |
| Control & Time | `if`, `else`, `match`, `for`, `loop`, `while`, `until`, `break`, `initial`, `return`, `emit` |
| Remap, Modifiers & Views | `as`, `into`, `with`, `without`, `matching`, `this` |
| Operators & Order | `in`, `not`, `is`, `div`, `mod`, `asc`, `desc`, `unordered` |
| Booleans | `true`, `false` |

### 3.3 Position-Sensitive Words (Not Reserved Outright)

Six words have specialized syntactic roles only in specific grammatical positions and remain ordinary identifiers everywhere else:

| Word | Special Syntactic Position | Elsewhere |
|---|---|---|
| `where` | `for` filter head, `match` arm guard, `law` clause, `TypeWhere` refinement | Ordinary identifier (e.g. `xs.where(p)`) |
| `then` | Directly after an `if` condition to introduce brace-less expression-`if` (`if cond then expr1 else expr2`) | Ordinary identifier (e.g. `outer.then(inner)`) |
| `carryForward` | Only after `with` at the end of an `initial` statement (`initial x = 0 with carryForward;`) | Ordinary identifier |
| `tree`, `compensated` | Only directly after the binary operator of `><` (`ReducePolicy`) | Ordinary identifiers |
| `sep` | Only inside `grammar { ... }` blocks (`p sep q`) | Ordinary identifier |

---

## 4. Numeric Literals

```peg
Number        = (Rational | Float | Integer) !NameChar !('.' '_'+ [0-9])
Rational      = (Real | Whole) 'r'
Float         = Real FloatSuffix?
Real          = Whole '.' Decimal Exponent? | Whole Exponent
FloatSuffix   = 'f8e4m3fnuz' | 'f8e5m2fnuz' | 'f8e4m3fn' | 'f8e4m3' | 'f8e5m2' | 'f6e2m3' | 'f6e3m2' | 'f4e2m1' | 'f8e8m0' | 'e8m0' | 'f128' | 'tf32' | 'bf16' | 'f16' | 'f32' | 'f64' | 'bf8'
Exponent      = [eE] [+\-]? Decimal
Integer       = '0' [xX] Hex ('_'? Hex)* | '0' [oO] [0-7] ('_'? [0-7])* | '0' [bB] [01] ('_'? [01])* | Whole
Hex           = [0-9a-fA-F]
Whole         = '0' | [1-9] ('_'? [0-9])*
Decimal       = [0-9] ('_'? [0-9])*
```

Normative rules:

1. **No Leading Zeros in Decimal:** The whole-number part of a decimal integer, float, or rational **MUST** be either `0` alone or begin with `[1-9]`. Forms such as `0755`, `00`, `01.5`, `01e3`, and `03r` **MUST** be rejected as `InvalidNumber` with a verified repair stripping the leading zeros (preventing C-style silent octal misinterpretation). Octal is written exclusively with `0o`/`0O`, hexadecimal with `0x`/`0X`, and binary with `0b`/`0B`.
2. **Underscore Digit Separators:** `_` **MUST** be immediately preceded and immediately followed by valid digits of that radix. Leading, trailing, or consecutive underscores (`1__000`, `0x_FF`, `10_`, `1_.5`, `1._5`) are `InvalidNumber` errors.
3. **No Integer Width Suffixes:** Integer literals carry no width suffix; domain inference selects the storage width. Writing a float suffix on a bare integer (`1f64`) **MUST** be rejected with the repair `1.0f64`. Unsuffixed integer literals adapt to any numeric carrier (`int`, `rat`, or any float carrier) that represents them exactly, defaulting to `int` when unconstrained.
4. **Float Literals Require a Leading Digit:** `.5` is **NOT** a float literal (preserving unambiguous `*.` and `?.` tokens); write `0.5`. Digits after `.` and inside exponents **MAY** begin with `0` (`1.05`, `1e-05`). Unsuffixed floats default to `f64` when unconstrained and adapt to float or `rat` carriers expected by context, never to `int`. Float suffixes are strictly the 15 canonical formats (`f16`, `bf16`, `f32`, `f64`, `f128`, `tf32`, `f8e4m3`, `f8e4m3fn`, `f8e4m3fnuz`, `f8e5m2`, `f8e5m2fnuz`, `f6e2m3`, `f6e3m2`, `f4e2m1`, `e8m0`) plus the documented aliases `bf8` (`f8e5m2`, accepted as both literal suffix and type name) and `f8e8m0` (`e8m0`, literal-suffix alias; canonical type name is `e8m0`).
5. **Exact Rational Literals:** A trailing `r` on a whole or decimal real (`3r`, `0.1r`) produces an exact `rat` literal (`0.1r` is exact `1/10`, never rounded through binary floating point). Non-decimal fractions are written by dividing exact rationals (`1r / 3r`).

---

## 5. Atoms, Annotations, and Infix Operator Tokens

```peg
AtomLit       = '#' Name
AnnotLit      = '@' Name
InfixName     = '~' !Keyword Name '~'
```

- **Atoms (`#name` and `#_`):** `#` followed immediately by a valid `Name` produces `TokenKind::Atom`. `#_` (not followed by `NameChar`) produces `TokenKind::WildAtom`, denoting the type of all atoms. Bare `#` or `#123` is an `InvalidAtom` error.
- **Annotations (`@name`):** `@` followed immediately by a valid `Name` produces `TokenKind::Annot`. Unlike identifiers, an annotation name **MAY** coincide with a keyword spelling (e.g. `@test`), because `AnnotLit` matches `Name` directly without keyword exclusion.
- **Infix Calls (`~name~`):** `~` followed by a single non-keyword `Name` and closing `~` with no whitespace or newline inside produces `TokenKind::Infix`. Bare `~`, unterminated `~foo`, spaces inside `~ foo ~`, or wrapping a keyword `~if~` are `InvalidInfix` lexical errors. Zed has no standalone `~` operator (bitwise operations are named functions such as `bitNot` and `bitXor`).

---

## 6. String Literals, Escapes, and Interpolation

```peg
String        = '"""' (!'"""' Char)* '"""' | '"' (!'"' ![\r\n] Char1)* '"'
String1       = '"""' (!'"""' ![\r\n] Char1)* '"""' | '"' (!'"' ![\r\n] Char1)* '"'
Char          = Escape | Hole | !('\\' | '${') TextChar
Char1         = Escape | &('${' HoleText1 '}') Hole | !('\\' | '${') TextChar
Escape        = '\\' ([ntr0\\"$] | 'u{' Hex+ '}')
Hole          = '${' HoleText '}'
```

### 6.1 Single-Line Strings (`"..."`)

- Single-line strings **MUST NOT** contain an unescaped line break anywhere, including inside `${...}` interpolation holes or nested comments within holes. An unescaped `\n` before the closing `"` produces `UnterminatedString`.
- Every string literal has type `Utf8String`. There are no character literals; single characters are constructed with `from_codepoint(cp)` (total `Utf8String` for Unicode scalar `cp: int[0..=0xD7FF, 0xE000..=0x10FFFF]`) or `char32("é")` / `char32(0xE9)`, leaving `'` unambiguous for generation primes.

### 6.2 Multi-Line Triple-Quoted Strings (`"""..."""`)

Triple-quoted strings span lines and end at the first unescaped `"""` (so a triple-quoted string ending in a literal double quote escapes it as `\"`).

**Canonical Dedent Algorithm (Normative):** When the opening `"""` is followed immediately by a line break and the closing `"""` is preceded on its line by spaces and tabs only:

1. The line break immediately after the opening `"""` and the line break immediately before the closing `"""`'s indentation are removed.
2. Let `P` be the exact sequence of spaces and tabs preceding the closing `"""`.
3. Every content line that begins outside an interpolation hole **MUST** either contain only spaces/tabs (in which case it becomes empty) or start with the exact prefix `P` (which is stripped). Any non-blank line indented less than `P`, or mixing tabs/spaces incompatibly with `P`, is a lexical error.
4. Escape sequences are decoded **after** indentation stripping.
5. Any `"""..."""` literal that does not match the opening/closing line-break shape is preserved verbatim without stripping.

### 6.3 Escape Sequences

Exactly eight escape forms are valid inside strings; any other `\x` sequence is an `InvalidEscape` error:

| Escape | Meaning |
|---|---|
| `\n` | Line feed (`U+000A`) |
| `\t` | Horizontal tab (`U+0009`) |
| `\r` | Carriage return (`U+000D`) |
| `\0` | Null scalar (`U+0000`) |
| `\\` | Backslash (`\`) |
| `\"` | Double quote (`"`) |
| `\$` | Literal dollar sign (`$`, suppressing `${` interpolation) |
| `\u{H+}` | Unicode scalar value (`1` to `6` hex digits, `0 <= val <= 0x10FFFF`, excluding UTF-16 surrogates `0xD800..=0xDFFF`) |

### 6.4 String Interpolation (`${...}`)

An unescaped `${` opens an interpolation hole whose contents are lexed and parsed as a Zed `Expr` (balancing nested `{ ... }`, nested strings, and comments; note that `//` inside a single-line string hole swallows the rest of the line including `}` and is therefore rejected — use `/* ... */` inside single-line holes).

**Normative Desugaring:** `"a${e1}b${e2}c"` desugars identically to:

<pre><code>"a" ++ <b>Utf8String</b>(e1) ++ "b" ++ <b>Utf8String</b>(e2) ++ "c"</code></pre>

Because interpolation expands to ordinary `Utf8String(...)` conversion and `++`, every facet — including taint labels and physical units — propagates through interpolation with zero bypasses. Interpolating a type without a `Utf8String` conversion arrow is an ordinary missing-overload type error.

---

## 7. Comments and Documentation Comments

1. **Line Comments (`// ...`):** Run from `//` to (but not including) `\n` or EOF. `Bidi_Control` characters inside comments are still lexical errors.
2. **Nested Block Comments (`/* ... */`):** Block comments **MUST** nest (`/* outer /* inner */ still comment */`). Reaching EOF with nesting depth `> 0` emits `UnterminatedBlockComment`. Comment delimiters inside string literals are ordinary characters.
3. **Documentation Comments (`/// ...` and `//! ...`):** A line comment beginning with `///` (not `////`) is a declaration doc comment, and `//!` at module top is a module-level doc comment. The lexer/grammar discards doc comments like ordinary comments so documentation never alters parse trees. Post-parse tooling strips one optional leading space per line, attaches `//!` blocks to the compilation unit and contiguous `///` blocks to the immediately following declaration, reports dangling doc blocks, and validates `[name]` cross-references against names in scope (`--strict-links`).

---

## 8. Operators and Punctuation Tokens

Multi-character tokens are scanned longest-first matching `Operator` in `lexical.peg` and `scan_punct` in `crates/zed-syntax/src/lexer/mod.rs`:

| Length | Tokens |
|---|---|
| **3 chars** | `->?`, `...`, `..<`, `..=`, `&&&`, `\|\|\|` |
| **2 chars** | `==`, `!=`, `<=`, `<-`, `>=`, `><`, `->`, `++`, `&&`, `\|\|`, `::`, `..`, `?.`, `*.`, `#_` |
| **1 char** | `=`, `+`, `-`, `*`, `/`, `^`, `<`, `>`, `&`, `\|`, `!`, `\`, `?`, `(`, `)`, `{`, `}`, `[`, `]`, `,`, `:`, `;`, `.` |

**Tokenization edge cases (Normative):**
- `<-` is a single token; comparing against a negative number **MUST** include a space (`x < -1`, never `x <- 1`).
- `?.` and `->?` are single tokens; a lambda whose body is a hole `?` **MUST** include a space (`x -> ?`).
- `*.` is a single token; float literals require a leading digit (`0.5`), so `x*.m()` and `a * 0.5` never collide.
- `...` is a single token; currying after a range argument (`f(r: 0.., ...)`) separates cleanly on the comma.

---

## 9. Lexical Recovery and Error Catalog

The lexer provides two entry points: `lex` (stopping at the first error) and `lex_recovering` (collecting all lexical errors in source order while continuing to scan to `TokenKind::Eof`). Every lexical error carries an exact UTF-8 byte `Span`:

| Error Variant | Trigger |
|---|---|
| `ForbiddenBidiChar` | Any of the 12 `Bidi_Control` code points anywhere in source, comments, or strings |
| `UnexpectedChar` | Any disallowed ASCII or non-ASCII character outside comments and strings (including bare `@` without a valid name) |
| `InvalidNumber` | Leading zero on decimal, malformed radix literal, invalid `_` placement, float suffix on bare integer, or unknown numeric suffix (carries verified `repair` string when unambiguous) |
| `InvalidEscape` | Unknown `\x` escape or invalid/unterminated `\u{...}` Unicode scalar value |
| `UnterminatedString` | Line break inside `"..."` or EOF before closing `"` / `"""` |
| `UnterminatedBlockComment` | EOF reached while nested `/*` depth `> 0` |
| `InvalidInfix` | Unterminated `~...`, empty `~~`, spaces/newlines inside, or keyword wrapped in `~...~` |
| `InvalidAtom` | `#` not followed by `_` or a valid ASCII `Name` |
