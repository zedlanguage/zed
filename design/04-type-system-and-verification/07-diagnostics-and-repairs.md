# Diagnostics, Canonical Printing, and Verified Repair Menus

[Zed Specification](../README.md) › [Part IV — Type System and Verification](./README.md) › Diagnostics, Canonical Printing, and Verified Repair Menus

**Related chapters:** [Set-Theoretic Types](./01-set-theoretic-types.md) · [Domains and Solvers](./02-domains-and-solvers.md) · [Checking and Narrowing](./03-checking-and-narrowing.md) · [Facets, Physical Units, and Security](./04-facets-units-and-security.md) · [Numerics and Approximation](./05-numerics-and-approx.md) · [Contracts and Proofs](./06-contracts-and-proofs.md) · [Tooling and IDE](../06-tooling-and-architecture/01-tooling-and-ide.md)

---

## 1. The Four-Part Diagnostic Contract

Because Zed rejects ambiguous or unsound programs rather than silently coercing or repairing them, diagnostics are a **normative language interface** rather than optional polish. Every static rejection and advisory warning must supply **four required components**:

1. **Witnesses:** The concrete counterexample or conflicting pair from the checker's own evidence (two colliding keypaths, two incomparable arrows, two conflicting import origins, an out-of-domain literal, or — for a structural refusal — the expression and the nearest tractable fragment rule it exceeded).
2. **Address (Span + Semantic `--suppress` Identity):**
   - Source span (`file`, byte offsets, 1-based UTF-8 scalar line/column bounds) for clickable navigation.
   - Stable 64-hex-digit BLAKE3-256 **semantic address** (printed on its own `address:` line only when `--addresses` is passed; omitted from default output so readers never confront opaque codes). The address hashes:
     - diagnostic severity;
     - permanent diagnostic rule identifier (stable across compiler versions, never renamed or reused);
     - enclosing top-level declaration name;
     - whitespace-stripped hash of the offending node's source text;
     - canonical semantic witnesses (types and sites — **never** the human prose wording of the headline, so refining prose never breaks `--suppress`);
     - occurrence index among otherwise identical diagnostics in the same unit;
     - package-relative canonical path (with symlinks and `.`/`..` resolved, tagged separately from package-free absolute paths, each path segment null-terminated).
   - Line and column numbers are excluded from the hash so unrelated edits above a diagnostic leave `--suppress <address>` invariant. Moving a package preserves every package-rooted address.
   - **Suppression rules:** `--suppress <address>` silences warnings only; it never alters generated ZIR or program outputs. Attempting to suppress a rejection is a compile error; passing an unrecognized address warns and continues; passing a non-hex-address string is a usage error.
3. **Verified Closed Repair Menu:** Every repair option is written in surface Zed syntax (rewriting the whole expression or statement, never *"write A in place of B"*), ordered with repairs the checker can automatically discharge listed first. A repair is offered as a machine-applicable edit **only after the checker verifies that applying it causes the unit to check cleanly**; unchecked guidance is emitted strictly as plain explanatory text.
4. **Causal Derivation:** Every constraint and propagation step leading to the conflict (annotations, literals, operator arrows, inferred signatures, narrowings, loose-atom bubbling paths with keypath positions, and domain steps), ordered causally, showing each shared step once and referencing it by step number `[k]`. Every message uses **surface Zed terms only** — never internal kernel rule names (`T-Reindex`, `T-Fold`), internal solver names, or algorithm names.

### 1.1 Advisory Warnings, Rejections, and Opt-In Optimization Remarks

The boundary between rejections, warnings, and remarks is strictly principled (preserving `P13(2)` context- and optimization-invariance of errors and warnings):
- **Rejection (`Severity::Error`):** Anything whose violation could change runtime meaning or violate soundness.
- **Advisory Warning (`Severity::Warning`):** Strictly optimization-independent and advisory so suppressing it is always sound; emitted identically across `OptLevel::Fast` and `OptLevel::Speed` (reported only for a unit with zero rejections). Includes **`@deprecated(use: replacement)`** (`W_DEPRECATED`), which attaches a verified `RepairSafety::BehaviorPreserving` mechanical migration edit replacing calls to the deprecated declaration.
- **Optimization Remark (`Severity::Remark`):** Strictly opt-in (`--remarks=<none|all|opt|reuse|tailcall>`, default `none` with zero runtime/compile overhead and zero remark allocations) and **legitimately optimization-dependent**, surfacing structured outcomes tagged by category (`opt.reuse`, `opt.fusion`, `opt.tailcall`, `opt.simd`, `opt.layout`). **Normative:** `Severity::Remark` is **never** counted as an error or warning, is **never** promoted to an error by `--deny-warnings` or `--strict`, and MUST NEVER alter emitted `PreSpecZir`, `ResidualZir`, or native code bytes.

---

## 2. Live Workspace Model (`zed-diag`)

Diagnostics are structured first-class artifacts implemented in Layer 0 crate [`zed-diag`](../../crates/zed-diag/src/model.rs) and shared across CLI, LSP, and Agent JSON consumers:

| Type / Function | Module | Role |
|---|---|---|
| `DiagDoc` | [`model.rs`](../../crates/zed-diag/src/model.rs) | Complete diagnostic: `code: DiagCode`, `severity: Severity` (`Error` \| `Warning` \| `Note` \| `Remark`), `headline`, `labels: Vec<Label>`, `derivation: Vec<DerivationStep>`, `notes: Vec<String>`, `repairs: Vec<RepairOption>` |
| `DiagBag` | [`model.rs`](../../crates/zed-diag/src/model.rs) | Deterministic diagnostic collector with sorted, deduplicated emission (`push`, `extend_docs`, `has_errors`, `remark_count`; `has_errors` and warning counts strictly exclude `Severity::Remark`) |
| `RepairOption`, `RepairSafety`, `TextEdit`, `DiagError` | [`repair.rs`](../../crates/zed-diag/src/repair.rs) | Multi-edit surface repair classified by closed `RepairSafety` semantics and validated in $O(n + e \log e)$ against `FileMismatch`, `InvertedSpan`, `OutOfBounds`, `InvalidCharBoundary`, and `OverlappingEdits` |
| `render_plain`, `render_ansi` | [`render_text.rs`](../../crates/zed-diag/src/render_text.rs) | UTF-8 scalar-aligned plain/ANSI text renderers (`^` primary, `-` secondary, `MAX_VERBATIM_MULTILINE = 5` elision) |
| `render_json`, `render_json_batch` | [`render_json.rs`](../../crates/zed-diag/src/render_json.rs) | Zero-dependency deterministic RFC 8259 JSON serializer for LSP and Agent APIs |

---

## 3. Readability, Anti-Quadratic Scaling, and Terminal Safety

### 3.1 Short Headlines, Multi-Line Context, and Bounded Chains

1. **Concise code-form headline:** One short sentence ending in a period, displaying the offending expression in code with operand types annotated, and ending with the first verified repair rewritten in full when one exists:
   ```text
   error: Cannot compare unequal types: `x[1] : int < y[1] : rat`. Try `rat(x[1]) < y[1]` instead.
   ```
   Sub-expressions inside larger expressions name both the inner piece and its enclosing expression:
   ```text
   error: Cannot compare unequal types: `x[1] : int < y[1] : rat` in `x < y`. Try `(x[0], rat(x[1])) < y` instead.
   ```
2. **Repeated headline grouping ($`\le 10`$ bullets):** When one statement triggers the same diagnostic headline at two or more pieces, the headline prints once (without the piece), followed by bullets for the first **10** pieces in source order (each with its own notes, repair, and distinct `--suppress` address), plus `... (additional instances not shown: N)` for any remainder — keeping total output $O(n)$ across $n$ errors.
3. **Multi-line context and derivation truncation ($`\le 5`$ lines):**
   - Multi-line causes (overlapping arrows, rebindings, duplicate sentinels) and variable-binding derivation chains show all lines when $\le 5$, or the reported line plus the 4 nearest preceding lines followed by `... (additional lines not shown: N)`. This prevents $O(n^2)$ output on an $n$-step binding chain.
   - **Cycle exception:** Cycles (definedness cycles, import cycles, `UnitDef` cycles, cyclic constraint-cell reads) **always print every step of the cycle in order** so the closing edge is visible (total length bounded by declaration count).
   - **Long-line bounded window elision:** Single source lines exceeding `160` bytes (`MAX_LINE_WINDOW_BYTES`) are sliced around each label's focus byte on valid UTF-8 scalar boundaries (up to `40` bytes of leading context, `LEAD_CONTEXT_BYTES`, and `160` bytes total per window), bracketing elided prefixes/suffixes with `...` and aligning `^`/`-` underlines strictly to rendered display-cell columns within each window. Labels on the same long line whose foci fall outside an existing window are partitioned into separate bounded windows rather than clamping onto `...`, keeping rendering strictly $O(d)$ across $d$ diagnostics on an $L$-byte minified line instead of $O(L \cdot d)$.
4. **Structural refusals are never stated as falsehoods:** When a check falls outside a tractable fragment, the headline explicitly states *"The checker could not decide whether ..., so it is not proved wrong."*, followed by `because ...` in the note (and recursive type definitions where relevant). Work-bound refusals state *"Here those questions would take more work than the checker allows."* — citing deterministic work units, never wall-clock timeouts.
5. **Runtime stops (`RT` sites):** Runtime faults (machine OOM, `main` `@limits` exceeded, stack overflow, `zedc replay` record mismatch with exit status 2, runtime OOM/stack exit status 3) print in identical `file:line:col: message` diagnostic layout with `the run stopped here`. Compiled binaries retain source lines solely for operations surviving partial evaluation/staging; sites live outside ZIR hashes so layout edits never change content addresses.

### 3.2 Terminal-Safe Control and Bidirectional Character Escaping

Any diagnostic quoting program text, dependency identifiers, source lines, string literals, or printed types escapes every invisible or terminal-unsafe character as `\u{X}` (uppercase hex, no leading zeros):
- Control characters (General Category `Cc`) other than tab (rendered as 4 spaces) and line feed (layout);
- Non-ASCII spaces (`White_Space` other than U+0020);
- Zero-width format characters (e.g., U+200B, U+200D, U+FEFF) and Unicode `Bidi_Control` characters (U+202A–U+202E, U+2066–U+2069) so malicious dependencies cannot spoof terminal output or reorder displayed lines;
- String literals also escape `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, `\$` before `{`, combining marks without a visible base, private-use/unassigned/noncharacter code points — guaranteeing every printed string literal parses back to the identical string.
*(Inside programmatic `Rejection` values, strings remain unescaped; escaping occurs solely during rendering.)*

### 3.3 $O(n \log n)$ Nearest-Spelling Index

Suggestions for unresolved value, type, parameter, field, or unit names never compute general Levenshtein edit distance (quadratic under SETH). Instead, the compiler builds a linear-time prefix-hash index over visible names storing:
- exact hash;
- all 1-character deletion hashes (with and without position);
- case-folded, underscore-stripped normalized spelling (`myVar` ≡ `my_var`).

A lookup queries the written name's hash, its $\ell$ deletions, and its $\ell - 1$ adjacent-character swaps via a source-order scope sweep in $O(n \log n)$ total time, verifying candidate spellings exactly and offering the first matching visible name in lexicographic order within 1 edit slip (insert, delete, replace, adjacent swap, or case/underscore fold).

---

## 4. Verified Repair Discipline

### 4.1 Non-Narrowing Cast Rule (Normative)

A repair menu **never** offers a cast or conversion that can fail or lose information on any value the operand may hold:
- **Permitted:** `rat(n)` for `int`, `f64(h)` for `f32`, `i64(k)` for `i32`, `f64(n)` for `int` statically proved within $\pm 2^{53}$.
- **Forbidden:** `int(r)` on `rat`, `f64(n)` on unbounded `int`, `rat(x)` on unrefined `f64` (may be NaN/inf), `f64(r)` on `rat` (inexact), `int(s)` on `Utf8String` (`#invalid`), or stringifying numeric comparisons when the string parses as a number (`n < "1/3"` offers `rat(n) < rat("1/3")`, never `String(n) < "1/3"` which sorts lexicographically; `n < "x8"` offers `String(n) < "x8"`).
- **Exact-first ordering:** Where both exact (`rat`) and floating-point (`f64`) repairs satisfy a carrierless literal expression such as `q = (1 + 2) / (3 + 4);`, exact `rat` fixes are listed first (`q = (1r + 2) / (3 + 4);`, `q: rat = ...`), followed by `f64` fixes.

### 4.2 Literal Value Previews, Grouped Multi-Part Fixes, and Split Naming

- **Result preview on literal fixes:** Each fix line for a literal-carrier error annotates the resulting value (`half is 1r/2r`, `the literal is then exactly 2.5, a rat`). To avoid exponential digit materialization, exact `int`/`rat` expressions reaching through `^` print the unevaluated expression on one line (`x is 3r^200000 / 2`) rather than computing its digits.
- **Grouped multi-part value errors:** When $k \ge 2$ components of one literal value lack a carrier (`t = (1 / 2, 3 / 4);`), the checker emits **one grouped diagnostic** counting the $k$ parts, quoting the line once, listing one step per part, and offering one unified fix line per carrier (`t = (1r / 2, 3r / 4);  t[0] is 1r/2r; t[1] is 3r/4r`) in $O(k)$ total output.
- **Fresh binder/function naming in repairs:**
  - Range/domain guard repairs bind non-name arguments to the target parameter's name (or suffixed with the smallest integer $\ge 2$ not appearing in the argument or call, e.g., `x2 = x - 1; if x2 >= 0 { popCount(x2) } else { ... }`).
  - Split repairs for linear-domain refusals on function `f` name helper functions `f1`, `f2` (or the least unused integer suffixes in that unit's text, independent of external importers).
  - Integer power with possibly negative exponent (`2 ^ k`) offers exact `2r^k` (or `rat(x)^k`) first in the headline whenever the surrounding context accepts `rat`, followed by an explicit `k >= 0` guard and `f64` power.

### 4.3 `RepairSafety` Taxonomy (Normative)

Every `RepairOption` emitted by `zed-diag` carries a mandatory closed **`RepairSafety`** classification so IDEs, `zedc check --fix-plan`, and automated code-generation agents can distinguish strictly semantics-preserving edits from edits that alter control flow, public APIs, capabilities, precision, or proof obligations:

| Variant | Semantic Impact | Examples |
|---|---|---|
| `FormatOnly` | Changes whitespace, canonical layout, or redundant parentheses only | Canonical `zedc fmt` fix, removing redundant parentheses |
| `BehaviorPreserving` | Preserves runtime behavior identically for every accepted input | Exact non-narrowing widening (`rat(n)`), disambiguating qualification (`m.x`), dead-branch guard cleanup |
| `LocalControlOrFallback` | Introduces explicit local error handling or runtime refinement check without changing exported types | Local `else #notFound -> default`, guarded `if`, runtime `.refine(p)` |
| `ApiChanging` | Modifies an exported function signature, struct field, or return union | Adding `#atom` to exported return type, renaming/adding parameter |
| `CapabilityOrTargetChanging` | Alters manifest capability grants, port signatures, or target requirements | Adding a manifest `grants` entry, switching target mode |
| `PrecisionOrOrderRelaxing` | Opts into bounded approximation, unordered reduction, or fixed/quantized carriers | Adding `@approx(...)`, `unordered` reduction policy, `Fixed`/`Quant` |
| `ProofWaiver` | Introduces an explicit unchecked assumption site | Inserting `@assume(reason: "...")` (rejected under `--strict`) |

Regardless of `RepairSafety` class, every machine-applicable `RepairOption` MUST still pass `zed-check` against the unit's current content digest before application.

---

## 5. Canonical Round-Trippable Type and Code Printing

Every type printed in a diagnostic, hover, obligation report, or hole **must parse back as valid Zed syntax and satisfy `==` on `Type`** against the internal type:

1. **Minimal exact precedence:** Parentheses appear solely where the grammar layering (`Arrow`, `TypeUnion`, `TypeDiff`/`TypeOr`, `TypeAnd`, `TypeNot`, `TypePostfix`, `TypePrimary`) requires them (`int -> bool`, `String | (int -> int)`, `(int | #a) -> int`, `int -> int | #a`).
2. **Fixed-width aliases and union-name folding:** Exact integer bounds print as aliases (`i8`–`i128`, `u8`–`u128`); sets print as `Set(T)` or `Set(U) & (L .. U -> U)`. Unions fold greedily against in-scope parameterless union `type` declarations in declaration order (prelude first, e.g. `Float`, `Num`, then user modules), indexed by leaf type in $O(m)$ steps. Single-type aliases (`type MyNum = int;`) stay printed only where values originate from or preserve that alias; operations widening past a refined alias (`Digit + Digit`) print the derived range (`int[0..=18]`).
3. **Residue sets and kept powers:** Classed integer ranges print as `(x: int[lo..=hi] where x mod m == r)` (or bare without parentheses on a binding `i: int[...] where i mod m == r`), falling back to explicit ranges when shorter. Large exact integer literal types print in compact kept-power form (`2^64`, `3^200000`, `12^100000`, `-5*3^200000`) whenever shorter than decimal digits (decided without materializing digits).
4. **Canonical union member order:** Equal unions always print identically regardless of source order: numeric literals ascending → integer ranges by lower bound → `bf16`, `f16`, `f32`, `f64`, `rat` → `false`, `true`, `bool` → char literals & `char8`/`char16`/`char32` → string literals → named types & type variables (natural numeric sort so `T5 < T10`, `Part2 < Part10`) → tuples → functions → atoms (by name, then payload) → `_` last (absorbing union members when top).
5. **Preserved type variables & `Partk` DAG sharing ($`O(m \log m)`$):**
   - Written type variables keep their authored names (`T`, `U`); synthesized fresh variables draw from `T, U, V, W, T5, ...` skipping every type variable written in the file. Single-occurrence unconstrained slots print `_`; multi-occurrence slots print linked type variables.
   - Structural parts shared across a type or across derivation steps are factored once into `type Part1 = ...; type Part2 = ...;` definitions printed directly below the headline (keyed structurally in $`O(m \log m)`$), preventing exponential blowup on deeply nested tuple or union chains. Repeated identical step types print `the same type as step k`; repeated declarations of one function print its inferred type once and thereafter write `` `f` is declared here; the error above gives the type the checker found for `f` ``.
6. **Code printing (`partN` / `envN`):** Staged or residual code printed in diagnostics factors shared DAG subexpressions into `part1 = ...;` (passing rebound environments as balanced pair trees `env1`→`env2`), bounding printed code size within a logarithmic factor of distinct DAG nodes.

---

## 6. Categorized Normative Diagnostic Catalog

The tables below consolidate the normative rejection and warning families across Zed's compiler subsystems, specifying required witnesses and closed repair menus. For the live, machine-checked offline catalog of all **`386`** permanent `E_*`/`W_*`/`R_*` diagnostic rule-contract entries (`crates/zed-diag/src/diag_catalog*.rs`), query `zedc explain <CODE>` (or `zedc explain --json <CODE>`).

### 6.1 Types, Domains, Literals, Casts, and Operators

| Diagnostic Family | Required Witnesses | Closed Repair Menu |
|---|---|---|
| Unequal types compared (`<`, `<=`, `>`, `>=`, `==`, `!=` disjoint) | Offending comparison annotated with operand types; origin of each type | Non-narrowing cast (`rat(x)`, `f64(x)` within $\pm 2^{53}$, `String(x)` when text is non-numeric); literal suffix |
| Numeric literal carrier mismatch / ambiguous `/` of int literals | Literal(s), operator, expected carrier, declaration setting carrier | Exact `rat` fix first (`1r`, `y: rat = ...`), then `f64` fix (`1.0`, `y: f64 = ...`), or matching int literal (`2`) |
| `No int equals the value` (`int(7r/2r)`, unproved-whole `int(x)`) | Cast site, constant value or domain containing non-integer | `round`, `round(..., ties: #away)`, `floor`, `ceil`, `trunc`, `awayFromZero`; runtime guard `r: f64 = trunc(x); if x.isFinite && x == r { int(x) } else { ... }` |
| Value outside integer domain (`mod`, `floatMod`, bit ops, `^`, `isqrt`/`ilog2`, parameter refinement) | Call + argument domain, required domain (`int[1..]`, `int[0..<2^w]`, etc.), refinement site | Guarded `if` test (binding complex expr to fresh name), `rat` power (`2r^k`) for `^`, wider literal `width`, or `.refine(p)` |
| Loose / family atom unhandled at call, index, `if`, destructuring, or non-bubbling position | Operation, keypath position, atom(s) with introduction sites | Explicit `else #a -> d` or multi-arm `else #a -> d1, #b -> d2` (using bare atom or `#_` patterns), `match` covering each atom + `rest -> rest`, or `where` filter on level |
| Operation that always fails / unsatisfiable declared constraints | Failing operation, disjoint domain/refinement derivation | Fix constant/domain or widen type; never silently accept dead always-failing code |
| Linear / residue / opaque-predicate structural refusal | Expression, undecided constraints/atoms, nearest tractable rule | Runtime `if` / `.refine(...)`, rewrite inside tractable fragment, split helper functions (`f1`, `f2`), or rung-8 `proof { }` |
| Non-contractive, non-regular, or non-monotone recursive type | Cycle of recursive `type` declarations and offending negative/expanding occurrence | Guard recursion under a constructor (`#cons`, struct field) or remove non-monotone negation |
| Unproven non-exhaustive `match` / unreachable arm / mismatched or-pattern bindings | Missing witness value or subsuming earlier arms; differing binder sets | Add missing arm(s), remove redundant arm, align or-pattern binder names, add explicit guard |
| Machine-word widening & decimal-digit truncation *(warnings)* | Literal or wide `int` operation exceeding machine word / float precision | Explicit `rat`, narrower domain refinement, or rounded literal |

### 6.2 Facets, Physical Units, Precision, and Security

| Diagnostic Family | Required Witnesses | Closed Repair Menu |
|---|---|---|
| Malformed `UnitText`, undeclared/colliding `UnitDef`, non-constant `UnitDef`, unit cycle | Offending text/name, conflicting declarations or cycle chain | Singular/declared spelling (`m^2`, `Mbit`/`MB`, `kB`/`KiB`, `char16`/`codepoint`, `K`), top-level constant `UnitDef`, narrow import |
| Unit mismatch, invalid `.to(t)`, irrational/non-integer conversion factor, argument unit mismatch | Both units (base + shortest form), exact ratio / irrational factor, parameter site | Explicit `.to(...)`, `rat` cast before `.to(...)` on `int`, explicit `with units(u)` or `assumedUnits(u)` on parameter |
| Point-unit violation (`°C + °C`, `°C * m`, `°C > K`) | Point unit, offset (`273.15 K`), operation | Parallel linear unit (`degK`/`°K`/`K`), difference `a - b`, or `.to("K")` / `.to("°C")` |
| Logarithmic-unit violation / mismatched exponential base | Logarithmic unit, scaling shift constant, base mismatch | Ratio to reference `log(x / (1.0 with units("m")))`, matching base (`10.0^x`), `.to("log(m)")` |
| Duplicate conflicting facet / invalid `without` / `assumedUnits` placement | Conflicting facet sites, `removable: false` reason | `.to(...)`, remove duplicate, apply `@sanitizer` (for `taint`), cast (for representation facets) |
| Precision violation (`inexact(false)` / `precision(#ieee)` refusal; `==` or key on `inexact` *warnings*) | Rounding / `@approx` / `Quant` origin sites & flow chain, parameter facet | `int`/`rat` exact carrier, tolerance `abs(a - b) <= tol`, remove parameter restriction, widen `@approx` budget |
| Taint at `#clean` sink | Taint source port, flow chain (including selectors/domains), sink parameter | Named `@sanitizer` taking that type or structured bound-parameter API |
| `@cryptosafe` violation (secret index/key, secret-bounded loop, variable-time op, secret-sized alloc, non-branch-free selection, unfollowable call, non-DIT host *warning*) | Secret provenance, offending site/operation, target DIT table status | Explicit full scan `(0..<256).map(...) >< (+)`, public loop bound + top-level `if c { break; };`, `ctDivRem`, fixed-width types / `U8String`/`Utf32String`, direct call / `@cryptosafe` foreign decl |

### 6.3 Contracts, Proofs, Cost Bounds, and Symbolic / AD

| Diagnostic Family | Required Witnesses | Closed Repair Menu |
|---|---|---|
| Obligation below proof grade (`law`, `@invariant`, `@ensure`, struct law, demanded facet) | Obligation grade, concrete refutation witness or remaining open subgoals/hypotheses | Fix code, add `proof { }` / tactic / pin, strengthen `@invariant`, write runtime `.refine(p)` / guard, or `@assume` (where permitted) |
| Undecidable premise class / expansion $`\gt W`$ / number $\ge 2^{128}$ to factor | Premise, class name, predicted expansion size or wide composite | Explicit `proof { }` steps, Pratt factorization `Proof`, or narrower domain |
| Value hole, type-annotation hole, or proof hole (`?`, `E_TYPED_HOLE`) | Expected/inferred surface type or active hypotheses & goal (`zedc query --holes --json [--dot-assign]`) | Subtype-filtered in-scope candidate bindings/calls (value hole), inferred canonical type (type hole), or kernel-checked `#use` law invocations (proof hole) |
| `@cost` exceeded, `#unbounded` under claim, missing claim under `@cost(#required);`, $`\gt O(n \log n)`$ without `reason:`, bare/`Omega`/`Theta`/time-unit `@cost` | Derived bound, culprit nested loop/call, missing `reason:` | Write derived `@cost(O(...))` / `@cost(atMost(...))`, add `reason: "..."`, replace time unit with `@timeout(...)` |
| `@equivalent` invalid shape, missing `inputs:` (`--strict`/`#required`), crossover drift *(warning)* | Offending condition/branches or disagreeing input & both outputs | Rewrite to `if s < t { f(x) } else { g(x) }`, supply `inputs:` generator, update threshold `t` |
| `@fused` / `@noalloc` / `@memoized` / `memoizationArena` violation | Materialization/allocation site or impure dependency | Fuse pipeline, eliminate allocation, move pure code under `@memoized`, apply `@memoizationArena` properly |
| `integral` `#noClosedForm` / multi-parameter `integral` / non-differentiable carrier or port in `jvp`/`vjp`/`gradient`/`hvp` | Failure reason (`#notInCarrier`, `#notElementary`, `#outsideFragment`), unsupported parameter/port | Switch carrier (`int`→`rat`), capture extra parameters, remove port read |

### 6.4 Collections, Generations, Ports, FFI, Syntax, and Resolution

| Diagnostic Family | Required Witnesses | Closed Repair Menu |
|---|---|---|
| Remap collision / duplicate computed display keys / unlifted fold carrier / missing reducer law | Colliding source keypaths (or non-injective key expr), missing operator law | Drop values to set-leaf, add verified reducer `>< (op)`, fix injective key expression, handle `#empty` |
| Collection level/order/string-view errors (unviewed `s[0]`, invalid view `u::codepoints`, `patch` on positional list, `splice`/`++` on non-rank map, conflicting `order`, unnamed codec level, invalid `names` facet) | Offending slice/view/level, existing level names/views/orders | `s.char_at(i)` / `s.byte_at(i)` / `s::codepoints[0]` / `s::u8[0]` / `s::chars[0]`, `u::u8.via(utf8Text())`, `Utf8String(u)`, explicit `with names(...)`, reconcile `order` |
| Generation, block, & loop errors (`*.` on non-state, `initial` outside loop / unused / reading loop var, `mutable` keyword, duplicate `x'` on one path `E_DUPLICATE_NEXT_STATE_ASSIGN`, `.x' = ...` `E_DOT_ON_STATE_UPDATE`, redundant `x' = x` *warning* `W_REDUNDANT_SELF_NEXT_ASSIGN`, block-level `local` `E_RETIRED_LOCAL_BINDING`, unbound Form 2 `.x` `E_DOT_EXPOSED_UNBOUND_BLOCK`, mixed `.x` + bare expr `E_BLOCK_BARE_WITH_EXPOSED`, unused value *warning* `W_UNUSED_VALUE`, `break` outside loop, unguarded history read / unbounded `::frames`) | Loop/block binding, duplicate/conflicting spans, boundary | Pure binding `p2, r = p.bump(3)`, add `initial`, omit redundant `x' = x;` (auto carry-forward), single `x'` per branch, drop `local` inside blocks, bind Form 2 record or drop `.`, `_ = e;` for deliberate discards, bounded history window |
| Port, capability, EOP resilience, & stream errors (push to non-port/read view/fallible target, non-idempotent EOP `retry`/`repeat`/`hedge` `E_EOP_NON_IDEMPOTENT_COMBINATOR`, missing/conflicting/invalid overflow policy, ungranted dependency port/library, non-commuting unordered port ops, `@nonblocking` calling blocking op, `@blocking` written, invalid `main` signature/signals) | Port site, grant boundary, conflicting operations/policies | Wrap in `else`, push to valid output port, annotate `@idempotentWrite` or supply an idempotency key, add explicit overflow policy (`#block`/`#dropOldest`/etc.), add manifest grant, order via generation/data edge, `main(m: MainArgs)` |
| FFI & export errors (misaligned `@foreign` field, un-owned `consumes()`, use-after-release / double release / held buffer conflict, cross-thread stateful library, non-isolated library under `--strict`, invalid `@export` symbol/generic/C-unrepresentable type) | Foreign declaration, conflicting release/thread/export sites | Align offset, remove post-release use, pass explicit library state token, enable `isolate: true`, specify monomorphic `@export` resolutions & valid C names |
| Syntax, lexical, & resolution errors (unresolved/ambiguous name, forward use in block, rebinding in same scope, `=` in condition, bare `else` `E_SYN_BARE_ELSE`, `E_IF_THEN_MISSING_ELSE`, `E_MIXED_IF_BRANCH_FORM`, `<-` vs `< -1`, leading `0` decimal, `Bidi_Control` in comment/string, reserved word as name, `-1.abs`, parameter/argument order & arity, overlapping incomparable arrows, import cycle, stale pin hash, local struct field access outside unit) | Offending token/name, overlapping declarations/imports, full import cycle, nearest 1-slip spelling | Nearest 1-slip name, qualified import (`m.x`), `==`, `else #atom -> d` / `else _ -> d`, add `else expr` / align `if` branch forms, `x < -1`, `(-1).abs`, fresh name `y2`, specific disambiguating arrow, update pin, remove leading zero / escape Bidi |

---

## 7. Diagnostics as First-Class Values and Tooling Integration

The compiler represents diagnostics as a keyed morphism indexed by semantic diagnostic address (`Address -> DiagDoc`), unifying four surfaces without duplicating logic:
- **CLI (`zedc build` / `check` / `run` / `test` / `explain`):** Plain or ANSI formatted via `zed-diag::render_plain` / `render_ansi`, with optional `--addresses`, `--suppress`, and opt-in `--remarks=<none|all|opt|reuse|tailcall>` (`remark[R_*]:` rendered in cyan/plain, never triggering `--deny-warnings`). `zedc explain [--json] <rule-id>` provides offline rule-contract lookup, and `zedc check --fix-plan [--json]` outputs a non-mutating verified repair plan tagged by `RepairSafety` (§4.3), including mechanical `W_DEPRECATED` (`@deprecated(use: ...)`) `BehaviorPreserving` migrations.
- **LSP Server:** Every published diagnostic and quick fix carries the unit's **content address**; quick-fix edits computed for a stale content address are rejected, and edits are derived solely from the server's own verified analysis (never echoed from untrusted client diagnostics).
- **Agent JSON API:** Serialized directly via `zed-diag::render_json_batch`, exposing `code`, `severity` (`"error" | "warning" | "note" | "remark"`), `headline`, `labels`, `derivation`, `notes`, `active_constraints` (canonical surface-syntax intervals, congruences, and linear premises from the failing cell's `Constraints` store, plus exact failing conjunct and exit span on `@ensure`/`law` rejections), optional `target_blocker` (`TargetBlocker { target, backend, stage, unsupported_feature, required_mode }`; see [Codegen and Targets §5](../05-compilation-and-runtime/04-codegen-and-targets.md#5-target-port-kind-capability-matrix-and-targetblocker-contract)), and machine-applicable `repairs` tagged with `RepairSafety`.
- **Obligations Report:** The same diagnostic morphism restricted to proof obligations (grade, evidence, residual, counterexample history trace), feeding both CLI summaries and time-travel debugger replay.
