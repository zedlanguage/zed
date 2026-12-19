[Zed Language Specification](../README.md) › [Part VI — Tooling, Self-Hosting, and Compiler Architecture](README.md) › **01 — Tooling, Debugging, IDE, and Live Programming**

# 1. Tooling, Debugging, IDE, and Live Programming

Zed's tooling ecosystem is built directly on the compiler's single-assignment value graph, constraint store, keypath provenance, and incremental memo engine. Every subcommand, editor view, notebook kernel, and programmatic agent query reads the compiler's own static facts and runtime traces without introducing parallel semantics or hidden mutable state.

---

## 1.1 The `zedc` Command-Line Interface and Build Modes

### Normative Subcommands

The `zedc` driver SHALL expose a deterministic, scriptable command surface whose subcommands share a single compilation pipeline and content-addressed cache. Canonical `.zed` files remain the **sole canonical source** of every package (no separate dual binary AST/graph store synchronized against text). All interactive commands follow a **plain-text-first** convention (concise, ANSI-free text by default for human and agent token efficiency), while accepting `--json` for exact schema-versioned machine consumption:

| Subcommand | Purpose |
| --- | --- |
| `zedc --format <path>` / `zedc fmt <path>` | Format a single `.zed` file or recursively format a source tree to Zed's unique, non-configurable Wadler–Lindig canonical layout preserving comments ([Canonical Formatting](../02-lexical-and-syntax/03-canonical-formatting.md)); re-parses and proves exact structural AST equality (ignoring whitespace, line numbers, and comments) before atomically replacing each modified file via sibling temp-file move (`rename(2)`). Parse errors or AST mismatches abort only the failing file (leaving it untouched while continuing the rest of a tree walk, exiting non-zero at the end); `--check` exits non-zero on any byte difference or failure without writing. |
| `zedc check` | Run parsing, resolution, type checking, domain verification, and interleaved check/partial-evaluation without emitting machine code; accepts `--incremental`, `--dot-assign`, `--deny-warnings`, `--verify-pins`, `--remarks=<none\|all\|opt\|reuse\|tailcall>` (`--replay-only` is currently on `zedc test`; `check` support planned post-`v0.0.1`), and `--fix-plan [--json]` (non-mutating plan emitting verified repairs tagged with `RepairSafety`). |
| `zedc run` | Compile and execute a unit or entry point via the native JIT backend; `--interp` executes through the definitional kernel interpreter as a semantic oracle; `--diff-interp` compares JIT vs. kernel; `--dot-assign`, `--deny-warnings`, `--replay-record <file>`, and `--debug-nan-origin` enable syntax mode, warning gating, trace capture, and debug-only numerical NaN/divergence stage tracing (§1.4). |
| `zedc build` | Emit native executables, static/shared C libraries (`--c-library`), WebAssembly modules (`--target wasm [--wasi\|--standalone]`), or GPU kernels (`--target gpu [--gpu-backend cuda\|spirv]` for CUDA PTX and Vulkan SPIR-V); accepts `--backend <name>` (including `mlir-llvm`), `--cpu-tiers <tiers\|multi>`, `--dot-assign`, `--debug`, `--no-dwarf`, `--debug-nan-origin`, `--strict`, `--remarks=<none\|all\|opt\|reuse\|tailcall>`, `--strip`, and `--output-mode` (`--total`, `--replay-only`, and `--explain-plan` planned post-`v0.0.1`). |
| `zedc check-exe <binary> <source-or-zir>` | Independently audit a standalone AOT ELF64 executable (`< 1 MB` default `--max-bytes`, `0` compiler symbols across defined and undefined tables, `0` host `DT_RPATH`/`DT_RUNPATH` entries) paired with checked `.zed` source or `.zir` artifact (`--dot-assign`, `--json`, schema `zedc.check_exe.v1`). |
| `zedc test` | Execute inline `test { ... }` tables, `test reject <DiagRuleId>` negative controls, `@exhaustive` checks, seeded property tests, documentation code fences, deterministic verification-hardening probes (`--distrust` boundary-value probing, `--hostile` 6-profile adversarial check, `--fault-all [--fault-budget <N>]` bounded exhaustive multi-fault site exploration), and optional scaling benchmarks (`--bench [--require-pmu] [--bench-size <n>] [--bench-runs <k>]`); accepts `--only <pat>`, `--skip <pat>`, `--dot-assign`, `--replay-only`, `--mutate`, and `--no-cache` (bypassing the persistent α-invariant ZIR-hash verdict cache, §1.2). |
| `zedc bench` | Run pure-Zed `1x -> 8x` hardware-PMU retired-instruction and `RtHeap` allocation scaling benchmarks through the capability-gated `port(Pmu)` port (`--require-pmu`, `--size <n>`, `--runs <k>`, `--only <pat>`, `--skip <pat>`, `--dot-assign`, `--json`). |
| `zedc repl` | Launch the interactive incremental JIT REPL session backed by content-addressed single-function compilation, live history inspection, and a lexically hardened `MultiLineBuffer` (`crates/zedc/src/repl_multiline.rs`: balanced `()`/`[]`/`{}`, nested `/* /* */ */` block comments, `"..."`/`"""..."""` strings with `${...}` interpolation holes, identifier primes `x'`, and depth-0-only `:` meta-commands). |
| `zedc lsp` | Start the stdio Language Server Protocol (LSP) daemon serving diagnostics, `↑ #atom` inlays, hover, go-to-definition, quick fixes, live comment auto-wrap/unwrap, and incremental `CompileDag` queries. |
| `zedc live-debug` | Run time-travel checkpoint inspection, `Replay`/`Continue` live-evolution resume verification, and `--debug-nan-origin` divergence localization (§1.4). |
| `zedc doc` | Compile structured `ZedDoc` API documentation (`--out <dir>`, `--test`, `--json`, `--document-private`, `--strict-links`, `--dot-assign`) honoring `@docHidden` (omitting internal helpers from public docs without altering visibility rules); `--test` and `--strict-links` verify `[sym]`/`[param]`/`[field]` cross-links, checked doc directives (`{@link}`, `{@type}`, `{@sig}`, `{@source}`, `{@eval}`), and executable Zed fences (§1.2). |
| `zedc inspect --emit clif\|vcode` | Read-only compiler-side inspection returning deterministic per-function lowered CLIF IR or native target disassembly (`vcode`), code-byte sizes, and optimization stats (`[--fn <name>] [--json]`; never exposed to user runtime semantics). |
| `zedc explain [--json] <rule-id>` | Offline `O(1)` lookup across the complete **`393`-code** permanent diagnostic rule catalog (`crates/zed-diag/src/diag_catalog*.rs`), returning rule title, severity, summary, spec reference, bad/good examples, and `RepairSafety` tier without triggering a build. |
| `zedc skill [--full] [--json]` | Print the version-pinned summary or complete verbatim [`design/ZED_AUTHORING_PROMPT.md`](../ZED_AUTHORING_PROMPT.md) embedded directly in `zedc` (`schema: zedc.skill.v1`, zero prompt/toolchain drift). |
| `zedc skills [get <topic> [--section <prefix>]]` | Serve version-locked, topic-sliced embedded agent documentation (`core`, `types`, `collections`, `diagnostics`, `cli`, `prelude`) directly from the installed compiler. |
| `zedc spec <file> [--dot-assign] [--json]` | Extract compiler-verified function signatures, inferred effects, capabilities, contracts, `idempotent_write`, foreign calls, `@assume` waivers, and `#bug` markers (`schema: zedc.spec.v1`). |
| `zedc context <file> --budget <tokens>` | Pack a deterministic `O(V + E)` BFS dependency-graph digest of signatures, effects, capabilities, and contracts from `--entry` within `--budget` tokens (`--dot-assign`, `--json`, schema `zedc.context.v1`). |
| `zedc view <unit>` | Token-budgeted scoped reads over canonical `.zed` (`--decl <name>`, `--outline`, `--around <text>`, `--handles`) assigning deterministic `O(n log n)` shortest-unique-prefix structural handles (`#a3f1`, `#head..tail`). |
| `zedc query <unit>` | Exact structural and semantic queries over workspace, `prelude`, and `libzed`: `--refs <sym>`, `--calls <sym>`, `--uses-port <port>`, `--handle <id>`, type-directed search `--type '<sig>' [--pure] [--no-writes]` (set-theoretic subtyping `F <: Q` with units and failure atoms), `--by-hash <blake3>`, `--duplicates` (α-equivalent ZIR duplicate finder), and **`--holes [--json] [--dot-assign]`** reporting every typed `?` expression/type hole (`E_TYPED_HOLE`) with expected type, sorted subtype-compatible in-scope candidates, and verified repairs. |
| `zedc edit <unit> --expect-hash <blake3>` | Optimistic-hash checked atomic edits (`--replace-decl`, `--body`/`--body-file`, `--rename`, `--add-param`, `--default`, `--dry-run`, `--force`, `--json`; `--replace-in`, `--impact`, and `--check-only` planned post-`v0.0.1`) that write canonical formatted `.zed` only after `zedc check` succeeds. |
| `zedc diff <revA..revB> [--impact] [--dry-run] [--json]` | α-invariant semantic diff comparing declarations, exported types, grades, and ports across revisions (ignoring formatting, comments, and non-exported local renames), emitting a topologically ordered breaking-change worklist with `RepairSafety` tags, machine-readable **`capability_escalation`** authority auditing (`readsExternal`, `writesExternal`, capabilities, `@foreign`, `@assume`, `#bug`), and an optional deterministic `--dry-run` external effect plan preview. |
| `zedc mcp` | Thin stdio Model Context Protocol (MCP) facade over the live incremental `CompileDag`/LSP server exposing `view`, `query`, `edit`, `rewrite`, `diff`, `dev`, `explain`, `obligations`, `ports`, and `skills` with zero cold-start overhead. |
| `zedc merge-driver` | Optional Git 3-way semantic merge driver (`.gitattributes` `merge=zed`) performing canonical declaration-level structural merges on plain `.zed` files while keeping Git 100% authoritative. |
| `zedc rewrite '<pattern>' --to '<template>'` | Typed `$A..$Z` metavariable structural rewrite-by-example over canonical `.zed` / ZIR (`--scope <decl>`, dry-run by default, `--apply` to write, optional `--verify-equiv` calling `verify(equivalence, witness)`). |
| `zedc dev --json <unit>` | Stateless single-shot IDE/agent snapshot returning `unit_hash`, `interface_fingerprint`, diagnostics, symbols, binding summaries, and obligations without LSP daemon startup overhead. |
| `zedc mem [--json]` | Project `zed-zir::ModuleRcPlan` and `EdgeFact::{repr, alias}`: unboxed vs. heap-RC counts, static/dynamic `TryReuse` hits/misses, outcome-conditioned restitutions, residual-shell field takes, `Shareable` atomic transitions, `::frames` ring widths, and `@preallocated`/`@stack` budgets. |
| `zedc size [--json]` | Report per-function, per-`mix`-specialization, and per-runtime-helper byte breakdowns, shortest reachability retention chains from `main` / `@export`, and actionable size-reduction hints. |
| `zedc targets [--json]` | Print the 7-target port-kind capability matrix, required strictness tiers, target/backend lifecycle status (`release` / `planned`), and detected linker/toolchain readiness (`cpu` [`cranelift` + `pure-zed`], `wasm`, `gpu` [CUDA + Vulkan SPIR-V], `c-library` active vs. `cluster`, `hdl`, `mcu` planned). |
| `zedc proof update \| check \| inspect` | Manage canonical `zed.proof` witness artifacts (`update` runs workspace search; `check` verifies via `--replay-only`; `inspect` prints per-obligation certificate summaries and interface pins). |
| `zedc abi dump --json` | Emit canonical C ABI metadata (structs, explicit `_pad` offsets, `TypeNamePlan` shape IDs, exported symbols, and `ABI_HASH`) for `--c-library` targets. |
| `zedc cover` | Perform static reachability analysis, deterministic witness synthesis, and failure-atom exit-site auditing (§1.3). |
| `zedc ports` | Walk the static call graph and report every port, capability, isolation domain, shortest reachability path, cross-target `linkPlan` host-path leak audit, and structured `scope`/`premises` TCB summary (§1.3). |
| `zedc trace <file>` | Record a deterministic canonical JSONL execution and port trace (`-o`/`--out`, `--stack-limit`, `--mock-ports`, `--mock-spec`, `--json`, `--dot-assign`) for bit-for-bit verification with `zedc replay --check <trace> <file>`. |
| `zedc replay` | Re-execute a recorded port trace (and optional live-edit sequence) bit-for-bit against the recorded `--option` set. |
| `zedc pin` | Lock transitive package digests, `zed.proof` digests, native library closures, and external toolchain digests in `zed.pins`. |
| `zedc kernel` | Run the Jupyter execution and inspection kernel over ZeroMQ (§1.5). |
| `zedc info` | Print compiler version, target triple, prelude BLAKE3 digest, and active workspace configuration. |

### Normative Build Strictness Tiers

Compilation strictness is strictly monotonic across three modes:

1. **Default (`zedc build` / `zedc check`):** Accepts programs whose types, refinement obligations, and explicit `else #atom -> fallback` handlers are sound; emits warnings for `#bug(m)` broken-invariant exits, unresolved documentation fences, and unexercised obligations.
2. **Strict (`--strict`):** Rejects every `#bug(m)` exit, every unresolved `Assumed(site)` boundary outside explicit FFI declarations, every doc-fence mismatch, and every compiler warning.
3. **Total (`@total`; CLI `--total` planned post-`v0.0.1`):** Requires every reachable function in the target unit to pass checked termination (structural descent or ordinal measure), every failure atom to be explicitly handled or declared in the return type, and zero runtime traps on the program's own state.

### Debug vs. Optimized Value-Identity Invariant

**Normative:** Every observable value produced by `zedc build --debug` SHALL equal the value produced by an optimized `zedc build` on the same inputs, bit-for-bit, including exact IEEE 754 floating-point results (unless the source itself explicitly opts into `@approx(relErr:, absErr:)` bounds; see [Numerics and Approximation](../04-type-system-and-verification/05-numerics-and-approx.md)). Debug mode MAY change execution speed, retained allocation lifetime, and attached provenance metadata; it MUST NEVER change program semantics.

### Diagnostic Test Builds

For compiler verification, runtime auditing, and memory-safety regression testing, `zedc` supports four composable diagnostic runtime configurations (none of which alter observable pure values):

| Build Mode | Mechanism | Defect Class Caught |
| --- | --- | --- |
| **Counting** | Exact live allocation, reference-count, and frame-slot counters asserted balanced at scope and process exit. | Memory leaks, unbalanced Perceus increments/decrements, retained dead arenas. |
| **Checked** | Runtime validation of every narrowed domain assertion, array bound, and tag invariant alongside static proofs. | Soundness regressions in domain narrowing or unsafe FFI boundary marshaling. |
| **Guard-page** | Page-aligned heap allocations bracketed by `PROT_NONE` guard pages on buffer boundaries. | Out-of-bounds native/FFI reads or writes and stack/buffer overflows. |
| **8-bit address collision** | Forces hash-table and memo-key buckets into a deliberate 8-bit collision space. | Latent hash-collision bugs, order-dependent iteration over hash maps, or `O(n^2)` collision fallbacks. |

---

## 1.2 Testing, Doc-Fence Verification, and Mutation Testing

### Inline `test` Tables as Structured Data

Unit tests in Zed attach directly to the definitions they verify as structured `test { ... }` trailer tables rather than imperative scripts:

<pre><code>clampUnit(x: <b>int</b>) -&gt; <b>int</b> = <b>if</b> x &lt; 0 { 0 } <b>else</b> <b>if</b> x &gt; 10 { 10 } <b>else</b> { x } <b>test</b> {
  -5 -&gt; 0,
  4 -&gt; 4,
  99 -&gt; 10,
}</code></pre>

**Normative:**

- A `test { ... }` trailer is ordinary checked Zed data whose `input -> expected` rows are type-checked against the attached definition's signature (including its domain refinements and failure-atom return type).
- **Negative compile-time controls (`test reject <DiagRuleId> { ... }`):** Package test suites MAY declare negative tests asserting that an embedded snippet is statically rejected with a specific diagnostic rule identifier (`DiagRuleId`); a `test reject` block that unexpectedly passes checking fails `zedc test`.
- **Deterministic fixture tracking (`tracked("fixtures/...")`):** Test rows referencing external fixture files via `tracked("fixtures/...")` record the fixture's BLAKE3 digest in the test dependency cone so edits to any fixture trigger exact incremental re-execution and prevent untracked workspace reads.
- **`--replay-only` verification:** `zedc test --replay-only` verifies all `zed.proof` witnesses via cold-cache `zed-verify` replay with tactic and e-graph search disabled.
- **Test selection filters (`--only` / `--skip`) and seeded deterministic property shrinking:** `zedc test --only <pattern>` and `--skip <pattern>` deterministically filter suites by qualified declaration/row name; property tests (`Rung 7` / `@equivalent` suites) accept an explicit deterministic seed and shrink failing witnesses in `O(n log n)` total work (halving integers toward `0` and halving collections without quadratic single-element deletion).
- `@exhaustive` instructs the test runner to enumerate the entire finite input domain of a function (for example, all `2^32` bit patterns of a unary `f32 -> T` routine, or every member of a bounded integer or enum domain) in parallel across worker threads.
- **Dependency-cone selection & persistent α-invariant ZIR-hash verdict cache:** When a source file changes, `zedc test` computes the reverse dependency cone in the verified call/value graph and executes only tests whose transitive dependencies changed, while guaranteeing identical pass/fail outcomes to a full suite run. In addition, `zedc test`, `@exhaustive`, `zedc doc --test`, and `zedc test --mutate` persist pass/fail verdicts in `build/cache/tests/` keyed by `(alpha_zir_hash, target_profile, rt_abi_hash, diag_build_mode, sorted_fixture_digests, seed)`. Pure tests (`!readsExternal && !writesExternal` inferred statically with dead-branch exclusion) and tests whose external ports are bound strictly to deterministic `test with p = e` doubles are auto-classified as cacheable (live external-port tests always re-run; zero extra syntax required), eliminating redundant re-execution across formatting, local renames, file moves, and branch switches. Cache eviction uses deterministic explicit pruning (zero heuristic LRU) and `--no-cache` forces fresh execution.
- **Cost-drift reporting:** Every test run records measured runtimes keyed by content address alongside predicted symbolic cost (`f::cost`), printing an informational drift report sorted by measured-to-predicted ratio (with no arbitrary pass/fail timing cutoff).

### Zero-Shot Agent Learnability Harness (`zed-evals`)

To measure machine-readability and specification clarity quantitatively (Goal `G4`), the toolchain ships a deterministic **zero-shot agent learnability harness (`zed-evals`)** evaluated against the 31-program falsification corpus. Evaluated agents receive **only** `zedc skills` (plus the thin repository `SKILL.md` pointer) and `zedc`'s 4-part diagnostics (`RepairSafety`, `active_constraints`, `zedc explain`, `zedc dev --json`) — zero external hints or undocumented prompt crutches. `zed-evals` tracks pass rate, turn count, check cycles, and token consumption across releases as an objective regression metric for Zed's syntax, diagnostics, and CLI ergonomics.

### Structured `ZedDoc` Format, Static Site Compiler, and Executable Fences (`zedc doc`)

**Normative:** `zedc doc <path> [--out <dir>] [--test] [--json] [--document-private] [--strict-links] [--dot-assign]` compiles structured API documentation from single `.zed` units or whole multi-package workspaces (discovering `zed.manifest` packages and `.zed` modules in deterministic lexicographic order while skipping hidden, `build/`, and `target/` directories), honoring `local` visibility (unless `--document-private`) and **`@docHidden`** (excluding internal helpers from public documentation without altering module visibility or type-checking rules).

- **Module and declaration comments (`//!` and `///`):** Leading `//!` lines (or top-of-file `///` lines separated by a blank line from the first import or declaration) document the module itself. Preceding `///` lines document `fn`, `method`, `struct` (including inline `///` on individual fields), `interface` (including its `law` members), and `type` declarations; exact relative indentation inside fenced code blocks and `$$ ... $$` math blocks is preserved.
- **CommonMark, GFM tables, and structured sections:** Documentation bodies support full CommonMark (headings, paragraphs, emphasis/strong/strikethrough, inline code spans, nested ordered/unordered lists, blockquotes, GFM pipe tables, thematic breaks, links, backslash escapes). Standard level-2 headings (`## Type Params`, `## Params`, `## Fields`, `## Variants`, `## Returns`, `## Fails`, `## Invariants`, `## Laws`, `## Example` / `## Examples`, `## Notes`) accept structured bullet definitions `- [name]: description` (merging inline field `///` docs into `Fields`).
- **Checked `[sym]` / `[label][Target]` cross-links and legacy directives:** Shorthand `[name]` and reference `[label][Target]` links resolve in strict lexical order: (1) own declaration parameters, type parameters, and struct/interface fields (rendered as distinct parameter/field chips), (2) failure atoms `[#atom]` (rendered as atom pills), (3) same-module declarations and members (`[foo]`, `[Point.dist]`, `[Point::x]`), (4) imported symbols and aliases, and (5) workspace-qualified paths (`[mod.sym]`, `[pkg.mod.sym]`). Unresolved cross-links and bogus `## Params` / `## Type Params` / `## Fields` names fail `zedc doc --test` (and `--out --strict-links`) with deterministic closest-match suggestions. Legacy inline directives (`{@link sym}`, `{@type T}`, `{@sig sym}`, `{@source sym}`, `{@eval expr}`) remain fully supported and verified under `zedc doc --test`.
- **Zed-default auto-formatted code fences and executable verification:** Bare ```` ``` ```` fences default to `zed`. Under `--out`, Zed fences (unless tagged `pseudo` or containing `✗`) are canonically auto-formatted via `zed_syntax::format` (falling back safely for partial snippets) and syntax-highlighted via `zed_syntax::lex`, while non-Zed fences (`rust`, `c`, `json`, `text`, etc.) preserve exact whitespace verbatim. Both `zedc test` and **`zedc doc --test`** parse, check, and execute every Zed fence (honoring `no-run`, `pseudo`, and `✗` expected-error markers, matching 4-way differential parity).
- **Offline LaTeX-to-MathML rendering:** Inline `$...$` (guarding currency literals like `$5 and $10`, honoring `\$` escapes, and ignored inside code spans/fences) and display `$$...$$` math blocks compile directly to self-contained HTML5 `<math xmlns="http://www.w3.org/1998/Math/MathML">` elements with zero external JavaScript or CDN dependencies, supporting grouping, sub/superscripts and big-operator limits, `\frac`, `\sqrt`, `\binom`, `\left`/`\right` delimiters, `cases` and matrix/aligned environments, Greek letters, font/text macros, accents, and standard mathematical operators.
- **Deterministic static site output (`--out <dir>`):** Emits a self-contained offline HTML site (`index.html`, `modules/<pkg>/<mod>.html`, `assets/style.css`, `assets/search.js`, `assets/search_index.json`) with byte-identical rebuilds and `O(N log N)` whole-codebase scaling.

#### Normative Docstring & Commenting Standard

For all durable Zed modules, libraries, and compiler/application packages (as opposed to throwaway REPL experiments or one-off scripts):

1. **Module header (`//!`):** Every `.zed` file MUST begin with a `//!` module docstring stating the module's responsibility, architectural layer/invariants, and primary exports.
2. **Declaration & field docstrings (`///`):** Every public declaration (`fn`, `method`, `struct`, `interface`, `type`) and durable `local` helper MUST carry a preceding `///` CommonMark docstring opening with a single concise summary sentence, followed as appropriate by structured level-2 headings (`## Type Params`, `## Params`, `## Fields`, `## Variants`, `## Returns`, `## Fails`, `## Invariants`, `## Laws`, `## Examples`, `## Notes` — including asymptotic time/space complexity or `@cost(...)` expectations where non-trivial). Document non-obvious struct fields with inline `///` lines.
3. **Checked cross-links vs. code spans:** Write `[param]`, `[field]`, `[#atom]`, `[Type]`, `[Type.method]`, `[Type::field]`, and `[mod.sym]` for compiler-verified cross-links. Always wrap non-link square brackets (`[int]`, `xs[i]`, `int[0..=15]`, `[0, n)`) in backticks `` `...` `` so `zedc doc --test --document-private --strict-links --dot-assign` passes with zero unresolved links.
4. **Executable examples:** Prefer minimal runnable ```` ```zed ```` doc fences verified by `zedc doc --test`; explicitly tag compile-only snippets ```` ```zed no-run ```` and illustrative sketches ```` ```zed pseudo ````.
5. **Inline `//` comments:** Explain *why* (invariants, boundary proofs, Perceus `RC=1` ownership requirements, complexity rationale, or non-obvious algorithm steps) rather than restating obvious code; rely on `zedc fmt` Markdown-aware comment reflow (`<= 110` cols).
6. **Hiding internal plumbing:** Apply `@docHidden` only to internal cross-module plumbing that must remain importable without polluting public API reference pages.

### Boundary-Condition and Formal-Spec Mutation Testing (`zedc test --mutate`)

Standard code coverage measures only whether an expression executed, not whether the test suite distinguishes correct boundary logic from off-by-one or operator errors. `zedc test --mutate` performs deterministic, compiler-integrated boundary mutation testing over checked AST/ZIR nodes (`[Offutt96]`, `[Kuhn99]`, `[Laurent16]`).

**Normative Mutation Operators (`H1`–`H13`):**

| ID | Written Node | Mutants Generated | Probe Needed to Detect |
| --- | --- | --- | --- |
| `H1` | `<`, `<=`, `>`, `>=`, `==`, `!=` | Strictness neighbor (`<` ↔ `<=`, `>` ↔ `>=`, `==` ↔ `!=`) | Tie point (`a == b`) |
| `H2` | `<`, `<=`, `>`, `>=` on `int` (non-literal operand) | Right bound shifted inward/outward by 1 (`a < b - 1`, `a <= b + 1`, `a > b + 1`, `a >= b - 1`) | Adjacent interior/exterior integer point |
| `H3` | `<`, `<=`, `>`, `>=` on non-`int` (`rat`, `f32`, `f64`) | Reversed comparison (`<` ↔ `>`, `<=` ↔ `>=`) | Point off the tie |
| `H4` | Inline `int`, `rat`, or float literal | ±1 unit of last written digit (omitting neighbors already covered by `H1` or `H12`) | Rows on both sides of the constant |
| `H5` | Written unary `-` (non-literal) | Removed (`-x` → `x`) | Nonzero operand |
| `H6` | Root of an arithmetic tree (not binary `-`, not under unary `-`) | Unary negation inserted (`-(...)`) | Nonzero expression value |
| `H7` | `&&`, `\|\|` | Swapped (`&&` ↔ `\|\|`), each operand dropped, `!` inserted before each non-negated operand | Row where each operand independently decides |
| `H8` | Written `!` | Removed (`!p` → `p`) | Any reaching row |
| `H9` | `if c { a } else { b }` | Replaced by `a`, replaced by `b`, condition negated (unless written `!`) | Row through each branch with `a != b` |
| `H10` | `+`, `-`, `*`, `/`, `div`, `mod` | `+` ↔ `-`, `*` ↔ `/` (where `/` is defined), `div` ↔ `mod` | Row where the two operators differ |
| `H11` | `-`, `/`, `div`, `mod`, `int ^ int`, string `++` | Operands swapped | Row with distinct non-symmetric operands |
| `H12` | Expression range `a..<b`, `a..=b` | High-end strictness flipped (`..<` ↔ `..=`) | Row depending on endpoint `b` |
| `H13` | `match` arm `p where c -> a` | Guard dropped (`p -> a`) | Row matching `p`, failing `c`, reaching a differing later arm |

**Normative Exemptions and Detection Rules:**

1. **Declared-constant exemption:** Declared constant definitions (`limit = 10`, named constants, and parameter defaults) represent specification requirements rather than inline slips and are NOT mutated by `H4`.
2. **Build-stage equivalence skipping:** Duplicate mutants covered by another operator are never emitted, and any mutant proved semantically equal to the original by build-time partial evaluation or canonicalization (or rejected as ill-typed) is skipped rather than reported as surviving.
3. **Formal-specification mutant detection:** A mutant is **killed** not only when a `test` row fails, but also when the verification discharge ladder refutes any attached `law`, `@ensure`, or `@invariant` on the mutated definition (`[LemmaScript]`). Conversely, planned post-`v0.0.1` `zedc test --mutate --laws` mutates `law` and `@ensure` clauses to expose vacuously weak specifications.
4. **Stable suppression hashes:** A surviving mutant that is genuinely benign MAY be suppressed only by a stable hash pairing the rule ID, canonical AST site path, and witness digest (planned post-`v0.0.1` `--suppress <hash>`), so any edit to the surrounding expression invalidates the suppression automatically.

---

## 1.3 Coverage Auditing (`zedc cover`) and Port Auditing (`zedc ports`)

### `zedc cover` — Static Reachability, Witnesses, and Failure Sites

**Normative:** `zedc cover` inspects every `match` arm, `if`/`else` branch, domain-narrowed refinement split, and `else #atom -> fallback` handler in the checked program and classifies each site into exactly one of three states:

1. **Reached:** Exercised by at least one `test` row (or proved tautologically reachable with a synthesized input).
2. **Unreachable:** Proved statically impossible by the domain and set-theoretic type checker (reported with the refuting premise spans).
3. **Undecided / Uncovered:** Statically feasible, not exercised by current tests. For every uncovered site inside the tractable constraint fragment, `zedc cover` deterministically synthesizes a **minimal witness input** satisfying all path constraints and verifies via provenance that evaluating the function on that witness reaches the target site.

In addition, `zedc cover` lists every **failure-atom exit site** (`#atom` construction or uncaught propagation) together with the caller chain that handles or exposes it.

### `zedc ports` — Linear Call-Graph Capability Audit

**Normative:** Because ports and effects are passed explicitly as typed values rather than ambient globals ([Ports, Capabilities, and Units](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md)), `zedc ports` audits every external boundary of a binary or package in a single `O(|V| + |E|)` linear walk of the call graph. Its report lists, for every reachable port:

- The port type, direction (input/output/bidirectional), and declared `commutes` / ordering property.
- Active security policies, taint labels, isolation compartment (process, sandbox, or Wasm), and resource limits.
- Every explicit capability grant and the **shortest call path** from `main` (or the exported entry point) to the site that invokes the port.
- Under `zedc ports --json` (and cross-target builds), the static `linkPlan` host-path leak audit verifying zero ambient host library/sysroot paths leak into target link plans, plus the structured `scope`/`premises` TCB summary ([Self-Hosting and Bootstrap §2.3](./02-self-hosting-and-bootstrap.md#normative-fixpoint-hermeticity-and-determinism-checks)).

No hidden ambient I/O can escape `zedc ports`: if a port does not appear in the report, the compiled binary cannot perform that effect.

---

## 1.4 Debugging, Keypath Provenance, and DWARF 5

### Keypath-Tagged Precise Logging and Relative Debugging

Every intermediate value in a Zed computation has a canonical **keypath** addressing its lexical binding, call stack, loop generation `t`, or collection element key ([Kernel Calculus](../03-core-calculus-and-semantics/01-kernel-calculus.md)). In debug and diagnostic runs:

- **Precise logging:** Any expression or region can record a keypath-indexed trace of facts without perturbing pure execution order.
- **Relative debugging:** `zedc run --diff-interp` compares every keypath-addressed fact produced by compiled native code against the definitional kernel interpreter (`--interp`) on the same input stream and pinpoints the **earliest divergent keypath** in topological dependency order rather than the final corrupted output.
- **Debug-only numerical NaN/divergence provenance (`--debug-nan-origin`):** Under `zedc run --debug-nan-origin`, `zedc build --debug --debug-nan-origin`, and GPU verification harnesses (`gpu-verify`), the runtime records stage-level provenance identifying the first fused stage or kernel where a NaN or accuracy divergence against exact `zed-kernel` reference outputs originates, surfacing it directly in the keypath provenance inspector. Strictly debug/audit-only: `--debug-nan-origin` MUST NEVER alter release codegen or observable program semantics (`P13(2)`).

### Normative Three-Condition Debug-Rewrite Admission Filter

Optimized builds aggressively fuse loops, specialize staged terms, and rewrite algebraic graphs. Under `zedc build --debug`, optimizations that obscure source-level stepping or inspectability are prohibited. Specifically, an optimization rewrite is **admitted under `--debug` if and only if all three conditions hold**:

1. **(a) Single source line:** Every ZIR node consumed and produced by the rewrite originates from the same source line span.
2. **(b) Single region instance:** The rewrite does not cross a lexical scope, loop generation, or region-allocation boundary.
3. **(c) No live line loses code:** Every executable source line that was live before the rewrite retains at least one emitted instruction carrying its `is_stmt` marker afterward.

**Normative Exemptions:** Two compiler transformations are explicitly exempt from the 3-condition filter because they preserve or clarify semantic contracts without breaking stepping:

- **Plan-assertion elimination:** Removing a statically discharged assertion whose witness is already recorded in the constraint store.
- **Bounded-queue lowering:** Lowering a bounded stream/wave channel to its deterministic ring buffer, which preserves every wave boundary and keypath identity.

### DWARF 5 Emission and Parallel Task Inspection

**Normative:**

- `zedc build --debug` (and `zedc build --debug-info` for optimized builds with symbols) emits standard **DWARF 5** debug sections (`.debug_info`, `.debug_line`, `.debug_loclists`, `.debug_frame`) covering:
  - Exact statement markers (`is_stmt`) mapped from canonical spans.
  - Function and inlined call trees (`DW_TAG_subprogram`, `DW_TAG_inlined_subroutine`).
  - Statically specialized / partially evaluated bindings (`DW_AT_const_value`) so staged constants remain inspectable in `gdb` and `lldb`.
  - Tagged unions and failure-atom returns (`DW_TAG_variant_part` / `DW_TAG_variant`).
  - Complete unwind tables (`.debug_frame`).
- **Zero code-byte perturbation:** Enabling DWARF emission on an optimized build MUST NOT change a single emitted machine-code byte (`.text` byte-identical with and without debug sections).
- **Parallel debugger hooks:** Under work-stealing parallel execution, each worker thread maintains two read-only thread-local inspection pointers — `zed_debug_task` (identifying the active fork-join task descriptor and parent link) and `zed_debug_keypath` (pointing to the active structured keypath frame) — enabling `gdb` / `lldb` pretty-printers to display logical Zed call stacks and keypaths across parallel workers without locks or synchronization overhead.

---

## 1.5 Incremental Language Server (LSP), Editor, Jupyter Mode, and Agent JSON API

### Self-Hosted Incremental Language Server

The Zed Language Server is implemented on top of the compiler's own incremental query and memoization engine (see [Interleaved Checking and Partial Evaluation](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md)).

**Normative Architecture Requirements:**

1. **Strict manifest version check:** Every project manifest pins `compiler = "major.minor.patch"`. The LSP verifies exact major/minor compatibility before serving semantic queries, preventing silent drift between editor diagnostics and CLI builds.
2. **Refcounted zero-threshold memo eviction:** Cached query outputs are evicted deterministically by reference count whenever no live dependency edge points to them, in `O(1)` amortized time per dropped edge. There are **no** heuristic LRU size caps, byte watermarks, or time-based eviction timers that could alter cache behavior non-deterministically.
3. **Keyed virtual-DOM tree diff and dirty-cone recomputation:** Incremental editor views (diagnostic trees, outline hierarchies, margin dependency graphs, and pinned visualizer outputs) diff structured output trees by canonical keypath in `O((h + d) log n)` time (tree height `h`, changed entries `d`, total nodes `n`), after topological dirty-cone recomputation in `O(c log c)` time for `c` affected dependency nodes.
4. **Domain-layer isolation on fact removal:** Removing a constraint or source fact invalidates exactly the queries that read it and produces output identical to a fresh compilation run. Per-domain-layer dependency edges ensure that an edit changing only one domain layer (for example, parity/congruence facts) re-evaluates only queries depending on that layer rather than re-running unrelated layers (such as intervals). Full incremental recomputation runs through the compiler's memoized dependency graph rather than DRedL, because widening operators are non-monotone under deletion.

### Editor Features, Inlays, and Dependency Views

The IDE integration (VS Code extension in `zed/tooling/vscode_ext/`, publisher `zedpl`, paired with `editors/textmate/zed.tmLanguage.json`, and the browser-hosted Wasm editor) surfaces compiler facts directly in place:

- **Full constraint-store hovers and side panel:** Hovering any expression or symbol displays every fact stored at its keypath address: inferred and declared types, active domain constraints (intervals, congruences, finite sets, relational bounds), physical units and security/taint facets, binding time and staged constant value, failure atoms and their discharge sites, asymptotic cost and depth (`f::cost`), termination measure, relied-on laws and verification grades, and clickable premise spans linking back to the source facts that established each entry.
- **Inlay hints:** The editor renders non-intrusive inline annotations for:
  - Inferred binding types and physical units.
  - Implicit grouping or materialization boundaries in queries and pipelines.
  - **Failure-propagation inlays (`↑ #atom`):** Every call site or expression that can propagate an unhandled failure atom displays an inline `↑ #atom` marker showing exactly which failure atoms travel upward from that site.
  - **Tool-only pure watch probes (`//> expr`):** Inside the LSP and Sketchbook, a comment line starting with `//> <expr>` evaluates `<expr>` live in place as an inlay (strictly pure expressions only, cached by α-invariant ZIR hash, with a one-click code action to promote the probe and observed output into an inline `test { ... }` row). Because `//>` is a comment, it is completely ignored by `zedc build`, excluded from ZIR and unit `@hash` digests, and adds zero core grammar complexity (`P13`).
- **Semantic type-directed & α-hash duplicate search (`zedc query`):** `zedc query --type '<sig>' [--pure] [--no-writes]` searches workspace, `prelude`, and `libzed` declarations in `O(n log n)` via set-theoretic subtyping (`F <: Q`) prefiltered by `O(1)` `CarrierMask` bitsets — matching physical units (`f64 with units("m") -> f64 with units("m/s")`), failure atoms (`-> T | #notFound`), and effect filters. `--by-hash <blake3>` and `--duplicates` index `zed-zir::alpha_hash_func` to locate α-equivalent definitions across packages.
- **Dependency margin and cone folding:** A column beside the editor renders edges from the ZIR value graph projected onto source lines (with loop/recursion back-edges visually distinguished). Selecting any line highlights its exact upstream and downstream cones, supports folding the buffer to that cone (`O(n)` with a visited set), and allows dragging bindings within their partial order while **rejecting** any drag that would cross a rank-sensitive order (match arms, overloads, grammar alternatives, return components, generators, or emit sites).
- **Verified closed-menu quick fixes:** Compiler diagnostics emit machine-checkable repairs from a closed, typed repair menu ([Diagnostics and Repairs](../04-type-system-and-verification/07-diagnostics-and-repairs.md)). Before applying a quick fix, the LSP verifies that the source buffer digest matches the diagnostic snapshot and that the rewritten unit passes `zedc check`; stale or ill-typed edits are rejected atomically.
- **In-browser WebAssembly editor:** The compiler targets `wasm32`, allowing the full editor, type checker, incremental recomputation engine, and visualizers to run completely client-side in a browser without any remote compilation server.

### Jupyter Notebook Mode (`zedc kernel`)

`zedc kernel` (`crates/zedc/src/protocol_commands.rs`) implements a deterministic JSON-framed stdio Jupyter-compatible execution and inspection kernel (`[--connection-file <p>] [--once]`, handling `kernel_info_request`, `execute_request`, `inspect_request`, and `shutdown_request`). Full ZeroMQ wire transport with HMAC-SHA256 message signing and `jupyter-lsp` integration over the shared incremental `CompileDag` memo cache are planned post-`v0.0.1`.

### Agent JSON API, `zedc mcp`, Semantic Diff, and Command Contracts

To support automated refactoring tools, proof assistants, and code-generation agents without brittle text scraping, `zedc` exposes a deterministic, schema-versioned JSON surface pairing four RPC queries with stateless CLI commands (`zedc dev --json`, `zedc explain --json` [393-code catalog], `zedc skill --full`, `zedc skills`, `zedc spec --json`, `zedc context --budget`, `zedc check-exe --json`, `zedc view`/`query` [`--holes --json`]/`edit`/`rewrite`/`diff` [`--dry-run` + `capability_escalation`], `zedc test` [`--distrust`/`--hostile`/`--fault-all`/`--bench`], `zedc bench --require-pmu`, `zedc check --fix-plan --json`, `zedc mem --json`, `zedc size --json`, `zedc targets --json`, `zedc abi dump --json`), plus a thin stdio **`zedc mcp`** facade wired directly to the live incremental `CompileDag`/LSP server (eliminating cold-start overhead) and an optional Git 3-way semantic **`zedc merge-driver`** (`.gitattributes` `merge=zed`) performing canonical declaration-level merges on plain `.zed` files while keeping Git authoritative:

| Endpoint | Input | Output |
| --- | --- | --- |
| `explain(value)` | Unit + keypath address (and optional run trace) | Complete static constraint-store record (`active_constraints`), derivation tree of premise spans, and (when traced) runtime provenance tree. |
| `obligations(unit)` | Unit path or digest | Every open verification obligation, domain refinement, termination measure, and **transitive `Assumed(site)` foreign assertion** with exact source spans and `RepairSafety`-classified closed repair menus. |
| `check(proof)` | Candidate proof term / law witness + target obligation ID | Structured verdict from the sealed proof kernel (`Accepted(cert)` or `Rejected(mismatch_span, expected, actual)`). |
| `verify(equivalence, witness)` | Original unit, transformed unit, and optional rewrite witness | Formal equivalence verdict certified by the compiler's equality/certificate checker, backing both LSP refactorings and `zedc rewrite --verify-equiv`. |

Every CLI diagnostic and JSON schema is tested under two dedicated conformance classes — **`command-contracts`** (exact exit codes, plain-text-first output stability, `--expect-hash` atomicity, `--replay-only` isolation, `TargetBlocker` stages) and **`agent-surface`** (schema stability of `zedc dev --json`, `active_constraints`, `RepairSafety`, `zedc explain`, `zedc skills`, and `zed-evals` zero-shot learnability). Together with Gardel Tier-A semantic compatibility diffing (`compat-diff`), deterministic execution trace replay, black-box mutation-site sensitivity testing, and the `doc-trust-box` executable ZedDoc verification contract, these interfaces keep both human and agent workflows deterministic and machine-verifiable.

---

## 1.6 Live Programming, Sketchbook, and Reactive Documents

Zed's single-assignment semantics, explicit generations (`::frames`), explicit input ports, and deterministic incremental engine make live programming a direct projection of the language semantics rather than a fragile hot-patching overlay.

### Visualizers and the `Picture` Type

A **visualizer** is an ordinary Zed function from a value's type to a `Picture` — a structured family of drawn primitives keyed by the **fact address** (keypath) of the value that produced each primitive. Because visualizers are standard Zed functions:

- Any user or library adds new visualizers without language extensions.
- Default visualizers cover scalars (with units), formatted strings, structs (trees), 1D families (tables, bar charts, line charts), 2D numeric families (tables, heat maps), ordered numeric series (histograms, trajectories in the plane such as paired `::frames`), relations/edges (graphs), sets (lists, Venn diagrams), grammar parses (syntax trees), and streams (wave timelines).
- Any pinned value supports a **comparison view** displaying the current value alongside the previous edit's value or a user-pinned reference (overlay series, shadow, or numeric difference).

### Bidirectional Provenance, Output Dragging, and Sweeps

- **Bidirectional highlighting:** Pointing at any element in a `Picture` highlights its exact upstream source spans; pointing at a source span highlights every visual element in its downstream cone; selecting a datum in one pinned view highlights all causally connected entries across every other pinned view.
- **Literals as controls:** Dragging a numeric literal adjusts it by the place value of the digit under the cursor, clamped to its declared refinement domain. During the drag, the literal is treated as a dynamic run-time input to avoid re-specializing the region on every frame; on release, it returns to a static literal and re-specializes with identical results.
- **Direct output manipulation (dragging the output):** Dragging a geometric element or chart point adjusts an upstream numeric literal. If the dependency path is catalog-invertible, the compiler solves for the exact target literal via the path inverse; otherwise each pointer move applies a single linearized step computed via Zed's exact symbolic `derivative` operator (with no hidden iterative solver or convergence tolerance). Unmovable coordinates (no upstream literal or zero derivative) are reported explicitly.
- **Parallel sweeps:** Sweeping one or two literals over a range executes independent evaluations in parallel across workers (plotting a curve or heat map), computing every node outside the literal's downstream cone exactly once.
- **Execution over time:** Loops, recursions, and reactive streams render as a step-by-line grid read directly from `::frames` and step-local keypaths. Zooming out across arbitrarily many steps aggregates pixel columns via a partial-range tree built once in `O(n)` and queried in `O(log n)` per column, keeping a uniform view at every zoom level.
- **Certified abstraction actions:** Refactoring actions (extract literal to binding, promote binding to parameter, extract repeated blocks to a loop or function) are certified equivalent by `verify(equivalence, witness)` before commit.

### Live Edits (`Replay` vs. `Continue`) and Migrations

Treating source code itself as a versioned input port gives live editing two clean, deterministic semantics:

| Mode | Semantics | Guarantees |
| --- | --- | --- |
| **`Replay`** | Re-evaluates the edited program over the recorded input-port stream from wave 0, reusing cached nodes whose upstream hashes (including active `--option` flags) are unchanged. | Every frame equals a fresh batch run of the edited program on the recorded stream; outputs emitted before the edit wave are reported and NOT re-emitted to external ports. |
| **`Continue`** | Advances from the current wave using kept, migrated, or restarted generation frames. | Unchanged-type frames persist; removed frames are dropped and reported; new frames start at `initial`; type-changed frames either run an explicit user migration (`--migrate new=fn(old)`) or restart together with every dependent variable and report every restarted site. |

**Normative Migration Atomicity:** If a `--migrate` conversion fails at any key inside a family (for example, returning a failure atom) or violates the target frame's refinement type, the entire edit is rejected atomically and execution continues uninterrupted on the previous program with the offending variable, key, and failure reported.

### Sketchbook, Input Devices, Tethered Hardware, and Live Documents

- **Sketchbook:** A reactive prototyping environment built on the incremental engine and `Picture` drawing library (2D and 3D). A sketch is an ordinary Zed program outputting a stream of frames driven by typed input ports: `clock(period:)`, `Pointer`, `Keys`, `Midi`, `Camera`, `Audio`, and `Sensors`, targeting both native windows and browsers via Wasm.
- **Tethered boards:** Embedded targets can run live on the host with physical board pins exposed as remote ports over a serial link; once validated, the exact same Zed program compiles statically to standalone firmware producing identical port outputs on the same recorded inputs.
- **State panel & completion previews:** A live state panel displays every active generation variable, retained window, pending wave, and recorded foreign call; expression completions preview their live value using the first row of their `test` table or struct defaults.
- **Reactive live documents:** A tool-level document format interleaving prose and Zed blocks into a single unit. References in prose render live values; marked literals render as interactive controls whose edits incrementally recompute every dependent prose display, natively or exported to static browser Wasm. Adding or removing document prose leaves compiled ZIR unchanged.

### Interactive Breadth-First User Documentation Site

Built directly atop the browser WebAssembly `Zed₀` compiler and the live document/sketchbook engine, Zed ships a comprehensive, fully client-side interactive user documentation site:

1. **Showcase overview & breadth-first curriculum:** Opens with a high-impact overview highlighting Zed's greatest strengths, unique capabilities, expressive flexibility, and concrete solutions to everyday pain points in other languages (silent `NaN`/null/overflow bugs, exception spaghetti, GC/borrow-checker friction, hidden quadratic allocations, non-reproducible parallel reductions, brittle serialization, decoupled units/proofs). From there, topics expand in **breadth-first search (BFS)** order — putting everything basic needed for rapid day-one productivity upfront and placing deeper, more technical, or esoteric internals (low-level ZIR/RVSDG, certificate replay, algebraic theories, custom backends, metatheory) last — navigated via a collapsible **topic/sub-topic treeview**.
2. **In-place live editable examples with guided experiments:** Every code example on the site is directly editable by the reader and re-evaluates **live in real time** in the browser (showing live outputs, inferred types/domains/units, and verified closed repair menus as the user edits, with instant reset). Surrounding prose explicitly prompts readers to try specific edits that illuminate syntax, semantics, type narrowing, failure bubbling, or surprising edge cases.
3. **Multi-level `Map` `colspan` table & graphical visualizers:** Multi-level Zed `Map`s and keypath-indexed families render as hierarchical tables using **`colspan`** to group items higher in the keypath cleanly. All concepts that benefit from graphical display — dependency DAGs/RVSDGs, `d`-D wavefront schedules, `::frames` rings, DBSP Z-set waves, persistent structural-sharing trees, set-theoretic type/domain lattices, tensors/layouts, and dimensional unit graphs — render through interactive `Picture`/SVG/Canvas visualizers that update live with every keystroke.
4. **Verified doc-site parity:** Every checked-in example is build-tested via `zedc doc --test` against the browser Wasm runner and `zed-kernel` oracle parity, alongside automated checks for `colspan` table grouping, visualizers, and zero broken treeview links.

### Explicit Tooling Non-Goals

To preserve predictability and determinism, Zed's live tooling intentionally excludes:

1. **No example-based program synthesis:** The editor never guesses hidden code changes from output demonstrations beyond exact algebraic inverses and single-step symbolic derivatives.
2. **No size-switched views:** Visualizers and time-series views never switch representations discontinuously at arbitrary element-count thresholds (using `O(log n)` partial-range trees instead).
3. **No hidden mutable workspace state:** Pinned inputs and test rows live in explicit, inspectable workspace files separate from program source, and never silently mutate source semantics.

---

## 1.7 Bijective Struct Grammars and Serialization Tooling

Zed derives parsers, serializers, syntax highlighting, and lossless codec layers (`records(T)`) from a single `struct T grammar { ... }` declaration ([Grammar and Surface](../02-lexical-and-syntax/02-grammar-and-surface.md), [Ports, Capabilities, and Units](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md)).

**Normative Grammar Tooling Contract:**

1. **Strict text vs. binary separation:** A struct grammar is strictly either a **text grammar** (yielding `T.parseText(s: Utf8String) -> T | #syntaxError(...)` and `v.serializeText -> Utf8String`) or a **binary grammar** (yielding `T.parseBytes(b: [u8]) -> T | #syntaxError(...)` and `v.serializeBytes -> [u8]`). Mixing text and binary items inside a single struct grammar is a compile error, and invoking the opposite mode's pair is a compile error naming the grammar's mode.
2. **Explicit binary wire layout:** Every multi-byte scalar in a binary grammar MUST declare `endian(#big)` or `endian(#little)`, and every sub-byte item (`int with bits(n)`, `n < 8`) MUST declare `bitorder(#msb)` or `bitorder(#lsb)`.
3. **Fixed-width field-counted repetitions (`O(1)` suffix count):** A field-counted item (`length(f)`) binds the relational domain constraint `x.count == f` directly into the struct's type and requires fixed-width elements so the left-recursive PEG engine (`[Pika]`, `[Squirrel]`) maintains linear-time parsing via precomputed `O(1)` failure-suffix counts. Tagged unions (`tagged(f, a, b, ...)`) enforce distinct constant tags sorted in `O(k log k)` and lookup in `O(log k)`.
4. **Bijective round-trip and emission-disjointness:** Every grammar satisfies `parse(serialize(v)) == v` (with bitwise canonicalized NaN comparison for floats), and `serialize(parse(s))` defines canonical emission. Overlapping ordered-choice alternatives owe compile-time **emission-disjointness** (or explicit hint-kind alternative witnesses), and failed parses return structured `#syntaxError(pos:, expected:, open:)` values with linear-time top-level declaration recovery.
