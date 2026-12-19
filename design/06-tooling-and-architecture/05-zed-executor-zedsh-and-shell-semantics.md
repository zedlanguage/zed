[Zed Language Specification](../README.md) › [Part VI](README.md) › **Chapter 5 — `zed` Executor, `zedsh` Shell, Shell Semantics, Stdio & Playground `show`**

# 5. `zed` Executor, `zedsh` Shell, Shell Semantics, Stdio & Playground `show`

> **Status:** Normative specification for post-Rust-retirement implementation (`docs/TODO.md` §§9.3 & 9.5.5, strictly before §9.6 full re-fuzzing and §9.7 final spec-vs-implementation sweep).

This chapter specifies:
1. The standalone **`zed`** interpreter/JIT executor binary (`.zir` and shebang `.zed`, zero AOT/compiler surface).
2. The **`zedsh`** interactive shell and multi-line command-line editor over `zed`.
3. **Zed-as-a-Shell** language constructs — backtick system commands, single-stream pipe `|`, explicit `stderr` routing via `with stderr:`, rightward sink/binding `=>`, and command execution/concurrency annotations.
4. Standard `print`/`println`/`printErr`/`printlnErr` stdio routines and structured **`show(...)`** output rendering for the browser playground (`docs/site/`) and `zedsh`.

---

## 5.1 The `zed` Standalone Executor Binary

**Normative.** `zed` is a lightweight runtime binary containing **only** the parser/checker/ZIR loader, `zed-kernel` interpreter, and fast native JIT engine — **NOT** the AOT object/linker emitter, LSP, MCP, doc generator, or audit commands of `zedc`.

- **Accepted inputs:**
  - Precompiled ZIR artifacts (`.zir` text or binary) — executed immediately without parsing/checking Zed source.
  - Zed source scripts (`.zed`, including shebang-topped scripts starting with `#!/usr/bin/env zed` or `#!/usr/bin/env zedsh` on line 1; the Zed lexer **MUST** ignore a leading `#!...` line on line 1, byte offset `0`).
  - Inline expressions via `zed -e '<expr>'` (and stdin when invoked with `-`).
- **Execution tiers:**
  - Default: fast JIT (`zed script.zed [args...]`).
  - `--interp`: pure `zed-kernel` / ZIR interpreter (`zed --interp script.zed [args...]`).
  - Bit-identical semantics across `--interp`, JIT, and `zedc`-compiled AOT binaries.
- **Script argument passing:** Everything after `<file>` (or `--`) populates `m.args[1..]` with `m.args[0] = <file>`.

---

## 5.2 The `zedsh` Interactive Shell & Non-Interactive Proxy

**Normative.** `zedsh` is a full-featured interactive command-line shell and multi-line editor written in pure Zed directly over `zed`:

- **Non-interactive proxy invariant:** When invoked non-interactively (`zedsh script.zed [args...]`, `#!/usr/bin/env zedsh`, `zedsh -c '<code...>'`, or non-TTY piped stdin), `zedsh` **SHALL** proxy directly to `zed` with identical parsing, typing, capabilities, and execution semantics.
- **Interactive mode:**
  - Uses standard Zed syntax (no separate "shell dialect" with different quoting or word-splitting rules).
  - Multi-line terminal editor with syntax highlighting, live type/port/effect hover hints, persistent history, tab completion over both in-scope Zed bindings/methods and `$PATH` executables/filesystem paths, and automatic continuation on unclosed `{...}`, `[...]`, `(...)`, trailing `|`, or trailing `else`.
  - Session state (`cwd`, `env`, `m.stdout`, `m.stderr`, `m.stdin`, `fs`, `port(Process)`) is carried explicitly on the session host `m` and persisted across prompts; top-level bare commands default to live streaming `(m.stdout, m.stderr)` while recording the last exit status.

---

## 5.3 Zed-as-a-Shell Language Constructs

Zed extends the core language (both `zedc` and `zed`/`zedsh`) with **four orthogonal, minimal mechanisms** that compose cleanly with Zed's existing `with`, `else`, `#atom`, `<-`, and capability-port calculus — avoiding Bash's word-splitting hazards, silent `stderr` swallowing, silent non-zero exits, and ad-hoc `2>&1` / `&>>` punctuation soup.

### 5.3.1 Backtick System Commands (`` `cmd` `` and `` `cmd`[args] ``)

**Normative.** Backtick literals (`` `...` ``, free in Zed's lexical grammar since infix operators use `~op~`) denote external OS executables executed through `port(Process)`:

```zed
// Bare command (zero arguments) or explicit `[Utf8String]` argument array:
(out1, err1) = `ls` else #exit(code:, stdout:, stderr:) -> ("", stderr);
(out2, err2) = `ls`["-l", "mydir"] else #_ -> ("", "");

// Dynamic arguments compose naturally with spread `...` (zero shell injection!):
flags = ["-n", "--color=never"];
(hits, gerr) = `rg`[...flags, pattern, ...files] else #_ -> ("", "");
```

- **Lexical form:** `` `name` `` where `name` is an executable name (resolved via `PATH`) or explicit path (containing `/`, e.g., `` `/usr/bin/env` `` or `` `./build/app` ``). No implicit glob expansion or whitespace splitting occurs inside argument strings; globs are explicit pure-Zed calls (`fs::glob("*.zed")`).
- **Capability & purity:** Evaluating `` `cmd` `` requires `port(Process)` and carries `writesExternal` / `readsOrderDependentExternal` by default; it is **statically rejected** inside `@pure` and `@cryptosafe` functions.
- **Exact return type (fail-closed on non-zero exit & spawn error):**
  - Default return type:
    `(Utf8String, Utf8String) | #exit(code: int[1..=255], stdout: Utf8String, stderr: Utf8String) | #spawnErr(ProcErr)`
    where the success tuple is `(stdout, stderr)`.
  - Binary mode (`with bytes: true` or `::bytes` facet): returns `(Bytes, Bytes) | #exit(...) | #spawnErr(ProcErr)`.
  - Exit-capturing mode (`with exit: #capture`): returns `{ stdout: Utf8String, stderr: Utf8String, code: int[0..=255] } | #spawnErr(ProcErr)` when non-zero exit codes are expected control data (e.g., `diff` returning `1`).

### 5.3.2 Single-Stream Pipe (`|`) and Explicit `stderr` Handling (`with stderr:`)

**Normative.** Single `|` (`TokenKind::Pipe`, unused in expression position because bitwise OR is `bitOr`, boolean OR is `||`, and parallel OR is `|||`) is Zed's left-associative streaming pipe operator (precedence strictly above `=>` and below postfix/call):

1. **Piping a value into a Zed function (`x | f`):** Passes `x` as the sole (or first) argument to `f(x)` (`text | trim | split("\n")`).
2. **Piping a single stream (`Utf8String`, `Bytes`, `Stream(Utf8String)`, `Stream(u8)`, or readable file port `fs[p]`) into a command (`x | `cmd`[args]`):** Connects `x` directly to `` `cmd` ``'s `stdin` port. When both sides are commands, the runtime wires an OS pipe (`pipe(2)` / multiplexed `EventLoop` pump) so data streams concurrently in $O(1)$ buffer memory without materializing the full output in RAM.
3. **Zero silent `stderr` swallowing (the `(stdout, stderr)` discipline):**
   - Because an unadorned command `` `cmd` `` returns a **2-tuple `(stdout, stderr)`**, writing bare `` `cmd1` | `cmd2` `` **SHALL** be rejected at compile time (`E_PIPE_UNHANDLED_STDERR`) with a 1-click verified repair menu offering every explicit `stderr` policy below.
   - Attaching **`with stderr: <policy>`** (reusing Zed's existing `with` keyword!) resolves `stderr` explicitly and narrows the command's success type from `(Utf8String, Utf8String)` to single-stream **`Utf8String`** (so it pipes cleanly into `|`!):

| `with stderr:` Policy | Semantics | Bash Equivalent |
| --- | --- | --- |
| `` `cmd` with stderr: #drop `` | Discards `stderr` explicitly | `2>/dev/null` |
| `` `cmd` with stderr: #merge `` | Chronologically merges complete `stderr` lines into `stdout` via `EventLoop` (no mid-line tearing) | `2>&1` (line-safe) |
| `` `cmd` with stderr: m.stderr `` | Streams `stderr` live directly to the console `m.stderr` | default terminal stderr |
| `` `cmd` with stderr: fs["e.log"] `` | Writes `stderr` to file (create/truncate) | `2> e.log` |
| `` `cmd` with stderr: fs["e.log"]::append `` | Appends `stderr` to file | `2>> e.log` |
| `` `cmd` with stderr: => errVar `` | Captures `stderr` into an immutable block-local binding `errVar: Utf8String` while `stdout` streams concurrently into `\|`! | *(impossible cleanly in Bash)* |

```zed
// Pipe a Zed string or file directly into a command (no `cat` needed!):
lines = fs["notes.txt"] | `wc`["-l"] with stderr: #drop else #_ -> "0";

// Multi-stage pipeline capturing each stage's stderr into immutable Zed bindings:
`rg`["TODO", "src/"] with stderr: => rg_err
  | `sort` with stderr: m.stderr
  | `uniq`["-c"] with stderr: #drop
  => summary;

// Merge stderr into stdout in line arrival order and feed into a Zed function:
report = `cargo`["test"] with stderr: #merge | parse_test_summary;
```

- **Additional standard `with` options on commands:** `with cwd: path`, `with env: { ...m.env, "RUST_LOG" -> "info" }`, `with timeout: 30s`, `with stdin: s`, `with exit: #capture`, `with bytes: true`. Multiple clauses combine cleanly in one `with`: `` `cmd`[args] with cwd: dir, stderr: #merge, timeout: 10s ``.

### 5.3.3 Rightward Sink & Pattern-Binding Sugar (`=>`)

**Normative.** `=>` (unused in Zed's core token set, which uses `->`, `->?`, `<->`, `<-`) is the left-to-right dual of `=` (binding) and `<-` (port write), allowing pipelines to read naturally left-to-right from source through stages to final sink(s):

- **Rightward binding (pure syntactic sugar for `=`):**
  - `expr => x;` $`\equiv`$ `x = expr;`
  - `expr => (out, err);` $`\equiv`$ `(out, err) = expr;`
  - `expr => (out, _);` $`\equiv`$ `(out, _) = expr;` (standard Zed `_` discard pattern — explicitly ignores `stderr`)
  - `expr => (_, err);` $`\equiv`$ `(_, err) = expr;`
  - `expr => _;` $`\equiv`$ `_ = expr;`
- **Rightward port write (pure syntactic sugar for `<-`):**
  - `expr => m.stdout;` $`\equiv`$ `m.stdout <- expr;`
  - `expr => fs["out.txt"];` $`\equiv`$ `fs["out.txt"] <- expr;` (create/truncate, replacing Bash `>`)
  - `expr => fs["out.txt"]::append;` $`\equiv`$ `fs["out.txt"]::append <- expr;` (append, replacing Bash `>>`)
- **Mixed tuple routing (independent per-channel sinks in one expression!):**
  - `` `build` => (m.stdout, m.stderr); `` — stream both live to console.
  - `` `build` => (fs["out.log"], fs["err.log"]); `` — stdout to `out.log`, stderr to `err.log` (`> out.log 2> err.log`).
  - `` `build` => (out, m.stderr); `` — capture stdout into variable `out` while streaming stderr live to console!
  - `` `build` => (fs["out.log"]::append, errs); `` — append stdout to `out.log` AND bind stderr to variable `errs`!
  - `` `build` with stderr: #merge => fs["all.log"]; `` — merged stdout+stderr to `all.log` (`&> all.log`).
  - `` `build` with stderr: #merge => fs["all.log"]::append; `` — append merged stdout+stderr (`&>> all.log`).

### 5.3.4 Command Concurrency, Idempotency & Isolation Annotations

**Normative.** External commands are opaque to static analysis, so unannotated `` `cmd` `` defaults **fail-closed** to `@exclusive` (`writesExternal = true`, `readsOrderDependentExternal = true`, `idempotentWrite = false`): it is strictly serialized against all other external-effect commands and never auto-parallelized, reordered, retried, hedged, or dead-eliminated.

Prefixing a backtick command with Zed's existing `@annotation` syntax refines its effect and scheduling contract (logged in the compiler's `Assumed(site)` proof ledger, matching `@foreign`):

| Annotation | Effect / Scheduling Contract | Unlocks |
| --- | --- | --- |
| *(none — default)* | `@exclusive`: `writesExternal`, `readsOrderDependentExternal`, `!idempotentWrite`, global barrier | Strict sequential order; zero accidental races |
| `@pure` | Deterministic pure function of `(stdin, argv)` only; no external reads/writes | Parallel `&&&`/`\|\|\|` & parallel `for`, `retry`/`hedge`, memoization, DCE |
| `@readOnly` | Reads external FS/env without mutating state (`!writesExternal`) | Concurrent execution with other `@readOnly` commands; serialized around writers |
| `@readOnly(orderIndependent)` | Same as `@readOnly` plus `orderIndependentRead = true` | Safe inside `&&&`/`\|\|\|` short-circuit speculation |
| `@idempotent` | `writesExternal` with `idempotentWrite = true` ($`f; f \equiv f`$, see [Ch. V.9](../05-compilation-and-runtime/09-perceus-resources-and-idempotency.md)) | Statically safe `retry(...)`, `hedge(...)`, Tier-2 live rewind |
| `@concurrent` / `@reentrant` | Safe to overlap with other `@concurrent` commands (no shared global mutable state) | Parallel execution across `&&&` and parallel `for` |
| `@serial(lock: "name")` | Mutually exclusive with all commands sharing lock `"name"`, concurrent with others | Fine-grained named resource queues (e.g., `@serial(lock: "gpu0")`, `@serial(lock: "cargo")`) |
| `@exclusive` | Explicit global execution barrier (runs strictly alone, zero sibling processes) | Explicit documentation of global-state mutators (e.g., `git rebase`) |
| `@stateful` | Depends on or mutates ambient session state (`cwd`, `env`, TTY raw mode) | Forbids reordering or parallel execution across state boundary |

```zed
// Parallel read-only searches + named lock serialization for builds:
(hits_a, hits_b) = (@readOnly `rg`["TODO", "crates/"] with stderr: #drop)
  &&& (@readOnly `rg`["TODO", "zed/"] with stderr: #drop);

@idempotent `mkdir`["-p", out_dir] with stderr: #drop => _;
@serial(lock: "gpu0") `bench_gpu`["--iters", "100"] => (gpu_out, m.stderr);
```

---

## 5.4 Standard Stdio Helpers (`print*`) and Structured Playground/Shell `show(...)`

### 5.4.1 Prelude Stdio Helpers (`zed/prelude/io.zed`)

**Normative.** While general library code receives explicit capability ports through `main` (`m.stdout <- s; m.stderr <- s;`), Zed provides four ergonomic stdio routines backed directly by the active `main` stdio port capability (and automatically bound in `zed`, `zedsh` REPL, and the browser playground `docs/site/`):

- `print(s: Utf8String)` — writes `s` to `stdout` without a trailing newline (`m.stdout <- s;`).
- `println(s: Utf8String)` — writes `s ++ "\n"` to `stdout` (`m.stdout <- s ++ "\n";`).
- `printErr(s: Utf8String)` — writes `s` to `stderr` without a trailing newline (`m.stderr <- s;`).
- `printlnErr(s: Utf8String)` — writes `s ++ "\n"` to `stderr` (`m.stderr <- s ++ "\n";`).

All four carry `writesExternal` (`port(Stdio)`), so `@pure` and `@cryptosafe` functions remain strictly shielded.

### 5.4.2 Structured `show(...)` Output Viewer (Playground & `zedsh`)

**Normative.** `show(value)` emits a structured, inspectable representation of any Zed value (`Map`, `BiMap`, multi-level nested `Map(K1, Map(K2, ...))`, `Set`, `Utf8String`, `Array`, `Record`/`Struct`, `Tuple`, `IntervalSet`) to the playground's structured output stream (and renders as rich Unicode box-drawing tables in `zedsh` interactive terminals):

- **Nested / Multi-Level Maps (`K1 -> (K2 -> ... -> V)` and `K1 -> [V]`):**
  Rendered as a **2D structured HTML table with automatic `rowspan` grouping** across every outer key that owns multiple inner sub-keys (verified by the exact rectangular grid invariant in `docs/site/tests/doc_verify.zed` `dv_verify_colspan_grid`), with multi-level column headers using `colspan` when nested record/map keys align.
- **Flat Maps & BiMaps (`K -> V` / `K <-> V`):** 2-column key/value table (showing `↔` arrows for `BiMap`).
- **Sets (`Set(T)`):** Sorted compact badge/pill collection or single-column table with cardinality header.
- **Lists/Arrays (`[T]`):** Indexed table (`0..len-1`), promoted automatically to a multi-column table when `T` is a homogeneous `Record`/`Struct` or `Tuple`.
- **Strings (`Utf8String`):** Clean formatted text card preserving newlines and visible whitespace inspection.
- **Playground Output Pane (`docs/site/`):** Displays `stdout` (`print`/`println`), distinct `stderr` (`printErr`/`printlnErr`), and structured `show(...)` widgets in chronological emission order.
