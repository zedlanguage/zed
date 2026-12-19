# `zedc` Command-Line Reference

Authoritative reference for every global switch, subcommand, subcommand flag, shorthand, and environment variable supported by the Zed compiler CLI (`zedc`).

- **Related specifications:** [`design/06-01 §1.1`](../design/06-tooling-and-architecture/01-tooling-and-ide.md#11-the-zedc-command-line-interface-and-build-modes) · [`design/ZED_AUTHORING_PROMPT.md`](../design/ZED_AUTHORING_PROMPT.md) · [`docs/README.md`](./README.md)
- **MCP access:** Served directly by `zedc mcp` at resource URI `zed://docs/cli-reference` and MCP prompt `zed-cli`.
- **Top-level formatting shorthand:** `zedc --format [--check] <PATH>` (and `--format=<PATH>`) is normalized directly to `zedc fmt [--check] <PATH>`.

---

## 1. Global Switches & Shorthands

Global switches apply across `run` / `build` (or top-level invocation) and may be placed before or after the subcommand name.

| Switch | Values / Default | Applies To | Description |
| --- | --- | --- | --- |
| `-h`, `--help` | — | All commands | Print usage help for `zedc` or a subcommand. |
| `-V`, `--version` | — | Top-level | Print the `zedc` compiler version. |
| `--target <TARGET>` | `cpu` (default), `wasm`, `gpu`, `cluster`, `hdl`, `c-library`, `mcu`, or 7-target release triple (`x86_64-linux`, `aarch64-linux`, `x86_64-macos`, `aarch64-macos`, `x86_64-windows`, `aarch64-windows`, `wasm32-wasi`, plus standard GNU/musl/Darwin/MSVC aliases) | `build`, `run` | Select compilation target class or zero-external-SDK release cross-compilation triple. |
| `--backend <BACKEND>` | `cranelift`, `pure-zed`, `mlir-llvm`, `wami` | `build`, `run` | Select the codegen backend (no silent fallback; unsupported pairs fail closed with `TargetBlocker`). |
| `--gpu-backend <DEVICE>` | `cuda`, `spirv` | `build`, `run` (with `--target gpu`) | Select CUDA executable or validated Vulkan SPIR-V shader format. |
| `--wasi` | flag (default for `--target wasm`, conflicts with `--standalone`) | `build`, `run` | Build/run a WASI Preview 1 command module. |
| `--standalone` | flag (conflicts with `--wasi`) | `build` (`--target wasm`) | Build a core Wasm module for a browser or custom embedding host. |
| `--debug-nan-origin` | flag | `run`, `build` | Record the first numerical node producing an IEEE-754 NaN (not supported with `--backend pure-zed` or cross-target release triples). |
| `--emit-obj` | flag | `build` (`--backend pure-zed`) | Emit a relocatable native `.o` object file without linking (`x86_64-linux`, `aarch64-linux`, `aarch64-macos`). |
| `--pgo-generate[=<DIR>]` | optional path (conflicts with `--pgo-use`) | `build` (`--backend mlir-llvm`) | Emit LLVM PGO instrumentation (`-fprofile-generate[=<dir>]`). |
| `--pgo-use <PATH>` | `.profdata` path (conflicts with `--pgo-generate`) | `build` (`--backend mlir-llvm`) | Optimize MLIR/LLVM output using a merged LLVM `.profdata` file. |
| `--format` / `--format=<PATH>` | top-level shorthand | Top-level | Shorthand rewritten to `zedc fmt [--check] <PATH>`. |

---

## 2. Subcommand Index

| Category | Subcommands |
| --- | --- |
| **Core build, run & check** | [`run`](#31-zedc-run), [`build`](#32-zedc-build), [`check`](#33-zedc-check), [`fmt`](#34-zedc-fmt), [`pin`](#35-zedc-pin) |
| **Testing, benchmarking & replay** | [`test`](#41-zedc-test), [`bench`](#42-zedc-bench), [`trace`](#43-zedc-trace), [`replay`](#44-zedc-replay), [`cover`](#45-zedc-cover), [`live-debug`](#46-zedc-live-debug) |
| **Inspection, proofs & auditing** | [`mem`](#51-zedc-mem), [`size`](#52-zedc-size), [`inspect`](#53-zedc-inspect), [`targets`](#54-zedc-targets), [`ports`](#55-zedc-ports), [`proof`](#56-zedc-proof), [`abi`](#57-zedc-abi), [`check-exe`](#58-zedc-check-exe), [`info`](#59-zedc-info) |
| **Agent, semantic & refactoring** | [`dev`](#61-zedc-dev), [`view`](#62-zedc-view), [`query`](#63-zedc-query), [`edit`](#64-zedc-edit), [`rewrite`](#65-zedc-rewrite), [`diff`](#66-zedc-diff), [`merge-driver`](#67-zedc-merge-driver), [`explain`](#68-zedc-explain), [`spec`](#69-zedc-spec), [`context`](#610-zedc-context), [`skill`](#611-zedc-skill), [`skills`](#612-zedc-skills) |
| **Docs, protocols & interactive** | [`doc`](#71-zedc-doc), [`mcp`](#72-zedc-mcp), [`lsp`](#73-zedc-lsp), [`kernel`](#74-zedc-kernel), [`repl`](#75-zedc-repl) |

---

## 3. Core Build, Run & Check Commands

### 3.1 `zedc run`

Compile and execute a `.zed` file or multi-unit package natively (Cranelift JIT by default, or selected `--target` / `--backend`).

```text
zedc run <FILE> [OPTIONS] [-- <ARGS>...]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `--opt <LEVEL>` | `release` (default), `off`, `debug`, `fast`, `speed` | Optimization & middle-end level (`off` disables middle-end optimizations, UMP allocation elision, and proof-driven opts for debugging; `debug`/`fast` = fast codegen + debug middle-end; `release`/`speed` = full UMP + release middle-end + speed codegen). |
| `--no-proof-opts` | flag | Disable proof-driven lowering optimizations (automatically disabled under `--opt off`). |
| `--stack-limit <N>` | `u32` (`DEFAULT_STACK_LIMIT`) | Maximum recursion call depth. |
| `--verify-pins` | flag | Enforce strict framed BLAKE3 `@hash` import and `zed.pins` verification. |
| `--remarks <CAT>` | `none` (default), `all`, `opt`, `reuse`, `tailcall`, `reactive` | Emit structured compiler optimization remarks. |
| `--deny-warnings` | flag | Promote all compiler warnings to fatal errors. |
| `--interp` | flag | Execute through the unoptimized reference kernel interpreter (`zed-kernel`). |
| `--diff-interp` | flag | Differentially compare JIT output against `zed-kernel` and fail on mismatch. |
| `--replay-record <PATH>` (alias `--record-log`) | path | Record external port interactions to a deterministic replay log. |
| `--mock-ports` | flag | Run against a deterministic in-memory `MockPortHost` instead of ambient OS ports. |
| `--mock-spec <PATH>` | path | Line-based `MockPortHost` fixture (`stdin=`, `clock=`, `file:`, `proc:`). |
| `--replay-log <PATH>` | path | Replay execution offline from a `ZEDRLOG3` / `ZEDRLOG2` file. |
| `--max-steps <N>` | `u64` | Override `MainLimits.max_steps` deterministic step budget. |
| `--max-wall-ms <MS>` | `u64` | Override `MainLimits.max_wall_ns` wall-clock budget in milliseconds. |
| `--max-heap-bytes <BYTES>` | `usize` | Override `MainLimits.max_heap_bytes` live heap memory budget. |
| `--single-core` | flag | Target specialization: restrict to 1 core (`SchedulerModel::SerialCooperative`, lowers parallel constructs inline). |
| `--no-threads` | flag | Target specialization: forbid OS threads (lowers parallel constructs inline). |
| `--freestanding` | flag | Target specialization: freestanding environment (implies `--no-threads`). |
| `--debug-nan-origin` | global flag | Track the first numerical node producing a NaN. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker (default canonical syntax). |
| `-- <ARGS>...` | trailing args | Positional arguments forwarded to `main(m: MainArgs)` as `m.args`. |

### 3.2 `zedc build`

Compile a `.zed` file or multi-unit package into a standalone native executable, cross-target release binary, Wasm module, GPU kernel, object file, or C-ABI library.

```text
zedc build <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `-o`, `--output <PATH>` | optional path | Output binary/object/library path. |
| `--opt <LEVEL>` | `release` (default), `off`, `debug`, `fast`, `speed` | Optimization & middle-end level (`--opt off` disables UMP allocation elision and proof opts). |
| `--strip` | flag | Strip symbol tables and debug sections for minimal standalone binaries (`< 1 MB`). |
| `--no-dwarf` | flag | Omit DWARF debug sections. |
| `--debug` | flag | Force debug middle-end lowering (`MiddleEndLevel::Debug`). |
| `--debug-info` | flag | Emit full DWARF debug information. |
| `--strict` | flag | Reject `@assume` / `proof-waiver` sites and deny warnings. |
| `--stack-limit <N>` | `u32` (`DEFAULT_STACK_LIMIT`) | Maximum recursion call depth compiled into the standalone entrypoint. |
| `--output-mode <MODE>` | `print` (default), `silent`, `exit-code` | Standalone entrypoint result mode (`print` prints canonical result; `silent` suppresses print; `exit-code` exits with integer status). |
| `--cpu-tiers <SPEC>` | `multi`, or comma-separated host tiers (x86-64: `baseline`, `v2+`, `v3`, `v3+`, `crypto`, `v4`, `v4+`; aarch64: `baseline`, `crypto`, `sve2`; arm: `softfp`, `vfpv4-neon`; wasm32: `baseline`, `simd128`; riscv64: `rv64imac`, `rv64gc_zbb_zkt`) | Compile multi-versioned CPU microarchitecture tiers (`multi` expands to `baseline,v3+,v4+` on x86-64, with `v4+` sole 512-bit auto-vectorization). |
| `--c-library` | flag | Build a C-ABI static/shared library exposing `@export` declarations (conflicts with cross-target triples). |
| `--verify-pins` | flag | Enforce strict BLAKE3 `@hash` import and `zed.pins` verification. |
| `--remarks <CAT>` | `none`, `all`, `opt`, `reuse`, `tailcall`, `reactive` | Emit structured compiler optimization remarks. |
| `--deny-warnings` | flag | Promote warnings to errors. |
| `--single-core` | flag | Collapse runtime onto `SchedulerModel::SerialCooperative` (`0 B` scheduler/thread-pool code). |
| `--no-threads` | flag | Forbid OS threads (`SerialCooperative`). |
| `--freestanding` | flag | Freestanding target specialization (implies `--no-threads`). |
| `--json` | flag | Emit deterministic JSON build summary. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

*(Also accepts global `--target`, `--backend`, `--gpu-backend`, `--wasi`, `--standalone`, `--emit-obj`, `--debug-nan-origin`, `--pgo-generate`, `--pgo-use`.)*

### 3.3 `zedc check`

Run multi-unit loading, manifest grant/pin verification, type/refinement/domain/effect/cost checking, and optional fix-plan projection.

```text
zedc check <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` file or package file. |
| `--format <FMT>` | `plain` (default), `ansi`, `json` | Diagnostic rendering format. |
| `--json` | flag | Force deterministic JSON diagnostics (equivalent to `--format json`). |
| `--fix-plan` | flag | Project a non-mutating ordered repair plan without editing disk. |
| `--max-safety <TIER>` | `format-only`, `behavior-preserving`, `local-control-or-fallback`, `api-changing`, `capability-or-target-changing`, `precision-or-order-relaxing`, `proof-waiver` (default for `--fix-plan`) | Filter `--fix-plan` repairs to `safety <= <TIER>` (also accepts snake_case or PascalCase). |
| `--verify-pins` | flag | Verify `@hash` import pins and `zed.pins`. |
| `--opt <LEVEL>` | `fast` (default), `off`, `debug`, `release`, `speed` | Middle-end analysis level during checking. |
| `--remarks <CAT>` | `none`, `all`, `opt`, `reuse`, `tailcall`, `reactive` | Emit compiler optimization remarks. |
| `--deny-warnings` | flag | Fail on any warning. |
| `--incremental` | flag | Verify workspace units via the `DirtyConeEngine` incremental session. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 3.4 `zedc fmt`

Canonically format a `.zed` file or directory tree in `O(n)` time (`CanonFmt(DotAssign)`).

```text
zedc fmt <FILE> [--check]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | file or directory path (required) | File (edited in place) or directory tree to format. |
| `--check` | flag | Dry-run verification: exit non-zero if any file deviates from canonical formatting. |

### 3.5 `zedc pin`

Compute, write, or verify framed BLAKE3 `@hash` import pins and `zed.pins`.

```text
zedc pin <PATH> [--check] [--repin]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<PATH>` | file or workspace path (required) | Target package or `.zed` source path. |
| `--check` | flag | Verify existing pins without modifying files; exit non-zero on mismatch or missing pin. |
| `--repin` | flag | Recompute and overwrite existing `@hash` pins and `zed.pins` with live digests. |

---

## 4. Testing, Benchmarking & Replay Commands

### 4.1 `zedc test`

Execute inline `test { ... }` / `test reject` suites, property tests, mutation tests, hardening probes, proof replay, and optional `1x -> 8x` PMU scaling benchmarks.

```text
zedc test <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | `.zed` source file to test. |
| `--stack-limit <N>` | `u32` (`DEFAULT_STACK_LIMIT`) | Maximum recursion depth per test case. |
| `--only <SUBSTR>` | string | Run only test cases whose label contains `<SUBSTR>`. |
| `--skip <SUBSTR>` | string | Skip test cases whose label contains `<SUBSTR>`. |
| `--replay-only` | flag | Verify sibling `zed.proof` witnesses via cold-cache replay with search disabled. |
| `--mutate` | flag | Run deterministic boundary mutation testing over checked expressions. |
| `--max-mutants <N>` | `usize` | Deterministic upper cap on evaluated mutants during `--mutate` (`O(M * T)`). |
| `--black-box` | flag | Restrict all test blocks to public/exported declarations (reject `local` access). |
| `--seed <U64>` | `0` (default) | Deterministic replay seed for generated integer property tests. |
| `--trials <N>` | `100` (default) | Number of generated examples per property test. |
| `--no-cache` | flag | Re-execute pure test cases and refresh saved verdict cache entries. |
| `--cache-dir <DIR>` | path (overrides `ZED_VERDICT_CACHE_DIR`) | Directory storing verified test verdicts. |
| `--bench` | flag | Also run `1x -> 8x` hardware-PMU and heap scaling benchmarks (`bench_*`). |
| `--require-pmu` | flag | Fail closed if Linux hardware PMU instruction counters are unavailable or multiplexed. |
| `--bench-size <N>` | `64` (default) | Base small input size `n` for `--bench` (compared against `8 * n`). |
| `--bench-runs <N>` | `5` (default) | Measured repetitions per size for `--bench`. |
| `--distrust` | flag | Run deterministic boundary-value probing over checked scalar functions. |
| `--hostile` | flag | Run all 6 adversarial hostile-environment profiles (`universal: true` check). |
| `--fault-all` | flag | Enumerate bounded exhaustive multi-fault site combinations across checked ZIR. |
| `--fault-budget <N>` | `64` (default) | Maximum deterministic fault combinations explored by `--fault-all`. |
| `--json` | flag | Emit deterministic JSON (`zedc.test.v1` / `zedc.mutate.v1` / `zedc.test_bench.v1`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.2 `zedc bench`

Run `1x -> 8x` hardware-PMU retired-instruction and heap-allocation scaling verdicts over `bench*(n: int)` functions.

```text
zedc bench <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | `.zed` source file containing `bench*(n: int)` functions. |
| `--require-pmu` | flag (also honors `ZED_BENCH_REQUIRE_PMU=1`) | Fail closed if Linux hardware PMU instruction counters are unavailable or multiplexed. |
| `--size <N>` | `64` (default) | Base input size `n` (measured at `n` vs `8 * n`). |
| `--runs <N>` | `5` (default) | Number of measured repetitions per size (minimum work sample chosen). |
| `--stack-limit <N>` | `u32` (`DEFAULT_STACK_LIMIT`) | Maximum recursion depth per benchmark invocation. |
| `--only <SUBSTR>` | string | Run only benchmarks whose name contains `<SUBSTR>`. |
| `--skip <SUBSTR>` | string | Skip benchmarks whose name contains `<SUBSTR>`. |
| `--json` | flag | Emit deterministic JSON (`zedc.bench.v1`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.3 `zedc trace`

Execute a `.zed` program while capturing a canonical JSONL port trace and Merkle root.

```text
zedc trace <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `-o`, `--out <PATH>` | optional path | Write canonical JSONL trace to `<PATH>` (prints to stdout when omitted). |
| `--stack-limit <N>` | `u32` (`DEFAULT_STACK_LIMIT`) | Maximum recursion call depth. |
| `--mock-ports`, `--mock-spec <PATH>`, `--replay-log <PATH>`, `--max-steps <N>`, `--max-wall-ms <MS>`, `--max-heap-bytes <BYTES>` | `RunPortArgs` | Same deterministic port test-double and resource budget flags as [`zedc run`](#31-zedc-run). |
| `--json` | flag | Emit structured JSON summary (with `--out`, writes JSONL to `--out`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.4 `zedc replay`

Deterministically replay a `.zed` file against a recorded `ZEDRLOG` file or verify a canonical JSONL trace (`--check`).

```text
zedc replay <FILE> [<LOG>] [--check <TRACE_FILE>] [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `<LOG>` | optional path | Binary `ZEDRLOG3` / `ZEDRLOG2` file (required unless `--check` is provided). |
| `--check <TRACE_FILE>` | path | Verify execution against a canonical JSONL trace file produced by `zedc trace`. |
| `--stack-limit <N>` | `u32` (`DEFAULT_STACK_LIMIT`) | Maximum recursion call depth. |
| `--json` | flag | Emit structured JSON verification report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.5 `zedc cover`

Execute static branch and function reachability probes and audit failure-atom exit sites.

```text
zedc cover <FILE> [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `--json` | flag | Emit deterministic JSON report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 4.6 `zedc live-debug`

Time-travel `Replay`/`Continue` checkpoint resume and `--debug-nan-origin` provenance inspector.

```text
zedc live-debug <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Primary `.zed` source file to inspect or record. |
| `--edit-file <PATH>` | path | Edited `.zed` source file to resume via `Replay` or `Continue`. |
| `--continue-from <WAVE>` | `u64` | Checkpoint wave epoch (`None` = strict `Replay`; `Some(w)` = `Continue` at wave `w`). |
| `--debug-nan-origin` | flag | Enable debug-only numerical NaN/divergence stage provenance tracking. |
| `--json` | flag | Emit deterministic RFC-8259 JSON report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

---

## 5. Inspection, Proofs, ABI & Binary Auditing Commands

### 5.1 `zedc mem`

Project `zed-zir::ModuleRcPlan` value representations, UMP ownership classifications, and Perceus RC/reuse counts.

```text
zedc mem <FILE> [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Canonical `.zed` source file. |
| `--json` | flag | Emit deterministic JSON report. |

### 5.2 `zedc size`

Report per-function / runtime-helper byte sizes and shortest reachability retention chains.

```text
zedc size <TARGET> [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<TARGET>` | path (required) | Canonical `.zed` source file OR compiled ELF binary/object. |
| `--json` | flag | Emit deterministic JSON report. |

### 5.3 `zedc inspect`

Inspect per-function lowered Cranelift IR (`clif`), native target machine code (`vcode`), multi-tier codegen, or active algebraic/refinement laws.

```text
zedc inspect <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `--emit <TIER>` | `vcode` (default), `clif` | Lowered IR output tier. |
| `--fn <NAME>` | string | Restrict output to a single top-level function (defaults to all top-level functions). |
| `--opt <LEVEL>` | `speed` (default), `off`, `debug`, `release`, `fast` | Optimization level. |
| `--no-proof-opts` | flag | Disable proof-driven lowering optimizations. |
| `--cpu-tiers <SPEC>` | tier list or `multi` | Inspect multi-versioned CPU microarchitecture tier output. |
| `--relevant-laws <TARGET>` (alias `--relevant_laws`) | symbol/expr name | Return algebraic, refinement, and security laws active on `<TARGET>`. |
| `--json` | flag | Emit deterministic JSON report. |

### 5.4 `zedc targets`

Display the 7-target capability matrix, backend lifecycles, and host toolchain readiness.

```text
zedc targets [--check <TARGET>] [--backend <BACKEND>] [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--check <TARGET>` | target slug or release triple | Verify readiness for `<TARGET>` (fails closed with `TargetBlocker` if blocked). |
| `--backend <BACKEND>` | `cranelift`, `pure-zed`, `mlir-llvm`, `wami` | Optional backend paired with `--check`. |
| `--json` | flag | Emit deterministic JSON matrix/check output. |

### 5.5 `zedc ports`

Linear `O(|V| + |E|)` call-graph capability and port reachability audit.

```text
zedc ports <FILE> [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Entry `.zed` source file. |
| `--json` | flag | Emit deterministic JSON audit report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 5.6 `zedc proof`

Manage canonical `zed.proof` witness artifacts.

```text
zedc proof update <FILE> [--proof-file <PATH>] [--json] [--dot-assign]
zedc proof check  <FILE> [--proof-file <PATH>] [--replay-only] [--json] [--dot-assign]
zedc proof inspect <FILE> [--proof-file <PATH>] [--json] [--dot-assign]
```

| Subcommand / Switch | Values / Default | Description |
| --- | --- | --- |
| `update <FILE>` | — | Compile and write `zed.proof` with live proof witnesses. |
| `check <FILE>` | — | Verify `zed.proof` against the live unit via cold-cache replay. |
| `inspect <FILE>` | — | Print per-certificate obligation and trace-order summaries. |
| `--proof-file <PATH>` | sibling `zed.proof` (default) | Custom path for the proof artifact. |
| `--replay-only` | flag (`check` only) | Enforce strict cold-cache replay-only verification with proof search disabled. |
| `--json` | flag | Emit structured JSON output. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 5.7 `zedc abi`

Emit canonical C ABI JSON metadata, C11/C++11 headers, or typed FFI bindings.

```text
zedc abi dump <FILE> [--prefix <P>] [--header] [--json] [--target-abi <ABI>] [--std <STD>] [--dot-assign]
zedc abi bindings <FILE> [--lang <c|python>] [--prefix <P>] [-o|--out <PATH>] [--target-abi <ABI>] [--std <STD>] [--dot-assign]
```

| Subcommand / Switch | Values / Default | Description |
| --- | --- | --- |
| `dump <FILE>` | — | Emit canonical C ABI JSON metadata (default) or a C11/C++11 header (`--header`). |
| `bindings <FILE>` | — | Emit typed C11 (`--lang c`) or Python `ctypes` (`--lang python`) bindings. |
| `--prefix <PREFIX>` | sanitized file stem (default) | C symbol/type prefix. |
| `--header` | flag (`dump`) | Emit a C11/C++11 header instead of JSON metadata. |
| `--json` | flag (`dump`) | Emit deterministic JSON (default when `--header` is unset). |
| `--lang <LANG>` | `c` (default), `python` (`bindings`) | Target binding language. |
| `-o`, `--out <PATH>` | stdout (default) (`bindings`) | Write generated bindings to `<PATH>`. |
| `--target-abi <ABI>` | `sysv-amd64`, `aarch64-aapcs64`, `win64`, `wasm32`, `rv32im`, `cortex-m` | Target C psABI profile. |
| `--std <STD>` | `c11`, `cpp11` | Target header language standard. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 5.8 `zedc check-exe`

Audit a standalone AOT ELF binary (`< 1 MB`, `0` compiler symbols, `0` host RPATHs).

```text
zedc check-exe <BINARY> <SOURCE_OR_ZIR> [--max-bytes <N>] [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<BINARY>` | path (required) | Standalone AOT ELF executable to audit. |
| `<SOURCE_OR_ZIR>` | path (required) | Corresponding `.zed` source file or `.zir` artifact. |
| `--max-bytes <N>` | `1048576` (`1 MiB`, default) | Strict maximum ELF size ceiling in bytes. |
| `--json` | flag | Emit deterministic JSON (`zedc.check_exe.v1`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 5.9 `zedc info`

Print compiler version, host target triple, embedded prelude BLAKE3 digest, workspace root, and detected `libzed` root.

```text
zedc info [--path <DIR_OR_FILE>] [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--path <PATH>` | CWD (default) | Workspace directory or `.zed` file to inspect. |
| `--json` | flag | Emit deterministic JSON (`zedc.info.v1`). |

---

## 6. Agent, Semantic Query & Refactoring Commands

### 6.1 `zedc dev`

Stateless single-shot agent check returning diagnostics, declaration outline, exported symbols, and interface fingerprints.

```text
zedc dev <FILE> [--json]
```

### 6.2 `zedc view`

Scoped, token-efficient source inspection with deterministic BLAKE3 `#handle` tags.

```text
zedc view <FILE> [--outline | --decl <NAME_OR_HANDLE> | --around <LINE_OR_TEXT>] [--radius <N>] [--handles] [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Canonical `.zed` file. |
| `--outline` | flag (conflicts with `--decl`, `--around`) | Print declaration signatures and doc summaries without bodies. |
| `--decl <SPEC>` | name or `#handle` (conflicts with `--outline`, `--around`) | Print exact source slice for one declaration. |
| `--around <LOC>` | 1-based line number or text substring (conflicts with `--outline`, `--decl`) | Print lines centered on `<LOC>`. |
| `--radius <N>` | `10` (default) | Context line radius above and below `--around`. |
| `--handles` | flag | Annotate declarations with deterministic `O(n log n)` BLAKE3 `#handle` tags. |
| `--json` | flag | Emit deterministic JSON. |

### 6.3 `zedc query`

Exact resolved structural, type-directed, α-hash, hole, and law queries over a `.zed` file.

```text
zedc query <FILE> <MODE_FLAG> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Canonical `.zed` file. |
| `--refs <NAME>` | symbol name (mutually exclusive mode) | Find all definition and resolved reference sites for `<NAME>`. |
| `--calls <NAME>` | fn/method name (mutually exclusive mode) | Find all incoming callers and outgoing callees for `<NAME>`. |
| `--uses-port <PORT>` | port name (mutually exclusive mode) | Find all push/reference sites interacting with `<PORT>`. |
| `--handle <HANDLE>` | `#a3f1` (mutually exclusive mode) | Resolve a shortest-unique-prefix structural handle. |
| `--type <SIG>` | type signature (mutually exclusive mode) | Search declarations whose type is a subtype of `<SIG>` (`F <: Q`). |
| `--pure` | flag (requires `--type`) | Restrict `--type` matches to pure declarations (`!readsExternal && !writesExternal`). |
| `--no-writes` | flag (requires `--type`) | Restrict `--type` matches to declarations without external writes (`!writesExternal`). |
| `--by-hash <HEX>` | BLAKE3 hex prefix (mutually exclusive mode) | Lookup declarations matching an α-invariant ZIR/AST hash prefix. |
| `--duplicates` | flag (mutually exclusive mode) | Detect α-invariant structurally duplicate declarations (`O(N log N)`). |
| `--holes` | flag (mutually exclusive mode) | Report all typed `?` holes (`E_TYPED_HOLE`) with expected types, candidates, and repairs. |
| `--relevant-laws <TARGET>` (alias `--relevant_laws`) | decl/expr name (mutually exclusive mode) | Return algebraic, refinement, and security laws active on `<TARGET>`. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |
| `--json` | flag | Emit deterministic JSON. |

### 6.4 `zedc edit`

Hash-guarded, type-checked atomic semantic edits over canonical `.zed` source.

```text
zedc edit <FILE> --expect-hash <BLAKE3> <ACTION_FLAG> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | Canonical `.zed` file to edit atomically. |
| `--expect-hash <HEX>` | BLAKE3 hex digest (required) | Exact expected digest of existing file (fail-closed on drift). |
| `--replace-decl <SPEC>` | name or `#handle` (conflicts with `--rename`, `--add-param`) | Replace top-level declaration matched by name or `#handle`. |
| `--body <SRC>` | string (conflicts with `--body-file`) | Inline replacement source for `--replace-decl`. |
| `--body-file <PATH>` | path (conflicts with `--body`) | File containing replacement source for `--replace-decl`. |
| `--rename <OLD> <NEW>` | 2 args (conflicts with `--replace-decl`, `--add-param`) | Capture-safe rename across definitions and resolved references. |
| `--add-param <FN> <PARAM>` | 2 args (conflicts with `--replace-decl`, `--rename`) | Add parameter `<name:Type>` to `<FN>` and update every resolved call site with `--default`. |
| `--default <EXPR>` | expression string | Default argument expression inserted at call sites for `--add-param`. |
| `--dry-run` | flag | Preview canonically formatted edit without modifying disk. |
| `--force` | flag | Allow writing even when post-edit type checking reports errors. |
| `--json` | flag | Emit deterministic JSON. |

### 6.5 `zedc rewrite`

Structural `$A..$Z` AST rewrite-by-example with optional proof-backed semantic equivalence verification.

```text
zedc rewrite <PATTERN_OR_FILE> [<FILE>] [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<PATTERN_OR_FILE>` | pattern or `.zed` path (required) | `$A..$Z` AST pattern (with `<FILE>` + `--to`), or target `.zed` file (with `--after-file`). |
| `<FILE>` | optional path | Target `.zed` source file when using `<pattern> --to <template>`. |
| `--to <TEMPLATE>` | string | Replacement AST template using `$A..$Z` metavariables. |
| `--after-file <PATH>` | path | Candidate rewritten `.zed` file to verify against `<PATTERN_OR_FILE>`. |
| `--scope <DECL>` | declaration name | Restrict rewrite and equivalence proof scope to one top-level declaration. |
| `--verify-equiv` | flag | Certify semantic equivalence via direct partial evaluation (`mix`) and kernel verification. |
| `--apply` | flag | Atomically write rewritten source to disk (dry-run by default; gated on `--verify-equiv` when set). |
| `--work-limit <N>` | `u64` (`DEFAULT_WORK_LIMIT`) | Explicit partial-evaluation work bound `W`. |
| `--mem-limit <BYTES>` | `usize` (`DEFAULT_MEM_LIMIT_BYTES`) | Explicit partial-evaluation memory bound `M` in bytes. |
| `--json` | flag | Emit deterministic JSON (`zedc.rewrite.v1`). |

### 6.6 `zedc diff`

Alpha-invariant semantic diff comparing declarations, types, capability escalation, ABI compatibility, and breaking impact.

```text
zedc diff <OLD> [<NEW>] [--impact] [--dry-run] [--compat] [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<OLD>` | path or `old..new` (required) | Base `.zed` file path, or `old..new` range pair. |
| `<NEW>` | optional path | Revised `.zed` file path (omit when passing `old..new`). |
| `--impact` | flag | Emit topological breaking-change impact worklist with `RepairSafety` tags. |
| `--dry-run` | flag | Emit a deterministic external effect plan preview for `<NEW>`. |
| `--compat` | flag | Classify exported API/ABI changes as `Compatible` vs `Breaking` (exit non-zero if breaking). |
| `--json` | flag | Emit deterministic JSON. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 6.7 `zedc merge-driver`

Canonical declaration-level Git 3-way semantic merge driver.

```text
zedc merge-driver <BASE> <OURS> <THEIRS> [-o|--output <PATH>] [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<BASE>`, `<OURS>`, `<THEIRS>` | 3 paths (required) | Common ancestor (`%O`), current branch (`%A`, overwritten unless `-o`), incoming branch (`%B`). |
| `-o`, `--output <PATH>` | `<OURS>` (default) | Explicit merged output file path. |
| `--json` | flag | Emit deterministic JSON merge summary. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 6.8 `zedc explain`

Offline `O(1)` lookup of any permanent diagnostic rule contract and repair safety tier (or `list` for the complete catalog).

```text
zedc explain <RULE_ID> [--json]
```

### 6.9 `zedc spec`

Extract compiler-verified function signatures, effects, capabilities, and contracts (`zedc.spec.v1`).

```text
zedc spec <FILE> [--json] [--dot-assign]
```

### 6.10 `zedc context`

Token-budgeted `O(V + E)` BFS dependency-graph digest of signatures, effects, and contracts (`zedc.context.v1`).

```text
zedc context <FILE> [--budget <N>] [--entry <FN>] [--json] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | path (required) | `.zed` source file. |
| `--budget <N>` | `512` (default) | Maximum deterministic token budget for the packed digest. |
| `--entry <FN>` | `main` or first decl (default) | Entry function name rooting the BFS traversal. |
| `--json` | flag | Emit deterministic JSON (`zedc.context.v1`). |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 6.11 `zedc skill`

Print concise summary or complete verbatim version-pinned `design/ZED_AUTHORING_PROMPT.md`.

```text
zedc skill [--full] [--json]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--full` | flag | Print the complete verbatim authoring prompt (`design/ZED_AUTHORING_PROMPT.md`). |
| `--json` | flag | Emit deterministic JSON (`zedc.skill.v1`). |

### 6.12 `zedc skills`

Serve version-locked, ring-accurate embedded compiler skill topics.

```text
zedc skills [--json] [list | get <TOPIC> [--section <HEADING>]]
```

| Subcommand / Switch | Values / Default | Description |
| --- | --- | --- |
| `list` (default) | — | List all embedded skill topics with token budgets and prelude digest. |
| `get <TOPIC>` | `core`, `types`, `collections`, `diagnostics`, `cli`, `prelude` | Fetch a specific embedded skill topic. |
| `--section <HEADING>` | prefix string (`get` only) | Optional `##`/`###` section heading prefix filter. |
| `--json` | global flag | Emit deterministic JSON. |

---

## 7. Documentation, Protocol Servers & Interactive Commands

### 7.1 `zedc doc`

Generate API documentation (honoring `@docHidden`), verify `[sym]`/`[param]`/`[field]` cross-links, and execute documentation code fences.

```text
zedc doc <FILE> [OPTIONS]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `<FILE>` | file or package directory (required) | Target `.zed` file or workspace directory. |
| `--out <DIR>` | directory path | Generate a self-contained static HTML documentation site in `<DIR>`. |
| `--test` | flag | Check cross-links, `{@...}` directives, and compile/execute ```` ```zed ```` doc fences. |
| `--markdown` | flag | Render Markdown documentation including Trust-Boundary Summary Boxes. |
| `--document-private` | flag | Include `local` declarations in extracted docs and generated HTML. |
| `--strict-links` | flag | Fail `--out` site generation on unresolved `[sym]` cross-links or bogus section bullets. |
| `--no-cache` | flag | Re-execute pure doc tests and refresh cached verdicts. |
| `--cache-dir <DIR>` | path | Override verdict cache directory. |
| `--json` | flag | Emit deterministic JSON report. |
| `--dot-assign` | flag | Explicit `SyntaxMode::DotAssign` marker. |

### 7.2 `zedc mcp`

Run the stdio Model Context Protocol (`2024-11-05`) server exposing 19 compiler/LSP tools, MCP resources (`zed://prompt/authoring`, `zed://docs/cli-reference`, `zed://grammar/full`, `zed://grammar/{syntax,lexical,notation}`, `zed://skills/index`, `zed://skills/<topic>`), and MCP prompts (`zed-authoring`, `zed-engineering`, `zed-cli`, `zed-grammar`, `zed-skill`).

```text
zedc mcp [--once] [--root <DIR>]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--once` | flag | Exit cleanly after processing a single JSON-RPC request. |
| `--root <DIR>` | directory path | Optional workspace root directory. |

### 7.3 `zedc lsp`

Run the stdio Language Server Protocol server with diagnostics, hover, goto-definition, references, symbols, completions, inlay hints, code actions, rename, formatting, semantic tokens, and live comment reflow.

```text
zedc lsp [--max-width <N>] [--dot-assign] [--once] [--live-patch]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--max-width <N>` | `110` (default, `CANON_LINE_WIDTH`) | Target max rendered line width for comment reflow. |
| `--dot-assign` | flag | Format documents using `SyntaxMode::DotAssign`. |
| `--once` | flag | Exit cleanly after processing a single framed JSON-RPC message. |
| `--live-patch` | flag | Authorize W^X single-function live patching (`zed/livePatch`). |

### 7.4 `zedc kernel`

Run the interactive JSON-framed execution and inspection kernel (Jupyter-compatible).

```text
zedc kernel [--connection-file <PATH>] [--once] [--dot-assign]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--connection-file <PATH>` | path | Optional Jupyter connection JSON file. |
| `--once` | flag | Exit cleanly after handling a single request. |
| `--dot-assign` | flag | Parse snippets using `SyntaxMode::DotAssign`. |

### 7.5 `zedc repl`

Evaluate an interactive or batch incremental JIT REPL session with multi-line buffering.

```text
zedc repl [--batch] [--json] [--dot-assign] [--stack-limit <N>]
```

| Switch | Values / Default | Description |
| --- | --- | --- |
| `--batch` | flag | Suppress interactive terminal prompts. |
| `--json` | flag | Emit one JSON object per response. |
| `--dot-assign` | flag | Parse `DotAssign` syntax. |
| `--stack-limit <N>` | `u32` (`DEFAULT_STACK_LIMIT`) | Maximum recursion depth. |

---

## 8. Compiler & Runtime Environment Variables

| Environment Variable | Component | Effect |
| --- | --- | --- |
| `ZED_BENCH_REQUIRE_PMU` | `zedc bench`, `zed-benchkit` | Set to `1` to fail closed if Linux hardware PMU retired-instruction counters are unavailable or multiplexed. |
| `ZED_RT_ASSERT_UNIQUE` | `zed-codegen`, `zed-rt` | Set to `1` to enable poisoned-heap runtime assertions verifying `rc == 1` at every UMP `Unique`-certified operation. |
| `ZED_THREADS` / `ZED_RT_WORKERS` | `zed-rt` | Override worker thread count (`1` skips pool spawn and runs serial fast path). |
| `ZED_CACHE_DIR` | `zed-driver` | Root directory for the global bounded-LRU content-addressed `.zedi` build cache (defaults to `$XDG_CACHE_HOME/zed`). |
| `ZED_VERDICT_CACHE_DIR` | `zedc test`, `zedc doc` | Default directory for cached pure test/doc verdicts (overridden by `--cache-dir`). |
| `ZED_LIBZED_DIR` | `zed-driver` | Explicit path override for resolving `import libzed.*` packages. |
| `ZED_WORKSPACE_ROOT` | `zed-codegen` | Explicit workspace root override used during native AOT linking and runtime archive resolution. |
| `ZED_RT_ARCHIVE` | `zed-codegen` | Explicit path to a prebuilt `libzed_aot_rt.a` static runtime archive. |
| `ZED_AOT_RT_CACHE_DIR` | `zed-codegen` | Directory for cached AOT runtime archives (`libzed_aot_rt.a`). |
| `ZED_AOT_RT_LOW_MEM` | `zed-codegen` | Force low-memory AOT runtime archive compilation mode (`1`/`true`). |
| `ZED_PURE_ZED_CACHE_DIR` | `zed-driver` | Cache directory for `--backend pure-zed` artifacts. |
| `ZED_PURE_ZED_RT_SHIM` | `zed-driver` | Explicit path to the pure-Zed runtime shim archive. |
| `ZED_CUDA_ARCH` | `zed-codegen` | Override CUDA SM target architecture for `--target gpu --gpu-backend cuda` (default: `sm_86`). |
| `ZED_FFI_LIB_PATH` | `zed-rt` | Additional search path for `@foreign` shared libraries. |
| `ZED_FFI_ISOLATE_WORKER_EXE` | `zed-rt` | Override worker executable path for `isolate: true` sandboxed `@foreign` FFI calls. |
| `SOURCE_DATE_EPOCH` | Hermetic builds | Unix timestamp (e.g. `0`) pinning deterministic timestamps during reproducible bootstrap builds. |
