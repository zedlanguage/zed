<p align="center">
  <img src="docs/assets/banner.svg" alt="Zed programming language" width="420">
</p>

<p align="center">
  <strong>Deterministic, race-free, pause-free dataflow systems &amp; numerical programming</strong><br>
  <a href="https://zedpl.org/">Playground &amp; Lessons</a> ·
  <a href="https://zedpl.org/benchmarks.html">Benchmarks</a> ·
  <a href="https://github.com/ZedPL/zedc/wiki">Wiki</a> ·
  <a href="design/README.md">Language Spec</a> ·
  <a href="design/ZED_AUTHORING_PROMPT.md">Authoring Prompt</a> ·
  <a href="docs/RELEASE_NOTES_v0.0.1.md"><code>v0.0.1</code> Release Notes</a>
</p>

---

# Zed Compiler & Runtime (`v0.0.1`)

**Zed** is a general-purpose dataflow programming language built on category theory and a single foundational premise: **removing the ability to read the "current" value of a mutable place turns every program's source text into an explicit, acyclic value-dependency DAG**.

From that single premise follow automatic multicore and GPU parallelization, zero data races, exact pause-free Perceus reference counting with `RC == 1` in-place reuse and zero-RAM register streaming, bit-identical deterministic parallel reductions (`1-core == N-core`), set-theoretic failure-as-data typing (`T | #atom` with single-`else` multi-arm recovery), universal partial-evaluation staging (`mix` & Futamura projections), and DBSP reactive incrementality over a 7-generator core (`fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`).

Zed ships a self-hosted compiler (`zedc`), pure-Zed standard library ([`ZedPL/libzed`](https://github.com/ZedPL/libzed)), and specialization-pruned runtime for systems, numerical, machine-learning, and structured/semi-structured data workloads across local files, network protocols, and cloud object stores. See [Solving the Multicore Dilemma](https://github.com/ZedPL/zedc/wiki/Solving-the-Multicore-Dilemma) and [Motivations and Design Philosophy Behind Zed](https://github.com/ZedPL/zedc/wiki/Motivations-and-Design-Philosophy-Behind-Zed) on the [`ZedPL/zedc` GitHub Wiki](https://github.com/ZedPL/zedc/wiki).

---

## Flagship Capabilities

| Capability | What Zed Delivers in `v0.0.1` |
| --- | --- |
| **Universal Partial Evaluation (`mix` & Futamura)** | One 5-tier variability lattice ($`\mathbf{S}_0`$ through $`\mathbf{H}_\infty`$) unifies static/dynamic domain checking, stage-polymorphic `mix` specialization (any pure Zed function runs at compile time — no `const fn` subset), `#ifdef`-free `TargetSpec` platform pruning, Futamura 1st-projection `struct ... grammar` binary/text codecs, runtime collapse into the compiled binary (`< 1 MB` stripped, `0 B` unused subsystems), and **`536 B` Tier-0 static-syscall Linux ELF64 executables** (`Hello, World!`, direct `SYS_write` + `SYS_exit_group`). |
| **Perceus Zero-RAM Fusion & Implicit Memory** | Zero GC pauses and zero lifetime/borrow sigils: cross-function producer-consumer collection fusion (`.where`/`.map`/`>< (+)` pipelines and 2-input zipped producers computed inline in CPU registers with `0 B` intermediate heap allocation), vertical/horizontal Weld loop fusion, recursive/TRMC deforestation, and DBSP push-pull stream fusion, backed by Perceus `RC == 1` in-place reuse (`live_objects() == 0`) and universal `PerceusResource` lifecycles. |
| **Algebraic Morphisms (`><`, `.scan`) & Wavefront DP** | One two-bound morphism law (`L .. U -> V`) unifies functions, arrays, tensors, strings, maps, sets, loops, and DBSP streams with bit-identical canonical-tree parallel reductions (`><`, `compensated`, `unordered`), parallel prefix `.scan`, and `.foldl`. Naive recursive functions (`fib`, Levenshtein, 3D LCS) and array-builder recurrences lower automatically to $O(\log n)$ companion-matrix squaring, $O(n)$ scalar rings, or tiled $d$-D affine wavefronts with SIMD strips and $O(\text{frontier})$ ring buffers. |
| **15 GPU/CPU Floats, Sub-Byte Ints, Units & Built-In AD** | Exact arbitrary-precision `int`/`rat`, strict IEEE 754 default (zero `-ffast-math`), all **15 IEEE & ML/GPU float formats** (`f4e2m1`, `f6e2m3`, `f6e3m2`, `f8e4m3`, `f8e4m3fn`, `f8e4m3fnuz`, `f8e5m2`, `f8e5m2fnuz`, `e8m0`, `f16`, `bf16`, `tf32`, `f32`, `f64`, `f128`) plus fixed-width and sub-byte integers (`i1..=i128`, `u1..=u128`, balanced ternary `t1_58`) with deterministic CPU/GPU emulation fallbacks and Ozaki II `fp64` emulation; zero-cost **SI & affine physical units** (`units("m s^-2")`, `units("degC")` / `units("K")`); and built-in **automatic differentiation (`grad`, `jvp`, `vjp`, `hvp`)** + symbolic `derivative`/`integral` over `::zir` with functorial unit propagation. |
| **$O(n \log n)$ Verification, Single-`else`, & `@cryptosafe`** | Set-theoretic types (`\|`, `&`, `!`, `\`), single-`else` multi-arm failure handling (`expr else #outOfBounds -> -1, #divByZero -> 0, _ -> -2`; zero `null`, zero uncaught exceptions), 12 polynomial abstract domains (zero wall-clock timeouts), sealed `zed-verify` certificate replay backed by **`1,327` Lean 4 (`--trust=0`, `v4.36.0`) verified kernel theorems** (`1,327` `#print axioms` guards, `1,358` definitions, `0` `sorry`/`admit`) and **`22/22` Rust crates closed** (`>= 95.00%` unrounded R/F/L coverage), information-flow taint (`@sanitizer`), and end-to-end **`@cryptosafe`** constant-time verification (Intel DOIT / Arm `PSTATE.DIT`, branchless `ctselect`, and automatic secret register/stack wiping). |
| **6 Native Targets + WASI Cross-Compilation (Zero SDKs)** | Self-hosted pure-Zed emitters and linkers (`zed/backend/link/`) produce standalone ELF64, Mach-O 64 (chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`), PE32+/COFF (`IAT` + SEH), and Wasm32 WASI Preview 1 binaries across **6 native targets (`{linux, macos, windows} x {x86_64, aarch64}`) + `wasm32-wasip1` (`wasm32-wasi`)** from any host with zero external platform SDKs, alongside CUDA PTX & Vulkan SPIR-V GPUs (`--gpu-backend cuda\|spirv`) and `--c-library`. |

---

## Idiomatic `DotAssign` Showcase

<pre><code><i>// Bounded domains, single-`else` atoms, units, AD, `@cryptosafe`, and morphisms.</i>
<b>type</b> Nibble = <b>int</b>[0..=15];

hex_digit(n: Nibble) -&gt; <b>Utf8String</b> = from_codepoint(<b>if</b> n &lt; 10 <b>then</b> 48 + n <b>else</b> 87 + n);

compute_rate(divisors: [<b>int</b>], slot: <b>int</b>) -&gt; <b>int</b> | <b>#outOfBounds</b> | <b>#divByZero</b> {
  d = divisors[slot];
  120 <b>div</b> d
}

<i>// Single `else` handles multiple failure atoms; `_` catches any remaining failure atom.</i>
rate_or_code(divisors: [<b>int</b>], slot: <b>int</b>, stale: <b>bool</b>) -&gt; <b>int</b> {
  raw = <b>if</b> stale { <b>#staleSlot</b> } <b>else</b> { compute_rate(divisors, slot) };
  raw <b>else</b> <b>#outOfBounds</b> -&gt; -1, <b>#divByZero</b> -&gt; 0, _ -&gt; -2
}

<i>// Zero-cost affine &amp; SI physical units (`degC - degC -&gt; K`, erased at S0 before codegen).</i>
temp_delta(t1: <b>f64</b> <b>with</b> <b>units</b>("degC"), t0: <b>f64</b> <b>with</b> <b>units</b>("degC")) -&gt; <b>f64</b> <b>with</b> <b>units</b>(
  "K",
) = t1 - t0;

<i>// End-to-end `@cryptosafe` constant-time secret byte equality (branchless + return wiping).</i>
<b><i>@cryptosafe</i></b>
ct_eq_byte(
  x: <b>int</b>[0..=255] <b>with</b> <b>taint</b>(<b>#secret</b>),
  y: <b>int</b>[0..=255] <b>with</b> <b>taint</b>(<b>#secret</b>),
) -&gt; <b>int</b> {
  d = bitXor(x, y);
  d1 = bitOr(d, shr(d, 4));
  d2 = bitOr(d1, shr(d1, 2));
  d3 = bitOr(d2, shr(d2, 1));
  bitXor(bitAnd(d3, 1), 1)
}

<i>// Algebraic morphisms (`&gt;&lt;` parallel tree reduction, `.scan`) + primed-update loop.</i>
summarize(xs: [<b>int</b>]) {
  par_sum = xs &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; 0;
  prefixes = xs.scan(0, (a, b) -&gt; a + b);
  loop_sum = <b>loop</b> i {
    <b>initial</b> acc = 0;
    <b>while</b> i &lt; xs.len;
    v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
    acc' = acc + v;
    acc'
  };
  .count = prefixes.len;
  .sum = par_sum + loop_sum;
}

main() -&gt; <b>int</b> {
  dt = temp_delta(25.0 <b>with</b> <b>units</b>("degC"), 20.0 <b>with</b> <b>units</b>("degC")) <b>without</b> <b>units</b>("K");
  stats = summarize([1, 2, 3, 4]);
  _ = hex_digit(10);
  _ = dt;
  stats.count + stats.sum + rate_or_code([6, 0], 0, <b>false</b>) + ct_eq_byte(42, 42)
}</code></pre>

Built-in forward and reverse automatic differentiation (`grad`, `jvp`, `vjp`, `hvp`) differentiate Zed functions directly with functorial unit propagation:

<pre><code><i>// Built-in forward &amp; reverse automatic differentiation (`grad`, `jvp`, `vjp`, `hvp`).</i>
cubic(x: <b>f64</b>) -&gt; <b>f64</b> = x * x * x - 3.0 * x;

ad_totals(x: <b>f64</b>) -&gt; <b>f64</b> {
  g = grad(cubic, x);
  (_, dy_fwd) = jvp(cubic, x, 1.0);
  (y_rev, pullback) = vjp(cubic, x);
  h = hvp(cubic, x, 1.0);
  g + dy_fwd + y_rev + pullback(1.0) + h
}

main() -&gt; <b>bool</b> = ad_totals(2.0) == 41.0;</code></pre>

---

## `v0.0.1` Implementation, Targets, & Self-Hosting Status

- **Prebuilt `v0.0.1` Release Binaries (6 Native + WASI):** [`ZedPL/zedc` Releases](https://github.com/ZedPL/zedc/releases) publishes 7 self-tested distribution artifacts (`zedc-x86_64-linux`, `zedc-aarch64-linux`, `zedc-x86_64-macos`, `zedc-aarch64-macos`, `zedc-x86_64-windows.exe`, `zedc-aarch64-windows.exe`, and universal portable `zedc-wasm32-wasi.wasm`) plus `SHA256SUMS.txt`. See [`docs/RELEASE_NOTES_v0.0.1.md`](docs/RELEASE_NOTES_v0.0.1.md) and [`docs/BOOTSTRAPPING.md`](docs/BOOTSTRAPPING.md).
- **Self-Hosting & Wheeler-DDC Fixpoint:** The pure-Zed self-hosting compiler (`zed/selfhost/`, `zed/backend/`, and `zed/bootstrap_full/`) is verified at a hermetic, bit-identical `stage1 -> stage2 == stage3` fixpoint (`env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0`, validated with Wheeler Diverse Double-Compiling) on zero-GC exact Perceus RC (`146 MB` peak RSS), alongside **146 pure-Zed selfhost verification, benchmark, and parity modules** (`95-module` `selfhost_suite*`, `15-module` `selfhost_bench_suite`, `11-module` `pure_zed_gap_closure`, and `25-module` `pure_zed_pre_retire_parity`, `PortCaps = []`). The Rust bootstrap compiler (`crates/`, `stage0`) remains preserved at `rust-bootstrap-v0.1` and active on `main` per [`BOOTSTRAP.md`](BOOTSTRAP.md) §7; the active backlog lives in [`docs/TODO.md`](docs/TODO.md).
- **4-Way Differential Oracle, 22/22 Crate Closure & Lean 4 Soundness:** Across all **`22/22` closed Rust bootstrap crates** (`>= 95.00%` unrounded R/F/L coverage in a strictly acyclic DAG, Layers 0–4 compiler/runtime + Layer 5 tooling; [`RUST_STANDARDS.md`](RUST_STANDARDS.md)), all 31/31 falsification corpus programs pass 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == standalone stripped AOT ELF < 1 MB`, `0` leaked compiler symbols, `0` host RPATHs, `live_objects() == 0`), `O(n log n)` hardware-PMU scaling (`zed-benchkit`), and **`1,327` Lean 4 (`--trust=0 -DwarningAsError=true`, `v4.36.0`) verified proof-kernel soundness theorems** (`1,327` `#print axioms` guards, `1,358` definitions, `0` `sorry`/`admit`, through Wave 13: `BiMapInvUfcsFold`, `DirectArrayCollOps`, `FlatMapRobinHoodFast`, `PVecPopPushUnique`, `ThetaUnpackMultiLevel`, and `ZirTextCodecLinear`; [`verify/lean/ZedVerify.lean`](verify/lean/ZedVerify.lean)), backed by the **Wave 7 76-program 4-way differential SMT fuzzer** (`fuzz_wave7_sroa_smallstr_fastmod_*`).
- **Verified Native Performance Waves (`#111`–`#144`):** Hardware-PMU-verified optimizations on `main` deliver **`118.59x`** Physika integrator speedup via multi-level nested-record `Theta` SROA + loop-depth hot inlining (`#111`), **`42.53x`** serial `ParBool` fast path + 64B cache-padded `HeartbeatDeque` + zero-copy tiled wavefront (`#117`), **`12.33x`** cold-path splitting + inline 112-bit register `SmallStr`/`SmallBytes` slicing (`#112`), 2-instruction Lemire `fastmod` + `bv_peephole` + overflow-elided small-int ops + branchless CMOV widening (`#113`), algebraic-union tree reuse pool (`0` extra heap bytes) & `#owned` promotion (`#115`), **`BiMap .inv`** UFCS resolution & constant-folding, **`O(N)` `ArrayPush` `flatMap`** + direct-array `SeqOrderedValues` elision, **`FlatMap`/`PMap`/`PVec`/`PAM`** unique-owner fast paths, and **`O(1)` undo-trail `ScopeStack`** + `O(log F)` foreign lookup + CSR `scope_edges` + zero-alloc export hashing.
- **LSP-Backed MCP `2024-11-05` Server (`#110`, `zedc mcp`):** Speaks Model Context Protocol `2024-11-05` over stdio with **19 tools** (7 core compiler/skill tools: `dev`, `explain`, `skills`, `ports`, `cover`, `patch_apply`, `skill_prompt` + **12 `lsp_*` semantic tools**: `lsp_diagnostics`, `lsp_hover`, `lsp_definition`, `lsp_references`, `lsp_document_symbols`, `lsp_workspace_symbols`, `lsp_completions`, `lsp_inlay_hints`, `lsp_code_actions`, `lsp_rename_preview`, `lsp_format`, `lsp_semantic_tokens`), plus `resources/*` (`zed://prompt/authoring` serving [`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md), `zed://skills/index`, `zed://skills/<topic>`) and `prompts/*` (`zed-authoring`, `zed-skill`).
- **Authoring Specification & Prompt:** The complete 7-part, 35-chapter language specification lives in [`design/README.md`](design/README.md), paired with the dense, copy-paste-ready authoring reference in **[`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md)** (also embedded verbatim in `zedc skill --full`).
- **Active vs. Planned Targets:** Active (`release`) targets cover all **7 zero-external-SDK distribution targets** (`{linux, macos, windows} x {x86_64, aarch64}` + `wasm32-wasip1` / `wasm32-wasi` via built-in pure-Zed linkers in `zed/backend/link/`), **`cpu`** (`cranelift` + `pthreads` multicore work-stealing, `--backend pure-zed`, and $`\mathbf{S}_0`$ runtime pruning via `--single-core`, `--no-threads`, and `--freestanding`), **`wasm`** (`wami`, `--wasi` / `--standalone`), **`gpu`** (`mlir-llvm` with `--gpu-backend cuda|spirv` for CUDA PTX & Vulkan SPIR-V), **`c-library`** (`--c-library`), and **`--backend mlir-llvm`**. Targets **`mcu`**, **`hdl`**, and **`cluster`** remain planned (failing closed via `TargetBlocker`).
- **`zedc` CLI Surface:** Supports `check`, `run` (including binary `readBytes`/`writeBytes`), `build`, `test` (`--no-cache`, `--distrust`, `--hostile`, `--fault-all`, `--mutate`, `--replay-only`, `--bench`), `bench` (`--require-pmu`), `fmt` (`110`-col `CanonFmt(DotAssign)`), `doc` (`--out`, `--test`, `--strict-links`), `explain --json` (`393`-code offline catalog), `skill --full`, `skills`, `spec --json`, `context --budget`, `check-exe`, `diff --json --dry-run` (`capability_escalation`), `query` (`--holes --json`, `--type`, `--refs`, `--calls`, `--by-hash`, `--duplicates`), `view`, `edit`, `dev`, `rewrite`, `targets`, `inspect`, `mem`, `size`, `cover`, `ports`, `proof`, `abi`, `lsp`, `mcp`, `repl` (lexically hardened `MultiLineBuffer`), `live-debug`, `merge-driver`, `replay`, `trace`, `pin`, `kernel`, and `info`.

---

## Quick Start

### Using a Prebuilt `v0.0.1` Release Binary (Zero Rust Toolchain)

```bash
# Verify checksums and inspect targets on a downloaded v0.0.1 release binary
sha256sum -c SHA256SUMS.txt --ignore-missing
chmod +x zedc-x86_64-linux
./zedc-x86_64-linux --version
./zedc-x86_64-linux targets

# Type-check, test, and compile a standalone < 1 MB native executable (or 536 B static-syscall ELF64)
./zedc-x86_64-linux check --deny-warnings --dot-assign zed/corpus/01-word-count.zed
./zedc-x86_64-linux build --dot-assign --strip --no-dwarf zed/corpus/01-word-count.zed -o word-count

# Cross-compile to macOS ARM64, Windows x64, or WASI Preview 1 with zero external SDKs
./zedc-x86_64-linux build --dot-assign --target aarch64-macos --strip --no-dwarf zed/corpus/01-word-count.zed -o word-count-macos
./zedc-x86_64-linux build --dot-assign --target x86_64-windows --strip --no-dwarf zed/corpus/01-word-count.zed -o word-count.exe
./zedc-x86_64-linux build --dot-assign --target wasm32-wasip1 --wasi zed/corpus/01-word-count.zed -o word-count.wasm
```

### Building & Verifying the Workspace from Source

```bash
# Run full workspace verification (DAG check, fmt, clippy -D warnings, tests, rustdoc)
cargo run -p xtask -- check

# Verify crate DAG layers and workspace hygiene alone
cargo run -p xtask -- check-dag

# Validate all Markdown MathJax expressions and GFM tables across the repository
cargo run -q -p xtask -- check-mathjax

# Run scaling benchmarks under the optimized bench-test profile
cargo test --workspace --profile bench-test -- --test-threads=1

# Inspect compiler metadata via the zedc CLI
cargo run -p zedc -- info
```

---

## Wiki Guides & Companion `ZedPL` Repositories

### Core Wiki Guides ([`ZedPL/zedc` Wiki](https://github.com/ZedPL/zedc/wiki), All 12 Pages — Simplest to Deepest)

1. **[Home](https://github.com/ZedPL/zedc/wiki)** — Overview of Zed's core capabilities, guides, and specifications.
2. **[Solving the Multicore Dilemma](https://github.com/ZedPL/zedc/wiki/Solving-the-Multicore-Dilemma)** — Approachable first-principles introduction to static value-dependency DAGs, automatic parallelization, and GC-free memory management.
3. **[Language Guide](https://github.com/ZedPL/zedc/wiki/Language-Guide)** — Authoritative quick-reference for writing idiomatic, compiler-verified Zed (`DotAssign` canonical syntax).
4. **[Zed Features](https://github.com/ZedPL/zedc/wiki/Zed-Features)** — Inverted-pyramid catalog of Zed's language, zero-RAM cross-function fusion, verification (`1,327` Lean 4 theorems, `22/22` crates closed), LSP-backed MCP `2024-11-05` server, numeric, and 5-layer performance capabilities.
5. **[Partial Evaluation](https://github.com/ZedPL/zedc/wiki/Partial-Evaluation)** — Concrete before/after guide unifying static/dynamic checking, `mix` staging, Futamura projections, `TargetSpec` runtime collapse (`< 1 MB` / `536 B`), units, and ML compiler-pushdown.
6. **[Unified Memory Plan](https://github.com/ZedPL/zedc/wiki/Unified-Memory-Plan)** — Unified compile-time Perceus elision, certified RC specialization, inter-procedural SROA, scoped bump `RegionArena`, and allocation-eliding fusion.
7. **[Motivations and Design Philosophy Behind Zed](https://github.com/ZedPL/zedc/wiki/Motivations-and-Design-Philosophy-Behind-Zed)** — Architectural walkthrough of design goals `G1`–`G10`, Three-Tier Acyclic DDGs, `PerceusResource`, set-theoretic refinement types, EOP without monads, and CWE/CVE elimination.
8. **[Tooling & MCP](https://github.com/ZedPL/zedc/wiki/Tooling-and-MCP)** — Developer tooling, canonical formatter, checked docs, and the 19-tool LSP-backed MCP `2024-11-05` server (`zedc mcp`).
9. **[Verification & Formal Proofs](https://github.com/ZedPL/zedc/wiki/Verification)** — `1,327` zero-trust Lean 4 theorems, `22/22` Rust crates closed `>= 95.00%`, `zed-verify` replay, 4-way differential parity, and Waves 1–7 adversarial SMT fuzzing.
10. **[Bootstrapping](https://github.com/ZedPL/zedc/wiki/Bootstrapping)** — Reproducible `v0.0.1` self-rebuild (6 native targets + `wasm32-wasip1`), 7-target cross-compilation, 146-module pure-Zed verification, and from-scratch `rust-bootstrap-v0.1` Wheeler-DDC fixpoint proof.
11. **[Fuzzing & Concolic Testing](https://github.com/ZedPL/zedc/wiki/Fuzzing-and-Concolic-Testing)** — Structure-aware compiler and binary-format fuzzing, deterministic path-solving (`libzed.fuzz_smt` + `libzed.smt`), and 1-minimal reproducer shrinking.
12. **[Wiki Sidebar Index](https://github.com/ZedPL/zedc/wiki/_Sidebar)** — Canonical navigation sidebar ordering all Wiki guides and companion `ZedPL/*` repositories.

### Companion Websites & `ZedPL/*` Repositories

- **[zedpl.org](https://zedpl.org/)** — Interactive browser playground featuring an **8-lesson simplest-to-most-complex showcase with live symbol hover inspector and `"Show values"` toggle**, plus 26 runnable lessons and 12 visualizers
- **[zedpl.org/benchmarks.html](https://zedpl.org/benchmarks.html)** — Cross-language performance & scaling results
- **[`ZedPL/zedc`](https://github.com/ZedPL/zedc)** — Zed compiler, self-hosted pure-Zed backend/linkers, Lean 4 proofs, and runtime
- **[`ZedPL/libzed`](https://github.com/ZedPL/libzed)** — 8-domain pure-Zed standard library (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`)
- **[`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)** — Reproducible cross-language benchmark suite
- **[`ZedPL/make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)** — Language-design defect catalog informing Zed's static guarantees

---

## Repository Layout

- [`crates/`](crates/) — 22 modular Rust bootstrap crates in a strictly acyclic DAG (Layers 0–4 compiler/runtime + Layer 5 tooling; see [`design/06-tooling-and-architecture/03-compiler-architecture.md`](design/06-tooling-and-architecture/03-compiler-architecture.md))
- [`design/`](design/README.md) — complete 7-part, 35-chapter language specification, compiler architecture, and authoring prompt ([`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md))
- [`docs/`](docs/README.md) — documentation index & Wiki links ([`docs/README.md`](docs/README.md)), roadmap and backlog ([`docs/TODO.md`](docs/TODO.md)), core minimization blueprint ([`docs/CORE_MINIMIZATION_STDLIB_PUSHDOWN.md`](docs/CORE_MINIMIZATION_STDLIB_PUSHDOWN.md)), two-axis compiler specialization spec ([`docs/TWO_AXIS_COMPILER_SPECIALIZATION.md`](docs/TWO_AXIS_COMPILER_SPECIALIZATION.md)), bootstrapping guide ([`docs/BOOTSTRAPPING.md`](docs/BOOTSTRAPPING.md)), `v0.0.1` release notes ([`docs/RELEASE_NOTES_v0.0.1.md`](docs/RELEASE_NOTES_v0.0.1.md)), interactive playground & 8-lesson showcase site ([`docs/site/`](docs/site/)), and artwork ([`docs/assets/banner.svg`](docs/assets/banner.svg))
- [`verify/lean/`](verify/lean/) — `1,327` machine-checked Lean 4 (`--trust=0 -DwarningAsError=true`, `v4.36.0`) kernel soundness theorems (`1,327` `#print axioms` guards, `1,358` definitions, `0` `sorry`/`admit`) for `zed-verify` certificate verification ([`verify/lean/ZedVerify.lean`](verify/lean/ZedVerify.lean))
- [`zed/grammar/`](zed/grammar/) — PEG lexical, surface syntax, and notation grammars
- [`zed/prelude/`](zed/prelude/) — standard Zed prelude (`core.zed`, `math.zed`, `text.zed`, `algebras.zed`, `linalg.zed`, `codec.zed`, `codec_text.zed`, `codec_bin.zed`), embedded at compile time
- [`zed/corpus/`](zed/corpus/) — 39 end-to-end reference Zed programs (25 top-level; 31 falsification corpus entries), input/output fixtures, and standalone Rust reference oracle (`zed/corpus/ref/`)
- [`zed/lib/`](zed/lib/) — pure-Zed protocol, OS/ISA (`zed/lib/arch/`), and flagship library modules, including declarative TCP/IP + HTTP/1.1–3 / gRPC / WebSocket / `HttpArena` (`zed/lib/net/`) and deterministic ML reference libraries (`zed/lib/ml/{llama,torch,jax}/`)
- [`zed/selfhost/`](zed/selfhost/) & [`zed/backend/`](zed/backend/) — pure-Zed self-hosting compiler, native/Wasm/GPU emitters, and 7-target zero-external-SDK pure-Zed linkers (`zed/backend/link/`)
- [`zed/tests/`](zed/tests/) — 15-part pure-Zed selfhost verification suite (`zed/tests/selfhost_suite*`, 95 modules), 15-module selfhost benchmark suite (`zed/tests/selfhost_bench_suite`), 11-module gap-closure suite (`pure_zed_gap_closure`), 25-module pre-retirement parity suite (`pure_zed_pre_retire_parity`), and diagnostic/domain regression suites

---

## License

Licensed under the [MIT License](LICENSE).

## Naming Style Guide

- **The name of this language is Zed, not ZedLang.** Please refer to this language simply as "Zed".
- "ZedPL" should be used where necessary to differentiate the Zed programming language from any other Zeds (yes, we're aware); the official domain is [zedpl.org](https://zedpl.org/) and the GitHub org is [ZedPL](https://github.com/ZedPL).
- "ZedLang" is used only in the official X/Twitter handle ([@ZedLang](https://twitter.com/ZedLang)) because `@zedpl` was already taken.
