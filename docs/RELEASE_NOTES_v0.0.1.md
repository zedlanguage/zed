# Zed `v0.0.1` Release Notes

Zed `v0.0.1` is the first multi-platform release of the bootstrapped Zed compiler (`zedc`) and runtime across **7 distribution targets** (6 native OS/architecture binaries plus portable `wasm32-wasi`).

- **Website & Interactive Docs:** <https://zedpl.org/>
- **Compiler Repository:** <https://github.com/ZedPL/zedc>
- **Standard Library:** <https://github.com/ZedPL/libzed>
- **Benchmarks:** <https://github.com/ZedPL/zed-benchmarks>
- **Bootstrapping Guide:** [`docs/BOOTSTRAPPING.md`](BOOTSTRAPPING.md) (Wiki: <https://github.com/ZedPL/zedc/wiki/Bootstrapping>)
- **Partial Evaluation Guide:** [Partial Evaluation on the GitHub Wiki](https://github.com/ZedPL/zedc/wiki/Partial-Evaluation)

---

## 1. Distribution Artifacts (7 Targets + `SHA256SUMS.txt`)

Every release artifact is built and natively self-tested (`zedc check --deny-warnings` and `zedc test --no-cache` across the full pure-Zed test suite — `zed/tests/` including all 15 pure-Zed selfhost verification suites, top-level `zed/tests/*.zed`, `zed/tests/pure_zed_gap_closure/*.zed`, and `zed/tests/pure_zed_pre_retire_parity/*.zed` suites, the `selfhost_bench_suite` benchmarks, `zed/backend/*/*test*.zed`, and `zed/lib/**/*test*.zed` including `zed/lib/arch/arch_test.zed` — plus `stage2 == stage3` fixpoint verification on Linux `x86_64` and `wasm-validate` + live `wasmtime` execution for `wasm32-wasi`) on its target platform before publication:

| # | Target | Artifact | Format & ABI |
| --- | --- | --- | --- |
| 1 | `x86_64-linux` | `zedc-x86_64-linux` | ELF64, SysV AMD64 |
| 2 | `aarch64-linux` | `zedc-aarch64-linux` | ELF64, AAPCS64 Linux |
| 3 | `x86_64-macos` | `zedc-x86_64-macos` | Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, SysV AMD64 |
| 4 | `aarch64-macos` | `zedc-aarch64-macos` | Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, Apple ARM64 |
| 5 | `x86_64-windows` | `zedc-x86_64-windows.exe` | PE32+ / COFF + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Win64 x64 |
| 6 | `aarch64-windows` | `zedc-aarch64-windows.exe` | PE32+ / COFF ARM64 + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Windows ARM64 |
| 7 | `wasm32-wasi` | `zedc-wasm32-wasi.wasm` | Wasm32 / WASI Preview 1 (`wasi_snapshot_preview1`) |
| — | Checksums | `SHA256SUMS.txt` | Deterministic SHA-256 manifest covering all 7 binaries |

### Quick Verification

```bash
sha256sum -c SHA256SUMS.txt
./zedc-x86_64-linux --version
wasm-validate zedc-wasm32-wasi.wasm && wasmtime run zedc-wasm32-wasi.wasm version
```

---

## 2. Bootstrapping & Reproducibility Verification

- **Pinned Rust Genesis Anchor:** Preserved permanently at tag `rust-bootstrap-v0.1` (commit `96d04e55267b5d28ba0c5eeb716d9fdf40fb6660`), with the initial self-hosted seal at `zed0-v0.1`.
- **Hermetic Three-Stage Fixpoint (`stage1 -> stage2 == stage3`):** Executed under `env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0` across distinct directories, producing bit-for-bit identical relocatable object files (`stage2.o == stage3.o`) and stripped executables (`stage2 == stage3`, verified via both SHA-256 and BLAKE3-256).
- **Wheeler Diverse Double-Compiling (DDC):** Independent host compiler paths (`stage1_A != stage1_B`) converge to bit-identical self-compiled compilers (`stage2_A == stage2_B`), defeating self-reproducing Trusting-Trust backdoors.
- **Formal Soundness Audit & 22/22 Crate Coverage Closure:** All `22/22` Rust bootstrap crates are closed at `>= 95.00%` unrounded R/F/L coverage, and sealed proof kernel certificate verification is machine-checked in Lean 4 under `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean` (Lean 4 `v4.36.0`: `1,327` theorems, `1,327` `#print axioms` guards, `1,358` definitions, zero `sorryAx`, including Waves 5–13 covering `OutcomeDisjointRestitution`, `SmallBytesRegPack`, `StrictIeeeUnroll4`, `FlatSlabBorrowedRetain`, `AdStrictIeeeCse`, `BiMapInvolutionSubtype`, `HwFloorCeilTrunc`, `WaveP2bFlatMutBce`, `LoopRecordSroa`, `UmpRecordTreeReuse`, `DualLayerOwnDemandBorrow`, `LivePatchEpochBatch`, `MlPushdownFusion`, `BiMapInvUfcsFold`, `DirectArrayCollOps`, `FlatMapRobinHoodFast`, `PVecPopPushUnique`, `ThetaUnpackMultiLevel`, and `ZirTextCodecLinear`).
- See [`docs/BOOTSTRAPPING.md`](BOOTSTRAPPING.md) for complete step-by-step reproduction instructions.

---

## 3. Core Language & Universal Partial Evaluation (PE) Highlights

### Value-Dependency DAG Semantics
- **Explicit Acyclic Dataflow:** Removing reads of mutable places turns every Zed program into a direct, acyclic value-dependency DAG over a 7-generator core (`fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`).
- **Deterministic Parallelism & Exact Memory Safety:** Automatic multicore work-stealing with bit-identical `1-core == N-core` reductions, zero data races, and exact pause-free Perceus reference counting with in-place `rc == 1` buffer reuse (`live_objects() == 0`).
- **Set-Theoretic Types, Full Numeric Family & DBSP:** Exact integer intervals (`int[lo..=hi]`), complete 15-format CPU/GPU floating-point (`f128`..`f4e2m1` + `e8m0`) and fixed-width/sub-byte integer (`i1..=i128`, `u1..=u128`, `t1_58`) carriers, physical units, failure-as-data tagged unions (`T | #atom`), long-lived multi-output DBSP plan handles with 2D bilinear mutable-edge `nested_fix`, capability-gated ports, and canonical `DotAssign` syntax (`zedc fmt`).

### Universal Partial Evaluation (`S0` Staging) & Slim Runtime
- **Zero-Dead-Code Target Specialization:** `S0` partial evaluation specializes runtime, OS, and ISA adapters over an immutable `TargetSpec` record and tree-shakes unused subsystems (`pthreads`, work-stealing, `BigInt`, DBSP, PMU) to `0 B`.
- **Standalone `< 1 MB` Executables:** Every stripped standalone user binary stays strictly below `1 MB`, with `0` leaked compiler symbols, `0` host `DT_RPATH`/`DT_RUNPATH` entries, `0` DWARF bytes, and 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`).

### Zero-External-SDK 7-Target Backend & WASI vs. Native PMU Policy
- **Unified Parameterized Pure-Zed Backend & Flagship Libraries:** Declarative 6-profile `AbiSpec`, `O(N log N)` Wimmer–Franz SSA linear-scan register allocator (`ArchRegModel`), and register-pressure-aware list instruction scheduler (`ArchSchedModel`) feeding built-in pure-Zed 7-target linkers (`zed/backend/link/`: ELF64, Mach-O 64 with ad-hoc SHA-256 `LC_CODE_SIGNATURE`, PE32+ SEH, and Wasm32 WASI), alongside deterministic pure-Zed ML (`zed/lib/ml/{llama,torch,jax}/`) and HTTP/1.1–3 / gRPC / WebSocket (`zed/lib/net/`) reference libraries.
- **Hardware-PMU WASI vs. Native Distribution Policy:** Bare-metal `RetiredInstructions` (`ZED_BENCH_REQUIRE_PMU=1`) benchmarks validate exact `native == wasi` output parity and `O(n)` `1x -> 8x` scaling across both native stripped AOT ELF and WASI Preview 1 (`wasmtime`). Shipping all 6 native binaries provides minimal peak RSS (`~2.4 MiB` vs. `~21 MiB` for Wasm runtimes), zero external runtime installation, and 1-to-16 core parallel speedup, while `zedc-wasm32-wasi.wasm` ships alongside them as the tiny universal portable compiler and independent DDC cross-check host.

---

## 4. Developer & Agent Tooling Included in `zedc`

`zedc` ships as a single self-contained CLI supporting `check`, `run`, `build`, `test` (`--no-cache`, `--mutate`, `--replay-only`, `--bench`), `bench --require-pmu`, `fmt`, `doc` (`--test`, `--strict-links`), `explain --json`, `skill --full`, `skills`, `spec --json`, `context`, `check-exe`, `diff`, `query`, `view`, `edit`, `dev`, `rewrite`, `targets`, `inspect`, `mem`, `size`, `cover`, `ports`, `proof`, `abi`, `lsp`, `mcp` (LSP-backed MCP `2024-11-05` server with 19 tools including 12 `lsp_*` semantic tools, plus `resources/*` and `prompts/*` serving `design/ZED_AUTHORING_PROMPT.md` and embedded skills), `repl`, `live-debug`, `merge-driver`, `replay`, `pin`, `trace`, `kernel`, and `info`.
