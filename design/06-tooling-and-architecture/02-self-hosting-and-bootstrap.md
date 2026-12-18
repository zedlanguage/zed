[Zed Language Specification](../README.md) › [Part VI — Tooling, Self-Hosting, and Compiler Architecture](README.md) › **02 — Self-Hosting and Bootstrap**

# 2. Self-Hosting and Bootstrap

Zed is designed from the beginning to compile itself. The initial implementation (`Zed₀`) is written in a disciplined, bootstrap-ready subset of Rust ("Zed-esque Rust"; see [Compiler Architecture](03-compiler-architecture.md) and [RUST_STANDARDS.md](../../RUST_STANDARDS.md)) so that every front-end, verification, partial-evaluation, optimization, runtime, and eventually lowering pass translates cleanly and mechanically into Zed itself.

---

## 2.1 Bootstrap Philosophy and Scope

**Normative Staging Principle:** Self-hosting rests on a **Finalized-Rust-First 1-to-1 Porting** discipline: each compiler crate is finalized, `>= 95.0%`-covered, hardware-PMU-benchmarked, and independently audited in the bootstrap host (`Zed₀`) before its pure-Zed mirror is synchronized under `zed/selfhost/`, verified for exact Rust-vs-Zed differential parity and `< 1 MB` 4-way AOT execution. Self-hosting the full language — including set-theoretic types, domain solvers, the complete 15-format CPU/GPU floating-point spectrum (`f128`..`f4e2m1` + `e8m0`) and fixed-width/sub-byte integer family (`i1..=i128`, `u1..=u128`, `t1_58`) with deterministic CPU/GPU software emulation fallbacks, interleaved checking and partial evaluation, $`\mathbf{S}_0`$ `TargetSpec` runtime specialization (`< 1 MB` standalone binaries and `536 B` Tier-0 static-syscall Linux ELF64 executables), equality-saturation certificates, concurrency, incremental DBSP streams, GPU/Wasm/6-native cross-compilation targets, and the full 39-file (25 top-level) falsification corpus — avoids maintaining two diverging compiler dialects simultaneously.

### Structure of the Self-Hosted Compiler and `libzed` Standard Library

The self-hosted codebase lives under `zed/selfhost/` (full 1-to-1 modular compiler port mirroring the Rust crate DAG, including the `73`-module self-hosting driver `zed/selfhost/stage1_driver/main.zed` + `2,211`-line C99 bootstrap OS/I/O shim `rt_shim.c` (implementing exact deterministic Perceus RC with `rc == 1` in-place reuse and zero GC), the bootstrap verification harnesses in `zed/bootstrap/`, the compact mirror in `zed/compiler/`, and the `231`-module pure-Zed target emitters and `25`-module 7-target zero-external-SDK linkers in `zed/backend/` and `zed/backend/link/`), continuously validated by a **15-part, 95-module pure-Zed selfhost verification suite** (`zed/tests/selfhost_suite*`), a **15-module pure-Zed benchmark suite** (`zed/tests/selfhost_bench_suite`, `110` modules total, `PortCaps = []`), an **11-module pure-Zed gap-closure suite** (`zed/tests/pure_zed_gap_closure`, `t01`..`t11`), and a **25-module pre-retirement parity suite** (`zed/tests/pure_zed_pre_retire_parity`). It consumes both the minimal compiled standard prelude (`zed/prelude/core.zed`, `zed/prelude/math.zed`, `zed/prelude/text.zed`, `zed/prelude/algebras.zed`, `zed/prelude/linalg.zed`, `zed/prelude/codec*.zed`) and the standalone sibling **`libzed`** standard library repository ([`ZedPL/libzed`](https://github.com/ZedPL/libzed), resolved via `ZED_LIBZED_DIR` / `zed.manifest` using domain-qualified imports `import libzed.<domain>.<mod>` across `core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, and `vfs`, with flat `libzed.<mod>` imports rejected fail-closed).

**Normative Two-Stage `libzed` Standard-Library Strategy:**

1. **Pre-Bootstrap `libzed` Core:** Audit the bootstrap compiler crates to identify every non-prelude standard-library facility required to bootstrap `zedc` cleanly (flat arenas, dense maps/sets, bitsets, union-find, graph/SCC/WTO/dominator/radix-sort algorithms, exact unbounded math, BLAKE3 framed hashing, UTF-8/span/line-index, arena string interning & SymSpell typo index, structured diagnostic/repair renderers, binary/text codecs, CLI parsing, and capability-safe filesystem/process/log/PMU/parallel-worklist utilities). Author and verify this foundational core directly in `ZedPL/libzed` before porting the compiler.
2. **Post-Bootstrap `libzed` Push-Down:** Keep the initial self-hosted port an apples-to-apples structural mirror of the bootstrap host so that exact equivalence and 1-to-16 core compilation-time scaling between bootstrap-compiled `zedc` and self-compiled `zedc` are measured cleanly first. Immediately after fixpoint verification seals, audit the self-hosted `zedc` codebase for every remaining generally useful, reusable subsystem that belongs in the standard library (such as the incremental `CompileDag`/dirty-cone engine, PEG grammar runtime, domain/interval/Presburger/e-graph solvers, content-addressed Merkle caches, and structured diff/patch engines), extract and push those subsystems down into `libzed` atop the bootstrap core (shrinking `zedc` while enriching `libzed`), rebind `zedc` to import them, and re-verify `stage2 == stage3` fixpoint equivalence and 1-to-16 core scaling with zero regression.

Outside the normative prelude, the self-hosted system rests on **four minimal compiled base components**:

| Component | Responsibility | Trust Boundary |
| --- | --- | --- |
| **Core evaluator (`mix`)** | Executes pure compile-time staging, partial evaluation, and the definitional oracle semantics. | Verified against the formal kernel calculus and differential oracle. |
| **Sealed proof kernel** | Independently checks every optimization certificate, refinement proof, and law witness. | **Sole trusted checking core:** only one trusted proof kernel is active in any build; no optimizer or solver may bypass it. |
| **Canonicalizer** | Enforces unique α-normal form, structural hashing (BLAKE3), and canonical source formatting. | Verified for confluence and idempotence (`canon(canon(x)) == canon(x)`). |
| **Quotation & reflection bridge** | Exposes checked `::zir` representations to compile-time metaprograms and symbolic passes. | Read-only immutable views; cannot construct unverified ZIR directly. |

### Normative Self-Hosting Engineering Invariants

Every unit inside `zed/selfhost/`, `zed/compiler/`, and `libzed` MUST satisfy four strict internal invariants:

1. **Mandatory complexity annotations (`@cost(#required);`):** Every compiler and runtime unit declares `@cost(#required);` at unit scope. Any pass whose inferred asymptotic cost exceeds its declared `O(n log n)` bound (or an explicitly justified structural exception) is rejected at compile time by Zed's own cost checker.
2. **Broken-invariant atom discipline (`#bug(m)`):** Internal compiler impossibility branches (states expected to be ruled out by compiler invariants, not user errors) use the reserved failure atom `#bug(m)` carrying a diagnostic message `m`.
   - Under default builds, `#bug(m)` emits a compiler warning (marking an unproved internal invariant).
   - Under `--strict` and `--total` builds, any reachable `#bug(m)` exit is **rejected at compile time**, driving the compiler toward statically checked internal invariants.
3. **Zero runtime panics on compiler state:** Every compiler pass parses, checks, optimizes, and lowers arbitrary (including malformed or adversarial) input without panicking, trapping, or exhausting stack depth. Termination is established via structural descent or explicit worklists (`--total` on core pure passes).
4. **Clean-room MIT implementation:** When porting algorithms studied from external compiler infrastructures (such as Cranelift, LLVM, or GCC), every Zed pass is authored cleanly from first principles under the repository's MIT license, and every known defect studied in reference compilers is captured as an explicit regression test.

---

## 2.2 Temporary Cranelift C-ABI Backend Shim (`zed-clif`)

The self-hosted compiler front end, type checker, domain solver, partial evaluator, optimizer, proof verifier, runtime (`libzed`), and direct pure-Zed machine-code emitters and 7-target linkers (`zed/backend/`) all compile through Zed itself and seal at a hermetic `stage1 -> stage2 == stage3` Wheeler Diverse Double-Compiling (DDC) fixpoint; a conceptual optional Rust C-ABI shim boundary (`zed-clif`, housed inside `crates/zed-codegen/` rather than a separate checked-in crate) is specified solely for cross-checking Cranelift bring-up parity before Rust retirement.

**Normative Shim Contract:**

- `zed-clif` exposes a narrow, stateless `#[no_mangle] extern "C"` interface consisting exclusively of:
  1. Target ISA selection and capability query.
  2. CLIF text parsing, structural verification, and compilation to relocatable machine code + relocation records.
  3. Read-only buffer extraction of emitted code, read-only data, and symbol relocations.
  4. Explicit buffer deallocation.
- **Panic isolation:** Every `extern "C"` entry point catches all Rust unwinds at the FFI boundary and translates any internal backend failure into a typed `#codegenRejected(reason)` failure atom returned cleanly to the Zed compiler. No panic may ever unwind across the C ABI.
- **Source-built only:** Any temporary bootstrap shim is built purely from source; no precompiled native binaries are checked into the repository.
- **Full retirement:** `zed-clif` is strictly temporary. Once pure-Zed lowering, native code generation, and zero-external-linker emission pass full equivalence and performance checks (§2.4 and [Codegen and Targets §7](../05-compilation-and-runtime/04-codegen-and-targets.md#7-zero-external-sdk-7-target-cross-compilation-architecture)), all temporary shim code and remaining Cargo/Rust host files are retired from the main branch.

---

## 2.3 Three-Stage Fixpoint (`Zed₀`) and Diverse Double-Compiling (DDC)

Bootstrapping correctness is established by two complementary end-to-end cryptographic checks: a **three-stage self-hosting fixpoint** and **Diverse Double-Compiling (DDC)**.

```mermaid
flowchart LR
    RustSrc["Rust Bootstrap Compiler (Zed0)"] -->|"compiles zed/compiler"| Stage1["stage1 compiler binary"]
    Stage1 -->|"compiles zed/compiler"| Stage2["stage2 compiler binary"]
    Stage2 -->|"compiles zed/compiler"| Stage3["stage3 compiler binary"]
    Stage2 -->|"BLAKE3 compare"| Fixpoint{"stage2 == stage3 (byte-identical)"}
    Stage3 -->|"BLAKE3 compare"| Fixpoint

    AltBackend["Independent Backend / Host Compiler"] -->|"compiles zed/compiler"| AltStage1["alt-stage1 binary"]
    AltStage1 -->|"compiles zed/compiler"| AltStage2["alt-stage2 binary"]
    AltStage2 -->|"DDC compare"| DDCCheck{"stage2 == alt-stage2 (byte-identical)"}
    Stage2 -->|"DDC compare"| DDCCheck
```

### Normative Fixpoint, Hermeticity, and Determinism Checks

1. **Three-stage fixpoint (`stage2 == stage3`):**
   - `stage1` is built by compiling the pure-Zed self-hosting compiler (`zed/selfhost/stage1_driver/main.zed` + `zed/backend/` / `zed/compiler/`) with the Rust bootstrap compiler (`Zed₀` / `stage0`).
   - `stage2` is built by compiling the identical pure-Zed compiler source with `stage1`.
   - `stage3` is built by compiling the identical pure-Zed compiler source with `stage2`.
   - **Requirement:** Both the relocatable objects (`stage2.o == stage3.o`) and linked executables (`stage2 == stage3`) MUST be **bit-for-bit identical** (identical SHA-256 and BLAKE3-256 digests across the entire binary and all emitted metadata).
2. **Hermetic `PATH=/nonexistent` invariance and pre/post identity check:** Bootstrap and release self-compilations MUST succeed under `env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0` across distinct source directories (`dir_a` vs. `dir_b`, proving zero ambient tool reliance, zero timestamp leakage, and zero host-path leakage), verify all compiler proofs under `--replay-only`, and assert identical BLAKE3 release-candidate identity hashes both before and after running every release verification suite.
3. **Structured `scope` and `premises` TCB reports:** Every verification and release build emits a machine-readable trusted-computing-base (TCB) report separating:
   - **`scope`:** checked obligations, verified proof certificates, covered compiler units, and binary-verified TCB functions;
   - **`premises`:** unchecked environmental assumptions (OS kernel, dynamic loader, CPU ISA / DOIT / DIT contract, explicit `Assumed(site)` waivers, and cryptographically pinned foreign native libraries).
4. **Parallelism determinism:** Compiling the self-hosted compiler with `stage2` using `1` worker thread and using `16`–`32` worker threads MUST produce **bit-for-bit identical** binaries, proving zero thread-scheduling nondeterminism in interning, hashing, solver order, or code layout.
5. **Diverse Double-Compiling (DDC):** To defend against Ken Thompson "Trusting Trust" self-reproducing compiler trojans, the pure-Zed compiler source is additionally compiled via an independent bootstrap path (such as an unoptimized host `stage1_B` using `MiddleEndLevel::Off` + `OptLevel::Fast` + system `cc`, portable `zedc-wasm32-wasi.wasm` under `wasmtime`, or the definitional interpreter backend) producing `alt-stage1`, which in turn compiles the compiler source to `alt-stage2`.
   - **Requirement:** `stage1 != alt-stage1` (genuinely diverse genesis binaries), yet `alt-stage2` MUST be **bit-for-bit identical** to `stage2`.

### Rust Compiler Retirement Criteria

The Rust bootstrap compiler (`Zed₀` / `stage0`, pinned at tag `rust-bootstrap-v0.1` alongside the initial self-hosted Wheeler-DDC seal `zed0-v0.1` in [`BOOTSTRAP.md`](../../BOOTSTRAP.md)) remains active on `main` and is retired to the archived `rust-bootstrap` tag/branch only when **all seven conditions** pass simultaneously on the unified pure-Zed self-hosted compiler:

| # | Retirement Condition | Verification Criterion |
| --- | --- | --- |
| 1 | **Full test & corpus equivalence** | Every test in the workspace suite and all 31 falsification corpus programs produce identical outputs across `Zed₀`, `stage2`, and the definitional interpreter. |
| 2 | **Differential fuzzing** | Structured grammar- and type-directed fuzzing across thousands of generated programs finds zero divergences between `Zed₀` and `stage2`. |
| 3 | **Zero open compiler defects** | Zero `#bug(m)` failures, zero sanitizer findings under Counting/Checked/Guard-page/8-bit-collision diagnostic builds, and zero known soundness regressions. |
| 4 | **Performance parity & 1–16 core scaling report** | Total self-compilation and corpus compilation wall-clock time, parallel speedup scaling from **1 to 16 cores** (1, 2, 4, 8, 12, 16 cores), retired instructions, peak allocation, and runtime benchmarks are measured apples-to-apples for Rust-compiled `zedc` (`Zed₀`) vs. self-compiled `zedc` (`stage2`) prior to `libzed` extraction (and `1x` vs. `8x` hardware-PMU scaling passes `<= 9.0x` target / `< 10.5x` hard ceiling), with any slower benchmark explicitly documented. |
| 5 | **Partial-evaluation & certificate verification** | Every partial-evaluation theorem, rewrite certificate, and law witness emitted by `stage2` is independently accepted by the sealed proof kernel under `--replay-only`. |
| 6 | **Complete `libzed` runtime & 3-repository ecosystem parity** | The target-specialized pure-Zed runtime (Perceus RC + arena/region runtime, work-stealing scheduler, DBSP incremental engine, and port/FFI runtime) runs natively in self-hosted Zed, and the full 3-repository ecosystem ([`ZedPL/zedc`](https://github.com/ZedPL/zedc), [`ZedPL/libzed`](https://github.com/ZedPL/libzed), [`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)) passes every parity, documentation, and pinned cross-language benchmark check. |
| 7 | **Post-link TCB binary verification & hermeticity** | `Zed₀`'s post-link machine-code verifier audits the emitted TCB-critical functions inside `stage2` (`zed-verify` replayer, `zed-rt` RC / `zed_rt_stack_enter` / FFI FP-state shims, and branch-displacement encoders), and the full bootstrap passes under `PATH=/nonexistent` with pre/post BLAKE3 identity invariance and a clean `scope`/`premises` report. |

---

## 2.4 Pure-Zed Lowering, Static Release Binaries, and Self-Checked Metatheory

### Pure-Zed Lowering and `O(N log N)` Register Allocation

Backend lowering, native code generation, and zero-external-linker binary emission are implemented pass-by-pass in pure Zed (`zed/backend/`), retiring both external LLVM dependencies on the hot path and the temporary `zed-clif` shim:

- **Incremental replacement:** Each lowering pass replaces its external counterpart only after passing the 4-way differential oracle across every target architecture (verified under target emulators on every change, not solely the host architecture) and recording measured compile-time and runtime deltas.
- **SSA block parameters (no phi nodes):** Post-structured-control-flow lowering operates strictly on SSA form with block parameters (analogous to MLIR's `cf` dialect), avoiding phi-node edge-splitting complications.
- **Target-independent `O(N log N)` SSA linear-scan register allocation:** Register allocation implements SSA linear scan (`[WimmerFranz]`) parameterized purely by declarative per-target register-class and constraint tables (zero per-target branching inside the allocator core):
  - Unplaced live intervals reside in a min-heap ordered by start position.
  - Placed intervals per physical register reside in a balanced tree ordered by program position.
  - Live ranges are computed from linear program positions and the loop-nesting tree: each interval spans from definition to last use, extending to loop end whenever a use lies inside a loop enclosing a definition outside that loop, in `O(U log D)` time for `U` uses and loop depth `D`.
- **Patchable `UnitImage`s, Fast Dev Link, and Rust removal:** A fast compile-time pass pipeline built on the Zed instruction selector and linear-scan allocator emits deterministic, format-neutral **`UnitImage`** caches (relocatable atoms, relocations, DWARF fragments, and out-of-hash `CodeLocations`) serving in-process `zedc run`/`zedc test`, parallel **Fast Dev Link** patching onto a prelinked `libzed_rt` host base image (zero external `ld.lld` on the edit loop; `ld.lld --gc-sections --icf=safe` retained for `--opt=speed` releases), and live-session `RunImage` swaps — retiring `zed-clif` ([Codegen and Targets §2.2](../05-compilation-and-runtime/04-codegen-and-targets.md#22-object-emission-patchable-unitimages-fast-dev-link-and-native-linkers)). Once every test passes and performance deltas are recorded, `crates/zed-codegen/`, Cargo manifests, and all Rust sources leave `main`. A fresh clone on a machine with **no Rust toolchain installed** MUST build `zedc` directly from the latest bootstrap release and pass the complete test and scaling suites.

### Single-Binary Static Release Builds

For distribution, a documented release build links the self-hosted compiler units and `libzed` statically into a single executable with whole-program link-time optimization (LTO):

- **musl Linux targets:** The resulting `zedc` binary MUST be fully static, containing zero `PT_INTERP` header and zero `DT_NEEDED` dynamic library entries.
- **glibc Linux targets:** The binary MUST depend exclusively on standard system glibc, `libm`, and the platform dynamic loader — zero Zed shared libraries.
- **Performance check:** Static LTO release binaries are benchmarked against non-LTO development builds across the corpus and lowering suites and MUST NOT regress on any benchmark.

### Self-Checked Compiler Metatheory and Continuous Lean 4 Audit

Building on the continuous Lean 4 formal audit of `zed-verify` (`lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean`, Lean 4 `v4.36.0`: `1,327` zero-trust theorems with matching `#guard_msgs in #print axioms` guards (through Wave 13; `verify/lean/baseline.lock` tracks the live merged baseline), zero `sorryAx`; see [Contracts and Proofs §5](../04-type-system-and-verification/06-contracts-and-proofs.md#5-sealed-proof-kernel-zed-verify)), Zed's own verification engine runs over the self-hosted compiler's source code and standard prelude to audit how much of Zed's metatheory the language proves about itself:

- **Audited theorems:** Keypath uniqueness, progress and preservation, confluence for pure regions, standard law catalog soundness, evaluation-order invariance, canonicalization termination, dependency soundness, domain transfer-rule soundness, and internal `#bug(m)` unreachability.
- **Checked-in verdict report:** Every theorem and internal invariant receives an explicit machine-verified verdict:
  - **`Proved(grade, cert)`:** Independently accepted by the sealed proof kernel.
  - **`Gap(reason, lean_statement, lean_metrics)`:** Explicitly records why Zed's tractable checker cannot discharge the property (for example, an alternating quantifier outside the tractable fragment), paired with the corresponding formal statement and proof effort verified under pinned Lean 4 (`--trust=0 -DwarningAsError=true` and `#print axioms`).
- **Gap closure rule:** Any gap that Lean discharges cheaply while Zed cannot is flagged for targeted checker strengthening; gaps requiring high-degree polynomial or exponential search even in an interactive theorem prover are documented as acceptable boundaries of an `O(n log n)` automated checker. Every CI run re-checks the compiler source against the checked-in report under `--replay-only` and fails on any unrecorded verdict regression.

---

## 2.5 Bootstrap Chain, Tagged Releases, and Multi-Platform Targets

### Verifiable Release Chain (`BOOTSTRAP.md`) and `v0.0.1` Two-Path Bootstrap

**Normative Repository Hygiene:** Compiled binaries MUST NEVER be committed to git history. Instead, [`BOOTSTRAP.md`](../../BOOTSTRAP.md) and [`docs/BOOTSTRAPPING.md`](../../docs/BOOTSTRAPPING.md) define two complementary, reproducible bootstrap workflows:

1. **Zero-Rust `v0.0.1` Self-Rebuild from Prebuilt 6-Target Native + `wasm32-wasip1` Release Binaries:**
   - Every tagged release (`v0.0.1` onward) publishes **7 self-tested release artifacts** outside git — 6 native executables (`zedc-x86_64-linux`, `zedc-aarch64-linux`, `zedc-x86_64-macos`, `zedc-aarch64-macos`, `zedc-x86_64-windows.exe`, `zedc-aarch64-windows.exe`) plus universal portable **`zedc-wasm32-wasi.wasm`** (`--target wasm32-wasip1 --wasi`) — verified against a deterministic `SHA256SUMS.txt` manifest.
   - **Path A (Native Seed Self-Rebuild):** On a machine with **zero Rust toolchain installed**, any prebuilt native `zedc` seed binary hermetically compiles the pure-Zed self-hosting compiler across distinct directories (`dir_a -> zedc_next`, `dir_b -> zedc_verify` under `env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0`) and verifies byte-for-byte fixpoint convergence (`zedc_next.o == zedc_verify.o` and `zedc_next == zedc_verify`).
   - **Path B (Universal Portable WASI Bootstrap & DDC Cross-Check):** On OS distributions without a preinstalled native `zedc` binary — or as an independent Wheeler DDC cross-check against a native host binary — `zedc-wasm32-wasi.wasm` executes inside any WASI Preview 1 runtime (`wasmtime`) to emit `zedc_from_wasi.o`, converging bit-identically with the native self-compiled binary (`zedc_from_wasi.o == zedc_verify.o`).
2. **From-Scratch Genesis Chain (`rust-bootstrap-v0.1` -> `zed0-v0.1`):**
   - The Rust genesis bootstrap compiler (`Zed₀` / `stage0`) is permanently anchored at immutable signed tag `rust-bootstrap-v0.1` (and preserved on an archived `rust-bootstrap` tag/branch upon full retirement from `main`), with the initial sealed self-hosted Wheeler-DDC chain tagged `zed0-v0.1`.
   - Every release publishes source archives, human-readable canonical ZIR artifacts, and a machine-verifiable `zed.bootstrap.zed0.v1` JSON manifest in [`BOOTSTRAP.md`](../../BOOTSTRAP.md) recording full 256-bit BLAKE3 digests in a linear append-only chain mapping each release `Zed_{k}` to the exact prior release `Zed_{k-1}` back to `stage0`.
   - Anyone auditing the toolchain can replay the full linear chain from `rust-bootstrap-v0.1` (including `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean`) or verify any single link via Wheeler DDC and reproduce identical SHA-256 and BLAKE3 hashes.

### Multi-Platform Target and Security Rules

Any `zedc` binary — across all **6 native OS/ISA platforms** (`{linux, macos, windows} x {x86_64, aarch64}`) or `zedc-wasm32-wasi.wasm` on WASI — cross-compiles with zero external SDK or linker to all **7 release targets** (`{linux, macos, windows} x {x86_64, aarch64}` + `wasm32-wasip1` / `wasm32-wasi`; full ABI, `libzed.sys.arch`, and built-in emitter/linker specification in [Codegen and Targets §7](../05-compilation-and-runtime/04-codegen-and-targets.md#7-zero-external-sdk-7-target-cross-compilation-architecture)), with RISC-V (`riscv64`) supported as an additional ISA target. Platform-specific runtime rules are strictly isolated behind typed $`\mathbf{S}_0`$-selected capability adapters (`libzed.sys.arch` and `zed/lib/arch/`), where $`\mathbf{S}_0`$ `TargetSpec` partial evaluation collapses unused runtime subsystems to `0 B` (`< 1 MB` stripped standalone user executables and `536 B` Tier-0 static-syscall Linux ELF64 binaries):

| Platform | Path, Process, and Isolation Requirements |
| --- | --- |
| **Linux (`x86_64`, `aarch64`)** | POSIX paths (`/`), ELF64 executables (`< 1 MB` stripped; `536 B` Tier-0 static-syscall fast path), `openat2`/`O_NOFOLLOW` symlink-free confinement, `seccomp-bpf` + Landlock + user/mount/network namespaces for sandboxed port execution, `io_uring`/epoll event loops. |
| **macOS (`x86_64`, `aarch64`)** | POSIX paths (`/`), Mach-O 64 executables (`LC_DYLD_CHAINED_FIXUPS` + built-in ad-hoc SHA-256 `LC_CODE_SIGNATURE`), `O_NOFOLLOW`/`F_GETPATH` confinement, `kqueue` event loops, **Seatbelt** sandbox profiles for isolated capability execution. |
| **Windows (`x86_64`, `aarch64`)** | Explicit `\` path separator and `\\?\` UTF-16 handling in host path adapters (never conflating normalized internal `/` package paths with OS filesystem paths), PE32+/COFF executables with synthesized OS DLL IATs, SEH `.pdata`/`.xdata`, and `__chkstk`, `FILE_FLAG_OPEN_REPARSE_POINT` reparse-point rejection, Winsock2/IOCP networking, **AppContainer** isolation; strict `osSpawn` hardening: executable lookup resolves strictly via `PATH` (never implicitly searching the current working directory), trailing dots on `.bat`/`.cmd` filenames are normalized/rejected, and `cmd.exe` argument quoting strictly escapes metacharacters to prevent command-injection vulnerabilities such as CVE-2024-43402. |
| **WebAssembly (`wasm32-wasip1` / `wasm32-wasi`)** | `wasm32` linear-memory / WASI Preview 1 target (`zedc-wasm32-wasi.wasm` and user `.wasm` modules) with host-imported typed capability port bindings (`wasi_snapshot_preview1`), $`\mathbf{S}_0`$ non-atomic RC specialization, and zero ambient filesystem/network capabilities. |
