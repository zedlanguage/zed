# Codegen and Targets (Part 2 (§7.3–§7.7))

> **Previous:** [Part 1 (§1–§7.2)](./04-codegen-and-targets.md)

### 7.3 Per-OS / Per-ISA ABI and FFI Call-Lowering Architecture

Both internal Zed calls (which may optimize private calling conventions freely after whole-module analysis) and OS/FFI (`@foreign` / `@export("c")`) call boundaries are driven by one declarative `AbiSpec` covering all **6 ABI profiles**:

| ABI Profile | Targets | Arg Registers | Return Registers | Callee-Saved Registers | Shadow / Stack / Alignment | Platform-Specific Mandatory Rules |
|---|---|---|---|---|---|---|
| **SysV AMD64** | `x86_64-linux`, `x86_64-macos` | GPR: `rdi, rsi, rdx, rcx, r8, r9`; FP: `xmm0..xmm7` (`al` = XMM count for varargs) | `rax, rdx` (16 B `Word` direct) / `xmm0, xmm1` | `rbx, rbp, r12..r15` | `0 B` shadow; `rsp % 16 == 0` before `call`; 128 B red zone (disabled in `@cryptosafe`) | Leading `_` symbol prefix on `x86_64-macos`; raw `syscall` (`rax, rdi, rsi, rdx, r10, r8, r9`) on Linux. |
| **Win64 x64** | `x86_64-windows` | 4 shared register slots (`rcx/xmm0, rdx/xmm1, r8/xmm2, r9/xmm3`); rest on stack | `rax` / `xmm0`; 16 B `Word` & aggregates `> 8 B` via hidden caller pointer in `rcx` (shifting args to `rdx, r8, r9`) | `rbx, rbp, rdi, rsi, r12..r15` **AND `xmm6..xmm15`** (160 B!) | **Mandatory 32 B shadow (home) space** above return address on every call; `rsp % 16 == 0`; `0 B` red zone | Synthesized pure-Zed **`__chkstk`** invoked for frames `>= 4096 B` (probing every 4 KiB guard page downward); mandatory **SEH `.pdata` (`RUNTIME_FUNCTION`) + `.xdata` (`UNWIND_INFO` / `UNWIND_CODE`)** on every non-leaf function with canonical epilogue sequence. |
| **AAPCS64 Linux** | `aarch64-linux` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect struct ptr in `x8` | `x0, x1` (16 B `Word` direct) / `v0..v3` (HFAs) | `x19..x28, x29 (fp), x30 (lr), d8..d15` | `0 B` shadow; hardware-enforced 16 B `sp` alignment; `0 B` red zone | Raw Linux `svc #0` (`x8` = syscall nr, `x0..x5` args); LSE atomics feature-gated with LL/SC baseline. |
| **Apple ARM64** | `aarch64-macos` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect ptr in `x8`; **all variadic args on stack** | `x0, x1` (16 B `Word` direct) / `v0..v3` | `x19..x28, x29, x30, d8..d15` | `0 B` shadow; 16 B `sp` align; stack args `< 8 B` pack to natural alignment | **`x18` strictly reserved** (excluded from allocatable set); **leading `_` symbol prefix**; `ADRP` + `ADD`/`LDR` `PAGE21`/`PAGEOFF12` (and `GOT_LOAD_PAGE21`/`PAGEOFF12` via `__got`); JIT pages use `MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`. |
| **Windows ARM64** | `aarch64-windows` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect ptr in `x8` | `x0, x1` (16 B `Word` direct) / `v0..v3` | `x19..x28, x29, x30, d8..d15` | `0 B` shadow; 16 B `sp` align; `0 B` red zone | **`x18` strictly reserved** for Windows TEB (excluded from allocatable set); **`__chkstk`** invoked for frames `>= 4096 B` (`x15 = bytes / 16`); mandatory **ARM64 SEH `.pdata`/`.xdata`** (packed 1-word `RUNTIME_FUNCTION` where eligible or full ARM64 unwind codes). |
| **Wasm32 WASI** | `wasm32-wasip1` / `wasm32-wasi` | Typed Wasm value-stack params (`i32`/`i64`/`f32`/`f64`/`v128`) | Multi-value `(i64, i64)` for 16 B `Word` or linear-memory out-pointer | Structured Wasm locals (no physical spill registers) | Linear-memory shadow stack via global `$__stack_pointer` (16 B aligned) | Direct `wasi_snapshot_preview1` imports; zero raw syscalls or hardware unwind tables. |

**Win64 16-Byte `Word` ABI Note:** On SysV AMD64 and all AArch64 ABIs, Zed's 16-byte `Word { tag: u64, payload: u64 }` passes and returns in two registers (`(rax, rdx)` or `(x0, x1)`). On Win64 x64, external C ABI functions (`@export("c")` / `@foreign`) strictly follow Microsoft's rule (16-byte structs pass and return by hidden pointer in `rcx`), while Zed-internal `fastcc` functions keep `(rax, rdx)` register-pair returns with zero stack round-trip!

### 7.4 Parameterized Lowerer, `ArchRegModel`, and `ArchSchedModel`

To prevent N-target code duplication and divergence across `x86_64`, `aarch64`, and `wasm32`, the pure-Zed backend shares one SSA block-parameter lowerer, one `O(N log N)` Wimmer–Franz SSA linear-scan register allocator, and one list instruction scheduler parameterized purely by declarative per-target tables:

1. **Parameterized MIR Lowerer (`AbiSpec` + `IsaLowering`):**
   - Lowers legalized Low ZIR (post-tree-shake, post-contification, post-Perceus RC) into SSA block-parameter MIR (`zed/backend/x64_full/`, `zed/backend/arm64_full/`, `zed/backend/wasm_full/`).
   - Call/return/prologue/epilogue synthesis reads `AbiSpec` directly (`shadow_space_bytes`, `callee_saved_gpr`, `callee_saved_vec`, `reserved_regs`, `stack_probe_threshold`, `symbol_prefix`, `emit_seh_unwind`), so Linux, macOS, and Windows share the exact same x86-64 or AArch64 instruction selection rules.
   - All instruction encoders compute encodings algorithmically (REX/VEX/EVEX/ModRM/SIB on x86-64; 32-bit fixed instruction fields on AArch64; LEB128/bytecode on Wasm32) and enforce `decode(encode(inst)) == inst` round-trip verification.
2. **Wimmer–Franz SSA Linear-Scan Register Allocator (`ArchRegModel`):**
   - Operates strictly in `O(N log N)` using a start-position min-heap for unhandled intervals and per-register balanced interval trees for active/inactive intervals, parameterized by `ArchRegModel`:
     - **`allocatable_gpr` / `allocatable_vec`:** Computed as `isa_regs & ~abi.reserved_regs` (automatically removing `rsp`/`rbp` on x86-64, `sp`/`x29`/`x30` on all AArch64 targets, and **`x18`** on `aarch64-macos` and `aarch64-windows`).
     - **`operand_form`:** Handles x86-64 two-address destructive ops (`dst == src0`, inserting minimal coalesced moves only when `src0` remains live) vs. AArch64 three-address non-destructive ops (`add xd, xn, xm`).
     - **`fixed_constraints`:** Pre-colors fixed-register operands (x86-64 `idiv` in `rax:rdx`, variable shift count in `cl`, call argument/return registers, callee-saved clobber masks including `xmm6..xmm15` on Win64).
     - **`par_copy` resolution:** Lowers SSA block-parameter parallel copies cycle-safely using a dedicated scratch register (`r11` on x86-64, `x16`/`x17` IP0/IP1 on AArch64) or register swap without corrupting live values.
     - **`spill_layout`:** Assigns `8 B` aligned GPR spill slots and `16 B` aligned vector spill slots, reserving `32 B` below frame locals on Win64 for outgoing shadow space and emitting exact SEH `UNWIND_CODE` / DWARF CFI frame offsets simultaneously.
3. **Register-Pressure-Aware Instruction Scheduler (`ArchSchedModel`):**
   - Runs a deterministic `O(N log N)` list scheduler per basic block parameterized by `ArchSchedModel`:
     - **Latency & critical-path ranking:** Hides load-to-use (`3–5` cycles), integer multiply (`3–4` cycles), and FP/FMA (`4–5` cycles) latencies by prioritizing nodes on the longest downward latency chain.
     - **Pressure throttling:** Tracks live GPR and vector counts against `ArchRegModel` headroom (`14` allocatable GPRs on x86-64 vs. `26–27` on AArch64), immediately preferring value-killing instructions when live pressure approaches `allocatable - 2` to prevent avoidable spills.
     - **ISA macro-fusion & pairing:** Keeps `cmp`/`test` adjacent to `jcc` on x86-64; keeps `adds`/`subs`/`cmp` adjacent to `b.cc` and pairs adjacent stack/frame loads & stores into `ldp`/`stp` on AArch64.
     - **`@cryptosafe` barrier:** Forbids hoisting or reordering secret-tainted operations across `DOIT`/`DIT` boundaries or breaking `select_spectre_guard` sequences.

### 7.5 Built-In Pure-Zed Binary Emitters and Zero-External-Linker Linkers

Implemented as the pure-Zed package **`zed/backend/link/`** (`PortCaps = []`, `24` `.zed` modules + `zed.manifest`), format-neutral `UnitImage` caches (`unit_image.zed`, `reloc_apply.zed`, `reg_sched_model.zed`, `link_bytes.zed`) are dispatched through `dispatch.zed` (`link_for_target`, `link_demo_by_index`, `link_all_seven_demos`) and `abi_spec.zed` (`TargetTriple`: `#x86_64Linux`, `#aarch64Linux`, `#x86_64Macos`, `#aarch64Macos`, `#x86_64Windows`, `#aarch64Windows`, `#wasm32Wasi`) into four built-in pure-Zed binary emitters & linkers (`elf64_link.zed`, `macho64_link.zed` + `macho64_lc.zed` + `macho64_fixups.zed` + `macho64_codesign.zed` + `sha256.zed`, `pe_coff_link.zed` + `pe_coff_tables.zed`, and `wasm32_wasi_link.zed`, verified by canonical target demos in `link_demos.zed` and `link_demos_win.zed`) — eliminating every external system linker and OS SDK on the cross-compilation path:

1. **ELF64 Emitter & Static/Dynamic Linker (`x86_64-linux`, `aarch64-linux`):**
   - Performs `--gc-sections` atom reachability mark-sweep from `_start` / `@export` roots and deterministic section layout (`PT_LOAD` RX `.text`, RO `.rodata`, RW `.data`/`.bss`, `PT_GNU_STACK` non-executable).
   - Resolves all x86-64 (`R_X86_64_PC32`, `PLT32`, `64`, `GOTPCREL`) and AArch64 (`R_AARCH64_CALL26`, `JUMP26`, `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`, `LDST64_ABS_LO12_NC`) relocations directly into linked section bytes, synthesizing branch veneers/islands automatically when call distance exceeds AArch64's `±128 MiB` `BL` range.
   - Emits pure-Zed Linux syscall startup `_start` (`argc`/`argv`/`envp` extraction -> `main` -> `exit_group`), producing **zero-`PT_INTERP`, zero-`DT_NEEDED` fully static ELF64 binaries `< 1 MB`** with optional `.debug_line` DWARF 5 sections and Sealed Object Boundary local symbol binding.
2. **Mach-O 64 Emitter, Chained-Fixups Linker & Built-In Ad-Hoc SHA-256 Code Signer (`x86_64-macos`, `aarch64-macos`):**
   - Emits 64-bit Mach-O executables (`MH_MAGIC_64`, `CPU_TYPE_X86_64` / `CPU_TYPE_ARM64`, `MH_EXECUTE`, `MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`) laid out on 16 KiB Apple Silicon page alignment (compatible with both 4 KiB x86-64 and 16 KiB ARM64 macOS kernels!):
     - Segments: `__PAGEZERO` (`0..4 GiB`), `__TEXT` (RX: `__text`, `__stubs`, `__const`, `__cstring`), `__DATA_CONST` (RO-after-fixup: `__got`), `__DATA` (RW: `__data`, `__bss`), and `__LINKEDIT` (RO).
     - Load commands: `LC_SEGMENT_64`, `LC_DYLD_CHAINED_FIXUPS`, `LC_DYLD_EXPORTS_TRIE`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER` (`/usr/lib/dyld`), `LC_LOAD_DYLIB` (`/usr/lib/libSystem.B.dylib` only — no macOS SDK `.tbd` files required because Zed embeds the minimal typed symbol table for POSIX/Mach primitives in `libSystem.B.dylib`), `LC_BUILD_VERSION`, `LC_MAIN`, deterministic BLAKE3-derived `LC_UUID`, and `LC_CODE_SIGNATURE`.
   - **Chained fixups (`LC_DYLD_CHAINED_FIXUPS`):** Encodes modern `dyld_chained_fixups_header`, `dyld_chained_starts_in_image`, and `DYLD_CHAINED_PTR_64_BIND` / `DYLD_CHAINED_PTR_64_REBASE` chains directly inside `__DATA_CONST.__got` and `__DATA`, linking `__stubs` trampolines (`adrp x16, slot@GOTPAGE; ldr x16, [x16, slot@GOTPAGEOFF]; br x16` on ARM64; `jmp [rip + got_slot]` on x86-64) with zero Apple `ld64` dependency.
   - **Built-in ad-hoc SHA-256 `LC_CODE_SIGNATURE`:** Because Apple Silicon enforces mandatory code signatures on every executed Mach-O image, the Mach-O linker computes and appends a complete `CS_MAGIC_EMBEDDED_SIGNATURE` SuperBlob containing a `CS_MAGIC_CODEDIRECTORY` (`version = 0x20400`, `flags = CS_ADHOC | CS_LINKER_SIGNED`, `hashType = CS_HASHTYPE_SHA256`, `pageSize = 12` [4 KiB], `execSegBase`/`execSegLimit`/`execSegFlags = CS_EXECSEG_MAIN_BINARY`) hashing every 4 KiB code page from offset `0` to the signature offset. Cross-compiled binaries from Linux, Windows, or `zedc.wasm` execute immediately on macOS ARM64/x86-64 with zero `codesign` step.
3. **PE32+ / COFF Emitter & Linker (`x86_64-windows`, `aarch64-windows`):**
   - Emits DOS stub + `PE\0\0` signature + COFF header (`IMAGE_FILE_MACHINE_AMD64` `0x8664` / `IMAGE_FILE_MACHINE_ARM64` `0xAA64`) + PE32+ Optional Header (`Magic = 0x20B`, `Subsystem = IMAGE_SUBSYSTEM_WINDOWS_CUI | GUI`, `DllCharacteristics = HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE`, deterministic zero `TimeDateStamp`, computed PE checksum).
   - Sections: `.text` (RX), `.rdata` (RO: `.rodata` constants, `.xdata` SEH unwind tables, and synthesized Import Directory Table / ILT / IAT / Hint-Name entries importing strictly standard OS DLLs `kernel32.dll`, `ws2_32.dll`, `bcrypt.dll`, `ntdll.dll`), `.pdata` (RO: address-sorted `RUNTIME_FUNCTION` array registered in Data Directory #3 `Exception Table`), `.data` (RW), and `.reloc` (RO: base relocation directory enabling full 64-bit ASLR).
   - Emits indirect IAT call thunks (`call [rip + iat_rva]` on x64; `adrp + ldr + blr` on ARM64) directly from declarative OS import tables — requiring zero Windows SDK `.lib` files, zero `link.exe`, and zero MinGW toolchain.
4. **Wasm32 / WASI Preview 1 Emitter (`wasm32-wasip1` / `wasm32-wasi`):**
   - Emits validated Wasm32 binaries directly from structured RVSDG `Gamma`/`Theta` regions (Type, Import `wasi_snapshot_preview1`, Function, Table, Memory, Global `$__stack_pointer`, Export `memory`/`_start`, Element, Code, and Data sections) with Wasm SIMD128 vector lowering (CLI `--simd128` flag planned post-`v0.0.1`) and zero external `wasm-ld` invocation.

### 7.6 Native vs. WASI (`zedc-wasm32-wasi.wasm`) PMU Benchmark Methodology and 7-Artifact CI Release Pipeline (`v0.0.1`)

#### Empirical Native vs. WASI (`zedc-wasm32-wasi.wasm`) Compile-Speed PMU Decision Benchmark

Because self-hosted `zedc` compiles to `wasm32-wasip1` (`wasm32-wasi`, published as `zedc-wasm32-wasi.wasm`) as well as all 6 native OS/ISA binaries, compiler distribution policy is grounded in reproducible hardware-PMU measurements comparing native host `zedc` against `zedc-wasm32-wasi.wasm` (executed under `wasmtime` and V8/Node):

1. **Benchmark Workloads:**
   - **Workload A (Full Self-Compilation):** Compiling the entire self-hosted `zedc` compiler (`zed/selfhost/` + `zed/backend/`) from scratch to native `stage3`.
   - **Workload B (Corpus & Pure-Zed Verification Suites):** Compiling and checking all 39 falsification corpus `.zed` files (25 top-level programs) plus the 15-part pure-Zed selfhost verification suite (95 modules), 15-module `selfhost_bench_suite` (110 modules total), 11-module `pure_zed_gap_closure` suite, and 25-module `pure_zed_pre_retire_parity` suite.
   - **Workload C (Incremental Edit Latency):** Single-module dirty-cone re-check and `UnitImage` relink (modeling LSP / `zedc dev` turnaround).
2. **Pinned Hardware-PMU & Scaling Protocol:**
   - Executed on a quiet, CPU-pinned host with `ZED_BENCH_REQUIRE_PMU=1` (failing closed on counter multiplexing), recording wall-clock time, hardware `RetiredInstructions`, peak RSS, cold startup latency, and **multi-core scaling at `1, 2, 4, 8, 12, 16` cores** (`Speedup(p)` and parallel efficiency vs. single-threaded WASI Preview 1).
   - **Distribution policy:** Native hosts receive minimal peak RSS (`~2.4 MiB` vs. `~21 MiB` for Wasm runtimes), full 1-to-16 core work-stealing speed, and zero external runtime dependency via the 6 native release binaries, while **`zedc-wasm32-wasi.wasm`** ships alongside them as the universal zero-install portable compiler, interactive browser playground compiler, and independent Diverse Double-Compiling (DDC) cross-check host.

#### Seven-Artifact CI Release Pipeline (`v0.0.1`)

Every tagged release (`v0.0.1` onward) executes a deterministic, self-tested 5-stage release pipeline:

1. **Hermetic Fixpoint & Wheeler DDC Verification:** Build `stage1 -> stage2 == stage3` on Linux `x86_64` under `env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0` across distinct directories (`dir_a` vs. `dir_b`), assert bit-for-bit SHA-256 and BLAKE3 equality (`stage2.o == stage3.o` and `stage2 == stage3`), and verify Wheeler DDC (`stage2_A == stage2_B` via diverse host compilation and `zedc-wasm32-wasi.wasm`).
2. **Seven-Target Build & Zero-SDK Cross-Compilation (`6 Native + wasm32-wasip1`):** Produce and validate all **7 release binaries** with zero external platform SDKs:
   - `zedc-x86_64-linux` (ELF64, SysV AMD64)
   - `zedc-aarch64-linux` (ELF64, AAPCS64 Linux)
   - `zedc-x86_64-macos` (Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, SysV AMD64)
   - `zedc-aarch64-macos` (Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, Apple ARM64)
   - `zedc-x86_64-windows.exe` (PE32+ / COFF + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Win64 x64)
   - `zedc-aarch64-windows.exe` (PE32+ / COFF ARM64 + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Windows ARM64)
   - `zedc-wasm32-wasi.wasm` (`--target wasm32-wasip1 --wasi`, Wasm32 WASI Preview 1)
3. **Cross-Host Bit-Identity Attestation:** Cross-compile identical pure-Zed target workspaces across Linux, macOS, Windows, and `zedc-wasm32-wasi.wasm` (`wasmtime`) and assert **identical SHA-256 and BLAKE3 digests across all 7 outputs** regardless of host OS or ISA.
4. **Native Self-Test & Pure-Zed Suite Matrix:** Execute every artifact natively on its platform runner (`ubuntu-latest`, `ubuntu-24.04-arm`, `macos-15-intel`, `macos-15` Apple Silicon, `windows-latest` x64, `windows-11-arm`, and `wasm-validate` + live `wasmtime` for `zedc-wasm32-wasi.wasm`), running `zedc --version`, `zedc info --json`, `zedc targets`, `zed/lib/arch/arch_test.zed`, and all 110 pure-Zed selfhost verification and benchmark modules (`zedc check --deny-warnings --dot-assign` + `zedc test --no-cache --dot-assign` + `zedc bench --dot-assign --size 64`) with `live_objects() == 0`.
5. **Checksums & Bootstrap Chain Attestation:** Publish all 7 release binaries alongside deterministic `SHA256SUMS.txt` and machine-verifiable `zed.bootstrap.zed0.v1` bootstrap chain records ([`BOOTSTRAP.md`](../../BOOTSTRAP.md), [`docs/BOOTSTRAPPING.md`](../../docs/BOOTSTRAPPING.md)).

### 7.7 Two-Axis `S0` Compiler Specialization (`HostSpec × TargetProfile`), Modular Entry Points & Compact Release Matrix

**Normative:** Because `zedc` is a self-hosted pure-Zed program compiled through Universal Partial Evaluation (`S0` PE) and interprocedural tree-shaking, compiling `zedc` itself is parameterized along **two completely orthogonal `S0` architectural specification axes** so adding new CPU, GPU, Wasm, or embedded MCU backends (AVR, ARM Cortex-M, RISC-V RV32, Xtensa) NEVER bloats compilers that do not need them:

1. **Axis 1 — `HostSpec` (the platform `zedc` itself runs on):**
   - Specifies `{ os, isa, abi, cores, simd_tier, numeric_impl, sched_mode }` for the `zedc` executable itself (e.g., `x86_64-linux`, `aarch64-macos`, `x86_64-windows`, `wasm32-wasip1`).
   - `S0` PE specializes `zedc`'s own OS substrate (`libzed.sys.arch.os.*`), ISA primitives (`libzed.sys.arch.isa.*`), concurrency runtime (erasing the multi-core work-stealing scheduler and atomic RC instructions completely on single-core or `wasm32-wasip1` hosts), and host numeric implementations (erasing irrelevant alternative software/hardware numeric implementations for the chosen host ISA).
2. **Axis 2 — `TargetProfile` (the exact set of output targets & capabilities compiled into that `zedc` build, independent of `HostSpec`):**
   - A compile-time `S0` descriptor `{ targets: TargetSet, gpu: GpuTargetSet, mcu: McuTargetSet, jit: bool, lsp: bool, dwarf: bool, numeric_emulation: NumFormatSet }` specifying every target architecture and optional compiler subsystem that the resulting `zedc` binary can emit.
   - Because target-backend dispatch (`lower_for_target`, `abi_for_target`, `link_for_target`, `numeric_lower_for_target`, `gpu_emit_for_target`) branches over `S0`-constant `TargetProfile` membership, `S0` PE + dead-code/dead-data elimination strips **every unrequested ISA lowerer, instruction encoder, object/executable linker (`ELF64`/`Mach-O`/`PE32+`/`Wasm`/`HEX`/`UF2`), GPU emitter (`PTX`/`SPIR-V`/`Metal`/`WGSL`), MCU backend, unused numeric emulation table, and unused scheduler/runtime helper** down to **zero emitted bytes**.
   - Requesting an omitted `--target <t>` at runtime fails closed with `#targetNotCompiledIn(t, enabled_targets)` (and `zedc targets` / `zedc info --json` report the exact compiled-in `TargetProfile`).

#### Modular Library & CLI Entry Points

Rather than hard-wiring a single monolithic `main`, `zedc` exposes its compiler driver as a `TargetProfile`-parameterized pure-Zed library with pre-wired CLI entry points (selectable via `zedc build --entry <name> --target <host>`):

<pre><code><b>struct</b> <i>TargetProfile</i> {
  targets: <i>TargetSet</i>,
  gpu: <i>GpuTargetSet</i>,
  mcu: <i>McuTargetSet</i>,
  jit: <b>bool</b>,
  lsp: <b>bool</b>,
  dwarf: <b>bool</b>,
}

<small><i>/// General library entry point specialized at S0 to `profile`.</i></small>
<b>pub</b> compile_with_profile(p: <i>TargetProfile</i>, req: <i>CompileReq</i>) -&gt; <i>CompileOut</i> | <i>CompileErr</i>
<b>pub</b> run_cli_with_profile(p: <i>TargetProfile</i>, args: [<b>str</b>]) -&gt; <b>int</b>

<small><i>/// Pre-wired CLI entry points for compact &amp; general zedc builds:</i></small>
<b>pub</b> main(args: [<b>str</b>]) -&gt; <b>int</b>           = run_cli_with_profile(PROFILE_ALL, args);
<b>pub</b> main_self(args: [<b>str</b>]) -&gt; <b>int</b>      = run_cli_with_profile(PROFILE_SELF, args);
<b>pub</b> main_cpu_only(args: [<b>str</b>]) -&gt; <b>int</b>  = run_cli_with_profile(PROFILE_CPU_ONLY, args);
<b>pub</b> main_wasm_only(args: [<b>str</b>]) -&gt; <b>int</b> = run_cli_with_profile(PROFILE_WASM_ONLY, args);
<b>pub</b> main_mcu_avr(args: [<b>str</b>]) -&gt; <b>int</b>   = run_cli_with_profile(PROFILE_MCU_AVR, args);
</code></pre>

#### Dual-Flavor Release Matrix (`full` + `self` per Native Host + `wasm32-wasi` + Specialized Profiles)

| Release Artifact Pattern | `HostSpec` | Compiled-In `TargetProfile` | Purpose |
|---|---|---|---|
| `zedc-<host>-full` (all 6 native hosts) | `{x86_64,aarch64}-{linux,macos,windows}` | `PROFILE_ALL` (all CPU + Wasm + enabled GPU/MCU targets) | Universal zero-SDK cross-compiler |
| `zedc-<host>-self` (all 6 native hosts) | `{x86_64,aarch64}-{linux,macos,windows}` | `profile_same_as(HOST_SPEC)` (strictly its own OS + ISA only) | Minimal-footprint native compiler (single lowerer + single linker, zero GPU/MCU/cross tables) |
| `zedc-<host>-cpu` (optional profile) | Any native host | `PROFILE_CPU_ONLY` (CPU + Wasm, `gpu = {}`) | GPU-less server/CI compute compiler |
| `zedc-wasm32-wasi.wasm` (`full` + `wasm-only`) | `wasm32-wasip1` (single-core, no scheduler) | `PROFILE_ALL` / `PROFILE_WASM_ONLY` | Portable universal cross-compiler & tiny browser playground compiler |
| `zedc-<host>-mcu-<family>` (post-§14) | Any native host or `wasm32-wasip1` | `{#avr8}` / `{#armCortexM}` / `{#rv32imac}` / `{#xtensa}` | Compact embedded / Arduino cross-compiler (zero desktop linkers/GPU/scheduler) |

**Specialization Bit-Identity Invariant:** Compiling any Zed workspace `W` for target `T` using `zedc-<host>-self` (or any specialized `TargetProfile` with `T in profile.targets`) **MUST** emit a **bit-for-bit identical** SHA-256 / BLAKE3 output binary to compiling `W` for `T` using `zedc-<host>-full` (and identical across all hosts).
