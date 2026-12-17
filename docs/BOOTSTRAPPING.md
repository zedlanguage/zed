# Bootstrapping Zed (`zedc`) from Source

This guide documents how to independently reproduce the self-hosted Zed compiler (`zedc`) from the pinned Rust genesis compiler (`stage0`), verify the hermetic bit-identical three-stage fixpoint (`stage2 == stage3`) and Wheeler Diverse Double-Compiling (DDC) equivalence, validate all 7 distribution targets, and verify zero external SDK dependencies.

- **Repository:** <https://github.com/ZedPL/zedc>
- **Standard Library:** <https://github.com/ZedPL/libzed>
- **Documentation & Live Playground:** <https://zedpl.org/>

---

## 1. Pinned Bootstrap Anchor (`rust-bootstrap-v0.1`)

Compiled executables are never committed to Git history. The complete trust chain is anchored to an immutable, signed source tag in [`ZedPL/zedc`](https://github.com/ZedPL/zedc):

| Anchor Tag | Pinned Git Commit | Role |
| --- | --- | --- |
| `rust-bootstrap-v0.1` | `96d04e55267b5d28ba0c5eeb716d9fdf40fb6660` | Genesis Rust bootstrap compiler (`stage0` / `zedc-Rust`) |
| `zed0-v0.1` | `96d04e55267b5d28ba0c5eeb716d9fdf40fb6660` | Initial sealed self-hosted `stage2 == stage3` Wheeler-DDC compiler chain |

### Check Out and Verify the Pinned Anchor

```bash
git clone https://github.com/ZedPL/zedc.git
git clone https://github.com/ZedPL/libzed.git
cd zedc
git checkout rust-bootstrap-v0.1
test "$(git rev-parse HEAD)" = "96d04e55267b5d28ba0c5eeb716d9fdf40fb6660"
```

---

## 2. Build `stage0` (`zedc-Rust`)

Build the genesis Rust compiler with locked dependencies using the toolchain pinned in `rust-toolchain.toml`:

```bash
export ZED_LIBZED_DIR="$(cd ../libzed && pwd)"
cargo build --release --locked -p zedc
build/cargo/release/zedc --version
build/cargo/release/zedc info --json
```

Verify workspace architecture, formatting, documentation, and formal Lean 4 proof kernel soundness (`--trust=0`, zero `sorryAx`):

```bash
cargo fmt --all -- --check
cargo run --offline -p xtask -- check-dag
lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean
```

---

## 3. Compile `stage1` (`zedc-Zed`) from `stage0`

Use `stage0` (`zedc-Rust`) to compile the pure-Zed self-hosting compiler (`zed/selfhost/stage1_driver/main.zed`, `zed/backend/x64_full/`, and `zed/selfhost/{span,intern,hash,ds,syntax}/`) into the genesis self-hosted binary `stage1`:

```bash
mkdir -p build/bootstrap/{dir_a,dir_b,out}
cp -R zed/selfhost zed/backend build/bootstrap/dir_a/
cp -R zed/selfhost zed/backend build/bootstrap/dir_b/

build/cargo/release/zedc check --deny-warnings --dot-assign \
  zed/selfhost/stage1_driver/main.zed

build/cargo/release/zedc build --dot-assign --strip --no-dwarf --opt release \
  zed/selfhost/stage1_driver/main.zed -o build/bootstrap/out/stage1
```

`stage1` is host-compiled by `stage0` (`zedc-Rust`) and is expected to differ bit-for-bit from self-compiled `stage2`.

---

## 4. Verify Hermetic Bit-Identical Fixpoint (`stage2 == stage3`)

Every self-compilation step runs under a completely cleared environment (`env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0`) from two distinct source directory paths (`dir_a` vs. `dir_b`) to prove zero ambient tool dependency, zero timestamp leakage, and zero host-path leakage:

```bash
# Stage 1 compiles the pure-Zed compiler from dir_a -> stage2.o / stage2
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 \
  ./build/bootstrap/out/stage1 emit-obj \
  build/bootstrap/dir_a/selfhost/stage1_driver/main.zed \
  build/bootstrap/out/stage2.o

# Link stage2 using the minimal pure-C99 bootstrap runtime shim (or built-in pure-Zed ELF64 linker)
cc -O2 -g0 -no-pie -Wl,--build-id=none -s \
  build/bootstrap/out/stage2.o \
  zed/selfhost/stage1_driver/rt_shim.c \
  -lm -o build/bootstrap/out/stage2

# Stage 2 compiles the identical pure-Zed compiler from dir_b -> stage3.o / stage3
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 \
  ./build/bootstrap/out/stage2 emit-obj \
  build/bootstrap/dir_b/selfhost/stage1_driver/main.zed \
  build/bootstrap/out/stage3.o

cc -O2 -g0 -no-pie -Wl,--build-id=none -s \
  build/bootstrap/out/stage3.o \
  zed/selfhost/stage1_driver/rt_shim.c \
  -lm -o build/bootstrap/out/stage3
```

### Cryptographic Fixpoint Check (SHA-256 and BLAKE3)

Both the relocatable object files and the linked stripped executables must be bit-for-bit identical:

```bash
cmp -s build/bootstrap/out/stage2.o build/bootstrap/out/stage3.o
cmp -s build/bootstrap/out/stage2   build/bootstrap/out/stage3

sha256sum build/bootstrap/out/stage2.o build/bootstrap/out/stage3.o \
          build/bootstrap/out/stage2   build/bootstrap/out/stage3

b3sum build/bootstrap/out/stage2.o build/bootstrap/out/stage3.o \
      build/bootstrap/out/stage2   build/bootstrap/out/stage3
```

Reference verified `x86_64-linux` fixpoint digests from `zed0-v0.1`:

| Artifact | Size (bytes) | SHA-256 | BLAKE3-256 |
| --- | ---: | --- | --- |
| `stage1` (host `stage0`, `release_speed_lld`, `72.57s`) | `6,869,832` | `cdb643057c6ee43ef8da89f843d14e2dcd319eef6560ba54d7cff17f11b3f383` | distinct host-compiled genesis |
| `stage2.o == stage3.o` (`s1->s2`: `16.50s`, `s2->s3`: `7.93s`, `1,397` fns) | `1,840,720` | `c9f23b1a4acbbe443c207b103c4985d2476902c77d4ab88c73b934d32d315138` | deterministic per-stage seal |
| `stage2 == stage3` (stripped ELF64) | `1,349,776` | `e1d02d6d0fefad357b18f9c9381240a1b7ef7c5134dac4b340bd83252b053288` | `8838ba2074fa83174181470ea408d2393b238c7155d89f7d591b77d3fcc1efd7` |

Self-compiled `stage2` / `stage3` (`zed-stage1 0.1.0`) also natively supports `--version`, `targets`, `fmt [--check] <in.zed>`, `check [--deny-warnings] [--dot-assign] <in.zed>`, and hermetic `emit-obj <in.zed> <out.o>` without invoking `stage0` (`zedc-Rust`).

### Wheeler Diverse Double-Compiling (DDC) Verification

To guard against self-reproducing Trusting-Trust compiler backdoors, build two genuinely distinct genesis compilers (`stage1_A` using release middle-end + speed codegen + `ld.lld`; `stage1_B` using unoptimized middle-end + fast codegen + system linker or `zedc-wasm32-wasi.wasm`), hermetically compile the pure-Zed compiler source with each, and verify:

1. `sha256(stage1_A) != sha256(stage1_B)` (genuinely diverse compilation paths), AND
2. `sha256(stage2_A) == sha256(stage2_B)` and `blake3(stage2_A) == blake3(stage2_B)` (bit-identical self-compiled outputs).

For the permanent **Trusting-Trust genesis migration plan**, stepping-stone invariant (`bootstrap-step-N`), and full breaking-change migration ledger ahead of Rust retirement, see [Bootstrapping §5 on the GitHub Wiki](https://github.com/ZedPL/zedc/wiki/Bootstrapping#5-trusting-trust-bootstrap-chain--breaking-change-migration-ledger).

---

## 5. Verify All 7 Cross-Compilation Targets

Zed ships **7 distribution artifacts** spanning 6 native OS/ISA platforms plus portable `wasm32-wasi`:

| # | Target ID | Distribution Artifact | ABI Profile | Binary Format | Native CI Runner |
| --- | --- | --- | --- | --- | --- |
| 1 | `x86_64-linux` | `zedc-x86_64-linux` | SysV AMD64 | ELF64 (`W^X`, static/dynamic) | `ubuntu-latest` |
| 2 | `aarch64-linux` | `zedc-aarch64-linux` | AAPCS64 Linux | ELF64 (`W^X`, static/dynamic) | `ubuntu-24.04-arm` |
| 3 | `x86_64-macos` | `zedc-x86_64-macos` | SysV AMD64 (`_` prefix) | Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE` | `macos-15-intel` |
| 4 | `aarch64-macos` | `zedc-aarch64-macos` | Apple ARM64 (`x18` reserved) | Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE` | `macos-15` |
| 5 | `x86_64-windows` | `zedc-x86_64-windows.exe` | Win64 x64 (32 B shadow, SEH) | PE32+ / COFF + IAT + `.pdata`/`.xdata` + `.reloc` | `windows-latest` |
| 6 | `aarch64-windows` | `zedc-aarch64-windows.exe` | Windows ARM64 (`x18` TEB, SEH) | PE32+ / COFF ARM64 + IAT + `.pdata`/`.xdata` + `.reloc` | `windows-11-arm` |
| 7 | `wasm32-wasi` | `zedc-wasm32-wasi.wasm` | Wasm32 WASI Preview 1 | Wasm32 binary (`wasi_snapshot_preview1`) | `ubuntu-latest` (`wasmtime`) |

### Native Self-Test & Release Checksum Verification

Run the built compiler's own checks and tests directly on the target OS/architecture:

```bash
# Native binary verification (Linux / macOS / Windows)
./zedc-x86_64-linux --version
./zedc-x86_64-linux info --json
./zedc-x86_64-linux targets
./zedc-x86_64-linux check --deny-warnings --dot-assign zed/backend/abi/spec.zed
./zedc-x86_64-linux check --deny-warnings --dot-assign zed/backend/link/dispatch.zed
./zedc-x86_64-linux test --no-cache --dot-assign zed/tests/syntax/dot_assign_blocks.zed

# Run all 15 pure-Zed selfhost verification suites (95 modules), selfhost_bench_suite (15 modules),
# pure_zed_gap_closure (11 modules, t01..t11, PortCaps=[]), and pure_zed_pre_retire_parity (25 modules)
for dir in \
  zed/tests/selfhost_suite \
  zed/tests/selfhost_suite_part2 \
  zed/tests/selfhost_suite_part3 \
  zed/tests/selfhost_suite_part4 \
  zed/tests/selfhost_suite_part5 \
  zed/tests/selfhost_suite_part6 \
  zed/tests/selfhost_suite_part7 \
  zed/tests/selfhost_suite_part8 \
  zed/tests/selfhost_suite_part9 \
  zed/tests/selfhost_suite_part10 \
  zed/tests/selfhost_suite_part11 \
  zed/tests/selfhost_suite_part12 \
  zed/tests/selfhost_suite_part13 \
  zed/tests/selfhost_suite_part14 \
  zed/tests/selfhost_suite_part15 \
  zed/tests/selfhost_bench_suite \
  zed/tests/pure_zed_gap_closure \
  zed/tests/pure_zed_pre_retire_parity; do
  for suite in "$dir"/*.zed; do
    ./zedc-x86_64-linux check --deny-warnings --dot-assign "$suite"
    ./zedc-x86_64-linux test --no-cache --dot-assign "$suite"
  done
done
for suite in zed/tests/selfhost_bench_suite/b0[1-8]_*.zed zed/tests/selfhost_bench_suite/b1[0-5]_*.zed; do
  ./zedc-x86_64-linux bench --dot-assign --size 64 "$suite"
done

# WASI Preview 1 validation and live execution
wasm-validate zedc-wasm32-wasi.wasm
wasmtime run zedc-wasm32-wasi.wasm version

# Verify all 7 published release artifacts against SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
```

### Cross-Host Bit-Identity Attestation

Selecting `--target <target_id>` constructs a pure `S0` `TargetSpec` containing zero host-environment paths, timestamps, or host endianness leakage. Compiling the same pure-Zed workspace for any target triple on Linux, macOS, Windows, or `zedc-wasm32-wasi.wasm` produces identical SHA-256 and BLAKE3 digests across every host.

---

## 6. Verify Zero External SDK Dependencies

Self-hosted `zedc` embeds declarative ABI specs (`zed/backend/abi/`), `S0`-selected OS/ISA adapters (`libzed.sys.arch`), and built-in pure-Zed 7-target binary emitters/linkers (`zed/backend/link/`: ELF64, Mach-O 64 with ad-hoc SHA-256 `LC_CODE_SIGNATURE`, PE32+ with synthesized OS DLL import tables and SEH `.pdata`/`.xdata`, and Wasm32 WASI Preview 1).

Verify zero ambient SDK, C-compiler, or system-linker reliance:

1. **Empty `PATH` hermetic invocation:**
   ```bash
   env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 \
     ./build/bootstrap/out/stage2 emit-obj input.zed output.o
   ```
   A build that attempts to shell out to `gcc`, `clang`, `ld`, `lld`, `link.exe`, Apple `ld64`, `codesign`, or `wasm-ld` fails immediately when `PATH=/nonexistent`.
2. **Standalone binary hygiene audit:**
   ```bash
   ./zedc-x86_64-linux check-exe path/to/built_user_binary path/to/source.zed
   readelf -d path/to/built_user_binary   # verify zero DT_RPATH / DT_RUNPATH
   readelf -S path/to/built_user_binary   # verify zero .debug_* sections
   readelf -l path/to/built_user_binary   # verify zero RWX PT_LOAD segments and non-exec GNU_STACK
   ```
   - Every stripped standalone user executable stays strictly below `1,000,000` bytes (`< 1 MB`), with `0` leaked compiler symbols across both defined and undefined symbol tables, `0` host `DT_RPATH`/`DT_RUNPATH` entries, `0` DWARF debug bytes, and `live_objects() == 0` on exit.
   - Cross-compiled macOS Mach-O binaries depend strictly on `/usr/lib/libSystem.B.dylib` with a self-computed ad-hoc SHA-256 `LC_CODE_SIGNATURE` (zero Xcode SDK or `codesign` required).
   - Cross-compiled Windows PE32+ binaries import strictly standard OS DLLs (`kernel32.dll`, `ws2_32.dll`, `bcrypt.dll`, `ntdll.dll`) with synthesized `.pdata`/`.xdata` SEH unwind tables and `.reloc` ASLR blocks (zero Windows SDK or `link.exe` required).

---

## 7. Hardware-PMU WASI vs. Native Compile-Speed Verification

To reproduce the bare-metal hardware-PMU compile-speed comparison between native `zedc` and WASI Preview 1 (`wasmtime`), run the pinned single-core benchmark suite:

```bash
ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 \
  cargo test --profile bench-test --all-features -p zed-driver \
  --test r10_wasi_vs_native_compile_bench -- --test-threads=1 --nocapture
```

This verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`), exact `native == wasi` output equality, `1x -> 8x` hardware `RetiredInstructions` scaling (`<= 9.0x` preferred / `< 10.5x` hard cap), peak RSS, binary sizes, and fail-closed benchmark negative controls.
