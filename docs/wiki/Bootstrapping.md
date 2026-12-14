# Bootstrapping Zed (`zedc`) from Source

This guide provides complete, reproducible, step-by-step instructions to bootstrap the self-hosted Zed compiler (`zedc`) from the pinned Rust genesis compiler (`stage0`), verify the hermetic bit-identical three-stage fixpoint (`stage1 -> stage2 == stage3`) and Wheeler Diverse Double-Compiling (DDC) equivalence, cross-compile and validate all **7 distribution targets** (`{linux, macos, windows} x {x86_64, aarch64}` plus portable `wasm32-wasi` / `zedc.wasm`), and execute the **15-part, 94-module pure-Zed selfhost verification suite** plus the **9-module selfhost benchmark suite** (103 modules total, `PortCaps = []`).

- **Compiler Repository:** <https://github.com/ZedPL/zedc>
- **Standard Library:** <https://github.com/ZedPL/libzed>
- **Interactive Docs & Playground:** <https://zedlang.org/>
- **In-Repo Reference:** [`docs/BOOTSTRAPPING.md`](https://github.com/ZedPL/zedc/blob/main/docs/BOOTSTRAPPING.md) and [`BOOTSTRAP.md`](https://github.com/ZedPL/zedc/blob/main/BOOTSTRAP.md)

---

## 1. Pinned Rust Bootstrap Anchor (`rust-bootstrap-v0.1`)

Compiled executables are **never** committed to Git history. The trust chain is anchored to an immutable source tag in [`ZedPL/zedc`](https://github.com/ZedPL/zedc):

| Anchor Tag | Pinned Commit Hash | Role |
| --- | --- | --- |
| `rust-bootstrap-v0.1` | `96d04e55267b5d28ba0c5eeb716d9fdf40fb6660` *(final Rust-retirement commit hash updated when the Rust host crate is retired per `BOOTSTRAP.md` §7)* | Genesis Rust bootstrap compiler (`stage0` / `zedc-Rust`) |
| `zed0-v0.1` | `96d04e55267b5d28ba0c5eeb716d9fdf40fb6660` | Initial sealed self-hosted `stage2 == stage3` Wheeler-DDC compiler chain |

### Prerequisites

- **Rust toolchain:** The exact channel pinned in `rust-toolchain.toml` (`nightly-2026-11-18` with `rustfmt`, `clippy`, and `llvm-tools`).
- **Linux linker tools (Linux hosts):** `lld` and a C99 compiler (`cc`) for linking the minimal pure-C99 bootstrap runtime shim (`zed/selfhost/stage1_driver/rt_shim.c`).
- **WASI validation tools (for `wasm32-wasi` verification):** `wabt` (`wasm-validate`) and `wasmtime`.
- **Optional formal-proof & digest tools:** `lean` (Lean 4 for `--trust=0` proof kernel verification) and `b3sum` (BLAKE3-256).

### Clone and Verify the Pinned Anchor

```bash
git clone https://github.com/ZedPL/zedc.git
git clone https://github.com/ZedPL/libzed.git
cd zedc

# To reproduce from the pinned genesis tag:
git checkout rust-bootstrap-v0.1
test "$(git rev-parse HEAD)" = "96d04e55267b5d28ba0c5eeb716d9fdf40fb6660"

# Or, to verify the latest v0.0.1 release / main branch:
# git checkout v0.0.1
```

---

## 2. Build `stage0` (`zedc-Rust`) and Verify Workspace Soundness

Point `ZED_LIBZED_DIR` at the sibling `libzed` checkout and build the locked release binary:

```bash
export ZED_LIBZED_DIR="$(cd ../libzed && pwd)"
cargo build --release --locked -p zedc

build/cargo/release/zedc --version
build/cargo/release/zedc info --json
build/cargo/release/zedc targets
```

Verify formatting, strict acyclic crate DAG architecture, and machine-checked Lean 4 proof kernel soundness (`--trust=0`, zero `sorryAx`):

```bash
cargo fmt --all -- --check
cargo run --offline -p xtask -- check-dag
lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean
```

---

## 3. Compile `stage1` (`zedc-Zed`) from `stage0`

Use `stage0` (`zedc-Rust`) to type-check and compile the pure-Zed self-hosting compiler (`zed/selfhost/stage1_driver/main.zed`, `zed/backend/x64_full/`, and `zed/selfhost/{span,intern,hash,ds,syntax}/`) into `stage1`:

```bash
mkdir -p build/bootstrap/{dir_a,dir_b,out}
cp -R zed/selfhost zed/backend build/bootstrap/dir_a/
cp -R zed/selfhost zed/backend build/bootstrap/dir_b/

build/cargo/release/zedc check --deny-warnings --dot-assign \
  zed/selfhost/stage1_driver/main.zed

build/cargo/release/zedc build --dot-assign --strip --no-dwarf --opt release \
  zed/selfhost/stage1_driver/main.zed -o build/bootstrap/out/stage1
```

`stage1` is compiled by the host Rust compiler (`stage0`) and is expected to differ bit-for-bit from self-compiled `stage2`.

---

## 4. Verify Hermetic `stage1 -> stage2 == stage3` Fixpoint

Every self-compilation step executes under a completely cleared environment (`env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0`) from two distinct source directory paths (`dir_a` vs. `dir_b`) to prove zero ambient tool dependency, zero timestamp leakage, and zero host-path leakage:

```bash
# Stage 1 compiles the pure-Zed compiler from dir_a -> stage2.o -> stage2
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 \
  ./build/bootstrap/out/stage1 emit-obj \
  build/bootstrap/dir_a/selfhost/stage1_driver/main.zed \
  build/bootstrap/out/stage2.o

cc -O2 -g0 -no-pie -Wl,--build-id=none -s \
  build/bootstrap/out/stage2.o \
  zed/selfhost/stage1_driver/rt_shim.c \
  -lm -o build/bootstrap/out/stage2

# Stage 2 compiles the identical pure-Zed compiler from dir_b -> stage3.o -> stage3
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 \
  ./build/bootstrap/out/stage2 emit-obj \
  build/bootstrap/dir_b/selfhost/stage1_driver/main.zed \
  build/bootstrap/out/stage3.o

cc -O2 -g0 -no-pie -Wl,--build-id=none -s \
  build/bootstrap/out/stage3.o \
  zed/selfhost/stage1_driver/rt_shim.c \
  -lm -o build/bootstrap/out/stage3
```

### Bit-Identity & Cryptographic Digest Check

Both the relocatable object files and the stripped executables must match byte-for-byte:

```bash
cmp -s build/bootstrap/out/stage2.o build/bootstrap/out/stage3.o
cmp -s build/bootstrap/out/stage2   build/bootstrap/out/stage3

sha256sum build/bootstrap/out/stage2.o build/bootstrap/out/stage3.o \
          build/bootstrap/out/stage2   build/bootstrap/out/stage3

b3sum build/bootstrap/out/stage2.o build/bootstrap/out/stage3.o \
      build/bootstrap/out/stage2   build/bootstrap/out/stage3
```

Reference `x86_64-linux` fixpoint digests from `zed0-v0.1`:

| Artifact | Size (bytes) | SHA-256 | BLAKE3-256 |
| --- | ---: | --- | --- |
| `stage1` (host `stage0`, `release_speed_lld`, `72.57s`) | `6,869,832` | `cdb643057c6ee43ef8da89f843d14e2dcd319eef6560ba54d7cff17f11b3f383` | distinct host-compiled genesis |
| `stage2.o == stage3.o` (`s1->s2`: `16.50s`, `s2->s3`: `7.93s`, `1,397` fns) | `1,840,720` | `c9f23b1a4acbbe443c207b103c4985d2476902c77d4ab88c73b934d32d315138` | deterministic per-stage seal |
| `stage2 == stage3` (stripped ELF64) | `1,349,776` | `e1d02d6d0fefad357b18f9c9381240a1b7ef7c5134dac4b340bd83252b053288` | `8838ba2074fa83174181470ea408d2393b238c7155d89f7d591b77d3fcc1efd7` |

Self-compiled `stage2` / `stage3` (`zed-stage1 0.1.0`) also natively supports `--version`, `targets`, `fmt [--check] <in.zed>`, `check [--deny-warnings] [--dot-assign] <in.zed>`, and hermetic `emit-obj <in.zed> <out.o>` without invoking `stage0` (`zedc-Rust`).

### Automated Fixpoint & Wheeler Diverse Double-Compiling (DDC) Verification

To run the automated hermetic fixpoint and Wheeler DDC proofs (building two genuinely distinct genesis compilers `stage1_A != stage1_B` and proving `stage2_A == stage2_B` bit-for-bit, plus a fail-closed Trusting-Trust trojan negative control):

```bash
cargo test --profile bench-test --all-features -p zed-driver \
  --test r8_stage2_3_fixpoint -- --test-threads=1

cargo test --profile bench-test --all-features -p zed-driver \
  --test r8_ddc_audit -- --test-threads=1
```

---

## 5. Rebuilding `zedc` from Source Post-Rust-Retirement (Zero Rust Toolchain)

Once the Rust genesis host crate (`crates/`) is retired from `main`, contributors and packagers rebuild `zedc` directly from pure-Zed source with **zero Rust toolchain** using either an existing native `zedc` binary or the portable `wasm32-wasi` release artifact:

### Path A: Self-Rebuild from an Existing Native `zedc` Binary

```bash
git clone https://github.com/ZedPL/zedc.git
cd zedc
mkdir -p build/rebuild

# 1. Compile the pure-Zed compiler from source using your installed `zedc`
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 \
  zedc emit-obj zed/selfhost/stage1_driver/main.zed build/rebuild/zedc_next.o

cc -O2 -g0 -no-pie -Wl,--build-id=none -s \
  build/rebuild/zedc_next.o zed/selfhost/stage1_driver/rt_shim.c \
  -lm -o build/rebuild/zedc_next

# 2. Verify bit-identical self-compilation fixpoint (`zedc_next == zedc_verify`)
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 \
  ./build/rebuild/zedc_next emit-obj zed/selfhost/stage1_driver/main.zed build/rebuild/zedc_verify.o

cc -O2 -g0 -no-pie -Wl,--build-id=none -s \
  build/rebuild/zedc_verify.o zed/selfhost/stage1_driver/rt_shim.c \
  -lm -o build/rebuild/zedc_verify

cmp -s build/rebuild/zedc_next.o build/rebuild/zedc_verify.o
cmp -s build/rebuild/zedc_next   build/rebuild/zedc_verify
sha256sum build/rebuild/zedc_next build/rebuild/zedc_verify
```

### Path B: Architecture-Independent Bootstrap via `zedc-wasm32-wasi.wasm`

On a new OS or CPU architecture without a native `zedc` binary, verify `zedc-wasm32-wasi.wasm` against `SHA256SUMS.txt` and run it under `wasmtime` to emit the first native object file, then complete the native fixpoint step above:

```bash
sha256sum -c SHA256SUMS.txt --ignore-missing
wasm-validate zedc-wasm32-wasi.wasm
wasmtime run --dir=. zedc-wasm32-wasi.wasm emit-obj \
  zed/selfhost/stage1_driver/main.zed build/rebuild/zedc_from_wasi.o
```

For an independent from-scratch audit back to Rust source, check out the immutable `rust-bootstrap-v0.1` tag (`96d04e55267b5d28ba0c5eeb716d9fdf40fb6660`) and follow §§1–4 above.

---

## 6. Cross-Compile and Verify All 7 Distribution Targets

Zed builds **7 distribution targets** — 6 native OS/architecture platforms plus portable `wasm32-wasi` — with built-in pure-Zed linkers (`zed/backend/link/`) requiring zero external platform SDKs (no Xcode SDK, no Windows SDK, no `link.exe`, no `wasm-ld`):

| # | Target ID | Artifact Name | Binary Format & ABI |
| --- | --- | --- | --- |
| 1 | `x86_64-linux` | `zedc-x86_64-linux` | ELF64 (`W^X`), SysV AMD64 |
| 2 | `aarch64-linux` | `zedc-aarch64-linux` | ELF64 (`W^X`), AAPCS64 Linux |
| 3 | `x86_64-macos` | `zedc-x86_64-macos` | Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE` |
| 4 | `aarch64-macos` | `zedc-aarch64-macos` | Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE` (`x18` reserved) |
| 5 | `x86_64-windows` | `zedc-x86_64-windows.exe` | PE32+ / COFF + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Win64 x64 |
| 6 | `aarch64-windows` | `zedc-aarch64-windows.exe` | PE32+ / COFF ARM64 + IAT + SEH `.pdata`/`.xdata` + `.reloc` (`x18` TEB) |
| 7 | `wasm32-wasip1` (`wasm32-wasi`) | `zedc-wasm32-wasi.wasm` (`zedc.wasm`) | Wasm32 WASI Preview 1 (`wasi_snapshot_preview1`) |

### Cross-Compile a User Program for All 6 Native Targets + `wasm32-wasi`

```bash
ZEDC=build/cargo/release/zedc
SRC=zed/corpus/01-word-count.zed
mkdir -p build/cross

for target in \
  x86_64-linux aarch64-linux \
  x86_64-macos aarch64-macos \
  x86_64-windows aarch64-windows; do
  "$ZEDC" build --dot-assign --target "$target" --strip --no-dwarf "$SRC" \
    -o "build/cross/app-$target"
done

"$ZEDC" build --dot-assign --target wasm32-wasip1 --wasi "$SRC" \
  -o build/cross/app-wasm32-wasi.wasm

wasm-validate build/cross/app-wasm32-wasi.wasm
wasmtime run build/cross/app-wasm32-wasi.wasm
```

### Verify Standalone Binary Hygiene & Release Checksums

```bash
# Audit standalone executable hygiene (< 1 MB, 0 leaked compiler syms, 0 RPATH, 0 RWX)
./build/cargo/release/zedc check-exe build/cross/app-x86_64-linux "$SRC"
readelf -d build/cross/app-x86_64-linux   # verify zero DT_RPATH / DT_RUNPATH
readelf -l build/cross/app-x86_64-linux   # verify zero RWX PT_LOAD & non-exec GNU_STACK

# Verify all 7 downloaded release artifacts against the published manifest
sha256sum -c SHA256SUMS.txt
wasm-validate zedc-wasm32-wasi.wasm && wasmtime run zedc-wasm32-wasi.wasm version
```

Because `--target <target_id>` constructs a pure `S0` `TargetSpec` containing zero host paths or timestamps, compiling the same pure-Zed workspace for any target produces bit-identical SHA-256 and BLAKE3 digests across Linux, macOS, Windows, and WASI hosts.

---

## 7. Run the Pure-Zed Selfhost Verification Suite

Zed ships a **15-part, 94-module pure-Zed verification suite** plus a **9-module selfhost benchmark suite** (103 modules total, `PortCaps = []`, zero Rust test harness) that every release artifact executes natively before publication:

| Suite Directory | Modules | Focus Areas |
| --- | ---: | --- |
| `zed/tests/selfhost_suite/` | 7 | Core semantics, types/subtyping/polymorphism, collections/DBSP/parallelism, text & binary grammars, physical units & autodiff, benchmark kernels |
| `zed/tests/selfhost_suite_part2/` | 6 | 15-format GPU/CPU floats & sub-byte ints, staging/PE/records, security taint & `@cryptosafe`, net/stdlib codecs, ML libs smoke, 7-target linkers & binary formats |
| `zed/tests/selfhost_suite_part3/` | 6 | Closures/HOFs/recursion, collection laws & immutability, control flow & primed loops, error handling & contracts, exact math & intervals, UTF-8 strings & ropes |
| `zed/tests/selfhost_suite_part4/` | 6 | Compression & crypto test vectors, graph & tree algorithms, linear algebra & numerical methods, parsing & serialization stress, symbolic algebra & units, wavefront DP & parallel folds |
| `zed/tests/selfhost_suite_part5/` | 5 | Binary TCP/IP grammars, bitvector domains & peepholes, compat diff & trace replay, GPU numeric emulation, ML (softmax/attention/GGUF) & HTTP/HPACK/WebSocket end-to-end |
| `zed/tests/selfhost_suite_part6/` | 6 | Fast unboxed carriers (`FlatI64`/`FlatF64`/`SmallString`), wavefront DP recurrences, 15-format GPU floats & sub-byte ints, 7-target ABIs/linkers, `MOp` verification & microarch tiers, codecs |
| `zed/tests/selfhost_suite_part7/` | 6 | Universal PE unification, symbolic/unit calculus, DBSP frames & reactivity, live evolution & scope graphs, dataframes/VFS/codecs, crypto/TLS & HDL/MCU |
| `zed/tests/selfhost_suite_part8/` | 6 | C-parity fast ops, SMT float & bitvector peepholes, backend superopt & ICF, net protocols & tooling, loop generations & primed reads, symbolic units & binary grammars |
| `zed/tests/selfhost_suite_part9/` | 7 | `arch` platform intrinsics, cross-target linkers, ABI/regalloc/scheduler, `HttpArena` networking, GPU FP/int types, DBSP wavefronts, C-parity & superopt |
| `zed/tests/selfhost_suite_part10/` | 6 | End-to-end selfhost lowering, codegen/ABI parity, optimizer & verification regressions, stdlib/runtime invariants |
| `zed/tests/selfhost_suite_part11/` | 6 | Constant-divisor Euclidean fastdiv & bitvector peepholes, horizontal SLP vectorization & `@cryptosafe`, 7-target CLI triples, low-float CPU emulation, Z3 domains, oracle & `libzed` rebind |
| `zed/tests/selfhost_suite_part12/` | 8 | Flat-vector tag completeness, SCC contification, byte-fast & LICM lowering, wavefront edges, symbolic unit calculus, low-float/sub-byte ints, 7-target CLI triples & negative controls |
| `zed/tests/selfhost_suite_part13/` | 7 | Domain-guided arithmetic/congruence/e-graph laws, `Gamma` branch refinement & `Theta` LICM, boxed-int/match-skip & stack-fast workloads, archive/range regressions & fail-closed negative controls |
| `zed/tests/selfhost_suite_part14/` | 6 | `FlatF64`/`Bytes` fast paths & `Theta` loop-builder preallocation, small-helper inlining & scalar tuple/record returns, algebraic/bitwise e-graph rule replay, arch/PE selfhost closure |
| `zed/tests/selfhost_suite_part15/` | 6 | LSP JSON-RPC/hover/completion, `CanonFmt` & ZedDoc parity, agent query/edit & dirty-cone, package manifest & capability lattice, diagnostic spans & error recovery, design/wiki nomenclature audit |
| `zed/tests/selfhost_bench_suite/` | 9 | Scaling & performance benchmarks (`b01`–`b08`, `zedc bench --dot-assign --size 64`) plus `b09_negative_controls.zed` (148 tests) |

Run all 15 pure-Zed verification suites plus `selfhost_bench_suite` with strict warning denial and zero test caching:

```bash
ZEDC=build/cargo/release/zedc
ran=0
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
  zed/tests/selfhost_bench_suite; do
  matched=0
  for suite in "$dir"/*.zed; do
    [ -f "$suite" ] || continue
    "$ZEDC" check --deny-warnings --dot-assign "$suite"
    "$ZEDC" test --no-cache --dot-assign "$suite"
    matched=$((matched + 1))
    ran=$((ran + 1))
  done
  test "$matched" -gt 0 || { echo "ERROR: no .zed files found in $dir"; exit 1; }
done
for suite in zed/tests/selfhost_bench_suite/b0[1-8]_*.zed; do
  "$ZEDC" bench --dot-assign --size 64 "$suite"
done
echo "Passed all $ran pure-Zed selfhost verification and benchmark modules."
```

---

## 8. Hardware-PMU WASI vs. Native Verification (Optional)

To reproduce the pinned single-core bare-metal `RetiredInstructions` benchmark comparing native stripped AOT ELF against WASI Preview 1 (`wasmtime`):

```bash
ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 \
  cargo test --profile bench-test --all-features -p zed-driver \
  --test r10_wasi_vs_native_compile_bench -- --test-threads=1 --nocapture
```
