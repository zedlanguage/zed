# Zed Reproducible Bootstrap & `Zed0` Release Chain

This document specifies the reproducible bootstrap chain, live self-hosting verification results, Wheeler Diverse Double-Compiling (DDC) and Trusted Computing Base (TCB) audit criteria, Rust-versus-selfhost performance baseline, and `rust-bootstrap` retirement boundary for the self-hosted Zed compiler (`Zed0`).

> **Current Status:** The 52-module, `1,344`-function pure-Zed self-hosting compiler ([`zed/selfhost/stage1_driver/main.zed`](zed/selfhost/stage1_driver/main.zed), paired with [`zed/backend/x64_full/`](zed/backend/x64_full/zed.manifest), `zed/selfhost/{span,intern,hash,ds,syntax}/`, and the 658-line C99 runtime shim [`zed/selfhost/stage1_driver/rt_shim.c`](zed/selfhost/stage1_driver/rt_shim.c)) **live-bootstraps today** through a bit-for-bit hermetic `stage1 -> stage2 == stage3` fixpoint and a live Wheeler DDC proof (`stage1_A != stage1_B -> stage2_A == stage2_B`) with zero Rust or Cranelift code linked into `stage2`/`stage3`. The host Rust compiler (`stage0` under `crates/`) remains **active on `main`** until the remaining frontend/verifier/partial-evaluator crates (`types`, `check`, `opt`, `verify`, `stage`, `driver`, `zedc`, and full `31/31` corpus compilation via `stage2`) are folded into `stage1_driver` and all seven retirement criteria in [§7](#7-rust-bootstrap-retirement-boundary) pass on the unified self-hosted toolchain.

See [Self-Hosting and Bootstrap Architecture](design/06-tooling-and-architecture/02-self-hosting-and-bootstrap.md) for the normative specification.

---

## 1. Repository Hygiene & Binary-Free History

Compiled executables are **never** committed to git history. Instead:

1. When all retirement criteria in [§7](#7-rust-bootstrap-retirement-boundary) pass on the complete unified self-hosted compiler, the Rust bootstrap compiler (`stage0` host) is permanently preserved at tag `rust-bootstrap-v0.1`.
2. The first sealed self-hosted compiler chain is tagged `zed0-v0.1`.
3. Every release publishes a machine-verifiable [`zed.bootstrap.zed0.v1`](#6-manifest-schema-zedbootstrapzed0v1) JSON manifest recording full 256-bit BLAKE3 digests for every stage in the linear append-only chain anchored back to `stage0`.
4. **Strict ELF Hygiene:**
   - Every stripped standalone **user** executable emitted by either host Rust `zedc` or self-compiled `stage2` stays strictly below `1,048,576` bytes (`< 1 MB`), with zero compiler symbols (defined or undefined), zero host `DT_RPATH` / `DT_RUNPATH` entries, zero DWARF debug bytes, and zero unexpected `DT_NEEDED` dynamic libraries.
   - Stripped self-hosted **compiler** executables (`stage2 == stage3`) are `1,293,328` bytes (`1.23 MiB`, well within the `16 MiB` compiler-binary ceiling), with zero compiler symbols, zero host RPATHs, zero DWARF debug bytes, zero RWX `PT_LOAD` segments, and zero Rust/Cranelift code linked in.

---

## 2. Live Three-Stage Hermetic Fixpoint (`stage1 -> stage2 == stage3`)

The self-hosted bootstrap compiler and verification modules live in two layers:

| Layer / Module | Role |
| --- | --- |
| [`zed/selfhost/stage1_driver/main.zed`](zed/selfhost/stage1_driver/main.zed) + [`rt_shim.c`](zed/selfhost/stage1_driver/rt_shim.c) | Live 52-module, `1,344`-function pure-Zed self-hosting x86-64 compiler (`stage1`/`stage2`/`stage3`) plus minimal 658-line C99 OS/allocator/I/O shim (zero Rust, zero Cranelift). |
| [`zed/bootstrap/stage1.zed`](zed/bootstrap/stage1.zed) + [`stage1/`](zed/bootstrap/stage1/manifest.zed) | Self-hosted frontend, ZIR elaborator, optimizer, certificate checker (`s1_verify_zir_cert`), bounded evaluator, and CLIF/ELF planner. |
| [`zed/bootstrap/fixpoint.zed`](zed/bootstrap/fixpoint.zed) | Hermetic `stage1 -> stage2 -> stage3` fixpoint verifier, cross-directory path-invariance checker, and `zed.fixpoint.stage23.v1` JSON emitter. |
| [`zed/bootstrap/ddc.zed`](zed/bootstrap/ddc.zed) + [`ddc/elf_audit.zed`](zed/bootstrap/ddc/elf_audit.zed) | Wheeler Diverse Double-Compiling (DDC) verifier, Trusting-Trust detector, post-link ELF64 `W^X` & x86-64 machine-code verifier, and `zed.tcb.ddc.v1` report emitter. |
| [`zed/bootstrap/equiv_scale_bench.zed`](zed/bootstrap/equiv_scale_bench.zed) | 70/70 equivalence verifier and 1-to-16 core compilation-time scaling analyzer (`zed.bootstrap.equiv_scale.v1`). |
| [`zed/bootstrap/manifest.zed`](zed/bootstrap/manifest.zed) | Full 256-bit `Zed0` release-chain seal verifier, `O(1)` seal slot comparator, and `zed.bootstrap.zed0.v1` manifest emitter. |

Every self-compilation step executes inside a completely cleared hermetic environment from distinct workspace directories:

```bash
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 ./stage1 emit-obj /dir_a/main.zed /out/stage2.o
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 ./stage2 emit-obj /dir_b/main.zed /out/stage3.o
```

### Live Verified Fixpoint Artifacts (`x86_64-unknown-linux-gnu`)

| Artifact | Size (bytes) | SHA-256 Digest | Notes |
| --- | ---: | --- | --- |
| `stage1_A` (host Rust `zedc`: `Release` + `OptLevel::Speed` + `ld.lld`) | `6,558,576` | `b2b79b3deb7da745b1778b9a007ce5f9f56f013fd2e2bd0b3b404951cb27ed48` | Host-compiled genesis compiler (`stage1 != stage2`). |
| `stage2.o == stage3.o` (self-emitted ELF64 `.o`, `1,344` functions) | `1,761,096` | `ad75b0e6c9fd1646c172e5be8616406f20f40bef4174ed8af810b556328542c0` | Bit-identical across `stage1 -> stage2` (`~117 s`) and `stage2 -> stage3` (`~5 s`, `> 22x` faster) from distinct directories. |
| `stage2 == stage3` (stripped `-O2 -g0 -no-pie -Wl,--build-id=none -s`) | `1,293,328` | `c4bf5b444bfcda91e41f64f6f912de4be25830e27c1e1f184e8a84cfedb79371` | Bit-identical ELF (`blake3 = 243a856518328501a198cd1583856e5f57f059b60aad8bc7895b743856bdff20`), `0` debug bytes, `0` RWX segments, `0` compiler syms. |
| `stage2 == stage3` (unstripped `-g0` link in `r8_stage1_real_compiler`) | `1,382,816` | `2ef6dd93bfb9199de9f90033f3a15a525b8def08f6fc17e9607046cfd9301994` | Linked from the exact same `1,761,096`-byte `stage2.o == stage3.o`. |

Required fixpoint invariants enforced by `r8_stage1_real_compiler`, `r8_stage2_3_fixpoint`, and `r9_post_extract_reverify`:
- `stage1` (host-compiled genesis) differs bit-for-bit from self-compiled `stage2`.
- `stage2.o == stage3.o` and `stage2 == stage3` are **bit-for-bit identical** (identical ELF bytes, SHA-256, and BLAKE3-256 digests).
- Independent builds in distinct directories (`dir_a` vs `dir_b`) produce bit-for-bit identical `.o` and linked ELF binaries with zero leaked host paths.
- A 1-byte source modification (`stage2_tampered`) yields a distinct binary digest and is rejected fail-closed (`error_code = 4`).
- Pre-execution and post-execution binary digests are identical.

---

## 3. Wheeler Diverse Double-Compiling (DDC) & Post-Link TCB Audit

To defend against self-reproducing Trusting-Trust compiler backdoors, `r8_ddc_audit` runs a live Wheeler Diverse Double-Compiling proof over the real self-hosting compiler:

1. **Genuinely Diverse Host Compilation Paths (`stage1_A != stage1_B -> stage2_A == stage2_B`):**
   - **Path A (`stage1_A`):** Host Rust `zedc` with `MiddleEndLevel::Release`, `OptLevel::Speed`, proof-driven lowering enabled, and `ld.lld` produces `6,558,576`-byte `stage1_A` (`sha256 = b2b79b3deb7da745b1778b9a007ce5f9f56f013fd2e2bd0b3b404951cb27ed48`).
   - **Path B (`stage1_B`):** Host Rust `zedc` with `MiddleEndLevel::Off`, `OptLevel::Fast`, proof-driven lowering disabled, and the system `cc` linker produces `7,907,224`-byte `stage1_B` (`sha256 = 301110c3c18b7bd08c1223fcaa95f0b801a1525d2e0c7bdc58e78af6b8b957f0`).
   - Both `stage1_A` and `stage1_B` hermetically compile the exact same 52-module `stage1_driver` source tree from distinct directories under `env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0`.
   - **Verified Result:** `stage1_A != stage1_B`, yet **`stage2_A.o == stage2_B.o` (`1,761,096` B, `ad75b0e6...`) AND `stage2_A == stage2_B` (`1,293,328` B, `c4bf5b44...`) are bit-for-bit identical**.
2. **Real Trusting-Trust Trojan Negative Control:** Injecting a self-reproducing source payload into Path A produces a self-consistent trojan fixpoint (`stage2_trojan == stage3_trojan`) that passes naive fixpoint checks, yet is deterministically caught when compared against clean diverse `stage2_B` (`trojan_detected: true`, `error_code: 4`).
3. **Formal Kernel & `TraceOrderCert` Self-Verification:**
   - Sealed proof kernel axioms are machine-checked under `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean` using only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`; zero `sorryAx`).
   - Compiled self-hosted bootstrap TCB modules pass independent `TraceOrderCert` verification (`Grade::Proved`) on both `PreSpecZir` and `ResidualZir`, with 1-byte digest tampers and uncertified recursive call-graph SCCs rejected fail-closed.
4. **Post-Link Native ELF64 & x86-64 Machine-Code Audit:**
   - `elf_audit.zed` audits stripped `stage2_A` (`1,293,328` B): every `PT_LOAD` segment satisfies `W^X` (`0` `RWX` segments), `PT_GNU_STACK` is non-executable, `.text` is executable and non-writable, and `.debug_*` byte count is `0`.
   - `31` real linked x86-64 routines (both self-compiled `stage2_A` compiler routines and linked `zed-rt` TCB routines) are decoded at instruction boundaries, verifying zero privileged/shellcode opcodes (`syscall`, `sysenter`, `sysret`, `int imm8`, `hlt`, `cli`, `sti`, `in`/`out`, `wrmsr`/`rdmsr`), bounded instruction-aligned branch targets, and valid `ret`/`ud2`/tail-`jmp` terminators.

---

## 4. Real Equivalence & Live 1-to-16 Core Rust vs Self-Compiled `stage2` Scaling

`r8_equiv_scale_bench` and `r9_post_extract_reverify` measure genuine apples-to-apples native code generation between host Rust `zedc` and self-compiled native `stage2`:

- **Equivalence Coverage (`70 / 70` targets, `0` divergences):**
  - `25 / 25` live hardware equivalence targets compiled and executed by BOTH host Rust `zedc` and self-compiled `stage2` (`19` language-feature programs covering loops, structs, arrays, `f64`, closures, strings, `is` intervals, recursion, and multi-module imports, plus `6` real `zed/selfhost/{span,intern,hash,ds,syntax}` + compiler kernel drivers, alongside `25/25` `zed/compiler/**/*.zed` + `zed/rt/libzed.zed` host check/digest verification and `8` `stage2 fmt` round-trips).
  - `14 / 14` `libzed` core-domain live hardware equivalence programs compiled and executed by BOTH Rust `zedc` and `stage2` (plus cross-directory sibling `libzed` 8-domain workspace compilation by `stage2` yielding a `11,096`-byte `< 1 MB` ELF with exact `hw == host == 857` parity in `r9_post_extract_reverify`).
  - `31 / 31` falsification corpus programs (`zed/corpus/01-word-count` through `31-typechecker`, `39 / 39` units, including Corpus `#20` taint sanitizer enforcement) verified on host Rust `zedc`, plus `stage2` live hardware parity on supported corpus kernels.
- **Live 1-to-16 Core Native `.o` Emission Scaling (`64` multi-function Zed units, symmetric thread barriers, bit-identical aggregate 256-bit BLAKE3 across all core counts `1, 2, 4, 8, 16`, `stage2` digest `17e5ce92de029e705a734e6911af7e1d215c68ccfac3c9f8662912bdbe9cc111`):**

| Cores | Host Rust `zedc` (`us`) | Self-Compiled `stage2` (`us`) | Aggregate Output Invariance |
| ---: | ---: | ---: | --- |
| 1 | `354,421` | `164,389` | Exact 256-bit match (`parity_1c = 0.46x`, `stage2` `2.16x` faster) |
| 2 | `181,186` | `84,627` | Exact 256-bit match |
| 4 | `91,653` | `45,310` | Exact 256-bit match |
| 8 | `48,721` | `22,179` | Exact 256-bit match |
| 16 | `33,071` (`10.72x`) | `19,082` (`8.61x`) | Exact 256-bit match (`parity_16c = 0.58x`, `stage2` `1.73x` faster) |

---

## 5. Verification Commands

Run the full offline verification suite (static checks, Lean 4 formal audit, live `stage1 -> stage2 == stage3` fixpoint, Wheeler DDC, real Rust-vs-`stage2` equivalence and `1 -> 16` core scaling, `Zed0` chain seal, post-extraction verification, and pinned hardware-PMU scaling):

```bash
cargo fmt --all -- --check
cargo run --offline -p xtask -- check-dag
lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean
cargo clippy --offline --workspace --all-targets --all-features -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --offline --workspace --no-deps

# Live self-hosting fixpoint, Wheeler DDC, equivalence, scaling & Zed0 seal
cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_stage1_real_compiler -- --test-threads=1
cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_stage2_3_fixpoint -- --test-threads=1
cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_ddc_audit -- --test-threads=1
cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_equiv_scale_bench -- --test-threads=1
cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_rust_retire -- --test-threads=1
cargo test --offline --profile bench-test --all-features -p zed-driver --test r9_post_extract_reverify -- --test-threads=1

# Pinned hardware-PMU 1x -> 8x scaling (single-threaded)
for suite in r8_stage2_3_fixpoint_scaling r8_ddc_audit_scaling r8_equiv_scale_bench_scaling r8_rust_retire_scaling r9_post_extract_reverify_scaling; do
  ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features \
    -p zed-driver --test "$suite" -- --test-threads=1 --nocapture
done
```

---

## 6. Manifest Schema (`zed.bootstrap.zed0.v1`)

`zed/bootstrap/manifest.zed` emits strict RFC-8259 JSON conforming to schema `zed.bootstrap.zed0.v1` (illustrated below with live stripped `stage2 == stage3` dimensions):

```json
{
  "schema": "zed.bootstrap.zed0.v1",
  "ok": true,
  "error_code": 0,
  "tags": {
    "rust_bootstrap": "rust-bootstrap-v0.1",
    "zed0": "zed0-v0.1"
  },
  "chain": {
    "stage0_digest": "<64-hex BLAKE3-256>",
    "stage1_digest": "<64-hex BLAKE3-256>",
    "stage2_digest": "243a856518328501a198cd1583856e5f57f059b60aad8bc7895b743856bdff20",
    "stage3_digest": "243a856518328501a198cd1583856e5f57f059b60aad8bc7895b743856bdff20",
    "ddc_stage2_b_digest": "243a856518328501a198cd1583856e5f57f059b60aad8bc7895b743856bdff20",
    "seal_digest": "<64-hex BLAKE3-256>",
    "stage2_elf_bytes": 1293328
  },
  "verdicts": {
    "fixpoint_equal": true,
    "ddc_equal": true,
    "chain_linked": true,
    "hygiene_clean": true,
    "tags_valid": true,
    "rust_retired": true
  },
  "coverage": {
    "compiler_units": 25,
    "libzed_core_count": 14,
    "corpus_passed": 31,
    "postlink_tcb_routines": 31
  }
}
```

---

## 7. `rust-bootstrap` Retirement Boundary

Native self-compiled `stage2 == stage3` already self-hosts its full 52-module, `1,344`-function compiler and `x64_full` backend, compiles multi-file `zed/selfhost/` crates and 8-domain sibling `libzed` workspaces, passes live Wheeler DDC (`stage1_A != stage1_B -> stage2_A == stage2_B`), and outperforms host Rust `zedc` across `1 -> 16` core native `.o` emission.

`stage0` (the host Rust compiler under `crates/`) remains active on `main` until all seven retirement criteria pass simultaneously on the unified pure-Zed self-hosted compiler (once the remaining `zed/selfhost/` type/refinement/capability/proof checker, partial evaluator, `TraceOrderCert` emitter, and full `31/31` corpus frontend/backend coverage are folded into `stage1_driver`):
1. `70/70` end-to-end equivalence across compiler units, `libzed` core modules, and `31/31` corpus programs compiled directly by `stage2`.
2. Zero open soundness defects.
3. Reproducible `1 -> 16` core compilation-time baseline recorded.
4. `TraceOrderCert` + Lean 4 `--trust=0` proof kernel replay.
5. Self-hosted `libzed` runtime core replacing the remaining host runtime dependencies.
6. Post-link TCB machine-code verification on stripped `stage2`.
7. Hermetic `stage2 == stage3` fixpoint and Wheeler DDC `stage2_A == stage2_B`.

Once all seven retirement criteria pass on the unified self-hosted compiler, `stage0` will be sealed at tag `rust-bootstrap-v0.1` and subsequent toolchain releases will extend the append-only `zed0-v0.1` chain.
