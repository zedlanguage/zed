# Zed Reproducible Bootstrap & `Zed0` Release Chain

This document specifies the reproducible bootstrap chain, verification commands, trusted computing base (TCB) audit criteria, pre-extraction performance baseline, and `rust-bootstrap` retirement boundary for the self-hosted Zed compiler (`Zed0`).

> **Current Status:** The Rust bootstrap compiler (`stage0` under `crates/`) remains **active on `main`** while the full line-by-line pure-Zed compiler port (`zed/selfhost/`), delta-sync, and true self-hosted `stage1 -> stage2 == stage3` fixpoint are being completed and audited. The `zed/bootstrap/` harness and schema below define the release-chain contract and pre-retirement verification gates; Rust retirement executes only once all seven criteria in [§7](#7-rust-bootstrap-retirement-boundary) pass on the full self-hosted compiler.

See [Self-Hosting and Bootstrap Architecture](design/06-tooling-and-architecture/02-self-hosting-and-bootstrap.md) for the normative specification.

---

## 1. Repository Hygiene & Binary-Free History

Compiled executables are **never** committed to git history. Instead:

1. When retirement criteria pass, the Rust bootstrap compiler (`stage0` / `Zed0` host) is permanently preserved at tag `rust-bootstrap-v0.1`.
2. The first sealed self-hosted compiler chain is tagged `zed0-v0.1`.
3. Every release publishes a machine-verifiable [`zed.bootstrap.zed0.v1`](#6-manifest-schema-zedbootstrapzed0v1) JSON manifest recording full 256-bit BLAKE3 digests for every stage in the linear append-only chain anchored back to `stage0`.
4. Every stripped standalone native executable emitted by the bootstrap pipeline stays strictly below `1,048,576` bytes (`< 1 MB`), with zero compiler symbols (defined or undefined), zero host `DT_RPATH` / `DT_RUNPATH` entries, zero DWARF debug bytes, and zero unexpected `DT_NEEDED` dynamic libraries.

---

## 2. Three-Stage Hermetic Fixpoint (`stage2 == stage3`)

The self-hosted bootstrap modules reside under [`zed/bootstrap/`](zed/bootstrap/manifest.zed):

| Stage / Module | Role |
| --- | --- |
| [`zed/bootstrap/stage1.zed`](zed/bootstrap/stage1.zed) + [`stage1/`](zed/bootstrap/stage1/manifest.zed) | Self-hosted frontend, ZIR elaborator, optimizer, certificate checker (`s1_verify_zir_cert`), bounded evaluator, and CLIF/ELF planner. |
| [`zed/bootstrap/fixpoint.zed`](zed/bootstrap/fixpoint.zed) | Hermetic `stage1 -> stage2 -> stage3` fixpoint verifier, cross-directory path-invariance checker, and `zed.fixpoint.stage23.v1` JSON emitter. |
| [`zed/bootstrap/ddc.zed`](zed/bootstrap/ddc.zed) + [`ddc/elf_audit.zed`](zed/bootstrap/ddc/elf_audit.zed) | Wheeler Diverse Double-Compiling (DDC) verifier, Trusting-Trust detector, post-link ELF64 `W^X` & x86-64 machine-code verifier, and `zed.tcb.ddc.v1` report emitter. |
| [`zed/bootstrap/equiv_scale_bench.zed`](zed/bootstrap/equiv_scale_bench.zed) | 70/70 equivalence verifier and 1-to-16 core compilation-time scaling analyzer (`zed.bootstrap.equiv_scale.v1`). |
| [`zed/bootstrap/manifest.zed`](zed/bootstrap/manifest.zed) | Full 256-bit `Zed0` release-chain seal verifier, `O(1)` seal slot comparator, and `zed.bootstrap.zed0.v1` manifest emitter. |

Every bootstrap binary executes inside a hermetic environment:

```bash
env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0 ./stage2
```

Required fixpoint invariants:
- `stage1` (genesis) differs from seeded `stage2`.
- `stage2` and `stage3` are **bit-for-bit identical** (identical ELF bytes, identical BLAKE3-256 digest, identical stdout artifact digest).
- Independent builds in distinct directories produce bit-for-bit identical ELFs with zero leaked host paths.
- Pre-execution and post-execution binary BLAKE3-256 digests are identical.

---

## 3. Diverse Double-Compiling (DDC) & Post-Link TCB Audit

To defend against self-reproducing Trusting-Trust compiler backdoors:

1. **Diverse Compilation Paths:**
   - **Path A:** Optimizing Post-PE pipeline (`OptLevel::Speed`, proof-driven lowering enabled) builds `stage1_A -> stage2_A`.
   - **Path B:** Independent diverse pipeline (proof-driven lowering disabled, cross-checked against unoptimized Pre-PE `OptLevel::Fast` JIT and the independent `zed-kernel` definitional interpreter with zero Cranelift/LLVM codegen) builds `stage1_B -> stage2_B`.
   - **Requirements:** `stage1_A != stage1_B` (genuinely distinct machine code) AND **bit-for-bit `stage2_A == stage2_B`**.
2. **Trusting-Trust Negative Control:** A self-reproducing compromised Path A (`stage2_trojan == stage3_trojan`) passes naive fixpoint checks yet is deterministically caught when compared against clean diverse `stage2_B` (`trojan_detected: true`, `error_code: 4`).
3. **Formal Kernel & `TraceOrderCert` Self-Verification:**
   - Sealed proof kernel axioms are machine-checked under `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean` using only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`; zero `sorryAx`).
   - Compiled self-hosted TCB modules pass independent `TraceOrderCert` verification (`Grade::Proved`) on both `PreSpecZir` and `ResidualZir`, with 1-byte digest tampers and uncertified recursive call-graph SCCs rejected fail-closed.
4. **Post-Link Native ELF64 & x86-64 Machine-Code Audit:**
   - Every `PT_LOAD` segment satisfies `W^X` (`0` `RWX` segments); `PT_GNU_STACK` is non-executable; `.text` is executable and non-writable; zero `.debug_*` sections exist.
   - TCB-critical linked `zed-rt` and verifier x86-64 routines are decoded at instruction boundaries, verifying zero privileged/shellcode opcodes (`syscall`, `sysenter`, `sysret`, `int imm8`, `hlt`, `cli`, `sti`, `in`/`out`, `wrmsr`/`rdmsr`), bounded instruction-aligned branch targets (rejecting mid-instruction jumps and off-by-one targets), and valid `ret`/`ud2`/tail-`jmp` terminators.

---

## 4. Exact 70/70 Equivalence & 1-to-16 Core Baseline

Before extracting reusable compiler subsystems down into `libzed`, exact equivalence and parallel scaling are recorded apples-to-apples between host Rust `zedc` and self-compiled `zedc`:

- **Coverage (`70 / 70` targets, `0` divergences):**
  - `25 / 25` self-hosted compiler and runtime units (`zed/compiler/**/*.zed`, `zed/rt/libzed.zed`)
  - `14 / 14` `libzed` bootstrap core modules (`brand`, `cli`, `codec`, `diag`, `ds`, `fs`, `graph`, `hash`, `intern`, `log`, `num`, `parallel`, `proc`, `text`)
  - `31 / 31` falsification corpus programs (`zed/corpus/01-word-count` through `31-typechecker`, `39 / 39` units, including Corpus `#20` taint sanitizer enforcement)
- **Pre-Extraction 1-to-16 Core Compilation-Time Scaling Baseline (64 distinct programs, symmetric barriers, identical 256-bit aggregate BLAKE3 across all core counts `1, 2, 4, 8, 16`):**

| Cores | Host Rust `zedc` (`us`) | Self-Compiled `zedc` (`us`) | Aggregate Output Invariance |
| ---: | ---: | ---: | --- |
| 1 | 881,108 | 870,106 | Exact 256-bit match (`parity_1c = 0.99x`) |
| 2 | 482,269 | 451,356 | Exact 256-bit match |
| 4 | 221,290 | 263,874 | Exact 256-bit match |
| 8 | 127,414 | 137,972 | Exact 256-bit match |
| 16 | 88,460 (`9.96x`) | 173,513 (`5.01x`) | Exact 256-bit match (`parity_16c = 1.96x`) |

---

## 5. Verification Commands

Run the full offline verification suite (static checks, Lean 4 formal audit, 4-way differential parity, hermetic fixpoint, DDC, 70/70 equivalence, `Zed0` chain seal, and pinned hardware-PMU scaling):

```bash
cargo fmt --all -- --check
cargo run --offline -p xtask -- check-dag
lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean
cargo clippy --offline --workspace --all-targets --all-features -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --offline --workspace --no-deps --all-features

# End-to-end bootstrap & Zed0 seal verification
cargo test --offline --all-features -p zed-driver --test r8_stage1_build
cargo test --offline --all-features -p zed-driver --test r8_stage2_3_fixpoint
cargo test --offline --all-features -p zed-driver --test r8_ddc_audit
cargo test --offline --all-features -p zed-driver --test r8_equiv_scale_bench
cargo test --offline --all-features -p zed-driver --test r8_rust_retire

# Pinned hardware-PMU 1x -> 8x scaling (single-threaded on isolated cores)
ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features \
  -p zed-driver --test r8_rust_retire_scaling -- --test-threads=1 --nocapture
```

---

## 6. Manifest Schema (`zed.bootstrap.zed0.v1`)

`zed/bootstrap/manifest.zed` emits strict RFC-8259 JSON conforming to schema `zed.bootstrap.zed0.v1` (illustrated below with a sealed target-release payload):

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
    "stage2_digest": "<64-hex BLAKE3-256>",
    "stage3_digest": "<64-hex BLAKE3-256>",
    "ddc_stage2_b_digest": "<64-hex BLAKE3-256>",
    "seal_digest": "<64-hex BLAKE3-256>",
    "stage2_elf_bytes": 937824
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
    "postlink_tcb_routines": 5
  }
}
```

---

## 7. `rust-bootstrap` Retirement Boundary

`stage0` (the host Rust bootstrap compiler under `crates/`) remains active on `main` until all seven retirement criteria pass simultaneously on the full pure-Zed self-hosted compiler (`zed/selfhost/`): 70/70 equivalence, 31/31 corpus parity, zero open soundness defects, 1-to-16 core baseline recorded, `TraceOrderCert` + Lean 4 `--trust=0` proof kernel replay, self-hosted `libzed` runtime core, and post-link TCB machine-code verification + hermetic `stage2 == stage3` & DDC `stage2_A == stage2_B`. Once all seven gates pass, `stage0` will be sealed at tag `rust-bootstrap-v0.1`, and subsequent toolchain releases will extend the append-only `zed0-v0.1` chain.
