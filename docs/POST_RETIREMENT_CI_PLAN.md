# Cargo-Free Post-Retirement CI Verification Blueprint

This document defines the exact transition from the Rust-hosted bootstrap workflows in `.github/workflows/` to a 100% Cargo-free, pure-Zed continuous integration and release pipeline after retiring `crates/`.

- **Repository:** https://github.com/ZedPL/zedc
- **Documentation:** https://zedpl.org/
- **Pinned Rust stage0 bootstrap anchor:** tag `rust-bootstrap-v0.1` (`96d04e55267b5d28ba0c5eeb716d9fdf40fb6660`)

## 1. Audit of Remaining Cargo / Rust References in `.github/workflows/`

A full scan of `.github/workflows/*.yml` identified exactly two workflows with `cargo`, `crates/`, or `rust-toolchain` dependencies (`deploy-docs-firebase.yml`, `firebase-hosting-pull-request.yml`, and `publish-vscode-extension.yml` have zero Rust/Cargo references):

| Workflow | Line(s) | Current Rust/Cargo Reference | Post-Retirement Replacement |
|---|---|---|---|
| `.github/workflows/ci.yml` | 30–31, 67–68 | `dtolnay/rust-toolchain@master` (`nightly-2026-11-18`) | Download verified stage0 `zedc` from `rust-bootstrap-v0.1` release asset (or build once from pinned `rust-bootstrap-v0.1` tag in a dedicated seed job) |
| `.github/workflows/ci.yml` | 34 | `cargo run -p xtask -- check` | Pure-Zed checks: `zedc fmt --check`, `zedc check --deny-warnings --dot-assign`, `zedc doc --strict-links`, plus `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean` |
| `.github/workflows/ci.yml` | 35 | `cargo test --workspace --all-features --profile bench-test -- --test-threads=1` | Self-compile `stage1 -> stage2 == stage3` and execute all pure-Zed suites (`zed/tests/selfhost_suite`, `selfhost_suite_part2..15`, `selfhost_bench_suite`, `pure_zed_gap_closure`, `pure_zed_pre_retire_parity`, `zed/lib/arch/arch_test.zed`, `zed/tests/part16_*.zed`..`part23_*.zed`, and `libzed/tests/*_test.zed`) with `stage3` |
| `.github/workflows/ci.yml` | 71 | `cargo run -p xtask -- cov` | Pure-Zed coverage & differential parity runner via `stage3` `zedc test --no-cache --dot-assign` + `zedc bench --dot-assign --size 64` |
| `.github/workflows/release-v0.0.1.yml` | 116–134 | `dtolnay/rust-toolchain@master` + `actions/cache@v4` for `~/.cargo/` & `zed/build/cargo/` | Cache pinned `stage0` seed binary keyed by `rust-bootstrap-v0.1` SHA-256 |
| `.github/workflows/release-v0.0.1.yml` | 141–147 | `cargo build --release --locked -p zedc` | `stage0` builds `stage1`, `stage1` builds `stage2`, `stage2` builds `stage3`, verify `sha256(stage2) == sha256(stage3)`, cross-compile target with `stage3` |
| `.github/workflows/release-v0.0.1.yml` | 273–274 | `cargo test ... --test r8_stage2_3_fixpoint` | Direct shell fixpoint check: `stage1 -> stage2 -> stage3` with `cmp -s stage2 stage3` and `sha256sum` + `b3sum` equality under `PATH=/nonexistent` execution test |
| `.github/workflows/release-v0.0.1.yml` | 282–283 | `cargo build --release --locked -p zedc` (WASI job host compiler) | Use the verified `stage3` Linux host binary downloaded from the `bootstrap` job |
| `.github/workflows/release-v0.0.1.yml` | 381–386 | `cargo test ... --test r10_wasi_compiler_parity`, `--test r10_wasi_vs_native_compile_bench`, & `--test r10_wasi_full_compiler_e2e` | Direct `wasm-validate` + `wasmtime run` parity check against `stage3` native output on `zed/tests/selfhost_suite`, `selfhost_suite_part{2..15}`, `pure_zed_gap_closure`, `pure_zed_pre_retire_parity`, `part16_*.zed`..`part23_*.zed`, and `zed/tests/selfhost_bench_suite` (plus `scripts/bench_wasi_vs_native.sh`) |

## 2. Post-Retirement 3-Stage Pipeline Architecture

```text
Job 1: bootstrap-fixpoint (ubuntu-latest)
  ├── Fetch pinned stage0 from tag `rust-bootstrap-v0.1` (commit 96d04e55267b5d28ba0c5eeb716d9fdf40fb6660)
  ├── Verify stage0 SHA-256 against checked-in `SHA256SUMS.stage0`
  ├── stage0 build --dot-assign zed/selfhost/zedc/main.zed -o dist/zedc-stage1
  ├── stage1 build --dot-assign zed/selfhost/zedc/main.zed -o dist/zedc-stage2
  ├── stage2 build --dot-assign zed/selfhost/zedc/main.zed -o dist/zedc-stage3
  ├── Assert bit-identical fixpoint: cmp -s dist/zedc-stage2 dist/zedc-stage3
  ├── Assert zero external toolchain dependency: env -i PATH=/nonexistent dist/zedc-stage3 --version
  └── Upload dist/zedc-stage3 as `zedc-host-stage3`

Job 2: cross-build-and-verify (matrix: all 7 targets, needs: [bootstrap-fixpoint])
  ├── x86_64-linux     -> zedc-x86_64-linux      (ubuntu-latest)
  ├── aarch64-linux    -> zedc-aarch64-linux     (ubuntu-24.04-arm)
  ├── x86_64-macos     -> zedc-x86_64-macos      (macos-15-intel)
  ├── aarch64-macos    -> zedc-aarch64-macos     (macos-15)
  ├── x86_64-windows   -> zedc-x86_64-windows.exe (windows-latest)
  ├── aarch64-windows  -> zedc-aarch64-windows.exe (windows-11-arm)
  └── wasm32-wasi      -> zedc-wasm32-wasi.wasm  (ubuntu-latest + wabt + wasmtime)
  Steps on each target runner (ZERO cargo/rustc invocations):
  ├── Cross-build target binary with `zedc-stage3 build --target ${{ matrix.triple }} --dot-assign`
  ├── Run native self-test on target OS/arch (or `wasm-validate` + `wasmtime run` for WASI)
  ├── Execute `zedc check --deny-warnings --dot-assign` and `zedc test --no-cache --dot-assign`
  │   across `zed/tests/selfhost_suite`, `selfhost_suite_part2..15`, `selfhost_bench_suite`, `pure_zed_gap_closure`, `pure_zed_pre_retire_parity`, `zed/lib/arch/arch_test.zed`, and `zed/tests/part16_*.zed`..`part23_*.zed`
  └── Execute `zedc bench --dot-assign --size 64` across `b0[1-8]_*.zed` and `b1[0-5]_*.zed`

Job 3: release (ubuntu-latest, needs: [cross-build-and-verify])
  ├── Verify all 7 artifacts exist and are non-empty
  ├── Compute & verify `SHA256SUMS.txt` (`sha256sum -c SHA256SUMS.txt`)
  └── Publish GitHub Release on `refs/tags/v*` (when `inputs.dry_run != true`)
```

## 3. Validated Post-Retirement Workflow Diff Plan (`.github/workflows/release-v0.0.1.yml`)

When `crates/` is retired, apply the following minimal structural replacement to `.github/workflows/release-v0.0.1.yml`:

```yaml
jobs:
  bootstrap:
    name: Hermetic Stage1 -> Stage2 == Stage3 Fixpoint
    runs-on: ubuntu-latest
    env:
      ZED_LIBZED_DIR: ${{ github.workspace }}/libzed
      STAGE0_TAG: rust-bootstrap-v0.1
      STAGE0_COMMIT: 96d04e55267b5d28ba0c5eeb716d9fdf40fb6660
    steps:
      - uses: actions/checkout@v5
        with: { path: zed }
      - uses: actions/checkout@v5
        with: { repository: ZedPL/libzed, path: libzed }
      - name: Fetch and verify pinned stage0 binary
        shell: bash
        run: |
          set -euo pipefail
          mkdir -p stage0
          gh release download "$STAGE0_TAG" --repo ZedPL/zedc \
            --pattern "zedc-x86_64-linux" --pattern "SHA256SUMS.txt" --dir stage0
          (cd stage0 && grep "zedc-x86_64-linux" SHA256SUMS.txt | sha256sum -c -)
          chmod +x stage0/zedc-x86_64-linux
      - name: Self-compile stage1 -> stage2 == stage3
        shell: bash
        working-directory: zed
        run: |
          set -euo pipefail
          mkdir -p dist
          ../stage0/zedc-x86_64-linux build --dot-assign zed/selfhost/zedc/main.zed -o dist/zedc-stage1
          ./dist/zedc-stage1 build --dot-assign zed/selfhost/zedc/main.zed -o dist/zedc-stage2
          ./dist/zedc-stage2 build --dot-assign zed/selfhost/zedc/main.zed -o dist/zedc-stage3
          cmp -s dist/zedc-stage2 dist/zedc-stage3
          sha256sum dist/zedc-stage2 dist/zedc-stage3
          env -i PATH=/nonexistent ./dist/zedc-stage3 --version
      - uses: actions/upload-artifact@v4
        with:
          name: zedc-host-stage3
          path: zed/dist/zedc-stage3
          if-no-files-found: error
```

In the `build` matrix job (`needs: [bootstrap]`):
1. Remove `dtolnay/rust-toolchain@master`, `actions/cache@v4` for `~/.cargo/`, and every `cargo build` / `cargo test` line.
2. Download `zedc-host-stage3` via `actions/download-artifact@v4`.
3. Cross-compile each of the 7 targets with `./zedc-stage3 build --target "${{ matrix.rust_target }}" --dot-assign zed/selfhost/zedc/main.zed -o "dist/${{ matrix.artifact_name }}"` (adding `--wasi` for `wasm32-wasip1`).
4. Keep the exact pure-Zed self-test loop covering `zed/tests/{syntax,types_domains,loops_gen,parallel_rc,stage_pe,ad_calculus,bench_pmu}`, `zed/tests/effects_caps/{cryptosafe_secret,purity_and_taint}.zed`, `zed/tests/diagnostics/repaired_*.zed`, `zed/tests/selfhost_suite`, `selfhost_suite_part2` through `selfhost_suite_part15`, `selfhost_bench_suite`, `zed/tests/pure_zed_gap_closure`, `zed/tests/pure_zed_pre_retire_parity`, `zed/lib/arch/arch_test.zed`, and `zed/tests/part16_*.zed`..`part23_*.zed`, plus `b0[1-8]_*.zed` & `b1[0-5]_*.zed` benchmarks and `scripts/bench_wasi_vs_native.sh`.
5. Keep the `lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean` theorem check in `ci.yml` with zero Rust dependency.

## 4. Pre-Switch Checklist

1. Confirm `rust-bootstrap-v0.1` (`96d04e55267b5d28ba0c5eeb716d9fdf40fb6660`) has its `zedc-x86_64-linux` + `SHA256SUMS.txt` release assets published and checksum-pinned.
2. Confirm `zed/selfhost/zedc/main.zed` cross-emits all 7 target binaries cleanly and passes `stage2 == stage3` bit-identity on `ubuntu-latest`.
3. Confirm every pure-Zed suite (`zed/tests/{syntax,types_domains,loops_gen,parallel_rc,stage_pe,ad_calculus,bench_pmu}`, `zed/tests/effects_caps/{cryptosafe_secret,purity_and_taint}.zed`, `zed/tests/diagnostics/repaired_*.zed`, `zed/tests/selfhost_suite`, `zed/tests/selfhost_suite_part{2..15}`, `zed/tests/selfhost_bench_suite`, `zed/tests/pure_zed_gap_closure`, `zed/tests/pure_zed_pre_retire_parity`, `zed/lib/arch/arch_test.zed`, and `zed/tests/part16_*.zed`..`part23_*.zed`) passes `zedc fmt --check`, `zedc check --deny-warnings --dot-assign`, and `zedc test --no-cache --dot-assign` under `stage3`.
4. Only after steps 1–3 pass in a dry-run (`workflow_dispatch` with `dry_run: true`), remove `crates/`, `Cargo.toml`, `Cargo.lock`, and `rust-toolchain.toml` in a single atomic retirement PR.
