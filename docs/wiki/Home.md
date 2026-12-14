# Zed Language & Compiler Wiki

Welcome to the official wiki for **Zed** ([zedlang.org](https://zedlang.org/) | [ZedPL/zedc](https://github.com/ZedPL/zedc)).

Zed is a dataflow programming language built on a single foundational premise: removing the ability to read the "current" value of a mutable place turns every program into an explicit, acyclic value-dependency DAG. From that single design choice follow deterministic multicore and GPU parallelization, zero data races, exact pause-free Perceus reference counting with in-place reuse and zero-RAM register streaming, set-theoretic failure-as-data typing, universal partial evaluation, and reactive incrementality.

## Core Wiki Guides (Simplest to Deepest)

1. **[Zed Features](Zed-Features.md)** — Exhaustive inverted-pyramid catalog of Zed's unique language and compiler capabilities: universal partial evaluation, implicit Perceus memory & zero-RAM producer-consumer fusion, auto-vectorized/parallelized recurrences and DP (from both naive recursion and array builders), tractable $O(n \log n)$ static verification & 9-rung proof ladder, set-theoretic two-bound morphisms, facets/theories/taints/`@cryptosafe`, 15 GPU/CPU floats + sub-byte integers, SI & affine physical units, built-in AD (`grad`/`jvp`/`vjp`/`hvp`) & symbolic calculus, 5-layer performance architecture (`536 B` static-syscall ELF64 fast path, `< 1 MB` stripped binaries), and 6 native targets + WASI.
2. **[Solving the Multicore Dilemma](Solving-the-Multicore-Dilemma.md)** — First-principles introduction to how removing reads of mutable places makes every program's value-dependency DAG static, unlocking automatic deterministic parallelization and exact pause-free memory management without a garbage collector.
3. **[Motivations and Design Philosophy Behind Zed](Motivations-and-Design-Philosophy-Behind-Zed.md)** — End-to-end architectural walkthrough of Zed's design goals (`G1`–`G10`), No-Surprises Invariance (`P13`), Three-Tier Acyclic DDGs, 7-generator RVSDG calculus, default-local `DotAssign` blocks, universal `PerceusResource` lifecycles, set-theoretic refinement types, `idempotentWrite` & Effect-Oriented Programming without monads, unified reactivity & live binary evolution, static CWE/CVE elimination, and self-hosting.
4. **[Partial Evaluation](Partial-Evaluation.md)** — How Zed unifies static/dynamic checking, `mix` staging, Futamura projections, `#ifdef`-free `BuildEnv`/`TargetSpec` platform pruning, physical unit erasure, declarative codecs, ML compiler-pushdown (fused quantized GEMM, online softmax, `vmap`), and `< 1 MB` / `536 B` runtime elision under one five-tier variability lattice ($`\mathbf{S}_0`$ through $`\mathbf{H}_\infty`$).
5. **[Bootstrapping](Bootstrapping.md)** — Step-by-step instructions to run and self-rebuild `zedc` `v0.0.1` from prebuilt 6-target native + WASI release binaries (zero Rust toolchain), cross-compile all 7 targets with zero external SDKs, run the 103-module pure-Zed verification and benchmark suites, or reproduce the hermetic `stage1 -> stage2 == stage3` fixpoint and Wheeler Diverse Double-Compiling (DDC) proof from the pinned `rust-bootstrap-v0.1` genesis tag.

## Key Capabilities

- **Zero-Overhead Partial Evaluation & Runtime Elision:** Every pure Zed function runs at compile time under deterministic resource bounds. Platform flags (`--single-core`, `--no-threads`, `--freestanding`) specialize over typed `TargetSpec` records, pruning unreachable runtime subsystems to `0 B` — keeping standalone stripped user executables under `1 MB` and emitting **`536 B` zero-dependency static-syscall Linux ELF64 binaries** (`Hello, World!`) when $`\mathbf{S}_0`$ PE resolves `main` to constant `stdout`/`stderr` writes.
- **15 GPU/CPU Floating-Point & Sub-Byte Integer Types:** First-class support for all 15 IEEE-754 and ML/GPU numeric formats (`f4e2m1`, `f6e2m3`, `f6e3m2`, `f8e4m3`, `f8e4m3fn`, `f8e4m3fnuz`, `f8e5m2`, `f8e5m2fnuz`, `e8m0`, `f16`, `bf16`, `tf32`, `f32`, `f64`, `f128`) plus fixed-width and sub-byte integers (`i1..=i128`, `u1..=u128`, `t1_58`), with deterministic CPU and GPU emulation fallbacks whenever native hardware instructions are unavailable.
- **ML Compiler-Pushdown & Algebraic Calculus:** Pure-Zed quantized GEMM, online softmax, and `vmap` batching fuse automatically through $`\mathbf{S}_0`$ partial evaluation and Perceus `RC == 1` in-place reuse without custom C++/CUDA kernels, paired with built-in automatic differentiation (`grad`, `jvp`, `vjp`, `hvp`) and static SI & affine physical unit analysis (`units("m s^-2")`, `units("degC")`) erased to zero runtime overhead.
- **6 Native Targets + WASI Cross-Compilation (Zero External SDKs):** Built-in pure-Zed emitters and linkers produce standalone binaries for `{linux, macos, windows} x {x86_64, aarch64}` and `wasm32-wasip1` (`wasm32-wasi`), verified across 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`) and Lean 4 (`--trust=0`) certificate soundness proofs.

## Specifications & Companion Repositories

- **Language Specification:** [`design/README.md`](https://github.com/ZedPL/zedc/blob/main/design/README.md) (7-part, 34-chapter spec) and [`design/ZED_AUTHORING_PROMPT.md`](https://github.com/ZedPL/zedc/blob/main/design/ZED_AUTHORING_PROMPT.md)
- **Interactive Playground & Lessons:** [zedlang.org](https://zedlang.org/) and [zedlang.org/benchmarks.html](https://zedlang.org/benchmarks.html)
- **Compiler & Self-Hosted Toolchain:** [`ZedPL/zedc`](https://github.com/ZedPL/zedc)
- **Standard Library:** [`ZedPL/libzed`](https://github.com/ZedPL/libzed)
- **Cross-Language Benchmarks:** [`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)
- **Language-Design Defect Catalog:** [`ZedPL/make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)
