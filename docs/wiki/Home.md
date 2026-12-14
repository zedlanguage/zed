# Zed Language & Compiler Wiki

Welcome to the official wiki for **Zed** ([zedlang.org](https://zedlang.org/) | [ZedPL/zedc](https://github.com/ZedPL/zedc)).

Zed is a dataflow programming language built on a single premise: removing the ability to read the "current" value of a mutable place turns every program into an explicit, acyclic value-dependency DAG. From that single design choice follow deterministic multicore and GPU parallelization, zero data races, exact pause-free Perceus reference counting with in-place reuse, set-theoretic failure-as-data typing, universal partial evaluation, and reactive incrementality.

## Core Wiki Guides

- **[Zed Features](Zed-Features.md)** — Exhaustive inverted-pyramid catalog of Zed's unique language and compiler capabilities: universal partial evaluation, auto-vectorized/parallelized recurrences and DP (from both array builders and naive recursion), $O(n \log n)$ static verification & 9-rung ladder, set-theoretic two-bound morphisms, facets/theories/taints/`@cryptosafe`, 15 GPU/CPU floats, physical units & symbolic/AD calculus, algebraic property tracking, proof-carrying lowering, and all supported ISAs and targets.
- **[Partial Evaluation](Partial-Evaluation.md)** — How Zed unifies static/dynamic checking, compile-time specialization, target pruning (`TargetSpec`), physical unit erasure, declarative codecs, ML compiler-pushdown (fused quantized GEMM, online softmax, `vmap`), and zero-overhead `< 1 MB` runtime tree-shaking under one five-tier variability lattice (`S0` through `H_inf`).
- **[Bootstrapping](Bootstrapping.md)** — How the pure-Zed self-hosting compiler (`zed/selfhost/`, `zed/backend/`) reaches a hermetic, bit-identical `stage1 -> stage2 == stage3` fixpoint and cross-compiles all 7 release targets without external SDKs.

## Key Capabilities

- **Zero-Overhead Partial Evaluation & Runtime Specialization:** Every pure Zed function runs at compile time under deterministic resource bounds. Platform flags (`--single-core`, `--no-threads`, `--freestanding`) specialize over typed `TargetSpec` records, pruning unreachable runtime subsystems to `0 B` and keeping standalone stripped executables under `1 MB`.
- **15 GPU/CPU Floating-Point & Sub-Byte Integer Types:** First-class support for all 15 IEEE-754 and ML/GPU numeric formats (`f4e2m1`, `f6e2m3`, `f6e3m2`, `f8e4m3`, `f8e4m3fn`, `f8e4m3fnuz`, `f8e5m2`, `f8e5m2fnuz`, `e8m0`, `f16`, `bf16`, `tf32`, `f32`, `f64`, `f128`) plus fixed-width and sub-byte integers (`i1..=i128`, `u1..=u128`, `t1_58`), with deterministic CPU and GPU emulation fallbacks whenever native hardware instructions are unavailable.
- **ML Compiler-Pushdown & Algebraic Calculus:** Pure-Zed quantized GEMM, online softmax, and `vmap` batching fuse automatically through `S0` partial evaluation and Perceus `RC=1` reuse without custom C++/CUDA kernels, paired with first-class forward-mode (JVP) and reverse-mode (VJP) automatic differentiation and static SI dimensional unit analysis (`units("m s^-2")`) erased to zero runtime overhead.
- **7-Target Native & WASI Cross-Compilation:** Built-in pure-Zed emitters and linkers produce standalone binaries for `{linux, macos, windows} x {x86_64, aarch64}` and `wasm32-wasip1` (`wasm32-wasi`), verified across 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`) and Lean 4 (`--trust=0`) certificate soundness proofs.

## Specifications & Companion Repositories

- **Language Specification:** [`design/README.md`](https://github.com/ZedPL/zedc/blob/main/design/README.md) (7-part, 34-chapter spec) and [`design/ZED_AUTHORING_PROMPT.md`](https://github.com/ZedPL/zedc/blob/main/design/ZED_AUTHORING_PROMPT.md)
- **Interactive Playground & Lessons:** [zedlang.org](https://zedlang.org/) and [zedlang.org/benchmarks.html](https://zedlang.org/benchmarks.html)
- **Standard Library:** [`ZedPL/libzed`](https://github.com/ZedPL/libzed)
- **Cross-Language Benchmarks:** [`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)
- **Language-Design Defect Catalog:** [`ZedPL/make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)
