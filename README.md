<p align="center">
  <img src="docs/assets/banner.svg" alt="Zed programming language" width="420">
</p>

# Zed Compiler & Runtime (`zed-impl`)

**Zed** is a dataflow programming language built from a single core premise:
removing the ability to read the "current" value of a mutable place turns every
program's source text into an explicit, acyclic value-dependency DAG. From that
single premise follow automatic multicore/GPU parallelization, zero data races,
exact pause-free reference counting with in-place reuse, bit-identical
deterministic parallel reductions, set-theoretic failure-as-data typing,
partial-evaluation staging, and reactive incrementality over a 7-generator core
(`fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`).

> **Current Implementation Status (Phase 2 — Clean Modular DAG Bootstrap):**
> This repository is undergoing a clean, strictly acyclic modular
> re-architecture across 21 focused crates organized in 5 layers. The prior
> prototype codebase is permanently preserved in git history under tag
> `archive/opus-2026-11-29`. Live milestone progress is tracked in
> [`docs/plan_dag.md`](docs/plan_dag.md) (viewable live via [`zed-dev-dag`](https://github.com/zedlanguage/zed-dev-dag)).

---

## Workspace Architecture (5-Layer Strictly Acyclic DAG)

Every crate dependency flows strictly downward, verified mechanically by
`cargo run -p xtask -- check-dag`:

| Layer | Crates | Role |
|---|---|---|
| **Layer 0** | `zed-span`, `zed-intern`, `zed-hash`, `zed-num`, `zed-diag`, `zed-ds` | Zero/minimal-dep foundation: `Copy` spans & `SymId` interner, framed BLAKE3 content addressing, exact `Int`/`Rat`/`CanonF64`, structured diagnostics, shared arenas & graph algorithms. |
| **Layer 1** | `zed-syntax`, `zed-kernel`, `zed-domains`, `zed-zir` | Lexer & arena AST; small trusted 7-generator kernel evaluator; exact unbounded integer intervals, congruences & reduced products; canonical RVSDG ZIR & RC memory planner. |
| **Layer 2** | `zed-types`, `zed-resolve`, `zed-check` | Hash-consed set-theoretic type arena; lexical & acyclic module resolution; local bidirectional checker & AST-to-ZIR elaborator. |
| **Layer 3** | `zed-stage`, `zed-opt`, `zed-verify` | Partial evaluation (`mix`); certificate-emitting optimizer; independent zero-shared-code verifier. |
| **Layer 4** | `zed-rt`, `zed-codegen`, `zed-driver`, `zedc` | Standalone minimal RC runtime (zero compiler dependencies); SSA Cranelift JIT/AOT + LLD backend; incremental compiler driver; thin `zedc` CLI. |
| **Tooling** | `zed-benchkit`, `xtask` | Strict `O(n log n)` 1x-vs-8x scaling harness (`<= 9.0x` goal / `< 10.5x` hard ceiling); typed Rust workspace verification CLI. |

Additional retained language assets:
- [`zed/grammar/`](zed/grammar/) — PEG lexical and surface syntax grammars
- [`zed/corpus/`](zed/corpus/) — 31 end-to-end corpus programs and ground-truth reference outputs
- [`zed/prelude/`](zed/prelude/) and [`zed/fences/`](zed/fences/) — prelude definitions and language test snippets
- [`tools/dagview/`](tools/dagview/README.md) — pointer to the standalone [`zed-dev-dag`](https://github.com/zedlanguage/zed-dev-dag) live viewer for `docs/plan_dag.md`

---

## Quick Start

```bash
# Run full verification checks (DAG check, fmt, clippy -D warnings, tests, rustdoc)
cargo run -p xtask -- check

# Verify crate DAG layers and docs/plan_dag.md integrity alone
cargo run -p xtask -- check-dag

# Run scaling benchmarks under optimized bench-test profile
cargo run -p xtask -- bench

# Run the zedc CLI
cargo run -p zedc -- info

# Launch the live plan DAG viewer on http://127.0.0.1:4317 (from a zed-dev-dag checkout)
node ../zed-dev-dag/src/server.ts --repo . --plan docs/plan_dag.md --port 4317
```

---

## Engineering Standards

All code follows [`RUST_STANDARDS.md`](RUST_STANDARDS.md):
- Zero borrow-checker `.clone()` / `Rc` / `RefCell` / `unsafe` dodges; flat owning arenas with `Copy` `u32` IDs.
- Zed-esque Rust: pure value-to-value data-flow passes ready for future self-hosting.
- Strict workspace Clippy & rustc lints (`unsafe_code = "forbid"` by default, `unwrap_used = "deny"`, `allow_attributes = "deny"`, zero `ignore-interior-mutability` exemptions).
- Fast incremental builds via `opt-level = 0` in `dev`, LLD linking, and zero `dylib` workarounds.

## License

Licensed under the [MIT License](LICENSE).
