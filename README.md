<p align="center">
  <img src="docs/assets/banner.svg" alt="Zed programming language" width="420">
</p>

# Zed Compiler & Runtime

**Zed** is a dataflow programming language built on top of category theory, with a single core premise:
removing the ability to read the "current" value of a mutable place turns every
program's source text into an explicit, acyclic value-dependency DAG. From that
single premise follow automatic multicore/GPU parallelization, zero data races,
exact pause-free reference counting with in-place reuse, bit-identical
deterministic parallel reductions, set-theoretic failure-as-data typing,
partial-evaluation staging, and reactive incrementality over a 7-generator core
(`fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`).

# The purpose of Zed:

Zed provides a compiler, standard library, and a tiny task-scheduling runtime environment that allows you to easily import, export, query, analyze, and transform structured and semi-structured data, across local files, network file systems, and cloud object stores.

See the [motivations and design philosophy behind Zed](https://github.com/ZedPL/zedc/wiki/Motivations-and-Design-Philosophy-Behind-Zed).

# Current Implementation Status

- **Authoring & Language Spec:** The complete 7-part, 34-chapter language specification lives in [`design/README.md`](design/README.md), paired with the dense, copy-paste-ready LLM authoring prompt in **[`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md)** (also embedded verbatim in `zedc skill --full`).
- **Compiler & Verification Status:** The Rust bootstrap compiler spans 22 modular crates in a strictly acyclic DAG (Layers 0–4 compiler/runtime + Layer 5 tooling), with all 31/31 falsification corpus programs passing 4-way differential parity (`zed-kernel` == pre-PE JIT == post-PE JIT == standalone stripped AOT ELF `< 1 MB`, `0` leaked compiler symbols, `0` host RPATHs, `live_objects() == 0`), `O(n log n)` hardware-PMU scaling (`zed-benchkit`), and Lean 4 (`--trust=0`) certificate soundness proofs.
- **Self-Hosting Status:** The pure-Zed self-hosting compiler port (`zed/selfhost/`, `zed/backend/`, and `zed/bootstrap_full/`) is complete and verified at a live hermetic, bit-identical `stage1 -> stage2 == stage3` fixpoint (`stage2 -> stage3` self-compilation in ~5s, validated with Wheeler Diverse Double-Compiling) alongside a **15-part, 94-module pure-Zed selfhost verification suite** plus a **9-module benchmark suite** (103 modules total: `zed/tests/selfhost_suite*` and `zed/tests/selfhost_bench_suite`, `PortCaps = []`). The Rust host bootstrap compiler (`crates/`, `stage0`) remains active on `main` per [`BOOTSTRAP.md`](BOOTSTRAP.md) §7. The active roadmap and backlog live in [`docs/TODO.md`](docs/TODO.md).
- **Interactive Docs & Companion Repositories:** Explore live runnable lessons at **[zedlang.org](https://zedlang.org/)**, cross-language benchmarks at **[zedlang.org/benchmarks.html](https://zedlang.org/benchmarks.html)** ([`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)), the pure-Zed standard library ([`ZedPL/libzed`](https://github.com/ZedPL/libzed)), and the language-design defect catalog ([`ZedPL/make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)).
- **Active vs. Planned Targets:** Active (`release`) targets cover all **7 zero-external-SDK distribution targets** (`{linux, macos, windows} x {x86_64, aarch64}` + `wasm32-wasip1` / `wasm32-wasi` via built-in pure-Zed emitters/linkers in `zed/backend/link/`), **`cpu`** (`cranelift` + `pthreads` multicore work-stealing, plus `--backend pure-zed` and Universal PE runtime pruning via `--single-core`, `--no-threads`, and `--freestanding`), **`wasm`** (`wami`, `--wasi` / `--standalone`), **`gpu`** (`mlir-llvm` with `--gpu-backend cuda|spirv` for CUDA PTX & Vulkan SPIR-V, full 15-float GPU/CPU family `f4e2m1`..`f128` + sub-byte integers with deterministic CPU/GPU emulation fallbacks, plus algebraic calculus (forward/reverse AD) with static SI physical units), **`c-library`** (`--c-library`), and **`--backend mlir-llvm`**. Targets **`mcu`**, **`hdl`**, and **`cluster`** remain planned (failing closed via `TargetBlocker` on the bootstrap CLI).
- **`zedc` CLI Surface:** Supports `check`, `run` (including binary `fs.readBytes`/`fs.writeBytes`), `build`, `test` (`--distrust`, `--hostile`, `--fault-all`, `--mutate`, `--bench`), `bench` (`--require-pmu`), `fmt` (`110`-col `CanonFmt(DotAssign)`), `doc` (`--out`, `--test`, `--strict-links`), `explain --json` (`386`-code offline catalog), `skill --full`, `skills`, `spec --json`, `context --budget`, `check-exe`, `diff --json --dry-run` (`capability_escalation`), `query` (`--holes --json`, `--type`, `--refs`, `--calls`, `--by-hash`, `--duplicates`), `view`, `edit`, `dev`, `rewrite`, `targets`, `inspect`, `mem`, `size`, `cover`, `ports`, `proof`, `abi`, `lsp`, `mcp`, `repl` (lexically hardened `MultiLineBuffer`), `live-debug`, `merge-driver`, `replay`, `pin`, `kernel`, and `info`.
- **Engineering Standards:** Workspace architecture, crate DAG layers, verification discipline, and coding rules are documented in [`RUST_STANDARDS.md`](RUST_STANDARDS.md) and [`design/06-tooling-and-architecture/03-compiler-architecture.md`](design/06-tooling-and-architecture/03-compiler-architecture.md).

---

## Idiomatic `DotAssign` Example

```zed
// Bounded domains, default-local blocks, dot-exposed Form 2 records, and explicit failure atoms.
type Nibble = int[0..=15];

hex_digit(n: Nibble) -> Utf8String = from_codepoint(if n < 10 then 48 + n else 87 + n);

summarize(xs: [int]) {
  // Form 3 bare-return loop: `acc` always holds the pre-update value entering step `i` (ending with bare
  // `acc` returns the penultimate value); `acc'` is DAG-scheduled after `acc' = acc + v` computes and returns
  // the final updated total.
  total = loop i {
    initial acc = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
    acc'
  };
  // Equivalently, Form 2 dot-exposes `.acc'` directly and projects `.acc'` on exit:
  .last_acc = loop i {
    initial acc = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    .acc' = acc + v;
  }.acc';
  .count = xs.len;
  .sum = total;
}

main() -> int {
  stats = summarize([1, 2, 3, 4]);
  _ = hex_digit(10);
  stats.count + stats.sum + stats.last_acc
}
```

---

## Repository Layout

- [`crates/`](crates/) — 22 modular Rust crates in a strictly acyclic DAG (Layers 0–4 compiler/runtime + Layer 5 tooling; see [`design/06-tooling-and-architecture/03-compiler-architecture.md`](design/06-tooling-and-architecture/03-compiler-architecture.md))
- [`design/`](design/README.md) — complete 7-part language specification, compiler architecture, and the concise LLM authoring prompt ([`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md))
- [`docs/`](docs/) — consolidated roadmap and backlog ([`docs/TODO.md`](docs/TODO.md)), bootstrapping guide ([`docs/BOOTSTRAPPING.md`](docs/BOOTSTRAPPING.md)), wiki guides ([`docs/wiki/Home.md`](docs/wiki/Home.md), [`Zed-Features.md`](docs/wiki/Zed-Features.md), [`Partial-Evaluation.md`](docs/wiki/Partial-Evaluation.md), [`Bootstrapping.md`](docs/wiki/Bootstrapping.md)), `v0.0.1` release notes ([`docs/RELEASE_NOTES_v0.0.1.md`](docs/RELEASE_NOTES_v0.0.1.md)), interactive playground site ([`docs/site/`](docs/site/)), and project artwork
- [`verify/lean/`](verify/lean/) — machine-checked Lean 4 (`--trust=0`) soundness proofs for certificate verification
- [`zed/grammar/`](zed/grammar/) — PEG lexical, surface syntax, and notation grammars
- [`zed/prelude/`](zed/prelude/) — standard Zed prelude library (`core.zed`, `math.zed`, `text.zed`, `algebras.zed`, `linalg.zed`, `codec.zed`, `codec_text.zed`, `codec_bin.zed`), embedded at compile time
- [`zed/corpus/`](zed/corpus/) — 31 end-to-end reference Zed programs, input/output fixtures, and standalone Rust reference oracle (`zed/corpus/ref/`)
- [`zed/lib/`](zed/lib/) — pure-Zed protocol and flagship library modules, including declarative TCP/IP + HTTP/1.1–3 / gRPC / WebSocket / HttpArena (`zed/lib/net/`) and deterministic ML reference libraries (`zed/lib/ml/{llama,torch,jax}/`)
- [`zed/selfhost/`](zed/selfhost/) & [`zed/backend/`](zed/backend/) — pure-Zed self-hosting compiler port, native/Wasm/GPU target emitters, and 7-target zero-external-SDK pure-Zed linkers (`zed/backend/link/`)

---

## Quick Start

```bash
# Run full verification checks (DAG check, fmt, clippy -D warnings, tests, rustdoc)
cargo run -p xtask -- check

# Verify crate DAG layers and workspace hygiene alone
cargo run -p xtask -- check-dag

# Validate all Markdown MathJax expressions across the repository
cargo run -q -p xtask -- check-mathjax

# Run scaling benchmarks under optimized bench-test profile
cargo test --workspace --profile bench-test -- --test-threads=1

# Run the zedc CLI
cargo run -p zedc -- info
```

---

## License

Licensed under the [MIT License](LICENSE).

## Naming style guide:

* **The name of this language is Zed, not ZedLang.** Please refer to this language as simply "Zed".
* "ZedPL" should be used where necessary to differentiate the Zed programming language from any other Zeds (yes, I'm aware).
* "ZedLang" is used in the official X/Twitter handle ([@ZedLang](https://twitter.com/ZedLang)) only because the `@zedpl` handle was already taken.
