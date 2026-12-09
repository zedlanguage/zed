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

Zed provides a compiler, standard library, and a tiny task-scheduling runtime environment that allows you to easly import, export, query, analyze, and transform structured and semi-structured data, across local files, network file systems, and cloud object stores.

See the [motivations and design philosophy behind Zed](https://github.com/zedlanguage/zed/wiki/Motivations-and-Design-Philosophy-Behind-Zed).

# Current Implementation Status (`R0`–`R4` Complete, `R5` Active):

Organized across 22 focused crates in a strictly acyclic 5-layer DAG
(`zedc check`, `run`, `build`, `test`, `fmt`, `replay`, `pin`, `info`),
backed by a 4-way differential oracle (`zed-kernel` == pre-PE JIT == post-PE
JIT == standalone stripped AOT ELF) and `O(n log n)` scaling verification.
Live milestone progress is tracked in [`docs/plan_dag.md`](docs/plan_dag.md)
(viewable interactively via [`make-no-mistakes`](https://github.com/zedlanguage/make-no-mistakes)).
The complete, self-contained language specification lives in
[`design/README.md`](design/README.md) (with a dense, copy-paste-ready LLM
authoring prompt in [`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md)),
and the workspace architecture,
build order (`R0`–`R9`), verification discipline, and engineering standards
are documented in the **[Engineering Zed](https://github.com/zedlanguage/zed/wiki/Engineering-Zed)**
wiki page (with full coding rules in [`RUST_STANDARDS.md`](RUST_STANDARDS.md)).

---

## Repository Layout

- [`crates/`](crates/) — 22 modular Rust crates in a strictly acyclic 5-layer DAG (see [Engineering Zed](https://github.com/zedlanguage/zed/wiki/Engineering-Zed) for the full layer map)
- [`design/`](design/README.md) — complete 7-part language specification, compiler architecture, and the concise LLM authoring prompt ([`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md))
- [`docs/`](docs/) — live milestone DAG ([`docs/plan_dag.md`](docs/plan_dag.md)) and project artwork
- [`verify/lean/`](verify/lean/) — machine-checked Lean 4 (`--trust=0`) soundness proofs for certificate verification
- [`zed/grammar/`](zed/grammar/) — PEG lexical, surface syntax, and notation grammars
- [`zed/prelude/`](zed/prelude/) — standard Zed prelude library (`core.zed`, `math.zed`), embedded at compile time
- [`zed/corpus/`](zed/corpus/) — 31 end-to-end reference Zed programs, input/output fixtures, and standalone Rust reference oracle (`zed/corpus/ref/`)

---

## Quick Start

```bash
# Run full verification checks (DAG check, fmt, clippy -D warnings, tests, rustdoc)
cargo run -p xtask -- check

# Verify crate DAG layers and docs/plan_dag.md integrity alone
cargo run -p xtask -- check-dag

# Run scaling benchmarks under optimized bench-test profile
cargo test --workspace --profile bench-test -- --test-threads=1

# Run the zedc CLI
cargo run -p zedc -- info

# Launch the live plan DAG viewer on http://127.0.0.1:4317 (from a make-no-mistakes checkout)
node ../make-no-mistakes/src/server.ts --repo . --plan docs/plan_dag.md --port 4317
```

---

## License

Licensed under the [MIT License](LICENSE).

## Naming style guide:

* **The name of this language is Zed, not ZedLang.** Please refer to this language as simply "Zed".
* "ZedLang" should only be used where necessary to differentiate the Zed programming language from any other Zeds (yes, I'm aware).
* "ZedLang" is used in the official X/Twitter handle ([@ZedLang](https://twitter.com/ZedLang)) and domain ([zedlang.org](https://zedlang.org)) only to follow the *de facto* naming pattern for handles and domains of programming languages.
