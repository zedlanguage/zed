# Zed Compiler & Runtime Documentation

This directory holds engineering documents, release notes, audit reports, interactive site assets, and the active roadmap for [`ZedPL/zedc`](https://github.com/ZedPL/zedc).

Long-form conceptual guides and walkthroughs live in the canonical **[`ZedPL/zedc` GitHub Wiki](https://github.com/ZedPL/zedc/wiki)** (`https://github.com/ZedPL/zedc.wiki.git`) rather than being duplicated in this repository.

---

## GitHub Wiki Guides (`ZedPL/zedc` Wiki, Simplest to Deepest)

1. **[Home](https://github.com/ZedPL/zedc/wiki)** — Overview of Zed's core capabilities, guides, and specifications.
2. **[Solving the Multicore Dilemma](https://github.com/ZedPL/zedc/wiki/Solving-the-Multicore-Dilemma)** — First-principles introduction to static value-dependency DAGs, automatic parallelization, and GC-free memory management.
3. **[Zed Features](https://github.com/ZedPL/zedc/wiki/Zed-Features)** — Inverted-pyramid catalog of Zed's language, zero-RAM cross-function fusion, verification, numeric formats, and 5-layer performance model.
4. **[Partial Evaluation](https://github.com/ZedPL/zedc/wiki/Partial-Evaluation)** — Concrete before/after guide unifying static/dynamic checking, `mix` staging, Futamura projections, `TargetSpec` runtime collapse (`< 1 MB` / `536 B`), units, and ML compiler-pushdown.
5. **[Unified Memory Plan](https://github.com/ZedPL/zedc/wiki/Unified-Memory-Plan)** — Unified compile-time Perceus elision, certified RC specialization, inter-procedural SROA, scoped bump `RegionArena`, and cross-function allocation-eliding fusion.
6. **[Motivations and Design Philosophy Behind Zed](https://github.com/ZedPL/zedc/wiki/Motivations-and-Design-Philosophy-Behind-Zed)** — Architectural walkthrough of design goals `G1`–`G10`, Three-Tier Acyclic DDGs, `PerceusResource`, set-theoretic refinement types, EOP without monads, and CWE/CVE elimination.
7. **[Bootstrapping](https://github.com/ZedPL/zedc/wiki/Bootstrapping)** — Reproducible `v0.0.1` self-rebuild (6 native targets + `wasm32-wasip1`), 7-target cross-compilation, 146-module pure-Zed verification, and the permanent Trusting-Trust genesis migration ledger from `rust-bootstrap-v0.1`.
8. **[Fuzzing & Concolic Testing](https://github.com/ZedPL/zedc/wiki/Fuzzing-and-Concolic-Testing)** — Structure-aware compiler and binary-format fuzzing, deterministic path-solving (`libzed.fuzz_smt` + `libzed.smt`), and 1-minimal reproducer shrinking.

---

## Engineering Documents in `docs/`

| Document | Purpose |
| --- | --- |
| [`BOOTSTRAPPING.md`](BOOTSTRAPPING.md) | Step-by-step `v0.0.1` self-rebuild, hermetic `stage2 == stage3` fixpoint, Wheeler DDC, and 7-target cross-compilation commands. |
| [`RELEASE_NOTES_v0.0.1.md`](RELEASE_NOTES_v0.0.1.md) | `v0.0.1` multi-platform release summary, artifact matrix, and checksum verification instructions. |
| [`TODO.md`](TODO.md) | Active pre-`v0.0.1` and post-retirement engineering backlog. |
| [`OPTIMIZER_LOWERING_AUDIT_AND_PLAN.md`](OPTIMIZER_LOWERING_AUDIT_AND_PLAN.md) | Middle-end optimizer, fusion, and backend lowering audit and implementation plan. |
| [`OPTIMIZER_COMPARATIVE_AUDIT.md`](OPTIMIZER_COMPARATIVE_AUDIT.md) | Comparative audit of Zed's optimization and lowering passes against baseline targets. |
| [`POST_RETIREMENT_CI_PLAN.md`](POST_RETIREMENT_CI_PLAN.md) | CI and release-verification architecture after Rust bootstrap retirement. |
| [`PURE_ZED_TEST_PARITY_REPORT.md`](PURE_ZED_TEST_PARITY_REPORT.md) | Pure-Zed self-hosting test parity inventory across compiler and runtime suites. |
| [`site/`](site/) | Interactive browser playground and 8-lesson showcase site deployed to [zedpl.org](https://zedpl.org/). |
| [`assets/`](assets/) | Repository banner and artwork ([`assets/banner.svg`](assets/banner.svg)). |

---

## Formal Language Specification & Companion Repositories

- **[`design/README.md`](../design/README.md)** — Complete 7-part, 35-chapter formal language specification and compiler architecture.
- **[`design/ZED_AUTHORING_PROMPT.md`](../design/ZED_AUTHORING_PROMPT.md)** — Dense authoring reference (also embedded in `zedc skill --full`).
- **[`BOOTSTRAP.md`](../BOOTSTRAP.md)** — Top-level self-hosting bootstrap policy and retirement criteria.
- **[`ZedPL/libzed`](https://github.com/ZedPL/libzed)** — Pure-Zed standard library (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`).
- **[`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)** — Reproducible cross-language performance and scaling benchmarks.
