# Zed Compiler & Runtime Documentation

This directory holds engineering documents, release notes, audit reports, interactive site assets, and the active roadmap for [`ZedPL/zedc`](https://github.com/ZedPL/zedc).

Long-form conceptual guides and walkthroughs live in the canonical **[`ZedPL/zedc` GitHub Wiki](https://github.com/ZedPL/zedc/wiki)** (`https://github.com/ZedPL/zedc.wiki.git`) rather than being duplicated in this repository.

**Current Ground-Truth Status on `main`:**
- **Coverage, Formal Soundness & Adversarial Fuzzing:** **`22/22` Rust crates closed** (`>= 95.00%` unrounded R/F/L coverage), **`1,327` zero-trust Lean 4 theorems** (`1,327` `#guard_msgs in #print axioms` guards, `1,358` definitions, `lean --trust=0 -DwarningAsError=true`, `v4.36.0`, through Wave 13), and **Wave 7 76-program 4-way differential SMT fuzzer** (`fuzz_wave7_sroa_smallstr_fastmod_*`).
- **Agent & Editor Tooling (`#110`):** LSP-backed MCP `2024-11-05` server (`zedc mcp`) exposing **19 tools** (7 core compiler/skill tools + **12 `lsp_*` semantic tools**), `resources/*` (`zed://prompt/authoring`, `zed://docs/cli-reference`, `zed://grammar/full`, `zed://skills/index`, `zed://skills/<topic>`), and `prompts/*` (`zed-authoring`, `zed-engineering`, `zed-cli`, `zed-grammar`, `zed-skill`) serving [`design/ZED_AUTHORING_PROMPT.md`](../design/ZED_AUTHORING_PROMPT.md), [`docs/CLI_REFERENCE.md`](CLI_REFERENCE.md), the full normative PEG grammar, and embedded compiler skills.
- **Performance & Correctness Waves (`#111`–`#144`):** `118.59x` multi-level nested-record `Theta` SROA + loop-depth hot inlining, `42.53x` serial `ParBool` fast path + 64B cache-padded `HeartbeatDeque` + zero-copy tiled wavefront, `12.33x` inline 112-bit register `SmallStr`/`SmallBytes` slicing, `BiMap .inv` UFCS resolution & constant-folding, `O(N)` `ArrayPush` `flatMap` + direct-array `SeqOrderedValues` elision, `FlatMap`/`PMap`/`PVec`/`PAM` unique-owner fast paths, and `O(1)` undo-trail `ScopeStack` + `O(log F)` foreign lookup + CSR `scope_edges` + zero-alloc export hashing.

---

## GitHub Wiki Guides (`ZedPL/zedc` Wiki — All 12 Pages, Simplest to Deepest)

1. **[Home](https://github.com/ZedPL/zedc/wiki)** — Overview of Zed's core capabilities, guides, and specifications.
2. **[Solving the Multicore Dilemma](https://github.com/ZedPL/zedc/wiki/Solving-the-Multicore-Dilemma)** — First-principles introduction to static value-dependency DAGs, automatic parallelization, and GC-free memory management.
3. **[Language Guide](https://github.com/ZedPL/zedc/wiki/Language-Guide)** — Authoritative quick-reference for writing idiomatic, compiler-verified Zed (`DotAssign` canonical syntax).
4. **[Zed Features](https://github.com/ZedPL/zedc/wiki/Zed-Features)** — Inverted-pyramid catalog of Zed's language, zero-RAM cross-function fusion, verification, numeric formats, and 5-layer performance model.
5. **[Partial Evaluation](https://github.com/ZedPL/zedc/wiki/Partial-Evaluation)** — Concrete before/after guide unifying static/dynamic checking, `mix` staging, Futamura projections, `TargetSpec` runtime collapse (`< 1 MB` / `536 B`), units, and ML compiler-pushdown.
6. **[Unified Memory Plan](https://github.com/ZedPL/zedc/wiki/Unified-Memory-Plan)** — Unified compile-time Perceus elision, certified RC specialization, inter-procedural SROA, scoped bump `RegionArena`, and cross-function allocation-eliding fusion.
7. **[Motivations and Design Philosophy Behind Zed](https://github.com/ZedPL/zedc/wiki/Motivations-and-Design-Philosophy-Behind-Zed)** — Architectural walkthrough of design goals `G1`–`G10`, Three-Tier Acyclic DDGs, `PerceusResource`, set-theoretic refinement types, EOP without monads, and CWE/CVE elimination.
8. **[Tooling & MCP](https://github.com/ZedPL/zedc/wiki/Tooling-and-MCP)** — Complete guide to `zedc`'s developer tooling, canonical formatter, checked documentation engine, and 19-tool LSP-backed MCP `2024-11-05` server.
9. **[Verification & Formal Proofs](https://github.com/ZedPL/zedc/wiki/Verification)** — End-to-end verification architecture (`1,327` zero-trust Lean 4 theorems, `22/22` Rust crates closed `>= 95.00%`, `zed-verify` replay, 4-way parity, and adversarial SMT fuzzing).
10. **[Bootstrapping](https://github.com/ZedPL/zedc/wiki/Bootstrapping)** — Reproducible `v0.0.1` self-rebuild (6 native targets + `wasm32-wasip1`), 7-target cross-compilation, 146-module pure-Zed verification, and the permanent Trusting-Trust genesis migration ledger from `rust-bootstrap-v0.1`.
11. **[Fuzzing & Concolic Testing](https://github.com/ZedPL/zedc/wiki/Fuzzing-and-Concolic-Testing)** — Structure-aware compiler and binary-format fuzzing, deterministic path-solving (`libzed.fuzz_smt` + `libzed.smt`), and 1-minimal reproducer shrinking.
12. **[Wiki Sidebar Index](https://github.com/ZedPL/zedc/wiki/_Sidebar)** — Canonical navigation sidebar ordering all Wiki guides and companion `ZedPL/*` links.

---

## Engineering Documents in `docs/`

| Document | Purpose |
| --- | --- |
| [`CLI_REFERENCE.md`](CLI_REFERENCE.md) | Complete reference for every `zedc` global switch, subcommand, flag, shorthand, and environment variable (also served by `zedc mcp` at `zed://docs/cli-reference`). |
| [`BOOTSTRAPPING.md`](BOOTSTRAPPING.md) | Step-by-step `v0.0.1` self-rebuild, hermetic `stage2 == stage3` fixpoint, Wheeler DDC, and 7-target cross-compilation commands. |
| [`RELEASE_NOTES_v0.0.1.md`](RELEASE_NOTES_v0.0.1.md) | `v0.0.1` multi-platform release summary, artifact matrix, and checksum verification instructions. |
| [`TODO.md`](TODO.md) | Active pre-`v0.0.1` and post-retirement engineering backlog (`§9.1 -> §9.2 -> §9.5 -> §10.0`). |
| [`CORE_MINIMIZATION_STDLIB_PUSHDOWN.md`](CORE_MINIMIZATION_STDLIB_PUSHDOWN.md) | §9.2 blueprint: shrinking ZIR `PrimOp` `129 -> ~52` and pushing `~46,500+` LOC into pure-Zed `zed/prelude/` & `ZedPL/libzed` via `S0` PE + UMP. |
| [`TWO_AXIS_COMPILER_SPECIALIZATION.md`](TWO_AXIS_COMPILER_SPECIALIZATION.md) | §10.0 spec: `CompilerBuild = HostSpec × CompilerTargetProfile` `S0` specialization (zero `#ifdef`, `0 B` pruned backends/linkers/CLI subsystems). |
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
