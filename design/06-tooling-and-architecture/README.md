[Zed Language Specification](../README.md) › **Part VI — Tooling, Self-Hosting, and Compiler Architecture**

# Part VI — Tooling, Self-Hosting, and Compiler Architecture

Part VI specifies the developer-facing toolchain, the self-hosting bootstrap architecture, the workspace and verification architecture of the Zed compiler, and the global consistency invariants that hold across the language specification.

Every tool in Zed — the command-line driver, test and mutation runner, coverage and port auditor, debugger, incremental language server, live sketchbook, and self-hosted compiler — reads the same compiler data structures, constraint store, provenance graph, and verified ZIR as the compiler itself. No tool re-implements type checking, partial evaluation, or semantics out of band.

## Reading Guide

| Chapter | Scope |
| --- | --- |
| [01 — Tooling, Debugging, IDE, and Live Programming](01-tooling-and-ide.md) | `zedc` CLI and build modes; inline `test` tables, doc-fence checking, and boundary-condition mutation testing (`H1`–`H13` + formal-spec laws); `zedc cover` and `zedc ports`; keypath logging, 3-condition debug-rewrite admission, and DWARF 5; incremental LSP, editor dependency views, Jupyter kernel, and Agent JSON API; sketchbook, live edits (`Replay`/`Continue`), bidirectional `Picture` provenance, and reactive live documents. |
| [02 — Self-Hosting and Bootstrap](02-self-hosting-and-bootstrap.md) | Bootstrap architecture (`R8`–`R9`); the four compiled base components and trusted proof kernel; `#bug(m)` invariants and `@cost(#required);` compiler complexity enforcement; temporary `zed-clif` C-ABI backend shim; three-stage fixpoint (`stage2 == stage3`) and Diverse Double-Compiling (DDC); pure-Zed lowering, `O(N log N)` SSA linear-scan register allocation, and static LTO release binaries; bootstrap archive chain, multi-platform targets, and self-checked metatheory. |
| [03 — Compiler Architecture and Verification](03-compiler-architecture.md) | Strictly acyclic 5-layer, 22-crate workspace DAG; the 10 strictly nested architectural layers (`R0`–`R9`) and 31-program falsification corpus; Zed-esque Rust engineering rules ([RUST_STANDARDS.md](../../RUST_STANDARDS.md)); compositional `O(n log n)` dual-metric scaling standard, tractable fragments with deterministic structural refusal, and zero behavior-changing thresholds; 6 on-demand pull properties; V-model verification and 4-way differential oracle. |
| [04 — Consistency, Invariants, and Design Trade-Offs](04-consistency-and-invariants.md) | Resolution of the 12 core architectural tensions; the complete operations-to-kernel compendium; the normative corner-case ledger; and a curated summary of major design alternatives considered and rejected. |

## Related Repository Documents

- [Master Specification Index](../README.md)
- [Part III — Core Calculus and Semantics](../03-core-calculus-and-semantics/README.md)
- [Part IV — Type System and Verification](../04-type-system-and-verification/README.md)
- [Part V — Compilation and Runtime](../05-compilation-and-runtime/README.md)
- [Part VII — References](../07-references/README.md)
- [Zed Rust Engineering Standards](../../RUST_STANDARDS.md)
- [Implementation Plan DAG](../../docs/plan_dag.md)
