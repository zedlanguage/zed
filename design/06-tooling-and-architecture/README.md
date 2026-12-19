[Zed Language Specification](../README.md) › **Part VI — Tooling, Self-Hosting, and Compiler Architecture**

# Part VI — Tooling, Self-Hosting, and Compiler Architecture

Part VI specifies the developer-facing toolchain, the self-hosting bootstrap architecture, the workspace and verification architecture of the Zed compiler, and the global consistency invariants that hold across the language specification.

Every tool in Zed — the command-line driver, test and mutation runner, coverage and port auditor, debugger, incremental language server, live sketchbook, and self-hosted compiler — reads the same compiler data structures, constraint store, provenance graph, and verified ZIR as the compiler itself. No tool re-implements type checking, partial evaluation, or semantics out of band.

## Reading Guide

| Chapter | Scope |
| --- | --- |
| [01 — Tooling, Debugging, IDE, and Live Programming](01-tooling-and-ide.md) | `zedc` CLI and build modes; inline `test` tables, doc-fence checking, and boundary-condition mutation testing (`H1`–`H13` + formal-spec laws); `zedc cover` and `zedc ports`; keypath logging, 3-condition debug-rewrite admission, and DWARF 5; incremental LSP, editor dependency views, Jupyter kernel, and Agent JSON API; sketchbook, live edits (`Replay`/`Continue`), bidirectional `Picture` provenance, and reactive live documents. |
| [02 — Self-Hosting and Bootstrap](02-self-hosting-and-bootstrap.md) | Self-hosting architecture; the four compiled base components and trusted proof kernel; `#bug(m)` invariants and `@cost(#required);` compiler complexity enforcement; temporary `zed-clif` C-ABI shim retirement; `v0.0.1` zero-Rust self-rebuild (6 native + `wasm32-wasip1` release binaries), three-stage fixpoint (`stage2 == stage3`), and Wheeler Diverse Double-Compiling (DDC); pure-Zed lowering, `O(N log N)` SSA linear-scan register allocation, $`\mathbf{S}_0`$ `TargetSpec` runtime specialization (`< 1 MB` / `536 B`), and static LTO release binaries; verifiable bootstrap chain (`rust-bootstrap-v0.1` -> `zed0-v0.1`), zero-external-SDK 7-target cross-compilation, and self-checked metatheory. |
| [03 — Compiler Architecture and Verification](03-compiler-architecture.md) | End-to-end compilation pipeline and three enforced trust boundaries; strictly acyclic 6-layer, 22-crate workspace DAG and ecosystem layout; conceptual language strata and 31-program falsification corpus; Zed-esque Rust engineering rules ([RUST_STANDARDS.md](../../RUST_STANDARDS.md)); compositional `O(n log n)` hardware-PMU `1x -> 8x` scaling standard, tractable fragments with deterministic structural refusal, and zero behavior-changing thresholds; 6 on-demand pull properties; V-model verification, permanent 4-way / multi-target differential oracle, and independent audit regression discipline. |
| [04 — Consistency, Invariants, and Design Trade-Offs](04-consistency-and-invariants.md) | Resolution of the 13 core architectural tensions; the complete operations-to-kernel compendium; the normative corner-case ledger; and a curated summary of major design alternatives considered and rejected. |
| [05 — `zed` Executor, `zedsh` Shell, Shell Semantics, Stdio & Playground `show`](05-zed-executor-zedsh-and-shell-semantics.md) | Standalone `zed` `.zir`/shebang `.zed` interpreter+JIT binary; `zedsh` interactive shell & non-interactive proxy; backtick `` `cmd`[args] `` commands, single-stream `\|`, explicit `with stderr:` policies, rightward sink/binding `=>`, command concurrency/idempotency/lock annotations, prelude `print*`, and playground/shell `rowspan`-grouped `show(...)`. |

## Related Repository Documents

- [Master Specification Index](../README.md)
- [Part III — Core Calculus and Semantics](../03-core-calculus-and-semantics/README.md)
- [Part IV — Type System and Verification](../04-type-system-and-verification/README.md)
- [Part V — Compilation and Runtime](../05-compilation-and-runtime/README.md)
- [Part VII — References](../07-references/README.md)
- [Zed Rust Engineering Standards](../../RUST_STANDARDS.md)
- [Verifiable Bootstrap Chain](../../BOOTSTRAP.md)
- [Step-by-Step Bootstrapping Guide](../../docs/BOOTSTRAPPING.md)
