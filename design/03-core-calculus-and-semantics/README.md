# Part III: Core Calculus & Operational Semantics

Part III specifies the normative semantics of Zed: the seven-generator kernel
calculus that defines what every Zed program means, the value model and
failure-as-data algebra, keyed collections and relational remapping, time-ordered
generations and information-ordered recursion, reactive streams and DBSP
incremental execution, and the port, capability, codec, and compilation-unit
boundaries.

## Document Map

| Chapter | File | Scope |
|---|---|---|
| 1 | [Kernel Calculus](./01-kernel-calculus.md) | Denotation, causality, Tiers 0 and 1, the 7 kernel generators, elaboration table, definedness `fix`, typing rules, 28 algebraic laws, metatheory, and reference evaluator semantics (a)–(j) |
| 2 | [Values, Equality & Failure](./02-values-and-equality.md) | Values, morphisms, calls and argument placement, keypaths and fact addresses, equality and natural order, failure-as-data (`else #atom -> d`), IEEE 754-2019 conformance, float hazards, and `Signal` |
| 3 | [Collections, Remapping & Codecs](./03-collections-and-remapping.md) | Remap conservation law, grouping and injectivity witnesses, ranking and stability, canonical-tree reductions and scans, 3-region join algebra, string carriers and views, push-pull duality, and layered codecs |
| 4 | [Generations, Loops & Recursion](./04-generations-and-recursion.md) | Mutable state as `Gen -> T`, `initial` and automatic carry-forward, guard timing, deterministic `break;` checkpoints, `for` stops, `patch` and `splice`, retention windows, termination, and `fix` vs `gen` |
| 5 | [Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md) | Unbounded streams, hierarchical wave stamps, product vs lexicographic order, Naiad progress tracking and watermarks, `.merge`/`.latest`, and the DBSP/DDlog incremental engine |
| 5b | [Default-Local & Dot-Exposed Blocks](./05-default-local-and-dot-exposed-blocks.md) | Default-local bare assignments (`x = e`), dot-exposed block fields (`.x = e`), block-level `local` retirement, outer-scope `x' = f(x)` bare-return coexistence, path-sensitive single-mutation loop lattice (`E_DUPLICATE_NEXT_STATE_ASSIGN`), and nested `if..else` three-form trichotomy, `.x` lifting & Form 3 union-of-return-types typing |
| 6 | [Ports, Capabilities & Units](./06-ports-capabilities-and-units.md) | Push vs pull ports, commit strength, `commutes` and `concurrency`, `IoReason`, `main` limits and signals, processes and OS layer, logging, event classes, stores, derived queue sizes, and unit/import/pin rules |
| 7 | [Event Loops & Multiplexed I/O](./07-event-loops-and-multiplexed-io.md) *(Post-`v0.0.1` — Planned)* | Multi-port/stream `EventLoop` reactor, `WaitMode` (`#registered`/`#poll`/`#blocking`), chronological `(at, seq)` sequencing, `KeepAlivePolicy`, `ClosePolicy`/`ReopenPolicy` backoff & frequency caps, port liveness FSM, `#serial`/`#concurrent`/`#keyed` dispatch, and two-tier hysteresis backpressure |

## Normative Conventions

Sections in Part III distinguish between two registers:

- **Normative specification** states binding semantic rules, typing premises,
  algebraic laws, and observable program behavior. Every conforming compiler,
  optimizer, runtime, and differential oracle must satisfy these rules.
- **Rationale / Note** explains design motivations, complexity tradeoffs,
  non-taken alternatives, or implementation strategies. Notes clarify why a rule
  exists without altering normative behavior.

All surface examples in Part III follow Zed's lexical and syntactic rules in
[Part II: Lexical Structure & Syntax](../02-lexical-and-syntax/README.md) and
the repository PEG grammar in
[`zed/grammar/syntax.peg`](../../zed/grammar/syntax.peg). Failure recovery always
names explicit failure atoms (`else #atom -> fallback`), IEEE floating-point
arithmetic (`f64`, `f32`, `f16`, `bf16`) is strict by default with static hazard
facts and `@checked` float types, and IR introspection uses `::zir`.

## Cross-Part References

- **Philosophy & Language Overview:**
  [Part I](../01-philosophy-and-overview/README.md)
- **Lexical Structure, Grammar & Formatting:**
  [Part II](../02-lexical-and-syntax/README.md)
- **Set-Theoretic Types, Domains, Facets & Verification:**
  [Part IV](../04-type-system-and-verification/README.md)
- **ZIR, Memory Reuse, Optimization, Codegen, Runtime & FFI:**
  [Part V](../05-compilation-and-runtime/README.md)
- **Tooling, Bootstrap, Compiler Architecture & Consistency:**
  [Part VI](../06-tooling-and-architecture/README.md)
- **Bibliography & Academic Foundations:**
  [Part VII](../07-references/README.md)
- **Executable Reference Kernel:**
  [`crates/zed-kernel/src/lib.rs`](../../crates/zed-kernel/src/lib.rs)
