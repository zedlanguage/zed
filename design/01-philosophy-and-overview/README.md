# Part I — Philosophy and Overview

[Specification Index](../README.md) › Part I

Part I establishes why Zed exists, what invariants govern every design trade-off, what idiomatic Zed programs look like across the full feature spectrum, and which open design questions remain tracked alongside settled foundational decisions.

## Chapters

1. **[Design Philosophy, Goals & Pillars](01-design-philosophy.md)** — The Fundamental Principle (facts, not mutable places), Goals `G1`–`G10` with goal precedence and formal limits, structural consequences, query-iteration duality, Universal Partial Evaluation, Pillars `P1`–`P13`, core vs. optional conceptual strata, and intentional non-goals.
2. **[Language Overview & Power Gallery](02-language-overview.md)** — An example-driven tour of Zed's surface syntax and semantics followed by 20 self-contained gallery snippets demonstrating capabilities that require separate tools or manual engineering in mainstream languages.
3. **[Open Design Questions & Surface Ratifications](03-open-design-questions.md)** — Remaining tracked language-design item (`Q3`), ecosystem surface-API ratification items (`S3`, `S4`, `S7`), and the full ledger of settled closed decisions.

## Related Parts

- For exact tokenization, grammar productions, and canonical formatting, proceed to [Part II — Lexical and Syntactic Structure](../02-lexical-and-syntax/README.md).
- For the formal 7-generator operational semantics behind the premise, proceed to [Part III — Core Calculus and Operational Semantics](../03-core-calculus-and-semantics/README.md).
- For the compiler workspace architecture and verification invariants, proceed to [Part VI — Tooling, Self-Hosting, and Compiler Architecture](../06-tooling-and-architecture/README.md).
