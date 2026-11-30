# Part I — Philosophy and Overview

[Specification Index](../README.md) › Part I

Part I establishes why Zed exists, what invariants govern every design trade-off, what idiomatic Zed programs look like across the full feature spectrum, and which open design questions remain tracked ahead of their target implementation rings.

## Chapters

1. **[Design Philosophy, Goals & Pillars](01-design-philosophy.md)** — The Fundamental Principle (facts, not mutable places), Goals `G1`–`G10` with goal precedence and formal limits, structural consequences, query-iteration duality, Pillars `P1`–`P13`, core vs. optional layers (`R0`–`R9`), and intentional non-goals.
2. **[Language Overview & Power Gallery](02-language-overview.md)** — An example-driven tour of Zed's surface syntax and semantics followed by 20 self-contained gallery snippets demonstrating capabilities that require separate tools or manual engineering in mainstream languages.
3. **[Open Design Questions & Surface Ratifications](03-open-design-questions.md)** — The seven open language-design questions and seven upcoming surface-API ratification items, each with its target layer, options, and current working default.

## Related Parts

- For exact tokenization, grammar productions, and canonical formatting, proceed to [Part II — Lexical and Syntactic Structure](../02-lexical-and-syntax/README.md).
- For the formal 7-generator operational semantics behind the premise, proceed to [Part III — Core Calculus and Operational Semantics](../03-core-calculus-and-semantics/README.md).
- For the milestone dependency plan across layers `R0`–`R9`, see [`../../docs/plan_dag.md`](../../docs/plan_dag.md).
