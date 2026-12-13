# Part IV — Type System, Domains, and Verification

[Master Index](../README.md) › Part IV — Type System, Domains, and Verification

## Guiding Principle

One decidable, polynomial logic governs the entire Zed language: **set-theoretic types** (`|`, `&`, `!`, `\`, open/closed structural records, two-bound morphisms, and singleton atoms) combined with **tractable `O(n log n)` refinement domains** (unbounded integer intervals, congruences, finite sets, IEEE 754 `totalOrder` float classes, exact rationals, sparse difference graphs, UTVPI, and acyclic linear relations).

This single fragment simultaneously powers:

- semantic subtyping and occurrence flow narrowing;
- failure-atom bubbling and elimination (`#notFound`, `#outOfBounds`, `#divByZero`, `#invalid`, `#empty`, `#none`, `#overflow`);
- pattern-matching exhaustiveness, unreachable-arm diagnostics, and runtime guard planning;
- integer machine-width selection and zero-overflow arithmetic;
- physical units, security taint, capability tracking, precision/quantization lattices, and algebraic property witnesses;
- staging, partial-evaluation specialization, and proof-obligation discharge.

Core checking never invokes unconstrained SMT search, wall-clock timeouts, or empirical precision budgets. When an obligation lies outside the tractable fragment, the checker emits a deterministic **structural refusal** naming the exact cause and offering verified repairs or opt-in proof-certificate paths.

## Conventions

- **Normative** clauses define mandatory behavior for every conforming Zed compiler and toolchain.
- **Rationale** and **Note** callouts explain design motivation, trade-offs, or cross-references without introducing additional conformance requirements.
- Formal subtyping notation `S <: T` is metatheory notation (never Zed surface syntax); runtime value membership is written `x is T`.
- All cross-references resolve within this repository: surface grammar in [`zed/grammar/`](../../zed/grammar/syntax.peg), compiler architecture in [Part VI](../06-tooling-and-architecture/03-compiler-architecture.md), and implementation standards in [`RUST_STANDARDS.md`](../../RUST_STANDARDS.md).

## Chapters

| # | Document | Scope | Primary Crates | Stratum |
|---|---|---|---|---|
| 01 | [Set-Theoretic Types](01-set-theoretic-types.md) | Type grammar, kinded carriers, DNF and coinductive emptiness, two-bound morphisms, open/closed records, `Set(T)`, level names, `.fold`/`.map`, algebraic property tracking, theories and models | `zed-types`, `zed-check` | Core → Opt-In Staging |
| 02 | [Domains and Solvers](02-domains-and-solvers.md) | Constraint store, transparent vs. opaque refinements, exact kept powers, `floatMod`, Granger reduced product, `O(n log n)` relational solvers (`DiffGraph`, UTVPI, acyclic linear), structural refusal, Bourdoncle WTO fixpoints, backward preimages, pluggable domains, `::constraints`, cost domain | `zed-domains`, `zed-num`, `zed-types` | Core → Opt-In Rigor |
| 03 | [Checking and Narrowing](03-checking-and-narrowing.md) | Bidirectional type resolution, occurrence narrowing, failure-atom bubbling, `MatchTracker` exhaustiveness and `PatGuardPlan`, UFCS/infix precedence and overload coherence, compilation units/grants/`@hash` pins, equality/order rules, check-in-Zed architecture and build tiers | `zed-check`, `zed-resolve`, `zed-driver` | Core → Platform |
| 04 | [Facets, Units, and Security](04-facets-units-and-security.md) | Unified facet architecture (semantic, evidence, hint), physical units (affine and logarithmic), taint and capability flow, ordering facets, `@cryptosafe` constant-time discipline | `zed-domains`, `zed-check` | Core (`order`) → Opt-In Rigor |
| 05 | [Numerics and Approximation](05-numerics-and-approx.md) | Strict IEEE 754 default, precision lattice (`#exact < #ieee < #approx < #quantized`), `@approx`, `Fixed(m, n)` auto-integerization, `Quant(...)` sub-byte formats, seeded stochastic rounding, linear algebra, tensors, and automatic differentiation | `zed-num`, `zed-domains`, `zed-check` | Core (IEEE/Exact) → Opt-In Rigor |
| 06 | [Contracts and Proofs](06-contracts-and-proofs.md) | `@ensure`, `@invariant`, `law`, 9-rung discharge ladder, symbolic Taylor error bounds, cost bounds, sealed `zed-verify` proof kernel, and proof pinning | `zed-verify`, `zed-check` | Core (`zed-verify`) → Opt-In Rigor |
| 07 | [Diagnostics and Repairs](07-diagnostics-and-repairs.md) | Four-part rejection contract, canonical `TyDoc` type printing, verified closed repair menus, stable semantic `--suppress` hashes, and structured diagnostic schemas | `zed-diag`, `zed-types`, `zed-check` | Core → Platform |

## Cross-Part Links

- **Syntax and Grammar:** [Part II — Lexical Structure and Surface Syntax](../02-lexical-and-syntax/README.md)
- **Operational Semantics:** [Part III — Core Calculus and Operational Semantics](../03-core-calculus-and-semantics/README.md)
- **IR, Staging, and Optimization:** [Part V — Compilation, IR, Staging, and Runtime](../05-compilation-and-runtime/README.md)
- **Architecture and Tooling:** [Part VI — Tooling, Self-Hosting, and Compiler Architecture](../06-tooling-and-architecture/README.md)
