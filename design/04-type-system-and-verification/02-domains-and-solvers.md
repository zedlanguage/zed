# 02 — Refinement Domains, Exact Arithmetic, and Tractable Solvers

[Part IV Index](README.md) › 02 — Domains and Solvers

This chapter specifies Zed's unified constraint store, scalar and relational refinement domains, exact unbounded numeric representations, tractable `O(n log n)` solvers with deterministic structural refusal, two-phase Bourdoncle fixpoint iteration, backward preimage propagation, pluggable domain facets, `::constraints` introspection, and the cost domain.

---

## 1. The Unified Constraint Store and Refinements

### 1.1 Cells and Domain Taxonomy (Normative)

Every fact address in the program value graph owns one **cell** holding:

1. its **written constraints** (canonicalized ZIR predicates, evaluated by partial evaluation or emitted only where the program wrote a runtime check);
2. one **domain element** per active domain (a representable superset of the cell's exact semantic meaning);
3. its **premise set** (tracking the provenance certificate of every derived fact).

The prelude constraint store combines the following domains:

| Domain | Element Representation | Meet / Join | Representative Predicates |
|---|---|---|---|
| **Types** | Canonical set-theoretic `TypeId` ([Chapter 01](01-set-theoretic-types.md)) | Intersection / Union | `x is T`, written annotations, overload regions |
| **Integer Intervals** | `IntInterval` (`int[lo..=hi]`, finite sorted disjoint unions, symbolic/kept bounds) | Exact / Exact | `x < 10`, `0 <= i && i < n`, `x * x < 100` |
| **Congruences** | `Congruence` (`x ≡ rem (mod m)`, `m >= 0`; `m = 1` top, `m = 0` singleton) | CRT (`ModulusOverflow` refusal on bit overflow) / `gcd(m1, m2, \|r1 - r2\|)` | `n mod 2 == 0`, `x mod 3 == 1` |
| **Finite Sets** | Canonical sorted `FiniteSet<T>` of scalars or atoms | Intersection / Union | `c in {#red, #green}`, literal displays |
| **Float Classes** | `FloatInterval` (`f16`/`bf16`/`f32`/`f64`) in IEEE 754 `totalOrder` + `may_be_nan` flag | Interval meet; NaN iff both may be / Interval join; NaN if either may be | `x.isFinite`, `w >= 0.0`, `!x.isNaN` |
| **Rational Domains** | `rat[num a..=b, den c..=d]` (reduced form, `den >= 1`) | Componentwise meet / join | `x > 0r`, `x >= 1r && x <= 2r` |
| **Lengths / Cardinalities** | Integer interval over `len` or `::card` | As intervals | `s.len < 100`, `m::card >= 1` |
| **Grammar Types** | `Utf8String matching grammar { ... }` (nominal) | Recorded implications only | `type Ident = Utf8String matching grammar { ... }` |
| **Linear Relations** | Sparse difference, UTVPI, and acyclic/triangular linear constraints (`§3.2`) | Conjunction / Shared constraints + Karr equalities | `i < n`, `a + b <= 49`, `hi >= lo` |
| **Units & Facets** | Rational exponent vectors / facet lattices ([Chapter 04](04-facets-units-and-security.md)) | Unification / facet lattice | `x with units("m")` |
| **Binding Time** | Stage lattice ([Part V, 02](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md)) | Earliest / Latest | Static vs. dynamic reachability |
| **Cost** | Upper bound on work and depth (`§5.3`; cannot be empty) | None / Dominance join | `@cost(O(n * log(n)))` |

### 1.2 Transparent vs. Opaque Predicate Refinements (Normative)

A predicate enters either as a **checked coercion** `x.refine(p) : T | #invalid` (deleted at compile time when entailed, rejected as always-failing when refuted, else surfacing `#invalid`) or as a **type refinement** `t where p` (written `(x: t where p)` apart from a binding/parameter/field name).

1. **Decidable (transparent) fragment:** Built with `&&`, `||`, and `!` from:
   - equality/inequality `x == c`, `x != c` and ordered comparisons `<`, `<=`, `>`, `>=` against a literal or in-scope name/field `c` (translating symbolic names to symbolic singletons `{c}`);
   - range or finite-set membership `x in lo..<hi`, `x in lo..=hi`, `x in { ... }`;
   - type tests `x is U`;
   - constant-modulus congruences `x mod k == r` (`k > 0` literal);
   - comparisons on `x.len` or `x.count`;
   - linear-integer relations with literal coefficients over `x`, in-scope integer names, and lengths.

   Transparent refinements translate directly into domain elements and set connectives (`&&` → `&`, `||` → `|`, `!` → base complement), so `(x: int where x >= 0 && x < 10)` and `int[0..<10]` are identical types, and `(a: T where a != zero)` and `(a: T where a == zero)` are provably disjoint and cover `T`.
2. **Opaque atoms:** Every maximal subformula outside the decidable fragment (nonlinear predicates, arbitrary function calls, field reads other than length) becomes an **opaque atom** identified by its canonical alpha-normalized ZIR with resolved callee content addresses. Thus `(p: int where isPrime(p))` and `(q: int where isPrime(q))` are the same type, and `P` and `!P` are disjoint. Opaque atoms still contribute outer domain bounds (e.g., `x * x < 100` derives `int[-9..=9]`, printed alongside as a comment).
3. **Refinement scope order:** A predicate may reference the refined value itself, earlier parameters in the same parameter list, earlier fields in the same struct or interface (including imported fields at the `import` position), earlier bindings in the enclosing block, top-level constants (without cycles), and in-scope type/size variables. Forward references within a parameter, struct, or interface list are compile errors.
4. **Grammar refinements:** Language inclusion for `Utf8String matching grammar { ... }` is undecidable in general; grammar types participate nominally via identity and recorded implications only.

---

## 2. Numbers, Exact Kept Powers, Ranges, and `floatMod`

### 2.1 Unbounded Integers, Machine Widths, and Zero Implicit Conversions (Normative)

1. **Unbounded `int` and representation selection:** Semantic `int` is unbounded; inferred or declared bounds select the machine carrier (`i8`–`i128`, `u8`–`u128`, or arbitrary-precision kept representation), so silent overflow is unrepresentable (`int[0..=255] + int[0..=255]` has type `int[0..=510]`). Fixed-width aliases `i8`..`i128` and `u8`..`u128` are ordinary domain presets (`u8 = int[0..=255]`).
2. **Spare-value atom packing:** A union of atoms with a bounded integer domain that leaves unused patterns in its machine word stores the atoms in spare values without a separate tag (`int[0..<100] | #unknown | #bad` fits in one `u8`).
3. **Machine-word crossing warning:** Any `+`, `-`, `*`, `div`, `^`, or unary `-` whose operands fit in 128 bits (`i128`/`u128`) while its result does not emits a warning once at the crossing site (suppressed inside wrapping `mod 2^k` expressions for `k <= 128`, whose intermediates may compute in wrapping `w`-bit arithmetic by the ring homomorphism property).
4. **Capped `@checked` types:**
   - `@checked type Word = int[0..=65535];` performs non-widening arithmetic yielding `Word | #overflow` (with `#overflow` deleted when operands prove in-range and rejected as always-failing when proved out-of-range).
   - `@checked type Prob = f64;` surfaces `#NaN`, `#inf`, `#overflow`, `#divByZero`, `#underflow`, and `#lossOfPrecision` on operations.
5. **Strict carrier discipline:** Zed performs **zero implicit numeric conversions** between `int`, `rat`, and `bf16`/`f16`/`f32`/`f64` (explicit casts `f64(n)`, `rat(n)` are required). The prelude defines `type Float = bf16 | f16 | f32 | f64;` and `type Num = int | rat | Float;` as plain union aliases without introducing subtyping between carriers. The sole implicit rescaling is exact lossless physical unit rescaling ([Chapter 04](04-facets-units-and-security.md)).

### 2.2 Polymorphic Numeric Literals (Normative)

1. **Integer literals** (`1`, `0xFF`) adopt `int`, `bf16`, `f16`, `f32`, `f64`, or `rat` only when representable **exactly** in that carrier (`x: f64 = 9007199254740993` is rejected because `2^53 + 1` is not an exact `f64`, offering `int`, `rat`, `9007199254740992`, and `f64(...)` with `inexact()`).
2. **Decimal literals** (`0.1`, `1e9`) adopt `bf16`, `f16`, `f32`, `f64`, or `rat` (never `int`), parsed directly from digits to the target format in one rounding step (no double rounding).
3. **Round-trip precision fit:** A decimal literal with last written digit at `10^q` fits a float format iff its round-to-nearest-even value is finite, nonzero when the literal is nonzero, and differs by strictly less than `0.5 * 10^q`. Exceeding range or underflowing nonzero to zero is a compile error; precision loss within range warns with `rat` and shortest-round-trip fixes and attaches `inexact()`.
4. **Unconstrained defaults:** Where no context fixes a carrier, integer literals (and pure integer-literal expressions) default to `int`; decimal literals default to `f64`. Dividing integer literals (`1 / 2`) with no context is rejected because `/` has no `int` arrow, offering `1r / 2` (exact) and `1.0 / 2` (`f64`).
5. **Literal domains and widening:** Every literal infers a singleton domain (`x = 42` → `int[42..=42]`). Singletons collapse at explicit ascriptions (`x: int = 42` → `int`), widen at loop/recursion heads, and widen to their carrier at unannotated module exports (`limit = 10;` exports `int`).

### 2.3 Euclidean `div`/`mod`, `floatMod`, and Bit Operations (Normative)

1. **Euclidean `div` / `mod`:** `a div b` accepts any `b != 0` (`floor(a / b)` for `b > 0`, `-floor(a / -b)` for `b < 0`). `x mod m` requires a strictly positive modulus (`m : int[1..]`, producing `#divByZero` when `m <= 0` is not statically ruled out, and zero failure atoms once `m >= 1` is proved), guaranteeing `x == m * (x div m) + (x mod m)` and `0 <= x mod m < m`.
2. **`floatMod(x, m)`:** For finite `x` and finite `m > 0.0` of one float format (`f16`/`bf16`/`f32`/`f64`), returns the format value in `[0.0, m)` nearest the exact residue `ρ = x - m * floor(x / m)` (ties to even; `floatMod(-0.0, m) == 0.0`), computed monotonically without directed rounding via exact `f = fmod(x, m)`, `f + 0.0` for `f >= 0.0`, and `s = f + m` clamped to `nextDown(m)` when `s == m`. `mod` on floats is a type error suggesting `floatMod`.
3. **Bit operations:** `shl(x, k)` requires `k : int[0..]` (`x * 2^k`). `bitAnd`, `bitOr`, `bitXor`, `bitNot(x)` (`-1 - x`), and `shr(x, k)` (`x div 2^k`) operate over infinite two's-complement integers, agreeing with signed/unsigned fixed widths. Width-explicit `rotl`, `rotr`, `bitNot(x, width: w)`, and `popCount` on negative values read `w`-bit two's complement.

### 2.4 Unified ZIR Normal Form and Exact Kept Powers (Normative)

1. **Exact kept-power values (`s · ∏ q_i^e_i`):** Beyond machine words, exact `int` and `rat` values are stored as a sign times pairwise-coprime bases raised to exact kept exponents (`int`: positive exponents; `rat`: signed exponents), factoring bases within 64 bits into primes and classifying larger bases by perfect-power decomposition.
   - Multiplication, division, and exponentiation operate on exponents over the joint coprime base in essentially linear time without expanding digits.
   - **Exact equality:** Identical signs and exponent lists over the joint coprime base.
   - **Exact decidable order:** Refines interval bounds on `Λ = Σ c_i log q_i` at doubling precisions (`P = 64, 128, 256, ...`), guaranteed to terminate because `Λ = 0` iff equal (bounded by smaller operand bit-length and Laurent's two-logarithm bound).
   - **Exact float conversion:** Single correctly rounded conversion via logarithm/midpoint comparisons, attaching `inexact()` unless exact.
   - **Sums** factor out shared powers and materialize only the residual; compile-time build-size checks reject any materialized exact build exceeding target address space (`2^w` bytes) or the default `1 GiB` limit unless `@limits(memory: ...)` is declared on `main` ([Chapter 03 §6.2](03-checking-and-narrowing.md#62-compile-time-checking-written-in-zed-and-build-tiers-normative)).
2. **Unified ZIR normal form for bounds, sizes, and costs:** Range bounds (`int[0..<n^2]`, `int[0..=2 * n - 2]`, `int[0..=2^64]`), allocation sizes, and `@cost(...)` expressions share one canonical ZIR sum-of-monomials normal form `c0 + Σ c_j * m_j` with kept constants, exponentials `q^m`, opaque calls, and (in costs only) base-2 `log(a)`.
   - Monomials are ordered by a fixed total order extending Hardy's logarithmico-exponential dominance order (exponential degree/log-weight > polynomial degree > `log` degree > structural order).
   - Range bounds and sizes are read **exactly**; costs are read as **upper bounds** (`O(...)` drops dominated monomials and coefficients).
   - **Kept range comparisons:** Linear solvers treat monomials and kept constants as symbolic atoms with exact constant projections (including periodic congruence tails) and integer tangent-line facts (`n^2 >= (2a + 1) * n - a * (a + 1)` at `a ∈ {0, -1, lo, hi}`).

---

## 3. Tractable `O(n log n)` Solvers and Deterministic Structural Refusal

### 3.1 The Complexity and Structural Refusal Law (Normative)

**Normative rule:** Every core domain and constraint solver in `zed-domains` runs in provably polynomial time (targeting `O(n log n)`), with **zero wall-clock timeouts, zero empirical iteration budgets, and zero arbitrary size thresholds**.

Whenever a constraint system lies outside the exact tractable fragment, the solver MUST return a deterministic **`DomainRefusal`** (`crates/zed-domains/src/refusal.rs`) carrying a `RefusalKind`, plain-English explanation, and actionable repair hint:

| `RefusalKind` | Structural Condition | Actionable Repair Path |
|---|---|---|
| `NonLinearTerm` | Nonlinear product or unsupported term outside HC4 / linear fragment | Bind intermediate expression or factor into linear bounds |
| `CoupledDenseSystem` | Dense coupled multi-variable cyclic linear system (outside Diff/UTVPI/acyclic-triangular) | Add explicit intermediate bound or break coupled cycle; or supply opt-in proof tactic |
| `ModulusOverflow` | Combined congruence `lcm` modulus exceeds configured bit bound | Use compatible or smaller congruence moduli |
| `UnboundedSplit` | Exact integer feasibility requires unbounded odd-parity or disjunctive case splitting | Add explicit range or parity assertion on a cycle variable |
| `VarOutOfBounds` | Variable handle exceeds declared variable count | Internal / declaration consistency error |
| `InvalidConstraint` | Malformed constraint (e.g., zero modulus or empty term list) | Fix malformed constraint |

**Invariance requirement:** Every acceptance, rejection, and `DomainRefusal` is a pure function of the program's structure — strictly invariant to variable renaming, declaration order, constraint order, and host machine speed. Heavy super-polynomial reasoning (full Omega/Presburger projection, nonlinear algebra, exhaustive search) lives strictly outside core checking in opt-in verification tactics producing pinned `Proof` certificates ([Chapter 06](06-contracts-and-proofs.md)).

### 3.2 Scalar Reduced Product (`IntDomain` / `ScalarDomain`) (Normative)

`IntDomain` implements the Granger reduced product of `Interval`, `Congruence`, and `FiniteSet`:

1. **Reduction:** Interval endpoints tighten inward to the nearest members of the congruence class (`int[0..=10] ⊓ (1 mod 4) = int[1..=9]`; `int[2..=4] ⊓ (1 mod 4) = ⊥`); singleton intervals fix the congruence; finite sets intersect intervals and congruences.
2. **Closed-form congruence transfers (`O(log m)`):**
   - `(aZ + b) ± (cZ + d) = gcd(a, c)Z + (b ± d)`;
   - `(aZ + b) * (cZ + d) = gcd(a·c, a·d, b·c)Z + (b·d)`;
   - `x^k` iterates `k - 1` products.
3. **Polynomial residue sets (`p(x) mod m == c`):** Factored by CRT over prime-power factors of literal `m < 2^128`. Let `τ` be the number of prime-power factors admitting more than one residue class:
   - `τ <= 1`: exact interval intersection in `O(|S| log m)` via floor sums;
   - `τ >= 2`: tests each single multi-class factor's `τ = 1` superset; if none excludes the interval, emits a structural refusal naming the multi-class factors (avoiding NP-complete quadratic residue intersection), with `@exact`, listed set, or `proof { }` in the repair menu.
4. **Listed-set and equation-root enumeration:** Explicit literal finite sets and integer roots of single-variable polynomial equations (`p(x) == 0`) evaluate terminating written constraints at those exact points (independent of range width). General integer ranges are **never** enumerated unless the declaration explicitly opts into `@exact` branch-and-prune emptiness checking.

### 3.3 Sparse Relational Solvers (`crates/zed-domains`) (Normative)

Linear-integer constraints are partitioned into independent connected components; each component is routed by structure to an exact `O((V + E) log V)` solver:

1. **Sparse Difference Graph (`DiffGraph`):** Decides `x - y <= c` via sparse shortest-path potentials in `O((V + E) log V)`, producing concrete negative-cycle UNSAT witnesses and tight per-variable interval projections.
2. **UTVPI Solver (`UtvpiSolver`):** Decides unit two-variable-per-inequality constraints (`±x ± y <= c`, octagons) via doubled-variable reduction (`x+`, `x-`) into a sparse difference graph in `O((V + E) log V)`. Enforces exact integer tightening (`x + x <= 2k + 1 ⟹ x <= k`) and detects odd-weight zero cycles; returns `UnboundedSplit` rather than branching exponentially when integer parity requires unbounded splitting.
3. **Acyclic / Triangular Linear Solver (`AcyclicLinearSolver`):** Decides arbitrary multi-variable linear equalities and inequalities over `Rat`/`Int` whose dependency graph is acyclic or triangular by exact topological forward/backward propagation. Any dense coupled multi-variable cyclic core is rejected deterministically with `CoupledDenseSystem`.
4. **Farkas / Gomory–Chvátal Linear Contradiction Certificates:** Whenever `DiffGraph`, `UtvpiSolver`, `AcyclicLinearSolver`, or a rung-8 linear-arithmetic tactic establishes UNSAT (or entails a target linear inequality by refuting its negation), it emits a pruned 3-opcode exact linear contradiction certificate (`LinearCert`):
   - `Premise(id)` — cites a linear inequality `a · x <= b` from the active constraint store;
   - `NegatedGoal` — cites the negated target inequality (strict integer inequalities `e < f` normalized as `e - f <= -1`);
   - `Combine(w1, ref1, w2, ref2)` — forms a strictly positive exact linear combination `w1 * @ref1 + w2 * @ref2` followed by optional GCD-divide-and-floor integer tightening (`g · (a · x) <= b ⟹ a · x <= floor(b / g)`).
   Specifically, `DiffGraph` emits weight-1 sums around its negative cycle, `UtvpiSolver` emits doubled-graph negative-cycle sums plus GCD=2 integer floor tightenings (`2x <= 2k + 1 ⟹ x <= k`), and `AcyclicLinearSolver` records its topological elimination steps. Every emitted certificate terminates in a trivially false constant inequality (`0 <= -1`) and is independently replayed in `O(|cert|)` by `zed-verify` ([Chapter 06 §5](06-contracts-and-proofs.md#5-sealed-proof-kernel-zed-verify)) with zero dependency on `zed-domains`.

### 3.4 Nonlinear HC4 Interval Revision and Nelson–Oppen Sharing (Normative)

1. **HC4 hull consistency:** Nonlinear integer predicates (`x * x < 100`, `a * b <= 99`) undergo one upward interval evaluation pass and one downward projection pass per store round (collapsing repeated references to the same fact address `x * x` into `x^2` first, yielding exact `int[-9..=9]` for `x * x < 100`).
2. **Equality sharing:** Equalities from `shares`, linear entailment, and carrier matching populate one store-wide union-find (`O(k)` across `k` domains rather than `O(k^2)` pairwise coupling). Two equal cells meet in every domain; constants from author-defined domains propagate only to author-defined domains.

---

## 4. Two-Phase Iteration, Bourdoncle WTO Fixpoints, and Preimages

### 4.1 Deterministic Two-Phase Fixpoint (Normative)

To guarantee identical inferred domains across all conforming compilers regardless of declaration order:

1. **Phase 1 (Forward Bourdoncle WTO with Widening):**
   - Computes a weak topological ordering (WTO) of the value-dependency graph using Bourdoncle's algorithm over a deterministic DFS visit order (name → content address → structure → keypath; never source offset).
   - Evaluates forward projections recursively per WTO component, widening exclusively at component heads.
   - **Widening:** Interval endpoints move outward only to previous endpoints, syntactic program landmarks, or `±∞` (merging touching pieces; finite ascending chains with no arbitrary piece limit). Linear relations and symbolic interval bounds use Houdini-style conjunct retention (keeping the unique largest subset preserved by one body pass).
   - **Inductive contracting recurrences:** For monotone linear recurrences such as `y' = (3 * y) div 4 + x` with `y0 ∈ [a..=b]`, `x ∈ [-100..=100]`, the checker computes closed-form inductive invariants directly (hull of start domain and solved closed-form bounds `[min(a, -400)..=max(b, 397)]`), never iterating unrolled images.
2. **Phase 2 (Synchronous Narrowing & Reduction Rounds):**
   - Runs synchronous rounds over the store: every forward projection, backward projection, and cross-cell `abstract` evaluates against start-of-round state; each cell meets all incoming projections simultaneously; registered reductions fire once per round in content-address order.
   - Terminates deterministically without caps or budgets because Phase 2 only narrows against finite landmarks.

### 4.2 Backward Transfer (Preimages) and `@ensure` (Normative)

Every operator defines a relation projected forward (onto outputs) and backward (onto operands) via `preimage` (`narrow_guard`, `narrow_guards`, `guard_to_utvpi`):

- **Exact catalog:** Affine maps, Euclidean `div`/`mod` by constants (introducing auxiliary quotient/remainder variables `x = c * q + r`, `0 <= r < |c|`), monotone chains (endpoint inversion and pointwise bisection for `↑s`/`↓s` on integers), branch guard unions, bijective/injective remap inverses, `min`/`max`, and sufficient nonnegative `+`-fold bounds (`x <= floor(B / c2)`).
- **Stops:** Hashes, non-`len` string operations, and foreign calls halt backward transfer and report the stop.
- **Necessary vs. sufficient split:**
  1. **Narrowing** (`if`, `match`, `refine`) requires a *necessary* over-approximation (every value meeting the demand lies in the projection).
  2. **Preconditions** (`@ensure`, hoisted call demands) require a *sufficient* under-approximation: a backward projection becomes a precondition only after forward transfer confirms it entails the demand; otherwise the relation itself is carried as the precondition (`a + b <= 49`).
- **Six closed endings of `@ensure`:** A definition annotated `@ensure` MUST eliminate `#invalid` via: (1) store entailment, (2) compile-time partial evaluation on static inputs, (3) entailment by written parameter domains, (4) hoisting into inferred parameter signatures up to written/module boundaries, (5) absorption into a port's input parse schema, or (6) rejection naming the stopping operation. `@ensure` never inserts an implicit runtime check.

---

## 5. Pluggable Domains, `::constraints`, and the Cost Domain

### 5.1 Domains as `Facet(E, V)` Values (Normative)

Every domain is a compile-time value of the prelude structs `Lattice(E)`, `Facet(E, V)`, and `Reduction(E, R, V)`:

- `Lattice(E)` provides `le`, `join`, `top`, optional `meet` (`E | #empty`), `widen`, `narrow`, and algebraic lattice laws (`reflexive`, `antisymmetric`, `transitive`, `topAbove`, `joinAbove`, `joinLeast`, `meetGreatest`, `widenAbove`, `narrowBetween`).
- `Facet(E, V)` specifies `kind` (`#semantic | #evidence | #hint`), `lattice`, `holds` (concretization `(E, V) -> bool`, required iff `#evidence`), `transfer`, optional `abstract`, `project1`/`project2`, `shares`, `show`, `reject`, and mandatory monotonicity and soundness laws checked once at declaration by content address.
- `Reduction(E, R, V)` declares a well-typed pairwise narrowing `reduce: (E, R) -> E` over a shared carrier `V` without cyclic facet definitions or existential store reads.
- **Extension isolation:** Only prelude domains affect types or feed prelude reductions. Author-defined domains (such as a known-bits mask domain) may reject, hint, or propose proof-grade evidence facts, and never mutate prelude types or prelude equalities.

### 5.2 Introspecting Constraints (`::constraints`) (Normative)

`x::constraints` reads the checked cell of `x : V` as a `Constraints(V)` record (`subject`, `interval`, `congruence`, `values`, `length`, `floats`, `relations`, `written`) with prelude projections `::min`, `::max`, `::range`, `::residue`, `::minLen`, `::maxLen`, and algebraic methods `.meet(...)` and `.entails(...)` (`#entailed | #refuted | #unknown`).

- Lists appear in deterministic canonical order (`values` in natural order; `relations` in canonical ZIR order; `written` in source order).
- **Acyclicity of reads:** Any dependency path from `x::constraints` back into `x`'s own cell (via narrowing, demands, or hoisting) is a compile error. Reads observe the checked store prior to optimization rewrites.

### 5.3 The Cost Domain (Normative)

Work and span/depth form a hint-kind domain that **cannot reach bottom** (no `meet`; top is `#unbounded`; join is dominance over the unified ZIR normal form of `§2.4`):

- **Work:** Sums demanded nodes (sharing DAG nodes once), takes max over branches (ignoring branch size-narrowing tests), multiplies loops by trip-count normal forms, and substitutes at calls.
- **Depth:** Takes max across independent subexpressions, multiplies sequential loop iterations, and gives `log(n)` depth for associative reductions over `n` elements.
- **Recurrences:** Linear recurrences with constant coefficients and Akra–Bazzi divide-and-conquer recurrences solve to exact growth classes; irrational characteristic roots (such as `(1 + sqrt(5)) / 2` for naive `fib`) are represented as exact real algebraic atoms `realRoot([c0, c1, ...], k)`.
- `@cost(O(e))` and `@cost(atMost(e))` verify that the derived upper bound is dominated by `e`.
