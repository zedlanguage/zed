# Contracts, Proofs, Cost Bounds, and Introspection

[Zed Specification](../README.md) › [Part IV — Type System and Verification](./README.md) › Contracts, Proofs, Cost Bounds, and Introspection

**Related chapters:** [Set-Theoretic Types](./01-set-theoretic-types.md) · [Domains and Solvers](./02-domains-and-solvers.md) · [Checking and Narrowing](./03-checking-and-narrowing.md) · [Facets, Physical Units, and Security](./04-facets-units-and-security.md) · [Numerics and Approximation](./05-numerics-and-approx.md) · [Diagnostics and Repairs](./07-diagnostics-and-repairs.md) · [Generations and Recursion](../03-core-calculus-and-semantics/04-generations-and-recursion.md) · [Optimization and Certificates](../05-compilation-and-runtime/03-optimization-and-certs.md)

---

## 1. Propositions and Contracts

Zed widens its single static checking engine from type inhabitation to program-wide propositions without introducing a separate specification language. Verification serves two unified roles: assurance for authors and proof-grade licensing for compiler optimizations.

### 1.1 Law Declarations and Proposition Rules

A **proposition** is a closed boolean Zed expression universally quantified over typed binders:

<pre><code>law addComm(a: <b>int</b>, b: <b>int</b>) = a + b == b + a;

law sortIdempotent(xs: [<b>int</b>]) = xs.sort(asc x -&gt; x).sort(asc x -&gt; x) == xs.sort(asc x -&gt; x);

law noOverdraft(s: Account, t: Txn <b>where</b> t.amount &gt; 0) = (apply(s, t)
  <b>else</b> <b>#rejected</b> -&gt; s).balance
  &gt;= 0;</code></pre>

*Normative rules:*
1. **Exact `bool` body:** A law's body must have exact static type `bool`. A body carrying any unhandled failure atom (e.g., `bool | #divByZero` or `bool | #rejected`) is rejected at the law declaration; narrow a binder domain or handle the atom explicitly with `else #atom -> fallback`.
2. **Domain binders and finite existentials:** Binders accept arbitrary domain types and `where` refinements. Existential quantification is written `m.any(p)` over a finite morphism — never over an unbounded domain — so evaluation rungs can decide finite instances cleanly.
3. **Short-circuiting implication:** Implication is the prelude function `implies(a: bool, b: bool) = !a || b` (written `p.implies(q)`). Because `||` short-circuits, `q` is evaluated only where `p` holds (`false.implies(1 div 0 == 1)` evaluates to `true`).
4. **First-class declarations:** `law` declarations are content-addressed, exportable across code units, and unify all contract forms: `@associative f`, `@ensure(p)`, `@invariant(p)`, `@exhaustive`, `@measure(e)`, `@decides`, `@equivalent(...)`, and written result-type refinements are all obligations of the same record.
5. **Unproved refinements are rejected (never silently checked at runtime):** If the discharge ladder cannot prove a written refinement, signature precondition, or hoisted invariant, compilation rejects it. To perform a runtime check, the program explicitly writes `x.refine(p)` (yielding `T | #invalid`, which the caller handles with `else #invalid -> ...`; partial evaluation eliminates the runtime check whenever the constraint store proves `p`). `@ensure` forbids even a residual runtime check inside its definition.
6. **Diagnostic-only caller-site provenance (`callLocation`):** Library contract helpers, assertion wrappers, test utilities, and structured `@log` port emitters may attach caller-site span provenance via `callLocation` so failures point to the calling site rather than the internal helper body. **Normative purity invariant:** `callLocation` is strictly diagnostic metadata — it is **never** observable inside pure runtime value computations, is excluded from structural `==`, `@memoized` cache keys, and α-invariant BLAKE3 ZIR semantic hashes, and is erased completely from stripped operational binaries (`ResidualZir`).

---

## 2. Obligation Lattice and Three Build Tiers

### 2.1 The Obligation Grade Lattice

Every compiler obligation carries a grade in one total/partial lattice, queryable at compile time via `l::grade`:

```text
Axiom  >  CheckedExhaustive(domain) | Proved(certificate)  >  Bounded(instance)  >  Obligated(testId)  >  Unknown
```

- **Proof grade** means `Axiom`, `CheckedExhaustive(domain)` (exhaustive enumeration of the complete binder domain), or `Proved(certificate)` (verified certificate over an infinite domain). Only proof-grade obligations license semantic rewrites, check eliminations, or optimization transformations.
- **Orthogonal waiver (`Assumed(site)`):** Written trust (`@assume(...)`, `#assume(...)`, `@fair`, or unchecked foreign-library assertions) is recorded *beside* the obligation's achieved grade rather than competing inside the chain. An obligation licenses the union of what its grade and its waiver permit, while any refutation at any rung overrides waivers and rejects the claim.

### 2.2 Three Build Tiers (`build`, `--strict`, `--total`)

Zed has exactly three monotonic build tiers — each enforces every check of the preceding tier plus its own — and prints all diagnostics below proof grade (grade, evidence, residual, derivation, repair menu) directly as the **obligations report** (no separate audit command is needed; `obligations(unit)` exposes all obligations, including proved ones, to tooling):

| Finding / Obligation Category | `zedc build` | `zedc build --strict` | `zedc build --total` |
|---|---|---|---|
| Soundness / safety obligation (`law`, `@invariant`, `@ensure`, refinement, demanded facet) below proof grade | **Reject** | **Reject** | **Reject** |
| Refuted obligation or refuted carrier property (e.g. `@assume(@associative)` on `f64 +`) | **Reject** | **Reject** | **Reject** |
| Value hole or proof hole (`?`) | **Reject** | **Reject** | **Reject** |
| Unproven `#bug` site not eliminated by checking | Warn | **Reject** | **Reject** |
| Written trust (`@assume`, `check: #off`, `@fair`, ungranted foreign assertion) | Warn | **Reject** | **Reject** |
| Foreign assertion explicitly granted in `zed.manifest` | Note | Note | Note |
| `libzed` OS layer declarations | Silent | Silent | Silent |
| Non-isolated foreign library | Warn | **Reject** | **Reject** |
| Value without proved memory bound in terms of inputs | Warn | **Reject** | **Reject** |
| `@equivalent` switch below proof grade without `inputs:` | Warn | **Reject** | **Reject** |
| Code not proved to terminate (or wait/push/read without timeout under `#block`) | Warn | Warn | **Reject** |

*Note:* `--total` selects the static schedule by default; `preallocated` (requiring a constant peak memory bound) combines orthogonally with all three tiers.

---

## 3. Spec-Fixed Nine-Rung Discharge Ladder

Every obligation is processed by one **spec-fixed, deterministic sequence of nine rungs** with zero wall-clock budgets or heuristic timeouts. Thus the grade an obligation reaches is a pure function of source text and proof pins, identical across all conforming compilers. Any refutation terminates the ladder immediately with a concrete witness; proof grade stops rungs 1–7 (a written or pinned `Proof` is always validated at rung 8 even if an earlier rung succeeded, ensuring stale/invalid proofs are rejected).

### Rung 1: Exhaustive Evaluation & Parametric Naturality
- **Finite listed domains:** Enumerates `bool`, atom sets, literal sets, and tuples of listed domains, evaluating the proposition via partial evaluation. Any `false` or failing operation refutes with that binding as witness; all `true` yields `CheckedExhaustive(domain)`. Mixed listed + infinite binders enumerate the listed binders and forward each partially evaluated residual to rung 2.
- **Parametric naturality reduction:** For a binder built from a prenex type variable `T` (or `_`) in a fixed non-struct shape (tuple or `[T; n]` with constant `n`) where both sides only move `T` values (no type/union inspection, no `==`/order on `T`, no theory/function binder on `T`, structural equality at the result), rung 1 evaluates once at `T := int` on the **index instance** (distinct integers in every `T` slot). By parametric naturality, agreement proves `CheckedExhaustive` over all keyable types (excluding NaN-admitting floats); disagreement refutes with witness `T := int` and the index instance.

### Rung 2: Tractable Domain Reasoning, Algebraic Normal Forms & One-Unfolding Rules
Rung 2 operates strictly inside Zed's tractable polynomial core (`zed-domains` $O(n \log n)$ intervals, congruences, finite sets, WTO, sparse difference graph, UTVPI, and acyclic linear solver — see [Domains and Solvers](./02-domains-and-solvers.md)), augmented by deterministic algebraic normalizers:
1. **Sparse polynomial & bilinear premise layer:** Normalizes integer (`int`) and rational (`rat`) comparisons into sparse polynomials over $\mathbb{Z}$ or $\mathbb{Q}$. Substitutes known residue premises `x mod m == r` (`x = m*q + r`) and `div`/`mod` definitions `a == n*q + r` ($`0 \le r \lt |n|`$ when $n \neq 0$; `mod` requires $`n \ge 1`$). Multiplies factor linear premises $p \ge 0, q \ge 0 \implies p\cdot q \ge 0$ once for degree-2 product atoms (settling symbolic stride bounds like `y * w + x < h * w` from `0 <= y < h, 0 <= x < w`). Bounds `bitAnd(a, b)` via sound two's-complement inequalities.
2. **Factor-preserving check & anti-blowup bound `W`:** Before expanding products/powers, structurally compares canonical factorizations (proving `(1 + x)^4096 == (1 + x)^2048 * (1 + x)^2048` without expanding). Before any polynomial expansion, predicts work from term counts and coefficient widths; if predicted work exceeds the deterministic cost-model bound `W`, refuses structurally (*"Expansion too costly"*) with explicit proof-step repairs.
3. **Falling-factorial Stirling residue test:** Decides universal integer congruences `p mod m == c` (positive literal `m`) by rewriting $p - c$ into falling factorials $`\sum_\kappa c_\kappa \prod_i x_i^{(\kappa_i)}`$ using Stirling numbers of the second kind: $m \mid (p - c)$ everywhere iff $`m \mid c_\kappa \prod_i \kappa_i!`$ for every $\kappa$. Proves `(x^3 - x) mod 6 == 0` and `(x mod 2 == 1).implies((x * x) mod 8 == 1)`; refutations produce a concrete witness in the box $0..\!=\kappa$.
4. **Canonical operator normal forms:** Decides associativity, commutativity, idempotence, and identity on:
   - `int` `+` distributed over `min`/`max` (lattice normal form);
   - unit tropical forms (`+`, constants, single `min` or `max` with 0/1 coefficients);
   - chain-lattice forms (`min`/`max`/literals over box corners);
   - modular polynomial forms `p mod m` via the falling-factorial test;
   - `bool` ANF over $\mathrm{GF}(2)$ and fixed-width bit-word ANF (`bitAnd`/`bitOr`/`bitXor`/`bitNot`);
   - `int[1..]` multiplicative `gcd`/`lcm`/`*` via coprime-base exponent tropical forms;
   - finite set union/intersection/difference via column bit forms.
5. **Rational and algebraic premise recognizers:** Over `rat` (and `int` where sound), linear premises are closed by tractable equality substitution, doubled-graph UTVPI shortest paths (tight zero-cycles yielding implicit equalities), and acyclic linear propagation. Specialized structural recognizers handle univariate root pinning (Hensel lifting), monomial-factor splitting, exact polynomial divisibility, Sturm/difference monotone-key injectivity, single-variable linear elimination, two-consecutive-degree homogeneous curves, unimodular binomials, and diagonal/Legendre–Simon conics (factoring integers $`\lt 2^{128}`$ deterministically with Miller–Rabin bases $2..37$ below $2^{64}$ and Pratt primality certificates in $[2^{64}, 2^{128})$; numbers $\ge 2^{128}$ are never factored automatically and refuse structurally, offering a `Proof` carrying Pratt certificates).
6. **Structural refusal & Hilbert's 10th boundary:** Any remaining nonlinear Diophantine/rational premise, multi-variable non-tractable linear system outside the $O(n \log n)$ relational core, or unbounded existential falls into an undecidable or super-polynomial class (Hilbert's 10th problem over $\mathbb{Z}$ or $\mathbb{Q}$, or super-polynomial quantifier elimination). Rung 2 tests deterministic sample points satisfying linear premises for immediate refutation, and otherwise issues a **deterministic structural refusal** naming the premise class — delegating heavy proof search strictly to opt-in rung-8 tactics producing pinned certificates.
7. **Visited-set call unfolding & arms-as-rules:** Unfolds each call once along any call path (never unfolding a recursive call to a group already on the path; never executing program code on literal arguments so non-terminating calls like `spin(0)` or huge calls like `ack(4, 2)` never hang the build). Structurally descending `match` functions rewrite call atoms by disjoint ordered arm sets $`S_i \setminus \bigcup_{j \lt i} S_j`$ when premises decide all prior arms false and arm $i$ true, capped at one rewrite key per `(function, term node)` pair ($`O(F \cdot s \log s)`$).
8. **One round of proved-law instantiation:** Instantiates every proved implication and equation law in scope once against existing subterms of the obligation and premises (never chaining further automatically).

### Rung 3: Weakly Term-Acyclic E-Graph Normalization
Saturates the residual in the optimizer's e-graph under the kernel law catalog and all **already proved** laws in scope whose rewrite direction is non-growing and whose combined rule set passes a static **weak term-acyclicity** check guaranteeing termination without step limits. Associative-commutative operators use canonical sorted multiset nodes rather than cyclic AC rewrite rules. Merging the residual's e-class with `true` yields `Proved` with the e-graph merge explanation as its certificate.

### Rung 4: Induction Read Off the Definition
Automatic one-level induction with hypothesis `ih`, tried in canonical binder/call order (linear in binder/call count):
1. **Structural induction** on recursive union binders (plus fold-uniqueness checks for equations of two `.fold`s).
2. **Fixpoint induction (Park's rule)** on `fix` loops: property holds at $\bot$ and is preserved by the step; combined with the exit fact `step(R) == R` proving closure of the least fixed point.
3. **Loop induction (Hoare's rule):** Verifies `@invariant(p)` on initializers and across the step (`(p(s) && guard(s)).implies(p(step(s)))` for `while`; `p(s).implies(p(step(s)))` for `until`). A law on a loop's final value automatically receives all proved loop invariants plus the exit condition (negated `while` guard, active `until` guard, or `break;` path predicates; triangular affine loop updates also solve directly as closed-form recurrences at rung 2).
4. **Functional induction along a recursive call:** For any call `f(...)` with proof-grade descent whose changing arguments are distinct binders, generates one case per result-producing branch of `f` with recursive-call hypotheses `ih` (covering mutual groups sharing one descent measure, e.g. `even`/`odd`, and indexed definitions `c[i]` whose reads descend in `zed-domains`).
5. **Automatic monoid accumulator generalization:** For a tail-recursive function returning an accumulator combined by a proved monoid, automatically proves the accumulator shift law `sumAcc(l, a) == a + sumAcc(l, 0)`.

### Rung 5: Decision-List Selection and Non-Explosive Case Split
- **Ordered decision-list bypass ($`O(n \log n)`$):** A pure selection operator over linear keys, boolean fields, and one-sided linear tests compiles to an ordered decision diagram; when it forms a decision list, associativity/commutativity/idempotence/identity are decided directly in $O(n \log n)$ without case splitting.
- **Non-explosive conditional splitting:** Splits union binders, `match` expressions, `if` conditionals (splitting loose failure atoms on conditions first), and collection/function extensionality (`f == g` → `f::domain == g::domain` and `f[k] == g[k]`). Before splitting, asks rung 2 using lattice joins of branch arms; splits only on the earliest condition whose join lost needed precision. Independent conjuncts split additively rather than multiplicatively. To prevent exponential path blowup (coNP-hard in general), any split leaving **both** halves open stops further automatic splitting on that part, reporting remaining subgoals for explicit `#cases` at rung 8.

### Rung 6: Bounded Model Checking
Runs only when the **source explicitly writes finite bounds** (never an implicit constant cutoff, preserving threshold-free semantics). Enumerates all bindings (or index instances for parametric shapes) up to those bounds via rung 1. Any failure is a genuine refutation with trace; success yields `Bounded(instance)` (below proof grade, licensing nothing) — or `CheckedExhaustive(domain)` if the written bounds cover the entire domain.

### Rung 7: Deterministic Property Testing
Generates deterministic tests seeded exclusively by the law's content address (recording `Obligated(testId)` and case count; below proof grade). Parametric binders sample index instances per shape. Failing witnesses shrink deterministically in $O(n \log n)$ total work: integers halve distance toward `0`, collections halve by dropping second half then first half (never quadratic single-element deletion).

### Rung 8: Checked `Proof` Certificates and LCF Tactics
Validates a written `proof { ... }` block or a pinned certificate through the independent proof kernel (`zed-verify`, §5), yielding `Proved(certificate)`. External solvers and super-polynomial decision procedures (e.g., full Omega/Presburger projection, nonlinear algebra, SMT) may run solely as tool-side certificate generators feeding rung 8.

### Rung 9: Waivers (`@assume`)
Records `Assumed(site)` beside the highest grade achieved by rungs 1–8. A waiver on an already proved obligation emits an *"Unneeded waiver"* note; a waiver on a statically refuted obligation is a build error.

---

## 4. `Proof` Values, LCF Tactics, Proof Pins, and Holes

### 4.1 The Ten `Proof` Constructors

Proofs are erased compile-time values of the prelude union `Proof`, checked rule-by-rule by `zed-verify` following the LCF discipline (a bug in any tactic can never forge a `Proof`):

<pre><code><i>// Proof variants (rungs 1..=9): #eval (rung 1 enum), #domain (rung 2 Farkas/Chvátal),</i>
<i>// #rewrite (equational step), #chain (transitivity), #cases (exhaustive split), #induction</i>
<i>// (`ih` in `step`), #use (proved law), #implies (assume hypothesis), #reflect (verified</i>
<i>// reflection), #assume (rung 9 waiver).</i>
<b>type</b> Proof = <b>#eval</b>
  | <b>#domain</b>(cert: LinearCert)
  | <b>#rewrite</b>(rule: LawId, at: Path, bindings: Bindings)
  | <b>#chain</b>(steps: [Proof], claims: [Zir])
  | <b>#cases</b>(on: Zir, arms: Member -&gt; Proof)
  | <b>#induction</b>(on: Binder, base: Proof, step: Proof)
  | <b>#use</b>(rule: LawId, args: [Zir])
  | <b>#implies</b>(<b>assume</b>: Zir, <b>then</b>: Proof)
  | <b>#reflect</b>(sound: LawId)
  | <b>#assume</b>(why: <b>Utf8String</b>);</code></pre>

`#domain(cert: LinearCert)` carries the compact 3-opcode Farkas / Gomory–Chvátal linear contradiction witness (`Premise(id)`, `NegatedGoal`, `Combine(w1, ref1, w2, ref2)` with exact positive weights and GCD-divide-and-floor tightening, plus exact congruence witnesses) produced by `zed-domains` ([Chapter 02 §3.3](./02-domains-and-solvers.md#33-sparse-relational-solvers-crateszed-domains-normative)).

### 4.2 Standard LCF Tactics and Proof by Reflection

Tactics are ordinary compile-time Zed functions returning `Proof` (subject to the algebraic totality and compile-time-stage rules of [Facets §2.2](./04-facets-units-and-security.md#22-core-prelude-structs)):
- `using(l1, l2, ...)`: deterministic forward-chaining over subterms of the goal and initial hypotheses, returning a `#chain` of `#use` steps.
- `byInduction(x)`, `byStrongInduction(n)` (inducting over `(lo..=n).all(j -> P(j))` and concluding via `allElim`), `byCollectionInduction(s)` (base empty collection, step single appended/inserted entry), `bySimp(laws)`, `byCases(x)`.
- Prelude quantifier lemmas: `anyIntro`, `anyElim`, `allElim`, and `allIntro` (`law allIntro(m: _ -> V, p: (V) -> bool where m.map(p) == m.map(v -> true)) = m.all(p)`).
- **Proof by reflection (`#reflect(sound: LawId)`):** Reifies an obligation into a `Formula` via `::zir`, verifies canonically that `eval(f, env)` equals the obligation body, confirms `sound: decide(f).implies(eval(f, env))` is at proof grade, and evaluates `decide(f) == true` via the kernel evaluator to produce `Proved(#reflect)`.

### 4.3 Canonical `zed.proof` Artifacts, `--replay-only`, and Interface-Pinned Reuse

**Normative:** Proof **search** and proof **checking** are strictly separated across package boundaries:

1. **Canonical `zed.proof` file and `zed.pins` entry:** Non-trivial certificates discovered by tactics, e-graph rewrite search, Farkas/Chvátal linear refutation, or `FPTaylor` error-bound verification are serialized into a deterministic, canonically sorted, BLAKE3-addressed `zed.proof` artifact committed beside `zed.manifest` and pinned independently as `proof <blake3> <pkg>` in `zed.pins`. Subject digests and content-addressed judgment witness blocks are decoupled so untouched obligations survive unrelated edits cleanly. Routine core domain checks that discharge instantaneously without search are **never** written to `zed.proof`.
2. **Mandatory `--replay-only` dependency verification:** Editable workspace units may run proof search explicitly via `zedc proof update` (with `zedc proof check` and `zedc proof inspect` for verification and auditing). Every **imported dependency** — and any workspace build invoked with `--replay-only` (`zedc check --replay-only`, `zedc build --replay-only`, `zedc test --replay-only`) — **MUST** verify strictly via cold-cache `zed-verify` replay with tactic search and e-graph search disabled. A missing, stale, or invalid witness under `--replay-only` is a hard compile error.
3. **Cache keys and interface-pinned provider reuse:** Every cached verification verdict is keyed by:
   - the obligation's canonical normal form hash,
   - the proof kernel version, and
   - the content addresses of every `@decides` procedure and referenced **interface/theory signature** — **never** the content address of a bound provider implementation. Consequently, swapping a verified provider model (for example, `LinearMap` ↔ `PamMap` implementing the same `OrderedMap` theory) reuses every caller's proofs in `zed.proof` without re-checking callers.
4. **No hardcoded library predicates:** Library-specific proof predicates and domain theories **MUST NOT** be hardcoded into `zed-check`, `zed-domains`, or `zed-verify`; custom library automation belongs exclusively in user-level Zed via `#reflect` and `@decides`.

### 4.4 Value Holes and Proof Holes (`?`)

`?` is a nameless hole (distinct from optional join syntax `?b` in `a && ?b`; multiple holes are distinguished by line and column) rejected by every build so incomplete code never runs, while checking continues around it:
- **Value hole:** Infers the expected type from context, prints it in canonical surface syntax, and lists in-scope bindings whose type is a subtype of the expected type (nearest scope first, indexed by leading type constructor). Counts as a read of in-scope bindings so unused-variable warnings do not fire beside it.
- **Proof hole / failed `#chain` link:** Prints all active hypotheses and the current goal in surface syntax, plus candidate `#use` invocations from proved laws matching the goal's leading symbol (indexed via a discrimination tree, each pre-verified by the proof kernel before being listed).

---

## 5. Sealed Proof Kernel (`zed-verify`)

To guarantee that no bug in type inference, domain propagation, or optimization can validate its own unsoundness, the independent proof verifier lives in crate [`zed-verify`](../../crates/zed-verify/src/lib.rs) (Layer 3):

1. **Strict Cargo isolation (normative):** `zed-verify` sits at Layer 3 and depends **solely** on Layer 0/1 workspace primitives (`zed-ds`, `zed-hash`, `zed-intern`, `zed-num`, `zed-span`, and `zed-zir`, plus `num-bigint` and `thiserror`) — **never** on `zed-kernel`, `zed-domains`, `zed-check`, `zed-opt`, `zed-stage`, or `zed-codegen`.
2. **Core certificate verification:** `zed-verify` exposes `Grade` (`Assumed < Checked < Proved < Axiom`), `VerifyError` (`InvalidZir`, `InitialHashMismatch`, `FinalHashMismatch`, `BrokenChain`), and `verify_hash_chain(before, after, steps)`, validating structural integrity of both ZIR graphs and verifying every step in a contiguous BLAKE3 content-address certificate chain.
3. **Full verification responsibilities:**
   - **3-opcode Farkas / Gomory–Chvátal linear replay:** Independently replays `LinearCert` contradiction witnesses (`Premise`, `NegatedGoal`, `Combine` with positive exact weights + GCD-divide-and-floor tightening) in `O(|cert|)` with zero dependency on `zed-domains`.
   - **ZIR-to-ZIR optimizer rewrites:** Independently re-checks every e-graph rewrite chain and fusion step emitted by `zed-opt` ([Optimization and Certificates](../05-compilation-and-runtime/03-optimization-and-certs.md)).
   - **Memory and `@cryptosafe` plans:** Verifies ownership/borrowing/restitution/residual-shell/reuse safety invariants and constant-time preservation/wiping obligations.
   - **User `Proof` terms:** Executes the 10-constructor checking rules of §4.1 and Pratt primality certificates, including `--replay-only` checking of canonical `zed.proof` artifacts.
   - **Numerical error-bound certificates:** Verifies `FPTaylor`/symbolic Taylor first-order error bounds (`jvp`/`vjp` sensitivities + interval enclosures) for `@approx(...)` and `Fixed(m, n)` auto-integerization ([Numerics and Approximation §4.3](./05-numerics-and-approx.md#43-static-symbolic-taylor-error-verification-zed-verify)), issuing concrete worst-case witness points on refusal.
   - **Exact finite bilinear-contraction certificates (`BilinearCert`):** Independently replays sparse exact-integer factorizations $`D \cdot T_{ijk} = \sum_{r=1}^{R} U_{ir} V_{jr} W_{kr}`$ ($`D \in \mathbb{Z}_{\gt 0}`$, `D == 1` valid over every commutative ring) over `zed_num::Int` in $O(|\text{cert}|)$ time with zero dependency on `zed-opt` or `zed-domains`. Non-constructive asymptotic-spectrum arguments, border-rank / $\varepsilon \to 0$ degenerations, and compile-time tensor-rank search are explicitly excluded from `zed-verify`; library-specific structured transforms (e.g., FFT butterflies) belong in user `#reflect` / `@decides` proofs per §4.3 item 4.
4. **Continuous Lean 4 Formal Audit (normative):** The core certificate replay theorems in `verify/lean/ZedVerify.lean` (`1,327` zero-trust theorems (through Wave 13; `verify/lean/baseline.lock` tracks the live merged baseline) — including Farkas / Gomory–Chvátal linear replay, `verifyTraceOrderCert`, `verifyBilinearCert`, `verifyProofArtifact` container/interface-pinned reuse invariants, Scope Graph & Per-Symbol Cutoff, `DbspBilinear`, `MOpLayer` + `@cryptosafe` DOIT/DIT/`Zkt` trace-obliviousness + `unmodeledStep`, `SingleElseSemantics`, `Float15Overflow`, `x64_full`/`arm64_full` encoder/displacement, bounds-guard, pow2-rem, `RFLAGS`/`NZCV` `CMOV`/`CCMP` laws, `OutcomeDisjointRestitution`, `SmallBytesRegPack`, `StrictIeeeUnroll4`, `FlatSlabBorrowedRetain`, `AdStrictIeeeCse`, `BiMapInvolutionSubtype`, `HwFloorCeilTrunc`, `NestedRecordThetaSroa`, `InlineSmallStrSliceSplit`, `LemireFastModCmov`, `MlirRuntimeBoundsCap`, `UnionReuseOwnedPromotion`, `HeartbeatDequeWavefront`, `IntDomainHullSpanUnion`, `DbspEmptyDeltaMonotonic`, `LineIndexBimapSoundness`, `MutMethodForm23Bisim`, `CrossFnStreamFusion`, `TwoAxisSpecSoundness`, `StdlibPushdownEquiv`, `SwarTextScanSoundness`, `Slicing8Crc32Deflate`, `RecordWithSroaBisim`, `Stage1ConcatLinear`, `CodecGrammarZeroAlloc`, `SelfhostFixpointWheeler`, `InnerLicmAffineIvSr`, `CryptosafeHoistSwarAscii`, `StrSplitJoinStreaming`, `Unroll4TailPerceusRc`, `StaticStrEqRodata`, and `BytesConcatPerceusGrowth`) are formally verified in Lean 4 (`v4.36.0`) under `lean --trust=0 -DwarningAsError=true` prohibiting `sorry` or unreviewed axioms (while `verify_hash_chain`, the 10-constructor `Proof` rules, and `FPTaylor` interval-bound checks are verified in Rust `crates/zed-verify`).

---

## 6. Cost Bounds (`@cost`) and Equivalent-Algorithm Switches (`@equivalent`)

### 6.1 Complexity as a Derived Facet and Checked Claim

Every function automatically derives four `#hint` facets from the symbolic cost model over its parameter sizes (`xs::len`, `xs::card`, integer parameters, tensor shape variables):
- `f::cost` and `f::depth`: asymptotic work and critical-path depth (constants and dominated terms dropped), returned as functions over `f`'s parameters (or `#unbounded`).
- `f::costWithMultipliers` and `f::depthWithMultipliers`: exact operation counts of the cost model with constant factors and lower-order terms preserved.

*Normative claim rules:*
- `@cost(O(e))`, `@cost(o(e))`, `@cost(atMost(e))`, and depth variants `@cost(depth: O(e))`, `@cost(depth: atMost(e))` assert upper bounds checked against the derived cost (`with cost(...)` is the identical `with` spelling).
- Bare `@cost(e)` is refused (repair: `@cost(O(e))`). Lower bounds `Omega(e)` and `Theta(e)` are refused (repair: `O(e)`) because the analyzer derives sound upper bounds only. `@cost(#unbounded)` is refused.
- Cost expressions count abstract cost-model operations, never wall-clock time; writing time units (e.g., `@cost(atMost(5 with units("ms")))`) is rejected with `@timeout(5 with units("ms"))` as repair.
- Block syntax names derived graph/struct sizes cleanly: `@cost({ n = g.nodes::card; m = g.edges::card; O((n + m) * log(n)) })`.
- `atMost(e)` checks $e - \text{derivedCount} \ge 0$ monomial-by-monomial or via `zed-domains` (allowing fast paths that do less work).
- **Unit-level mandate (`@cost(#required);`):** Placing `@cost(#required);` at the top of a code unit requires an explicit checked `@cost` on every named function in that unit (including `main`), rejects `#unbounded`, and requires an explicit `reason: "..."` argument whenever any monomial exceeds $O(n \log n)$ (degree $`\gt 1`$ or degree $1$ with $\log^k(n)$ for $`k \gt 1`$ when all size variables collapse to $`n`$). Every unit of the self-hosted compiler begins with `@cost(#required);`.

### 6.2 `@equivalent` Algorithm Switches

`@equivalent(inputs: gen, cases: [...])` guards two forms of semantically identical algorithm dispatch:

1. **Size-threshold switches:** `@equivalent(inputs: gen, cases: [...]) if s < t { f(x) } else { g(x) }` declares a size-threshold switch between two distinct named functions `f` and `g` taking identical arguments `x` (each carrying `@cost`), where `s` is a size variable of `x` and `t` is a compile-time integer constant $\ge 1$.
2. **Active-intrinsic / runtime-feature switches:** `@equivalent(inputs: gen, cases: [...]) if target::has_intrinsic("<id>") { fast_wrapper(x) } else { fallback_wrapper(x) }` (or `match` / boolean combinations over `target::has_intrinsic(...)` and `target::intrinsics`) lets library wrapper code and compiler auto-vectorization select completely different non-intrinsic setup, tiling, unrolling, or SIMD wrapper code around active hardware intrinsics ([Code Generation and Targets §5b.5](../05-compilation-and-runtime/04-codegen-and-targets.md#5b5-stage-time--auto-vectorization-reasoning-over-active-intrinsics-targethas_intrinsic)). Querying `target::has_intrinsic(...)` outside `@equivalent` is rejected (`E_TARGET_QUERY_REQUIRES_EQUIVALENT`). In single-target builds `zed-stage` prunes inactive arms via `GuardSelect` before auto-vectorization; in `--cpu-tiers` multi-target builds `zed-stage` + `zed-opt` specialize and auto-vectorize each CPU tier independently behind a single startup-resolved feature dispatch slot.

Shared normative verification rules for both forms:
- Claims the semantic equivalence law `f(x) == g(x)` (floats compared bit-for-bit, or within an explicit `@approx` bound) over the full parameter domain; derived cost is the maximum of the arms' costs.
- For size-threshold switches, if the discharge ladder reaches proof grade, `inputs:` is unnecessary and the optimizer may retune `t` per target via a **measured pin** (the sole place measured crossover timing is permitted, because equivalence is proved).
- Below proof grade, the compiler leaves `t` untouched, emits a warning in `zedc build` if `inputs:` is omitted, and rejects missing `inputs:` under `--strict` or `@cost(#required);`.
- `zedc test` runs all arms on all explicit `cases:` and on `gen(n)` (for size switches: $n \in 0..=2t$ plus $4t$ and $8t$; for active-intrinsic switches: across every compiled CPU tier via `CpuFeatureOverride` against `zed-kernel`), blaming the switch with the first disagreeing input and both outputs. Timed `zedc test` benchmarks $t/8$ through $8t$ (doubling) and warns if a size-threshold switch's measured crossover falls outside $[t/2, 2t]$.

---

## 7. State Machines and Model Checking (TLA+ Correspondence)

A Zed generation loop is directly a state machine (`initial` = `Init`, primed step = `Next`, `::frames` = execution behavior):

| TLA+ Concept | Zed Construct & Discharge Rule |
|---|---|
| State invariant (`□P`) | `@invariant(p)` on loop updates → `(0..<run::len).all(t -> p(run::frames[t]))`, discharged by rung 4 loop induction; unreachable failing states are printed to guide invariant strengthening |
| Nondeterminism (`A ∨ B`) | Explicit choice binder `step(s, c: Choice)` (Zed has zero hidden nondeterminism; port arrival order is an explicit value) |
| Explicit-state model checking (TLC) | Ordinary monotone `fix` loop `seen' = seen.union(seen.flatMap(s -> choices.map(c -> step(s, c))).image)` + `seen.all(safe)`, evaluated at compile time by rung 1 (or rung 6 with explicit depth bound); symmetry/partial-order reductions require proved commutativity laws |
| Counterexample traces | First-class Zed history value `(state, choice)` extracted from fixpoint provenance, printed in canonical value syntax and replayable in the time-travel debugger; cross-checked in both interpreter and native build |
| Refinement mapping | Ordinary `law refines(s: ImplState, c: ImplChoice) = abs(stepI(s, c)) == stepS(abs(s), choiceOf(c)) \|\| abs(stepI(s, c)) == abs(s)` (allowing stuttering) |
| Liveness | Bounded (`<= k` steps, rung 1/6) or measured via strictly decreasing `@measure` ranking function. Unbounded fairness (`WF ⇒ ◇P`) is **not expressible**; environment fairness requires explicit waiver `with assume(@fair)` (`Assumed(site)`) |

---

## 8. Compile-Time Introspection

Programs inspect type structure, constraint cells, and canonical ZIR graphs uniformly via `::`. Every introspective read evaluates at compile time and returns ordinary prelude data types.

*Normative scope:* Zed exposes **only** resolved, hash-consed `::zir` (and compile-time-stage `::residual`) for program metaprogramming — raw token-level parse trees and formatting trivia remain internal to compiler diagnostics and the formatter ([Diagnostics and Repairs](./07-diagnostics-and-repairs.md)).

### 8.1 Introspective `::` Reads

| Read | Operand | Result Value | Stage / Semantic Status |
|---|---|---|---|
| `T::shape`, `x::shape` | Type or expression (`x` not evaluated) | `Shape` (one unfolded layer after set-theoretic normalization) | Semantic (fixed by source) |
| `T::fields` | Struct or interface type | Morphism from field keys to `Field` in declaration order | Semantic |
| `T::members` | Union type | `int[0..<n] -> Type` in declaration order | Semantic |
| `T::values` | Type-enumerable type (`bool`, int range, finite literal/atom set, compounds) | Self-map `T -> T` in `T`'s order | Semantic |
| `T::name`, `f::name` | Named type or declaration | Declared `Utf8String` | Semantic |
| `T::names`, `x::names` | Type or expression | Tuple of level-name strings outermost first + leaf (`"_"` if unnamed) | Semantic |
| `f::shape` | Declared function | `#function(params:, result:)` | Semantic |
| `f::zir`, `((...) -> ...)::zir` | Declared name or literal lambda | Canonical hash-consed `Zir` DAG before optimization/PE | Semantic (except hint-kind binder names & `address`) |
| `f::residual`, `((...) -> ...)::residual` | Declared function or literal lambda | Post-specialization residual `Zir` DAG | Compile-time stage (`#hint` ceiling) |
| `x::constraints`, `T::constraints` | Expression or type | `Constraints` cell (plus shorthands `::min`, `::max`, `::range`, `::residue`, `::minLen`, `::maxLen`) | Semantic on prelude domains; compile-time stage on user domains |

*Normative declaration restriction:* `f::zir`, `f::residual`, and `f::shape` require either a resolved declaration name or a literal lambda written directly as the operand (`(() -> f(3))::zir`), never a local variable bound to a function value — preserving extensional substitution of equal functions. Reading through a `Ref` inside a `Zir` graph is allowed because `Ref` identifies a declaration.

### 8.2 `Shape` and Hash-Consed `Zir` DAG API

<pre><code><b>type</b> Shape = <b>#scalar</b>(name: <b>Utf8String</b>, constraints: Constraints(_))
  | <b>#string</b>(name: <b>Utf8String</b>, syntax: Grammar | <b>#none</b>, constraints: Constraints(_))
  | <b>#atom</b>(name: <b>Utf8String</b>, payload: Type | <b>#none</b>)
  | <b>#struct</b>(name: <b>Utf8String</b> | <b>#none</b>, fields: [Field], syntax: Grammar | <b>#none</b>)
  | <b>#interface</b>(name: <b>Utf8String</b>, fields: [Field])
  | <b>#tuple</b>(items: [Type])
  | <b>#union</b>(name: <b>Utf8String</b> | <b>#none</b>, members: [Type])
  | <b>#morphism</b>(<b>guarantee</b>: Type, permission: Type, value: Type)
  | <b>#function</b>(params: [Param], result: Type)
  | <b>#refined</b>(base: Type, predicate: Zir)
  | <b>#negation</b>(of: Type)
  | <b>#intersection</b>(parts: [Type]);

<b>struct</b> Field {
  key: _,
  name: <b>Utf8String</b>,
  valueType: Type,
  default: Zir | <b>#none</b>,
  facets: [Zir],
}

<i>// Note: `#positional` in `Param.kind` distinguishes unnamed arrow parameter slots from</i>
<i>// named slots (distinct from the retired `positional` declaration keyword).</i>
<b>struct</b> Param {
  name: <b>Utf8String</b> | <b>#none</b>,
  kind: <b>#positional</b> | <b>#named</b>,
  valueType: Type,
  default: Zir | <b>#none</b>,
}</code></pre>

Every `Zir` node is hash-consed by canonical content address (`==` on `Zir` is $O(1)$ canonical identity). All `Zir` operations respect Zed's $O(n \log n)$ complexity ceiling:

| Operation | Result | Complexity |
|---|---|---|
| `kind(x)` | `ZirKind` (generators, ops, regions, constants, region args, `#reference(arrows: [Ref])`) | $O(1)$ |
| `operands(x)` | Shared list of input nodes and region roots | $O(1)$ |
| `uses(g, x)` | Nodes in `g` referencing `x`, in `reachable(g)` order | $O(k)$ after lazy $O(n + e)$ build |
| `address(x)` | 64-hex-digit canonical BLAKE3 address (compile-time stage only) | $O(1)$ |
| `valueType(x)` | Static `Type` of node `x` | $O(1)$ |
| `constraints(x)` | Constraint-store cell `Constraints` of `x` | On-demand |
| `reachable(g)` | Topological post-order DFS of all reachable nodes (shared nodes visited once) | $O(n + e)$ |
| `node(k, xs)` | Hash-consed valid `Zir` node or `#invalid(why: Utf8String)` (structural equality verified before reuse) | $O(k + \log n)$ |

**Binder hygiene & declaration references:** Local binders in `Zir` are addressed positionally; written local names are `#hint` facets that runtime values cannot observe, guaranteeing hygienic code generation with `compile`. Interface names (declaration names, struct fields, named parameters, atoms) are semantic. Calls to declared functions appear as `#reference(arrows: [Ref])` where each `Ref` exposes `name`, `shape`, and `zir` (`#notReadable` for `local` declarations in other units or bodyless `@foreign` signatures), deterministically ordered by `(qualified unit name, declaration name, written position)` — never by content address — so recursive graph traversals terminate over the finite declaration set.

### 8.3 Monomorphic Typing of Introspective Generics

A generic function reading `T::shape` or `T::fields` is typed after `mix` evaluates the read per instantiation (e.g., generic JSON `encode`/`decode`), subject to **three normative rules** ensuring separate compilation and finite instantiation:
1. **Explicit signature:** Callers type-check against the written signature.
2. **Per-instance error reporting:** An arm that fails to type for a specific instantiation `T` is reported as a library error at the instantiating call site, naming `T` and the failing arm.
3. **Finite subterm instantiation:** An introspective generic function may recursively call an introspective generic function **only** at `T` or at a type strictly reachable in the regular unfolding of `T` (field, union member, payload, item, key, value, parameter, or result type). Constructing larger types recursively (such as calling itself at `(T, T)`) is rejected at compile time.

*(Because introspective generics inspect `T`, parametric naturality does not apply to them.)*

---

## 9. Explicit Non-Goals and Decidability Boundaries

To preserve predictable, budget-free compilation:
- **No dependent `Π` types or quantification over types/propositions:** Binders range strictly over value domains (including function values).
- **No unbounded existentials:** `∃ n.` is written as an explicit witness function or finite `m.any(p)`.
- **No proof-relevant extraction:** All `Proof` values erase completely before code generation.
- **No mandatory proofs for ordinary types:** Type checking never requires writing a `proof { ... }` block; whenever domain checking cannot discharge a refinement, the repair menu always offers an explicit runtime guard or `.refine(p)` alongside proof options.

---

## 10. Conceptual Stratum and Crate Mapping

| Feature Area | Conceptual Stratum | Primary Workspace Crates |
|---|---|---|
| Core `Grade`, `VerifyError`, `verify_hash_chain` (isolated proof kernel) | Core Kernel & Verification | `zed-verify`, `zed-hash`, `zed-zir` |
| `::shape`, `::fields`, `::members`, `::values`, `::zir`, `::constraints`, finite-instantiation generics | Opt-In Introspection & Universal PE (`mix`) | `zed-types`, `zed-check`, `zed-stage`, `zed-zir` |
| `law`, `@ensure`, `@invariant`, 9-rung ladder, `Proof` checking, LCF tactics, proof pins, `?` holes, `BilinearCert` & `FPTaylor` verification | Opt-In Contracts & Proofs | `zed-check`, `zed-domains`, `zed-verify` |
| `@cost` derivation/checking, `@cost(#required);`, `@equivalent` switches & measured pins | Opt-In Cost Bounds & Staging | `zed-check`, `zed-opt`, `zed-driver` |
