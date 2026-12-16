# 03 — Type Checking, Narrowing, Exhaustiveness, Overloads, and Units

[Part IV Index](README.md) › 03 — Checking and Narrowing

This chapter specifies Zed's bidirectional type-resolution algorithm, occurrence narrowing, failure-atom bubbling (including unified tag-level struct constructor bubbling), `match` exhaustiveness and `PatGuardPlan` runtime distinguishability, UFCS/infix precedence and overload coherence, compilation units/grants/`@hash` pinning, equality/order rules, and the check-in-Zed execution architecture.

---

## 1. Bidirectional Type Resolution

Zed rejects global Hindley–Milner unification (principal types do not survive set-theoretic unions, literal singletons, and ad-hoc overloading) in favor of **local, bidirectional, graph-driven checking** governed by six normative rules:

### 1.1 Rule 1 — Bottom-Up Synthesis over the Value Graph (Normative)

Inside an acyclic value graph, each expression node's type is synthesized bottom-up from its operands via the operator's or callee's arrow set. Control-flow cycles (recursion and loops) are region-fenced and handled by Rule 5.

### 1.2 Rule 2 — Top-Down Checking Through Ascriptions (Normative)

1. Explicit annotations (`x: T = e`, parameter/return annotations) push expected types inward into displays, lambdas, and polymorphic numeric literals ([Chapter 02 §2.2](02-domains-and-solvers.md#22-polymorphic-numeric-literals-normative)).
2. **Call-site return propagation:** Expected return types match against the callee's return type before checking arguments, fixing type variables pushed into arguments (`x: f64 = pick(c, 1, 2)` resolves both literals to `f64`). Remaining variables are fixed by non-literal arguments before literals.
3. **Struct constructor type-parameter order:** Fixed in deterministic order: (a) explicit named type arguments and expected type, (b) non-lambda field values, (c) lambda field values checked against their substituted field types.
4. **Intersection-of-arrows checking:** A lambda or definition checked against an intersection of arrows `(A1 -> R1) & ... & (Ak -> Rk)` is checked **once per arrow** (`O(k)` linear in arrows) using that arrow's parameter domain and expected result type. Always-fails checks on operations in the body are evaluated over the **union** of the arrows' domains, enabling models such as `Field.inv` (`x -> 1r / x`) without wrappers. Named functions passed to an intersection arrow type are not re-checked; their inferred signature must fit arrow by arrow under `§4.4`.

### 1.3 Rule 3 — Union Splitting, Carrier-Preserving Joins, and Uniform Block Forms (Normative)

1. `match`, `if`, `is`, and `else` split the scrutinee's type via set arithmetic per branch.
2. Control-flow joins union branch types **without implicit conversion**: `if c { 1 } else { 2.5f64 }` has type `1 | f64`, and `if c { 1 } else { 2.5 }` has type `1 | 2.5` (each unsettled literal adopts its target carrier at the use site, or defaults independently to `int` and `f64` if unconstrained).
3. Unions with loose atoms (`T | #none`) remain first-class values at every join.
4. **Uniform four-form block checking and transitive external-effect inference (all block types, including `if`/`else`, one-armed `if`, `match`, bare blocks, functions/lambdas, and `loop`/`for`):**
   - **Implicit external-effect facts (`readsExternal`, `writesExternal`):** The checker infers `(readsExternal, writesExternal)` on every expression, block, function, method, and closure via an `O(V + E)` call-graph SCC fixpoint (propagating through calls and higher-order callbacks; pure iff `!readsExternal && !writesExternal`).
   - **Single bare-expression limit (`E_MULTIPLE_BARE_EXPRESSIONS`):** A block may contain **at most one** bare (non-assignment) expression (counting the trailing expression, `return e;`, and any value-producing expression statement `e;`, excluding statement-only forms such as bindings, `_ = e;`, `initial`, `while`/`until`/`break;`, `emit`, `p <- e;`, mutating `x*.m();`, and functionally empty statement-form `if c { ... };`). Having two or more bare (non-assignment) expressions in one block is rejected with primary and secondary labels showing both bare expressions' source lines and verified repairs.
   - **Form 0 (functionally empty / effect-only block — no bare expression and zero dot-exposed `.x` bindings, including `{}` and bare-local-only blocks):** Produces no external value and **cannot be assigned** or placed in value position (`E_EMPTY_BLOCK_VALUE`). Every explicit Form 0 block MUST carry `writesExternal` (directly or transitively) OR perform an enclosing-loop/stream effect (`break;`, `emit`, `x' =`, `x*.m()`); pure or read-only (`readsExternal` without `writesExternal`) Form 0 blocks are statically rejected (`E_DEAD_EFFECTLESS_BLOCK`).
   - **Form 1 (single bare (non-assignment) expression, zero assignments):** Synthesizes/checks that bare expression's type `T` (with expected type pushed inward).
   - **Form 2 (dot-exposed bindings record block, no bare (non-assignment) expression, `>= 1` `.x = e;` bindings):** **Bare local bindings and dot-exposed `.x` bindings freely coexist.** Dot-exposed value bindings synthesize the closed structural record type `{ f1: T1, ..., fk: Tk }` in canonical field order (bare local helper bindings and `_` discards remain private and are excluded). A Form 2 block MUST sit in a bindable value-consuming context (`E_DOT_EXPOSED_UNBOUND_BLOCK`).
   - **Form 3 (`>= 1` bare local bindings or outer-loop `x' = e;` updates plus one bare (non-assignment) expression):** Valid **only** when zero dot-exposed `.x` bindings appear in the block (`local` inside blocks is retired with `E_RETIRED_LOCAL_BINDING`). Any dot-exposed `.x = e;` binding coexisting with a bare (non-assignment) expression (or `return e;`) is rejected with `E_BLOCK_BARE_WITH_EXPOSED` with primary and secondary labels pointing at both the `.x` binding and the bare expression and verified closed repairs (drop the leading `.` to keep it block-local, or drop the bare expression to yield the Form 2 record). Computed bare locals or value expressions with zero downstream consumers emit `W_UNUSED_VALUE`, and redundant explicit `x' = x;` loop self-updates emit `W_REDUNDANT_SELF_NEXT_ASSIGN` ([III.5b](../03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md)).
   - **Conditional branch shape matching, brace-less `if..then..else`, nested `if..else` collapsing, and one-armed `if`:** Expression-form `if cond then e1 else e2` obeys strict branch-form symmetry (`E_MIXED_IF_BRANCH_FORM`) and mandatory `else` (`E_IF_THEN_MISSING_ELSE`). Across `if`/`else`, nested `if..else` trees, and `match`, every reachable branch MUST agree on external block shape: Form 0 (all functionally empty — an `if` without `else` has an implicit empty `else`, forcing `then` to be functionally empty, unassignable, and side-effectful), Form 1/3 (all bare-expression yielding union `T1 | ... | Tk`), or Form 2 (all dot-exposed records with identical `.x` field sets). Mismatched shapes reject with `E_BRANCH_SHAPE_MISMATCH`; mismatched Form 2 field sets reject with `E_BRANCH_EXPOSED_MISMATCH`; valid nested Form 2 trees collapse to leaf blocks yielding the set-theoretic record union `{ a: T1, b: U1 } | { a: T2, b: U2 }`.

### 1.4 Rule 4 — Implicit Genericity, Type Variables, and Module Boundaries (Normative)

1. **One inferred signature per definition:** Unannotated functions generalize over the domains and operations actually required by their body (`head(xs) = xs[0]` infers `(int[0..<n] -> T) -> T | #outOfBounds`).
2. **Lexical type-variable rule (`[A-Z][0-9]*`):** Every identifier matching one uppercase ASCII letter followed solely by digits (`T`, `K`, `V`, `X0`, `T12`) is a type variable; no `type`, `struct`, `interface`, field, function, parameter, value, or module may take that spelling (or that spelling followed by `'`). Any other capitalized identifier MUST resolve to an in-scope type declaration (preventing silent generic creation from typos such as `Confg` for `Config`).
3. **Single-occurrence and `_` rules:** A type variable appearing only once in a written signature (and unused in the body) is rejected, offering `_`. Writing `_` in a parameter or law binder infers requirements from body uses; in a bodyless signature (`@foreign`, interface member), every type variable must occur at least twice.
4. **Struct/type parameter completeness:** Type variables inside a `struct` field must be declared on the `struct`, every declared type parameter must be used, and no field may share a name with a type parameter.
5. **Module-boundary rule:** Every exported definition must have a written signature or one inferable without inspecting call sites (zero whole-program inference). Unannotated exported constants widen singletons to their carrier (`limit = 10;` exports `limit: int`; write `limit: int[10..=10] = 10;` to export a singleton).

### 1.5 Rule 5 — Recursive and Generational Post-Fixpoint (Normative)

Recursive functions and loops iterate upward from `⊥` (seeded by `initial` sentinel values for loops) using the spec-fixed Bourdoncle WTO widening ([Chapter 02 §4.1](02-domains-and-solvers.md#41-deterministic-two-phase-fixpoint-normative)) to a sound post-fixpoint.

### 1.6 Rule 6 — Set-Theoretic Overloads and Soundness Theorem (Normative)

Overload typing, dispatch, and failure-atom lifting follow `§2.3` and `§4`.

**Soundness guarantee (Normative):** Any accepted program (free of unverified foreign ABI assertions) never incurs a runtime type error: every value produced by an operation inhabits its static type, every failure (`#notFound`, `#outOfBounds`, `#divByZero`, `#invalid`, etc.) is an explicit member of the static type, `_` is the top type (requiring narrowing via `is` before operation, never an unchecked dynamic bypass), and immutability plus semantic two-bound variance prevent covariant container holes.

---

## 2. Occurrence Narrowing and Failure-Atom Bubbling

### 2.1 Set-Theoretic Occurrence Narrowing (Normative)

1. Testing `v is T` narrows `v` to `old & T` in the true branch and `old \ T` in the false branch. Compound boolean conditions (`&&`, `||`, `!`) compose narrowing via intersection, union, and complement.
2. Comparison and arithmetic guards (`x > 0`, `i < n`, `x mod 2 == 0`, `a + b <= 49`) narrow both scalar domains and relational constraints via `preimage::narrow_guard` ([Chapter 02 §4.2](02-domains-and-solvers.md#42-backward-transfer-preimages-and-ensure-normative)).
3. **Transactional scoping (`TrialTx`):** Branch narrowing and speculative checks mutate flat `DenseMap` tables (`narrowed`, `domains`, `scope_syms`) recorded on an undo log (`begin_tx` / `rollback_tx`), achieving `O(Δ)` branch entry/exit with zero environment cloning.
4. **Bottom and unreachability:**
   - Bottom produced by narrowing tests marks a branch/arm unreachable: it contributes `never` to the join and warns when provably dead from path tests alone (independent of build options or static constants).
   - Bottom produced solely from declared constraints (types, `where` clauses, hoisted demands) is a **compile error** with deterministically minimized witnesses (ordered by content address, then source offset).

### 2.2 Explicit `else` Failure Handling (Normative)

1. Strictly one `else` clause is permitted per expression (`expr else #divByZero -> 0`, `expr else #a -> d1, #b -> d2`, or braced `expr else { #a -> d1, #b -> d2 }`; chained `else ... else ...` is rejected with `E_SYNTAX_CHAINED_ELSE`). Every handler arm explicitly names the atom tags it handles (`#tag`, `#tag(x, ...)`, `(#a | #b)`) or uses an explicit atom/value wildcard catch-all (`#_` or `_`; bare `expr else fallback` without a pattern + `->` is rejected fail-closed with `E_SYN_BARE_ELSE`).
2. Typing: `e else #a -> d` has type `(T \ (#a | #a(..))) | U`.
3. **Reachability check:** A handler arm for `#tag` is reachable iff `is_subtype(#tag, remaining_atoms)` holds (correctly recognizing `#boom` as reachable on `#_ \ #ok`); otherwise a `W_UNREACHABLE_HANDLER` warning is emitted.

### 2.3 Failure-Atom Bubbling (Calls, Nested Values, and Struct Constructors) (Normative)

1. **Top-level call and overload-alias bubbling (unified tag-level `AtomBubblePolicy`):** When a call argument (in an ordinary function call, UFCS call, or annotated overload-alias call) carries loose atoms not accepted as a whole by any applicable overload arrow, `split_arg_atoms` partitions atoms **strictly at tag granularity** (matching Clause 3 below): for each tag `t`, let `at_tag = arg_atoms & (#t | #t(..))`. Tag `t` is accepted and participates in arrow selection **iff** `at_tag <: expected_atoms`; otherwise the **entire** tag `t` passes through unchanged and unions into the call's result type (`OnlyTags(bad_tags)` for finite atom sets, or `AllExcept(allowed_tags)` when `arg_ty` carries `#_`), ensuring static types and runtime values never diverge on arbitrary payloads. Higher-order calls propagate unaccepted argument atoms at the outer call site, while atoms newly created inside the callee propagate to the callee's result.
2. **Nested value-position bubbling:** When no arrow accepts an argument as-is, unaccepted loose atoms may bubble out of **value positions** (unions, struct fields, tuple components, atom payloads, and finite families `with finite()`), merging all present failures into the call result. Bubbling is **forbidden** (compile error) for: (a) family atoms, (b) non-atom type mismatches after stripping, (c) map keys, (d) inside function values, and (e) non-`finite()` streams.
3. **Unified tag-level struct constructor bubbling (`CtorAtomBubble` / `AtomBubblePolicy`):**
   - Struct constructors share the exact same tag-level `split_arg_atoms` policy as Clause 1: for each field argument `arg_ty` against expected `field_ty` in `StructName(f: arg, ...)`, if `arg_ty <: field_ty`, no guard is needed (`AtomBubblePolicy::None`).
   - Otherwise, `split_arg_atoms` partitions atoms **strictly at tag granularity** (never splitting one tag by payload via `arena.diff`): for each tag `t`, let `at_tag = arg_atoms & (#t | #t(..))`. Tag `t` is kept inside the record field **iff** `at_tag <: expected_atoms`; otherwise the **entire** tag `t` bubbles out of the constructor.
   - For finite atom sets this yields `OnlyTags(bad_tags)`; when `arg_ty` carries `#_` (`AnyAtom`), this yields `AllExcept(allowed_tags)` where `t ∈ allowed_tags` iff `#t | #t(..) <: expected_atoms` (so `struct S { x: int | #e(int[0..=5]) }` or `f(x: int | #e(1))` given `int | #e(int)` or `int | #_` bubbles `#e(3)` and `#e(9)` alike, guaranteeing static types and runtime values never diverge).
   - **Shared lowering plan:** The exact `AtomBubblePolicy` computed during checking is stored on `TypedUnit` (keyed by `(call_id, field_name)` for constructors and by `call_id` for calls) and consumed identically by:
     - **ZIR lowering:** emits `Gamma` guarded by `AtomIs` disjunctions (`OnlyTags`), `PrimOp::IsAnyAtom` (`AllExcept([])`), or `IsAnyAtom(v) && !(AtomIs(a1) || ...)` (`AllExcept(allowed)`), never using `Eq` on arbitrary/function values;
     - **Kernel oracle lowering:** emits `Term::Match(AnyAtom)` / `Term::Else` with identical tag filtering and zero sentinel values.

---

## 3. Pattern Matching, Exhaustiveness, and `PatGuardPlan`

### 3.1 Set-Theoretic Pattern Acceptance and Coverage (`MatchTracker`) (Normative)

`match` arms are evaluated top-to-bottom (first match wins). The type checker lowers each AST pattern into a syntax-independent `PatArena` (`PatNode::{Wild, Exact, StrLit, RatLit, Atom, Tuple, Record, Or, Opaque}`) in a single iterative `O(|pat|)` pass without exponential `2^k` or-pattern expansion.

`MatchTracker` tracks the uncovered residual type incrementally across arms:

1. **Fast `O(1)` / `O(log n)` specialization modes:** Scrutinees composed of flat atom unions, integer intervals, float domains, strings, or discriminated records run specialized incremental subtraction (`TrackerMode`), falling back to exact `EmptyEngine` subtraction for arbitrary nested unions, tuples, and intersections.
2. **Guarded arms (`pat where guard`):**
   - `guard` MUST typecheck as `bool` under the pattern's narrowed bindings.
   - Guard narrowing refines the arm body (`narrow_condition`).
   - A guarded arm is checked for reachability against the current residue, but **NEVER subtracts** from the uncovered residue (sound conservative handling of runtime guards).
3. **Or-patterns (`p1 | p2`):**
   - All alternatives MUST bind identical variable names with compatible types (unioning per-binder types across reachable alternatives).
   - Each alternative is checked for reachability against a pre-arm residue snapshot (`ArmResidueSnapshot`), diagnosing dead sub-alternatives inside an otherwise reachable arm.
4. **Unreachable arms:** An arm whose intersection with the current residue is empty is rejected with the exact earlier covering arm indices and spans plus a verified removal repair.
5. **Non-exhaustive matches:** After the final arm, if the uncovered residue is non-empty, `find_witnesses_with_hints` synthesizes concrete missing-value witnesses (atoms, integer boundaries, missing tuple/record combinations) and attaches verified closed repair arms (`match_repairs.rs`).

### 3.2 `PatGuardPlan` Runtime Distinguishability (Normative)

A structural pattern in a union match is accepted **only if** the runtime can soundly distinguish it from every surviving incompatible variant in the pre-arm residue without projecting missing fields or misclassifying shapes.

During checking, `check_arm_pat_soundness` validates every record, struct, tuple, and range sub-pattern against the pre-arm residue and records a **`PatGuardPlan`** on `TypedUnit` per `PatId`:

```text
PatGuardPlan {
    guard_not_atom:     bool,         // emit `!IsAnyAtom(scrut)` before testing/projecting
    active_field_order: Vec<usize>,   // discriminating non-trivial fields in dependency order
    undiscriminated:    bool,         // true when runtime cannot distinguish overlapping shapes
}
```

- **Shared lowering:** Both ZIR lowering and `KernelOracle` lowering consume `PatGuardPlan` directly, guaranteeing identical field test order and atom guards across static checking, ZIR, and execution.
- **Refusal of undiscriminated patterns:** If two surviving union variants cannot be distinguished by existing runtime checks (e.g., overlapping structural records lacking a discriminating tag/field value), checking rejects the pattern with an `undiscriminated_pat_diag` diagnostic and actionable repair rather than emitting unsound field projections.

---

## 4. UFCS, Infix Precedence, and Overload Coherence

### 4.1 UFCS and Infix Precedence Safety (Normative)

1. **Unified Function Call Syntax (UFCS):** `x.f(a: 1)` and zero-argument `x.f` resolve first to a record field `f` when `x` is a struct carrying `f`, and otherwise to in-scope functions/methods `f(x, ...)` matching `x` as the first parameter.
2. **Infix calls (`a ~op~ b`):** Desugar to `op(a, b)` (resolving through the same overload set as ordinary calls).
3. **Precedence guard:** Mixing unparenthesized `~op~` directly with arithmetic, comparison, logical, or prefix operators is rejected (`E_INFIX_PRECEDENCE`) with two verified parenthesization repairs computed by walking the adjacent operator spine (`a + b * c ~mix~ d` offers `(a + b * c) ~mix~ d` and `a + (b * c ~mix~ d)`).
   - **RHS-only negative-literal exemption:** `a ~op~ -1` is permitted (negative literal on the right-hand operand only); `-1 ~op~ 2` is rejected because prefix `-` on the LHS is ambiguous between `(-1) ~op~ 2` and `-(1 ~op~ 2)`.

### 4.2 Zero-Threshold `O(1)`/`O(log n)` Overload Dispatch (`OverloadBuckets`) (Normative)

Every overload set and UFCS candidate table (with **no minimum size threshold**) is indexed lazily by first required (non-defaulted) parameter bucket (`BucketCacheKey::{OverloadSet, UfcsName}`):

| `ParamBucket` Key | Matched Argument Shapes |
|---|---|
| `IntLit(Int)` | Exact integer singleton matching `!is_empty_int_dom && dom.contains(val)` |
| `Atom(SymId)` | Bare atom `#tag` |
| `AtomPayload(SymId)` | Payload-carrying atom `#tag(...)` |
| `TupleArity(usize)` | Fixed-arity tuple of length `k` |
| `Wide` | Defaulted `params[0]`, broad/union/record/morphism domains, or catch-all candidates |

- Dispatch probes only the argument's matching bucket plus `Wide` in `O(1)` / `O(log n)`.
- Phase 1 raw atom-accepting calls and `Resolution::Ufcs` both use the bucket index.
- On a cold no-match error, diagnostics fall back to the full candidate slice so error notes remain complete and deterministic at every overload-set size.

### 4.3 Order-Independent Overload Coherence (Normative)

Declaration order NEVER ranks overloads (within a unit or across units):

1. **Unique most-specific applicable arrow:** Two arrows of one name with equal domains are an error (`E_OVERLOAD_OVERLAP`). Two arrows whose domains overlap without inclusion are an error unless strictly more specific arrows of the same name cover the entire overlap.
2. **`O(N log N)` coherence verification (`ufcs_coherence.rs`):**
   - Candidates are grouped by **function name only** (not `(name, arity)`), catching cross-arity overlaps introduced by default parameters.
   - Disjointness checks use bucket partitioning plus an `O(N log N)` unified integer interval sweep-line (`sweep_int_pairs`), avoiding `O(N^2)` pairwise scans across large overload sets.
   - **Pass 2 reordered named parameters:** Functions sharing the same set of required parameter names in different orders (`f(a: int, b: bool)` vs. `f(b: bool, a: int)`) are checked for domain overlap at named call sites and rejected when ambiguous.
3. **Cross-unit extensibility:** Separate units may contribute disjoint arrows to one name (`show(p: Point)` vs. `show(c: Color)`). Overlapping incomparable arrows across units are rejected at the scope where both are visible, repaired by qualified calls (`shapes.show(x)`).

### 4.4 First-Class Overload Types and Function Subtyping (Normative)

1. **First-class overload narrowing (`compute_overload_set_type`):** When an overload set is used as a first-class value (`g = f`), any wider arrow whose codomain does not contain a strictly-more-specific overlapping specialization's return type has that specialization's domain subtracted (`f(int) -> int` + `f(int[1..=10]) -> Utf8String` types as `((int \ int[1..=10]) -> int) & (int[1..=10] -> Utf8String)`). Passing `f` where `int -> int` is expected is therefore rejected.
2. **Union-of-domains indirect calls (`try_union_domain_arrow_ret`):** Calling a first-class intersection arrow `g(y)` where `y` spans multiple arms (e.g., `y: int` against `((int \ int[1..=10]) -> int) & (int[1..=10] -> Utf8String)`) checks that the union of overlapping arm domains covers `y` and yields the union of their return types (`int | Utf8String`).
3. **Polynomial function subtyping (`F <: Q`):** Checking an intersection of arrows `F` against an expected arrow `Q` succeeds in linear time via (a) single-parameter union cover or (b) shared-domain codomain intersection (`((int) -> Utf8String | #a) & ((int) -> Utf8String | #b) <: (int) -> Utf8String`). Three super-polynomial cover classes are structurally refused: multi-parameter simultaneous DNF splits (coNP-complete), per-arrow bounded type-variable instantiation choices, and multi-subset orthogonal-vector codomain intersections.

---

## 5. Compilation Units, Visibility, Capability Grants, and `@hash` Pinning

### 5.1 Unit Structure, Manifest, and Visibility (Normative)

1. **File-to-unit mapping:** Every `.zed` file under a package root (marked by `zed.manifest`) is a static compilation unit named by its dotted relative path (`geometry/shapes.zed` → `geometry.shapes`). Units are namespaces, never first-class values.
2. **Top-level declarations only:** Unit top levels accept only declarations (bindings, functions, methods, structs, types, interfaces, laws, signatures, imports, indexed definitions, port declarations, annotations). Executable statements (`if`, `while`, `return`, `emit`, port pushes `<-`) are rejected at top level (eliminating import-time side effects and static initialization order hazards).
3. **`zed.manifest`:** Holds string-literal bindings only: `prelude`, `grants`, `libraries`, `compiler`, `options`, `cprefix`, `version`. Unknown keys, duplicates, or non-string values are rejected.
4. **Visibility (`local`):** Top-level declarations are exported by default unless marked `local`. `local` restricts naming across units without changing content addresses or inlining; `local` struct fields enforce abstract data types (`§4.2`).

### 5.2 Explicit Imports and Name Resolution (Normative)

Three import forms are legal in any block or unit top level (no wildcard imports):

<pre><code><b>import</b> geometry.shapes;  <i>// qualified: shapes.area(...)</i>

<b>import</b> geometry.shapes <b>as</b> g;  <i>// aliased:   g.area(...)</i>

<b>import</b> geometry.shapes.{area, Rect};  <i>// selective: area(...), Rect(...)</i></code></pre>

1. **Four-tier resolution order:** (1) enclosing block scopes (innermost outward, including block-scoped imports), (2) unit top level (including `local`), (3) top-level selective imports, (4) manifest `prelude` unit.
   - **Function overload merging:** When a bare name resolves to functions, arrows across tiers (2)–(4) merge into one overload set governed by `§4.3`. Non-function bindings stop search at the first hit.
   - **No silent ranking:** Ambiguous non-function selective imports reject at use sites naming both origins.
   - **Explicit re-export:** Selective imports never re-export; re-exporting requires an explicit definition `f = shapes.f;`.
2. **Acyclic import graph:** Verified in `O(V + E)` via Tarjan SCC; cycles are rejected deterministically by reporting the shortest cycle from the lexicographically first unit path in the SCC.

### 5.3 Content-Addressed Hashing and `zed.pins` (Normative)

1. **Unit `@hash` pins:** Builds stamp resolved content addresses directly onto imports (`import geometry.shapes @hash("...");`). Export hashes are alpha-invariant BLAKE3-256 digests over canonical exported declarations, field/named-param interfaces, and SCC callee-first local helper digests (comments, formatting, and non-exported local renames do not perturb `@hash`).
2. **`zed.pins` lockfile & hash-scoped coexisting transitive dependencies:** Stores `prelude`, `bytes`, `file`, and `unit` pins (64 lowercase hex chars). Re-pinning reports changed export types/grades/ports and runs the old unit's `test` tables against the new implementation. For pure/Zed-only transitive dependencies, `zed.pins` and the unit loader permit hash-qualified entries (`bytes <hex> <pkg>@<hash8>`) so diamond dependencies requiring two distinct versions of a package (`A -> util@h1`, `B -> util@h2`) coexist cleanly with zero ZIR link collisions (functions are addressed by BLAKE3 `ContentAddress`) and direct structural record interoperability — while preserving root-owned `libraries` C-FFI symbol uniqueness (§5.4(2)).
3. **Dependency byte pins (`bytes`):** Every external dependency root is hashed before lexing using deterministic path-sorted framed BLAKE3 over files and symlink targets (`O(b + f log f)`, never following cyclic directory symlinks). Tampered bytes halt the build before parsing; matching byte pins with differing `@hash` detect compiler-rule upgrades cleanly.
4. **Build-time file reads (`buildFile`):** Reads compile-time files strictly inside the package root (no `..`, no absolute paths) through the standard codec layers, pinning file bytes plus every elaborated type and static definition in `zed.pins`.

### 5.4 Transitive Capability Grants and Foreign Library Table (Normative)

1. **Least-privilege capability `grants`:** External dependencies reach zero foreign libraries, stores, or self-declared ports unless explicitly granted in `zed.manifest` (`grants = "vendor.geo: foreign(c); vendor.db: store(postgres), port(Socket);";`). Passed port arguments need no grant.
   - Grants are **transitive and intersectional**: a capability reached across a dependency chain must be granted by **every** manifest on that chain (checked via reverse traversal on the reached call DAG from `main`/exports, catching diamond bypasses without false denials on unreached imports or same-package siblings).
2. **Root-owned `libraries` table:** The root `zed.manifest` maps every non-`c` `@foreign` library name per `<arch>-<os>` target to its soname or relative path. Conflicting dependency mappings or duplicate C symbols across aliased library names resolving to one file are compile errors.

---

## 6. Equality Corner Rules and Check-in-Zed Architecture

### 6.1 Structural Equality, `finite()`, and Float Keys (Normative)

1. **`==` on morphisms:** Decidable structural equality requires either (a) a type-enumerable finite domain (with termination evidence for intensional function bodies) or (b) the **`finite()` evidence facet** carried by data maps (displays, collection results, finite ports — never arbitrary functions). Subsuming a function into `K ->? V` does **not** add `finite()`.
2. **Family vs. function orthogonality:** Whether a morphism is stored data (`finite()`) or code is orthogonal to subtyping; operations requiring iteration (`==`, `!=`, folds) infer `finite()` on parameters and reject function arguments at call sites.
3. **Float keys and signed zero:** Floats are permitted in key position **only** when their domain excludes NaN (ensuring reflexive, transitive, total IEEE `==`). Key formation canonicalizes `-0.0` to `0.0` (matching `-0.0 == 0.0` and `-0.0 <= 0.0`), whereas law equations and content addresses distinguish `-0.0` and `0.0` bitwise.

### 6.2 Compile-Time Checking Written in Zed and Build Tiers (Normative)

1. **Interleaved Check↔PE Dependency Graph & Call-Site Quiescent Specialization:** Checking, call-site polyvariant specialization (with `SpecMask` relevance projection and post-fold α-invariant `CanonicalSpecHash` deduplication), dead-branch fact exclusion, and compile-time partial evaluation (`mix`) execute over one fine-grained fact-level dependency graph ([Part V, 02](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md)) partitioned into **iterable** nodes (types, bounds, per-specialization effects/taints/capabilities/facets solved per SCC from `⊥` over live non-pruned edges once upstream specialization is quiescent) and **once** nodes (verdicts, static evaluations, `PeSpecialize`, `GuardSelect`, ZIR compilation — never revised). Tarjan demand-driven scheduling and dirty-node waves ensure order-independent, maximally precise verdicts with zero dead-branch fact leakage and reject any cycle passing through a `once` node.
2. **Four-piece built-in base:** Only four components live outside the normative Zed prelude: (1) the definitional evaluator + `mix`, (2) the sealed `zed-verify` proof kernel, (3) the canonicalizer, and (4) quotation (`::zir`, `::residual`, `compile`). All lattices, transfers, witness recognizers, and discharge rules live in the content-addressed normative prelude and specialize away interpretive overhead via the first Futamura projection (`mix(checker, tables)`).
3. **Extension rule:** Author checking code (`Facet`, `Reduction`, tactics, `#reflect` procedures) MUST be total by algebraic descent (no step fuel), compile-time stage (zero ports), and yield definite verdicts; it may reject, hint, or propose proof-grade facts, and never asserts `Axiom`.
4. **Static memory bounds for exact numbers:** Any exact-number operation proved to materialize `>= 2^w` bytes (target address space) or `>= 1 GiB` (without `@limits(memory: ...)` on `main`) is rejected at compile time (even inside untaken branches); symbolic kept powers that do not materialize (`3^(2^40)`, `x < 3^(2^40)`) compile cleanly.
5. **Deterministic partial evaluation (`mix`):** Evaluates a demanded static call at build iff: (1) its work is proved in the cost domain, (2) its asymptotic work is `O(N log N)` in input + result sizes, (3) concrete cost-model work `<= W` (default `10^8`) and peak memory `<= M` (default `64 MiB`) — deterministic compiler switches governing placement only, never changing semantics or grades — and (4) exact numeric results remain in kept-power form.
6. **Build tiers:**
   - **Default (`zedc build`):** All soundness/type/refinement checks finish at compile time; warns on `#bug`, `@assume`, unisolated foreign libraries, and unbounded memory/recursion.
   - **Strict (`zedc build --strict`):** Production tier; rejects every `@assume` (except manifest-granted foreign assertions), every reachable `#bug`, every unisolated foreign library (outside libzed's OS layer), and every value or recursion depth lacking a proved memory bound.
   - **Total (`zedc build --total`):** Enforces all `--strict` requirements plus proved termination for every loop and recursion (used to build the self-hosted Zed compiler).
