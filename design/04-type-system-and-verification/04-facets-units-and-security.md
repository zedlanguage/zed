# Facets, Physical Units, and Security

[Zed Specification](../README.md) › [Part IV — Type System and Verification](./README.md) › Facets, Physical Units, and Security

**Related chapters:** [Set-Theoretic Types](./01-set-theoretic-types.md) · [Domains and Solvers](./02-domains-and-solvers.md) · [Checking and Narrowing](./03-checking-and-narrowing.md) · [Numerics and Approximation](./05-numerics-and-approx.md) · [Contracts and Proofs](./06-contracts-and-proofs.md) · [Diagnostics and Repairs](./07-diagnostics-and-repairs.md) · [Values and Equality](../03-core-calculus-and-semantics/02-values-and-equality.md) · [Ports, Capabilities, and Code Units](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md) · [Codegen and Targets](../05-compilation-and-runtime/04-codegen-and-targets.md)

---

## 1. Normative Conventions

Throughout this chapter, **must**, **must not**, **is rejected**, and **normative** specify conformance requirements enforced by every Zed compiler. Paragraphs marked *Rationale* or *Note* are informative. All code examples conform to the concrete grammar in [syntax.peg](../../zed/grammar/syntax.peg) and [lexical.peg](../../zed/grammar/lexical.peg).

---

## 2. Unified Facet Model

Physical units, information-flow taint, precision tracking, collection orderings, matrix layouts, tensor dimension names, algebraic law proofs, cost bounds, and distribution hints are all instances of one uniform mechanism: **facets**.

A facet is a compile-time metadata algebra attached to types, values, domains, or declarations, propagated through expressions by monotone or algebraic transfer rules, and queried uniformly via `::`. Most facets form a commutative monoid annotation (either a join-semilattice or an abelian group); physical units form a finite-dimensional vector space over $\mathbb{Q}$.

### 2.1 Three Facet Kinds

Every facet declares one of three kinds, and the type checker enforces the power ceiling of each kind:

| Kind | Algebraic Structure | Typing & Value Equality | Proof Requirement | Examples |
|---|---|---|---|---|
| `#semantic` | Finite lattice, prelude lattice, or finite-dimensional vector space over $\mathbb{Q}$ | Participates in typing; participates in equality except `order`, which participates in typing only ([Values and Equality](../03-core-calculus-and-semantics/02-values-and-equality.md)) | Total monotone transfer (or decidable linear algebra over $`\mathbb{Q}`$); rejects invalid combinations, never licenses optimizations | `units`, `taint`, `order`, `inexact`, `precision` |
| `#evidence` | Finite or prelude lattice with concretization predicate `holds: (E, V) -> bool` | Never enters value equality; `::` reads are compile-time-stage only | Every transfer, projection, meet, and constant-sharing law must reach proof grade (`Proved` or `CheckedExhaustive`) where the facet is built | `associative`, `commutative`, `idempotent`, `injective`, user `parity` |
| `#hint` | Finite or prelude lattice (no `holds` predicate) | Never changes program meaning or equality; may steer compilation and placement plans | Total monotone transfer | `layout`, `names`, `cost`, `dist`, `latency`, `staleness` |

*Normative extension rule:* Checking code written by a program (user facets, transfer rules, reductions, tactics, or reflection decision procedures) may **reject**, **propose**, or **hint**; it **never asserts** an axiom. Only the language specification introduces `Axiom`. A proposed evidence fact enters the constraint store at the grade of the soundness law that justifies it; below proof grade it licenses no check elimination or rewrite.

### 2.2 Core Prelude Structs

A user-defined facet is an ordinary compile-time value of the prelude struct `Facet(E, V)` backed by a `Lattice(E)` value. No dedicated `facet` keyword exists.

<pre><code><b>struct</b> Lattice(E) {
  le: (E, E) -&gt; <b>bool</b>,
  join: (E, E) -&gt; E,
  top: E,
  meet: ((E, E) -&gt; E | <b>#empty</b>) | <b>#none</b>,
  widen: (E, E) -&gt; E = join,
  narrow: (E, E) -&gt; E = (a, b) -&gt; b,
  law reflexive(a: E) = le(a, a),
  law antisymmetric(a: E, b: E) = (le(a, b) &amp;&amp; le(b, a)).implies(a == b),
  law transitive(a: E, b: E, c: E) = (le(a, b) &amp;&amp; le(b, c)).implies(le(a, c)),
  law topAbove(a: E) = le(a, top),
  law joinAbove(a: E, b: E) = le(a, join(a, b)) &amp;&amp; le(b, join(a, b)),
  law joinLeast(a: E, b: E, c: E) = (le(a, c) &amp;&amp; le(b, c)).implies(le(join(a, b), c)),
  law meetGreatest(a: E, b: E, c: E) = <b>match</b> meet {
    <b>#none</b> -&gt; <b>true</b>,
    m -&gt; <b>match</b> m(a, b) {
      <b>#empty</b> -&gt; !(le(c, a) &amp;&amp; le(c, b)),
      d -&gt; le(d, a) &amp;&amp; le(d, b) &amp;&amp; (le(c, a) &amp;&amp; le(c, b)).implies(le(c, d)),
    },
  },
  law widenAbove(a: E, b: E) = le(a, widen(a, b)) &amp;&amp; le(b, widen(a, b)),
  law narrowBetween(a: E, b: E) = le(b, a).implies(
    le(b, narrow(a, b)) &amp;&amp; le(narrow(a, b), a),
  ),
}

<b>type</b> UnaryOp = <b>#neg</b> | <b>#abs</b> | <b>#not</b>;

<b>type</b> BinaryOp = <b>#add</b> | <b>#sub</b> | <b>#mul</b> | <b>#div</b> | <b>#mod</b> | <b>#and</b> | <b>#or</b>;

<b>struct</b> <b>Facet</b>(E, V) {
  kind: <b>#semantic</b> | <b>#evidence</b> | <b>#hint</b>,
  lattice: Lattice(E),
  holds: ((E, V) -&gt; <b>bool</b>) | <b>#none</b> <b>where</b> holds <b>is</b> <b>#none</b> == (kind != <b>#evidence</b>) = <b>#none</b>,
  evalUnary: (UnaryOp, V) -&gt; V,
  evalBinary: (BinaryOp, V, V) -&gt; V,
  transfer: ((UnaryOp, (E,)) -&gt; E) | ((BinaryOp, (E, E)) -&gt; E),
  abstract: ((Zir, Zir, Zir -&gt; E) -&gt; E) | <b>#none</b> = <b>#none</b>,
  project1: (UnaryOp, (E, E), <b>int</b>[0..=1]) -&gt; E = (op, (a, _), i) -&gt; <b>if</b> i == 1 {
    transfer(op, (a,))
  } <b>else</b> { lattice.top },
  project2: (BinaryOp, (E, E, E), <b>int</b>[0..=2]) -&gt; E = (op, (a, b, _), i) -&gt; <b>if</b> i == 2 {
    transfer(op, (a, b))
  } <b>else</b> { lattice.top },
  shares: E -&gt; <b>#constant</b>(V) | <b>#none</b> = e -&gt; <b>#none</b>,
  show: ((E, Zir) -&gt; Zir) | <b>#none</b> = <b>#none</b>,
  reject: ((E, E, Zir) -&gt; Rejection(_)) | <b>#none</b> = <b>#none</b>,
  printedForm: <b>#annotation</b> | <b>#with</b> = <b>#with</b>,
  typeChange: Type -&gt; Type = t -&gt; t,
  removable: <b>bool</b> = <b>false</b>,
  repeatable: <b>bool</b> <b>where</b> !(repeatable &amp;&amp; removable) = <b>false</b>,
  law transferMono1(op: UnaryOp, a: E, c: E) = lattice
    .le(a, c)
    .implies(lattice.le(transfer(op, (a,)), transfer(op, (c,)))),
  law transferMono2(op: BinaryOp, a: E, b: E, c: E, d: E) = (lattice.le(a, c)
    &amp;&amp; lattice.le(b, d)).implies(lattice.le(transfer(op, (a, b)), transfer(op, (c, d)))),
  law projectMono1(op: UnaryOp, a: E, r: E, c: E, s: E, i: <b>int</b>[0..=1]) = {
    le = lattice.le;
    (le(a, c) &amp;&amp; le(r, s)).implies(le(project1(op, (a, r), i), project1(op, (c, s), i)))
  },
  law projectMono2(op: BinaryOp, a: E, b: E, r: E, c: E, d: E, s: E, i: <b>int</b>[0..=2]) = {
    le = lattice.le;
    (le(a, c) &amp;&amp; le(b, d) &amp;&amp; le(r, s)).implies(
      le(project2(op, (a, b, r), i), project2(op, (c, d, s), i)),
    )
  },
  law topSound(x: V) = <b>match</b> holds { <b>#none</b> -&gt; <b>true</b>, h -&gt; h(lattice.top, x) },
  law transferSound1(op: UnaryOp, a: E, x: V) = <b>match</b> holds {
    <b>#none</b> -&gt; <b>true</b>,
    h -&gt; h(a, x).implies(h(transfer(op, (a,)), evalUnary(op, x))),
  },
  law transferSound2(op: BinaryOp, a: E, b: E, x: V, y: V) = <b>match</b> holds {
    <b>#none</b> -&gt; <b>true</b>,
    h -&gt; (h(a, x) &amp;&amp; h(b, y)).implies(h(transfer(op, (a, b)), evalBinary(op, x, y))),
  },
  law projectSound1(op: UnaryOp, a: E, r: E, x: V) = <b>match</b> holds {
    <b>#none</b> -&gt; <b>true</b>,
    h -&gt; (h(a, x) &amp;&amp; h(r, evalUnary(op, x))).implies(
      h(project1(op, (a, r), 0), x) &amp;&amp; h(project1(op, (a, r), 1), evalUnary(op, x)),
    ),
  },
  law projectSound2(op: BinaryOp, a: E, b: E, r: E, x: V, y: V) = <b>match</b> holds {
    <b>#none</b> -&gt; <b>true</b>,
    h -&gt; (h(a, x) &amp;&amp; h(b, y) &amp;&amp; h(r, evalBinary(op, x, y))).implies(
      h(project2(op, (a, b, r), 0), x)
        &amp;&amp; h(project2(op, (a, b, r), 1), y)
        &amp;&amp; h(project2(op, (a, b, r), 2), evalBinary(op, x, y)),
    ),
  },
  law meetSound(a: E, b: E, x: V) = <b>match</b> (holds, lattice.meet) {
    (<b>#none</b>, _) -&gt; <b>true</b>,
    (_, <b>#none</b>) -&gt; <b>true</b>,
    (h, m) -&gt; (h(a, x) &amp;&amp; h(b, x)).implies(<b>match</b> m(a, b) { <b>#empty</b> -&gt; <b>false</b>, c -&gt; h(c, x) }),
  },
  law sharesSound(e: E, x: V) = <b>match</b> (holds, shares(e)) {
    (<b>#none</b>, _) -&gt; <b>true</b>,
    (_, <b>#none</b>) -&gt; <b>true</b>,
    (h, <b>#constant</b>(c)) -&gt; h(e, x).implies(x == c),
  },
}

<b>struct</b> Reduction(E, R, V) {
  of: <b>Facet</b>(E, V),
  from: <b>Facet</b>(R, V),
  reduce: (E, R) -&gt; E,
  law reduceMono(e: E, e2: E, r: R, r2: R) = (of.lattice.le(e, e2)
    &amp;&amp; from.lattice.le(r, r2)).implies(of.lattice.le(reduce(e, r), reduce(e2, r2))),
  law reduceSound(e: E, r: R, x: V) = <b>match</b> (of.holds, from.holds) {
    (<b>#none</b>, _) -&gt; <b>true</b>,
    (_, <b>#none</b>) -&gt; <b>true</b>,
    (h, g) -&gt; (h(e, x) &amp;&amp; g(r, x)).implies(h(reduce(e, r), x)),
  },
}

<b>struct</b> Rejection(W) { site: Zir, witness: W, menu: [Zir] }</code></pre>

**Example (user evidence facet):**

<pre><code><b>type</b> Parity = <b>#even</b> | <b>#odd</b> | <b>#either</b>;

parity: <b>Facet</b>(Parity, <b>int</b>) = <b>Facet</b>(
  kind: <b>#evidence</b>,
  lattice: flat([<b>#even</b>, <b>#odd</b>], top: <b>#either</b>),
  holds: (p, x) -&gt; <b>match</b> p { <b>#even</b> -&gt; x <b>mod</b> 2 == 0, <b>#odd</b> -&gt; x <b>mod</b> 2 == 1, <b>#either</b> -&gt; <b>true</b> },
  transfer: (op, es) -&gt; <b>match</b> (op, es) {
    (<b>#neg</b>, (a,)) -&gt; a,
    (<b>#add</b>, (a, b)) -&gt; <b>if</b> a == <b>#either</b> || b == <b>#either</b> { <b>#either</b> } <b>else</b> <b>if</b> a == b {
      <b>#even</b>
    } <b>else</b> { <b>#odd</b> },
    (<b>#mul</b>, (a, b)) -&gt; <b>if</b> a == <b>#even</b> || b == <b>#even</b> { <b>#even</b> } <b>else</b> <b>if</b> a == <b>#odd</b> &amp;&amp; b == <b>#odd</b> {
      <b>#odd</b>
    } <b>else</b> { <b>#either</b> },
    _ -&gt; <b>#either</b>,
  },
);

half(x: <b>int</b> <b>with</b> parity(<b>#even</b>)) = x <b>div</b> 2;

doubled(n: <b>int</b> <b>with</b> parity(<b>#odd</b>)) = half(n + n);  <i>// Proved via case split + residue algebra</i>

prod(n: <b>int</b> <b>with</b> parity(<b>#odd</b>), m: <b>int</b> <b>with</b> parity(<b>#even</b>)) = half(n * m);

seven = 7 <b>with</b> parity(<b>#odd</b>);  <i>// Obligation holds(#odd, 7) discharged at rung 1</i></code></pre>

*Normative rules for checker-stage user code:* Every user facet, `Reduction`, tactic, or `decide` procedure runs inside compiler acceptance and must satisfy three conditions before execution:
1. **Algebraic totality:** Every loop and recursion in it (and its transitive callees) has checked structural descent or a verified `@measure`; `@fuel` does not satisfy this requirement.
2. **Compile-time stage:** No port operation is reachable from it.
3. **Definite verdict:** Its partial evaluation (`mix`) over the checked program produces a concrete verdict without leaving residual dynamic branches.

User checker tables are specialized once per content-addressed declaration via `mix(checker, tables)` ([Interleaved Check and Partial Evaluation](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md)). Core checking uses **zero heuristic precision budgets or wall-clock timeouts**: every built-in checker domain is exact and polynomial ($`O(n \log n)`$ target), issuing a deterministic structural refusal whenever an obligation leaves its fragment ([Domains and Solvers](./02-domains-and-solvers.md)).

### 2.3 Surface Spellings, Attachment, Repeatability, and Removal

1. **Annotations are facets.** `@name(args)` and `with name(args)` are two spellings of the same fact:
   - `@name(args)` precedes a declaration (attaching to the declared value/code) or an expression (attaching to the evaluation if its facet attaches to code, else to the result value).
   - `with name(args)` follows an expression (attaching to the value on its left) or a type (attaching to the type).
   - Arguments are ordinary expressions (including blocks, e.g., `@cost({ n = g.nodes::card; m = g.edges::card; O((n + m) * log(n)) })`) and may take nested annotations (e.g., `@assume(@associative)`).
   - `printedForm` (`#annotation` or `#with`, default `#with`) standardizes formatting in diagnostics and the canonical formatter; facts inside type positions always print with `with`.
   - `typeChange: (Type) -> Type` (default identity) specifies how an evaluation-attached fact transforms the result type (e.g., `@timeout(d)` maps `T` to `T | #timeout`).
2. **Attachment check.** Every facet specifies what target categories it attaches to (values, types, functions, evaluations, ports, declarations). Writing a fact on an unsupported target is rejected, naming the fact, its allowed target kind, and the target kind written.
   - *Function-result forwarding:* A fact written before a function declaration whose facet does not attach to functions forwards to the function's result type (through curried results to the first result accepting it, never into a parameter). Example: `@units("m") height(t: f64) = 0.5 * g * t^2` means `height(t: f64) -> f64 with units("m")`. Facts accepted by functions (such as `@taint(#clean)` or `@cost(O(n))`) stay on the function.
3. **Duplicate and repeatable facts.**
   - When `repeatable: false` (the default): writing two facts of the same facet with identical arguments is idempotent (one fact); writing two with different arguments on one value or type is rejected at the second occurrence with a note at the first (`x: f64 with units("m") with units("s")` is rejected). A derived fact carried from operands counts as an existing fact: writing `with` on such a value checks equality with the derived fact and never silently overwrites it (`(d / t) with units("km/h")` when `d` is in `m` and `t` in `s` is rejected, offering `(d / t).to("km/h")`).
   - When `repeatable: true`: multiple facts of the same facet on one declaration combine into an unordered **set** of argument lists read via `f::name`. Identical duplicates collapse; contradictions are checked across the whole set by the facet's own validation rule. By invariant `!(repeatable && removable)`, repeatable facets are never removable. The sole repeatable language-defined fact is `@export` (allowing one function to export distinct target-language symbols or monomorphized resolutions; two `@export` facts yielding the same C symbol are rejected as a contradictory pair).
4. **Checked claims vs hints vs waivers.**
   - Writing a `#semantic` fact is checked by typing.
   - Writing an `#evidence` fact is a proof obligation discharged by the verification ladder ([Contracts and Proofs](./06-contracts-and-proofs.md)).
   - Writing a `#hint` fact states a checked bound (`@cost(O(b))`) or a placement preference (`@target(#gpu)`) that the planner may override; wrapping a hint in `@require(...)` turns it into a hard constraint (`@require(@target(#gpu))`).
   - `@assume(...)` is the sole waiver mechanism, recorded with its source site at rung 9 of the verification ladder.
5. **Removing a fact (`without`).** `x without name(args)` produces `x` with fact `name(args)` removed, subject to two normative rules:
   - `x` must statically carry `name(args)` with those exact arguments (written or derived); dropping a fact `x` does not carry is rejected so a later unit change cannot silently change numeric meaning.
   - The facet must set `removable: true`. In the prelude, **only** `units`, `names`, and `order` set `removable: true`. `taint` is lowered only by `@sanitizer`; `inexact` and `precision` are never removable; laws, cost bounds, and representation facts (`bits`, `endian`, `layout`, `store`, `reducer`) are never removable.
   - `without` is valid only after a value expression, never on a type.

### 2.4 Prelude Facets vs Language-Defined Facts

All `25` prelude facets are registered in `crates/zed-types/src/facet/prelude.rs` (`PRELUDE_ROWS`, `PRELUDE_FACET_COUNT = 25`), and `35` of the `36` language-defined facts below are registered in `crates/zed-types/src/facet/prelude_facts.rs` (`LANG_FACTS`, while `@intrinsic` is validated directly in `crates/zed-check/src/intrinsics.rs` and `crates/zed-zir/src/intrinsics.rs`). The table below records both the normative category and the live compiler enforcement status of every entry:

| Category | Names & Live Compiler Enforcement Status |
|---|---|
| **Prelude facets (`25`, `zed-types/src/facet/prelude.rs`)** | **Enforced in `zed-check` (and downstream passes where noted) (`24`):** `units` & `assumedUnits` (`unit_check/`, `algebras/`, `linalg/`, `tensor/`, `cost_check/units.rs`), `taint` (`taint/`, `effects/`, `ffi/`, `zed-stage/src/bta/`), `inexact` & `precision` (`inexact/`, `approx/compat.rs`), `order` (`order_facet/`, `unit_check/user_facet.rs`), `names` (level-name propagation & introspection in `group.rs`, `introspect/queries.rs`, `effects/facts.rs`), `reducer` (`gen/indexed_piecewise.rs`), `bits` & `endian` (`zed-syntax/src/user_grammar/parse_facets.rs`, `ffi/unit_fields.rs` for `bits`, `effects/facts.rs`), `layout` (`layout/`, `ffi/unit.rs`), `store` (`store_schema/`, `order_facet/capability.rs`, `effects/`, `taint/`, `zed-stage/src/spec/eval_facts.rs`), `mustConsume` (`ports_consume.rs`, `gen.rs`, lowered in `elab/`), `associative` / `commutative` / `idempotent` / `idempotentWrite` / `injective` (`obligations/`, `effects/{idempotent,idempotent_ast,idempotent_wire}.rs`, `ports_consume/facets.rs`, `witness/body_verify.rs`, `zed-verify/src/discharge/`), `cost` / `fused` / `noalloc` / `preallocated` / `stack` (`cost_check/`, `descent/`, `zed-verify/src/cost_cert.rs`), `memoized` (`obligations/call_loc*`, `effects/facts.rs`, `zed-stage/src/reactive/model.rs`, `zed-rt/src/memo.rs`).<br>**Registered in `zed-types` + runtime arena API only (no surface AST annotation handler in `zed-check`) (`1`):** `memoizationArena` (`zed-rt/src/memo/{arena,concurrent}.rs::MemoArena` / `ConcurrentMemoArena`, `zed-driver/src/dirty_cone/`). |
| **Language-defined: Trust (`7`)** | **Enforced in `zed-check` (`5`):** `@assume` (`obligations/`, `witness/body_verify.rs`, `facet/stage.rs`, `zed-verify/src/discharge/`), `@sanitizer` (`taint/{transfer,sinks}.rs`, `effects/facts.rs`), `@cryptosafe` (end-to-end across `zed-check`, `zed-stage/src/spec/crypto.rs`, `zed-codegen`, `zed-verify`), `@foreign` (`ffi/`, `effects/`, `taint/`, `order_facet/nonblocking.rs`, `zed-codegen/src/ffi_call/`), `@stateless` (`order_facet/nonblocking.rs`).<br>**Registered in `zed-types` + IR/model API only; parsed/reserved in surface `zed-check` (`2`):** `@borrowed` (modeled in `zed-check/src/ffi/model.rs::ParamOwnership::Borrowed`, `zed-zir` `AliasClass::Borrowed`, `zed-codegen/src/ffi_call/plan_types.rs`), `@fair` (modeled in `zed-verify/src/discharge/lattice.rs`). |
| **Language-defined: Build (`6`)** | **Enforced in `zed-syntax` / `zed-check` / `zed-driver` / `zed-codegen` (`4`):** `@hash` (`zed-syntax/src/parser/decl.rs`, `zed-driver/src/{pin_ops,pin_workflow,workspace_loader,workspace_diags}.rs`, `zed-stage/src/bta/`), `@export` (`ffi/`, `facet/attach.rs::validate_export_repeatable_set`, `elab/reach.rs`, `zed-codegen/src/ffi_export/`), `@intrinsic` (end-to-end across `zed-check/src/intrinsics.rs`, `elab/lower_intrinsic.rs`, `zed-zir/src/intrinsics.rs`, `zed-codegen/src/intrinsics*.rs`), `@deprecated` (`obligations/{deprecated,deprecated_repair}.rs`, `W_DEPRECATED`).<br>**Enforced in pure-Zed `zed/tooling/` (`1`):** `@docHidden` (`zed/tooling/doc_cover/doc_gen.zed`; registered in `zed-types`, parsed/reserved in Rust `zed-check`).<br>**Registered in `zed-types`; parsed/reserved in Rust `zed-check` (`1`):** `@name` (declaration introspection `T::name` / `f::name` is handled by `introspect/queries.rs::read_decl_name`). |
| **Language-defined: Proof & Verification (`8`)** | **Enforced in `zed-check` (`6`):** `@measure` (`descent/{annots,numeric_measure,facts_expr,loops/variant}.rs`; also accepts `@decreases`), `@fuel` (`descent/`, lowered in `zed-codegen/src/ssa_lower_fuel/`), `@exhaustive` (`obligations/{check,check_diag,surface_poly}.rs`), `@ensure` & `@invariant` (`infer_decl.rs`, `infer_local_decl.rs`, `obligations/`, `erased/`), `@equivalent` (end-to-end across `cost_check/equiv.rs`, `intrinsics/query_walk.rs`, `zed-stage/src/{mix/equiv*,intrinsics_stage.rs}`).<br>**Enforced in `zed-stage` (`1`):** `@decides` (`zed-stage/src/decides.rs` post-`mix` normalizer registry + `zed-check/src/theories/chain*.rs`; registered in `zed-types`, no surface AST `@decides` decl-scanner in `zed-check`).<br>**Registered in `zed-types`; parsed/reserved as standalone annotation in `zed-check` (`1`):** `@exact` (exact precision is checked via `#exact` inside `with precision(#exact)` / `with inexact(false)` in `inexact/ast_parse.rs`). |
| **Language-defined: Numerics & Approximation (`3`)** | **Enforced in `zed-check` (`2`):** `@approx` (`approx/`, `inexact/ast_parse.rs`, `error_bounds/annot.rs`, `zed-codegen/src/approx_math/`), `@checked` (`infer_decl.rs`, `infer_local_decl.rs`).<br>**Registered in `zed-types` + modeled in pure-Zed `zed/backend/` (`1`):** `@exactEmulate` (`zed/backend/approx_quant.zed` Ozaki II dispatch planner; parsed/reserved in Rust `zed-check`). |
| **Language-defined: Effects & Runtime (`12`)** | **Enforced in `zed-check` (`6`):** `@log` (`obligations/call_loc*`, `block_check/`, `ports_consume/facets.rs`), `@nonblocking` (`ports.rs`, `ports_consume/`, `order_facet/{analyze,nonblocking}.rs`), `@timeout` (`ports.rs`, `ports_consume/facets.rs`, `cost_check/diag.rs`, `zed-codegen/src/atom_table.rs`), `@after` (`effects/{demand_cone_state,par_bool_diag,idempotent_ops}.rs`), `@retry` (`ports_consume/facets.rs`, `effects/idempotent_ops.rs`), `@idempotentWrite` (`effects/{idempotent,idempotent_ast,idempotent_wire}.rs`, gating EOP `retry`/`repeat`/`hedge` combinators with `E_EOP_NON_IDEMPOTENT_COMBINATOR`).<br>**Registered in `zed-types` + FFI plan model only (`1`):** `@thread` (`zed-codegen/src/ffi_call/plan_types.rs::ForeignExecutionModel::DedicatedThread`; parsed/reserved as surface AST annotation in `zed-check`).<br>**Registered in `zed-types`; parsed/reserved in Rust `zed-check` (`5`):** `@durable`, `@target` (distinct from enforced `target::has_intrinsic` / `target::intrinsics` queries in §3), `@require`, `@recovery`, `@concurrency`. |

*Note on additional enforced annotations:* Beyond the `25` prelude facets and `36` language-defined facts in the table above, `zed-check` also parses and enforces specialized surface/FFI/specification annotations documented in their respective chapters: `@pure`, `@total`, `@erased`, `@grants`, `@onAbort`, `@foreign(idempotentWrite: true)`, `@packed`, `@align`, `@wireLayout`, `@monotone`, and `@orderIndependent` (`crates/zed-check/src/{descent,effects,erased,ffi,fix_check,order_facet,ports_consume,taint}/`).

*Note on `mustConsume`:* `mustConsume` is a `#semantic`, non-removable (`removable: false`) linear resource facet (`with mustConsume(by: [f1, ..., fk], else: "...")`) enforcing that every value carrying it is consumed exactly once by one of the listed explicit consumer transitions (allowing fallible or multi-path finalizers such as `commit` / `rollback` returning `T | #atom` without introducing surface move sigils or mutable borrow syntax). Dropping an unconsumed `mustConsume` value or aliasing it across two consumers is rejected at compile time (`E_UNCONSUMED_RESOURCE`) surfacing the author's `else:` guidance and closed `RepairOption`s calling each listed consumer; an optional `with onAbort(fn)` pairing specifies teardown solely for Step-2 abnormal stop-release unwinding ([FFI and Interoperability §4.1](../05-compilation-and-runtime/06-ffi-and-interoperability.md#41-pure-zed-tokens-with-custom-releases-and-linear-mustconsume-protocols)).

*Note on `@durable`:* Applied to a file store (`fs = main::files with durable();`), `@durable` ensures each write flushes both the file and its parent directory (`fsync`) before returning `#ok`; writing durably to a FIFO yields `#ioError(why: #unsupported)`, and inability to open the directory yields `#ioError(why: #denied)`.

*Note on `@intrinsic`:* Applied to prelude or standard-library (`libzed`) functions (`@intrinsic("bit.popcount")`), `@intrinsic` registers a canonical compiler-recognized hook whose pure-Zed body remains the normative executable specification and universal fallback while allowing any compilation target to override calls with a bit-identical native hardware instruction ([Code Generation and Targets §5b](../05-compilation-and-runtime/04-codegen-and-targets.md#5b-target-overridable-intrinsics-intrinsic)).

### 2.5 Five Transfer Classes

Each facet's `transfer` defines its propagation across operations; its wildcard arm supplies the default. Prelude facets partition into five transfer classes orthogonal to the three facet kinds:

1. **Quantity facts** (`units`, including kinds, point units, and logarithmic units): exact per-operator rules in §4. Any operation without a unit rule requires operands with no unit fact or unit `1` with no kind. Numeric casts `T(x)` preserve all quantity facts (units, kinds, and point readings); string casts / interpolation format the value with its unit (§4.11).
2. **Flow facts** (`taint`, `inexact`, `precision`): `taint` joins across every input, selector, key, and domain read (§6.1); `inexact` and `precision` join across numeric operands and step upward on rounding, approximation, or quantization ([Numerics and Approximation](./05-numerics-and-approx.md)). Flow facts propagate through all casts.
3. **Representation facts** (`bits`, `endian`, `layout`, `store`, `reducer`): properties of a declared type rather than an expression's lineage; a result carries the representation facts of its declared type (or cast target type).
4. **Evidence and hint facts** (algebraic laws, `cost`, user evidence/hint facets): default to `lattice.top` unless `transfer` names the operation and (for evidence facets) its soundness law is proved; compiler-derived hints such as `f::cost` are re-derived for compound expressions.
5. **Level facts** (`names`, `order`): follow collection levels through `as`, `into`, joins, and reductions without being altered by element-wise operations.

**Normative — Dead-Branch Exclusion & Call-Site Quiescent Propagation:** Every facet in all five transfer classes — alongside implicit external effects (`readsExternal`/`writesExternal`), `mustConsume` obligations, and structural capability grants — obeys the path-sensitive dead-branch exclusion and call-site polyvariant specialization rules of [Interleaved Check–PE DAG §2.5 & §2.10](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md#210-call-site-polyvariant-specialization-canonical-post-fold-deduplication-and-quiescent-fact-wave-propagation). No fact, taint, precision downgrade, capability requirement, or user facet originating strictly inside a statically unreachable (`GuardSelect`-pruned or `Bottom`-narrowed) branch propagates into the enclosing scope or caller; facet and taint summary edges in `CompileDag` settle only after upstream specialization and pruning waves reach quiescence, and distinct call-site specializations folding to identical residual control flow and code share one deduplicated `CanonicalSpecId`. (Inside `@cryptosafe`, branches conditioned on secret values evaluate branch-free via `ctselect` and remain live unless the condition is a non-secret compile-time constant.)

---

## 3. Reading Facts (`::`) vs Calling Functions (`.`)

Zed separates fact reads (`::`) from field access and function calls (`.`):

- **`x.name`** reads field `name` if `x`'s type guarantees that field; otherwise it calls `name(x)` with `x` bound to the first parameter (UFCS). A prefix unary `-` does not bind into a postfix chain (`-1.abs` is rejected; write `(-1).abs` or `-(1.abs)`).
- **`x::name`** reads a fact about `x` and calls no function. Reads fall into three categories:
  1. *Attached or derived declaration/value facts:* `x::units`, `x::precision`, `f::associative`, `f::timeout`, `f::cost`. Facts attached to an evaluation (such as `(@timeout(d) fetch(u))`) do not persist on the result value, only their `typeChange` effect (`#timeout`) does.
  2. *Static type, IR, and constraint-store structure:* `T::fields`, `T::members`, `T::values`, `x::shape`, `f::zir`, `f::residual`, `x::constraints` (and shorthands `x::min`, `x::max`, `s::minLen`). `x` is not evaluated; `::` reads static structure at compile time (see [Contracts and Proofs §8](./06-contracts-and-proofs.md#8-compile-time-introspection)).
  3. *Collection level metadata:* `m::domain`, `m::card`, `s::len`, and string views (`s::u8`, `s::chars`, `s::codepoints`, `s::nfc`, `s::nfd`, `s::nfkc`, `s::nfkd`). These read level key metadata at compile time or run time without evaluating collection entries.

| `::` Read | `.` Call | Distinction |
|---|---|---|
| `x::constraints.floats.nonNaN` | `x.isNaN`, `x.isFinite` | Static proof covering all runs vs runtime predicate on current value (which narrows `x` in the taken branch) |
| `x::units` | `x.to("km/h")` | Reads static unit metadata vs computes a rescaled numeric value |
| `m::card` | `m.count` | Reads domain cardinality (`int \| #unbounded`) without touching entries vs folds over entries (rejected on unbounded ranges) |
| `f::associative` | `f(a, f(b, c)) == f(f(a, b), c)` | Reads universally proved law grade vs tests a single runtime triple |

#### Live Compiler Status of `::` Fact Reads

`crates/zed-check/src/introspect/queries.rs::classify_double_colon_read` classifies `::` reads into the three normative categories above, paired with specialized runtime/staging lowering for loop frames and target intrinsic queries:

| `::` Query Family | Exact Names | Live Compiler Enforcement & Lowering Status |
|---|---|---|
| **Static structure (`15` built-in names)** | `::shape`, `::fields`, `::members`, `::values`, `::name`, `::names`, `::zir`, `::residual`, `::constraints`, `::min`, `::max`, `::range`, `::residue`, `::minLen`, `::maxLen` | **Compile-time introspection only** (`crates/zed-check/src/introspect/{queries,shape,constraints,zir_view}.rs`, `crates/zed-stage/src/bta/shape.rs::ShapeTrigger`); never lowered to runtime ZIR (per [Open Design Questions §3](../01-philosophy-and-overview/03-open-design-questions.md)). |
| **Attached & derived facts (`59` unique registry names)** | All `25` prelude facets (`::units`, `::precision`, `::taint`, `::associative`, `::cost`, `::idempotentWrite`, ...) + `35` `LANG_FACTS` (`::timeout`, `::export`, `::idempotentWrite`, ...) | **Static classification & stage checking** (`classify_double_colon_read`, `unit_check/user_facet.rs::UserFacetChecker::check_read_stage` rejecting runtime reads of `#evidence` facets, `zed-stage/src/bta/shape.rs::HintFacetRead`, and domain passes in `zed-check/src/{unit_check,taint,inexact,cost_check,obligations,ports_consume}/`); not lowered as general runtime `Expr::ReadFacet` values in `elab`. |
| **Collection level metadata (`10` built-in names)** | `::domain`, `::card`, `::len`, `::u8`, `::chars`, `::codepoints`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd` | **Classified & statically tracked** in `introspect/queries.rs`, `cost_check/` (`::len`, `::card`), and `taint/transfer.rs` (`::len`, `::card`, `::domain`). At runtime in `elab`, loop/generation `::len` lowers via `elab/lower_gen.rs`, whereas general collection lengths/domains currently lower via method forms (`.len()`, `.count()`, `.domain()`) and string-view `::` reads (`::u8`, `::chars`, `::codepoints`, `::nfc`–`::nfkd`) are static classification entries only (not yet runtime `Expr::ReadFacet` ZIR ops). |
| **Loop / generation frame reads (`2`)** | `loop::len`, `loop::frames` (and `with bound(k)`) | **Enforced & lowered end-to-end** across `zed-check/src/gen/facet_check.rs`, `elab/lower_gen.rs`, `elab/lower_gen/resume.rs`, and `elab/kernel_bridge_flow/gen_loop.rs`. |
| **Target intrinsic queries (`2`)** | `target::has_intrinsic("<id>")`, `target::intrinsics` | **Enforced & staged/lowered end-to-end** (`crates/zed-check/src/intrinsics.rs` requiring `@equivalent`, `elab/lower_intrinsic.rs`, `zed-stage/src/intrinsics_stage.rs`, `zed-codegen/src/intrinsics*.rs`). |

---

> **Continued in:** [Part 2 (§4–§8)](./04-facets-units-and-security-part2.md)
