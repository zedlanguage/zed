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
| `#semantic` | Finite lattice, prelude lattice, or finite-dimensional vector space over $\mathbb{Q}$ | Participates in typing; participates in equality except `order`, which participates in typing only ([Values and Equality](../03-core-calculus-and-semantics/02-values-and-equality.md)) | Total monotone transfer (or decidable linear algebra over $\mathbb{Q}$); rejects invalid combinations, never licenses optimizations | `units`, `taint`, `order`, `inexact`, `precision` |
| `#evidence` | Finite or prelude lattice with concretization predicate `holds: (E, V) -> bool` | Never enters value equality; `::` reads are compile-time-stage only | Every transfer, projection, meet, and constant-sharing law must reach proof grade (`Proved` or `CheckedExhaustive`) where the facet is built | `associative`, `commutative`, `idempotent`, `injective`, user `parity` |
| `#hint` | Finite or prelude lattice (no `holds` predicate) | Never changes program meaning or equality; may steer compilation and placement plans | Total monotone transfer | `layout`, `names`, `cost`, `dist`, `latency`, `staleness` |

*Normative extension rule:* Checking code written by a program (user facets, transfer rules, reductions, tactics, or reflection decision procedures) may **reject**, **propose**, or **hint**; it **never asserts** an axiom. Only the language specification introduces `Axiom`. A proposed evidence fact enters the constraint store at the grade of the soundness law that justifies it; below proof grade it licenses no check elimination or rewrite.

### 2.2 Core Prelude Structs

A user-defined facet is an ordinary compile-time value of the prelude struct `Facet(E, V)` backed by a `Lattice(E)` value. No dedicated `facet` keyword exists.

```zed
struct Lattice(E) {
  le:     (E, E) -> bool,
  join:   (E, E) -> E,
  top:    E,
  meet:   ((E, E) -> E | #empty) | #none,
  widen:  (E, E) -> E = join,
  narrow: (E, E) -> E = (a, b) -> b,
  law reflexive(a: E) = le(a, a),
  law antisymmetric(a: E, b: E) = (le(a, b) && le(b, a)).implies(a == b),
  law transitive(a: E, b: E, c: E) = (le(a, b) && le(b, c)).implies(le(a, c)),
  law topAbove(a: E) = le(a, top),
  law joinAbove(a: E, b: E) = le(a, join(a, b)) && le(b, join(a, b)),
  law joinLeast(a: E, b: E, c: E) = (le(a, c) && le(b, c)).implies(le(join(a, b), c)),
  law meetGreatest(a: E, b: E, c: E) = match meet {
    #none -> true,
    m     -> match m(a, b) {
      #empty -> !(le(c, a) && le(c, b)),
      d      -> le(d, a) && le(d, b) && (le(c, a) && le(c, b)).implies(le(c, d)),
    },
  },
  law widenAbove(a: E, b: E) = le(a, widen(a, b)) && le(b, widen(a, b)),
  law narrowBetween(a: E, b: E) = le(b, a).implies(le(b, narrow(a, b)) && le(narrow(a, b), a)),
}

type UnaryOp  = #neg | #abs | #not;
type BinaryOp = #add | #sub | #mul | #div | #mod | #and | #or;

struct Facet(E, V) {
  kind:        #semantic | #evidence | #hint,
  lattice:     Lattice(E),
  holds:       ((E, V) -> bool) | #none where (holds is #none) == (kind != #evidence) = #none,
  evalUnary:   (UnaryOp, V) -> V,
  evalBinary:  (BinaryOp, V, V) -> V,
  transfer:    (UnaryOp, (E,)) -> E | (BinaryOp, (E, E)) -> E,
  abstract:    ((Zir, Zir, (Zir) -> E) -> E) | #none = #none,
  project1:    (UnaryOp, (E, E), int[0..=1]) -> E =
    (op, (a, _), i) -> if i == 1 { transfer(op, (a,)) } else { lattice.top },
  project2:    (BinaryOp, (E, E, E), int[0..=2]) -> E =
    (op, (a, b, _), i) -> if i == 2 { transfer(op, (a, b)) } else { lattice.top },
  shares:      (E) -> #constant(V) | #none = e -> #none,
  show:        ((E, Zir) -> Zir) | #none = #none,
  reject:      ((E, E, Zir) -> Rejection(_)) | #none = #none,
  printedForm: #annotation | #with = #with,
  typeChange:  (Type) -> Type = t -> t,
  removable:   bool = false,
  repeatable:  bool where !(repeatable && removable) = false,
  law transferMono1(op: UnaryOp, a: E, c: E) =
    lattice.le(a, c).implies(lattice.le(transfer(op, (a,)), transfer(op, (c,)))),
  law transferMono2(op: BinaryOp, a: E, b: E, c: E, d: E) =
    (lattice.le(a, c) && lattice.le(b, d)).implies(lattice.le(transfer(op, (a, b)), transfer(op, (c, d)))),
  law projectMono1(op: UnaryOp, a: E, r: E, c: E, s: E, i: int[0..=1]) =
    (lattice.le(a, c) && lattice.le(r, s)).implies(
      lattice.le(project1(op, (a, r), i), project1(op, (c, s), i)),
    ),
  law projectMono2(op: BinaryOp, a: E, b: E, r: E, c: E, d: E, s: E, i: int[0..=2]) =
    (lattice.le(a, c) && lattice.le(b, d) && lattice.le(r, s)).implies(
      lattice.le(project2(op, (a, b, r), i), project2(op, (c, d, s), i)),
    ),
  law topSound(x: V) = match holds { #none -> true, h -> h(lattice.top, x) },
  law transferSound1(op: UnaryOp, a: E, x: V) = match holds {
    #none -> true,
    h     -> h(a, x).implies(h(transfer(op, (a,)), evalUnary(op, x))),
  },
  law transferSound2(op: BinaryOp, a: E, b: E, x: V, y: V) = match holds {
    #none -> true,
    h     -> (h(a, x) && h(b, y)).implies(h(transfer(op, (a, b)), evalBinary(op, x, y))),
  },
  law projectSound1(op: UnaryOp, a: E, r: E, x: V) = match holds {
    #none -> true,
    h     -> (h(a, x) && h(r, evalUnary(op, x))).implies(
      h(project1(op, (a, r), 0), x) && h(project1(op, (a, r), 1), evalUnary(op, x)),
    ),
  },
  law projectSound2(op: BinaryOp, a: E, b: E, r: E, x: V, y: V) = match holds {
    #none -> true,
    h     -> (h(a, x) && h(b, y) && h(r, evalBinary(op, x, y))).implies(
      h(project2(op, (a, b, r), 0), x)
        && h(project2(op, (a, b, r), 1), y)
        && h(project2(op, (a, b, r), 2), evalBinary(op, x, y)),
    ),
  },
  law meetSound(a: E, b: E, x: V) = match (holds, lattice.meet) {
    (#none, _) -> true,
    (_, #none) -> true,
    (h, m)     -> (h(a, x) && h(b, x)).implies(match m(a, b) { #empty -> false, c -> h(c, x) }),
  },
  law sharesSound(e: E, x: V) = match (holds, shares(e)) {
    (#none, _)        -> true,
    (_, #none)        -> true,
    (h, #constant(c)) -> h(e, x).implies(x == c),
  },
}

struct Reduction(E, R, V) {
  of:     Facet(E, V),
  from:   Facet(R, V),
  reduce: (E, R) -> E,
  law reduceMono(e: E, e2: E, r: R, r2: R) =
    (of.lattice.le(e, e2) && from.lattice.le(r, r2)).implies(of.lattice.le(reduce(e, r), reduce(e2, r2))),
  law reduceSound(e: E, r: R, x: V) = match (of.holds, from.holds) {
    (#none, _) -> true,
    (_, #none) -> true,
    (h, g)     -> (h(e, x) && g(r, x)).implies(h(reduce(e, r), x)),
  },
}

struct Rejection(W) {
  site:    Zir,
  witness: W,
  menu:    [Zir],
}
```

**Example (user evidence facet):**

```zed
type Parity = #even | #odd | #either;

parity: Facet(Parity, int) = Facet(
  kind: #evidence,
  lattice: flat([#even, #odd], top: #either),
  holds: (p, x) -> match p { #even -> x mod 2 == 0, #odd -> x mod 2 == 1, #either -> true },
  transfer: (op, es) -> match (op, es) {
    (#neg, (a,)) -> a,
    (#add, (a, b)) -> if a == #either || b == #either { #either } else if a == b { #even } else { #odd },
    (#mul, (a, b)) -> if a == #even || b == #even { #even } else if a == #odd && b == #odd { #odd } else {
      #either
    },
    _ -> #either,
  },
);

half(x: int with parity(#even)) = x div 2;

doubled(n: int with parity(#odd)) = half(n + n);  // Proved via case split + residue algebra

prod(n: int with parity(#odd), m: int with parity(#even)) = half(n * m);

seven = 7 with parity(#odd);  // Obligation holds(#odd, 7) discharged at rung 1
```

*Normative rules for checker-stage user code:* Every user facet, `Reduction`, tactic, or `decide` procedure runs inside compiler acceptance and must satisfy three conditions before execution:
1. **Algebraic totality:** Every loop and recursion in it (and its transitive callees) has checked structural descent or a verified `@measure`; `@fuel` does not satisfy this requirement.
2. **Compile-time stage:** No port operation is reachable from it.
3. **Definite verdict:** Its partial evaluation (`mix`) over the checked program produces a concrete verdict without leaving residual dynamic branches.

User checker tables are specialized once per content-addressed declaration via `mix(checker, tables)` ([Interleaved Check and Partial Evaluation](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md)). Core checking uses **zero heuristic precision budgets or wall-clock timeouts**: every built-in checker domain is exact and polynomial ($O(n \log n)$ target), issuing a deterministic structural refusal whenever an obligation leaves its fragment ([Domains and Solvers](./02-domains-and-solvers.md)).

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

All `24` prelude facets are registered in `crates/zed-types/src/facet/prelude.rs` (`PRELUDE_ROWS`, `PRELUDE_FACET_COUNT = 24`), and `34` of the `35` language-defined facts below are registered in `crates/zed-types/src/facet/prelude_facts.rs` (`LANG_FACTS`, while `@intrinsic` is validated directly in `crates/zed-check/src/intrinsics.rs` and `crates/zed-zir/src/intrinsics.rs`). The table below records both the normative category and the live compiler enforcement status of every entry:

| Category | Names & Live Compiler Enforcement Status |
|---|---|
| **Prelude facets (`24`, `zed-types/src/facet/prelude.rs`)** | **Enforced in `zed-check` (and downstream passes where noted) (`23`):** `units` & `assumedUnits` (`unit_check/`, `algebras/`, `linalg/`, `tensor/`, `cost_check/units.rs`), `taint` (`taint/`, `effects/`, `ffi/`, `zed-stage/src/bta/`), `inexact` & `precision` (`inexact/`, `approx/compat.rs`), `order` (`order_facet/`, `unit_check/user_facet.rs`), `names` (level-name propagation & introspection in `group.rs`, `introspect/queries.rs`, `effects/facts.rs`), `reducer` (`gen/indexed_piecewise.rs`), `bits` & `endian` (`zed-syntax/src/user_grammar/parse_facets.rs`, `ffi/unit_fields.rs` for `bits`, `effects/facts.rs`), `layout` (`layout/`, `ffi/unit.rs`), `store` (`store_schema/`, `order_facet/capability.rs`, `effects/`, `taint/`, `zed-stage/src/spec/eval_facts.rs`), `mustConsume` (`ports_consume.rs`, `gen.rs`, lowered in `elab/`), `associative` / `commutative` / `idempotent` / `injective` (`obligations/`, `effects/idempotent_ast.rs`, `ports_consume/facets.rs`, `witness/body_verify.rs`, `zed-verify/src/discharge/`), `cost` / `fused` / `noalloc` / `preallocated` / `stack` (`cost_check/`, `descent/`, `zed-verify/src/cost_cert.rs`), `memoized` (`obligations/call_loc*`, `effects/facts.rs`, `zed-stage/src/reactive/model.rs`, `zed-rt/src/memo.rs`).<br>**Registered in `zed-types` + runtime arena API only (no surface AST annotation handler in `zed-check`) (`1`):** `memoizationArena` (`zed-rt/src/memo/{arena,concurrent}.rs::MemoArena` / `ConcurrentMemoArena`, `zed-driver/src/dirty_cone/`). |
| **Language-defined: Trust (`7`)** | **Enforced in `zed-check` (`5`):** `@assume` (`obligations/`, `witness/body_verify.rs`, `facet/stage.rs`, `zed-verify/src/discharge/`), `@sanitizer` (`taint/{transfer,sinks}.rs`, `effects/facts.rs`), `@cryptosafe` (end-to-end across `zed-check`, `zed-stage/src/spec/crypto.rs`, `zed-codegen`, `zed-verify`), `@foreign` (`ffi/`, `effects/`, `taint/`, `order_facet/nonblocking.rs`, `zed-codegen/src/ffi_call/`), `@stateless` (`order_facet/nonblocking.rs`).<br>**Registered in `zed-types` + IR/model API only; parsed/reserved in surface `zed-check` (`2`):** `@borrowed` (modeled in `zed-check/src/ffi/model.rs::ParamOwnership::Borrowed`, `zed-zir` `AliasClass::Borrowed`, `zed-codegen/src/ffi_call/plan_types.rs`), `@fair` (modeled in `zed-verify/src/discharge/lattice.rs`). |
| **Language-defined: Build (`6`)** | **Enforced in `zed-syntax` / `zed-check` / `zed-driver` / `zed-codegen` (`4`):** `@hash` (`zed-syntax/src/parser/decl.rs`, `zed-driver/src/{pin_ops,pin_workflow,workspace_loader,workspace_diags}.rs`, `zed-stage/src/bta/`), `@export` (`ffi/`, `facet/attach.rs::validate_export_repeatable_set`, `elab/reach.rs`, `zed-codegen/src/ffi_export/`), `@intrinsic` (end-to-end across `zed-check/src/intrinsics.rs`, `elab/lower_intrinsic.rs`, `zed-zir/src/intrinsics.rs`, `zed-codegen/src/intrinsics*.rs`), `@deprecated` (`obligations/{deprecated,deprecated_repair}.rs`, `W_DEPRECATED`).<br>**Enforced in pure-Zed `zed/tooling/` (`1`):** `@docHidden` (`zed/tooling/doc_cover/doc_gen.zed`; registered in `zed-types`, parsed/reserved in Rust `zed-check`).<br>**Registered in `zed-types`; parsed/reserved in Rust `zed-check` (`1`):** `@name` (declaration introspection `T::name` / `f::name` is handled by `introspect/queries.rs::read_decl_name`). |
| **Language-defined: Proof & Verification (`8`)** | **Enforced in `zed-check` (`6`):** `@measure` (`descent/{annots,numeric_measure,facts_expr,loops/variant}.rs`; also accepts `@decreases`), `@fuel` (`descent/`, lowered in `zed-codegen/src/ssa_lower_fuel/`), `@exhaustive` (`obligations/{check,check_diag,surface_poly}.rs`), `@ensure` & `@invariant` (`infer_decl.rs`, `infer_local_decl.rs`, `obligations/`, `erased/`), `@equivalent` (end-to-end across `cost_check/equiv.rs`, `intrinsics/query_walk.rs`, `zed-stage/src/{mix/equiv*,intrinsics_stage.rs}`).<br>**Enforced in `zed-stage` (`1`):** `@decides` (`zed-stage/src/decides.rs` post-`mix` normalizer registry + `zed-check/src/theories/chain*.rs`; registered in `zed-types`, no surface AST `@decides` decl-scanner in `zed-check`).<br>**Registered in `zed-types`; parsed/reserved as standalone annotation in `zed-check` (`1`):** `@exact` (exact precision is checked via `#exact` inside `with precision(#exact)` / `with inexact(false)` in `inexact/ast_parse.rs`). |
| **Language-defined: Numerics & Approximation (`3`)** | **Enforced in `zed-check` (`2`):** `@approx` (`approx/`, `inexact/ast_parse.rs`, `error_bounds/annot.rs`, `zed-codegen/src/approx_math/`), `@checked` (`infer_decl.rs`, `infer_local_decl.rs`).<br>**Registered in `zed-types` + modeled in pure-Zed `zed/backend/` (`1`):** `@exactEmulate` (`zed/backend/approx_quant.zed` Ozaki II dispatch planner; parsed/reserved in Rust `zed-check`). |
| **Language-defined: Effects & Runtime (`11`)** | **Enforced in `zed-check` (`5`):** `@log` (`obligations/call_loc*`, `block_check/`, `ports_consume/facets.rs`), `@nonblocking` (`ports.rs`, `ports_consume/`, `order_facet/{analyze,nonblocking}.rs`), `@timeout` (`ports.rs`, `ports_consume/facets.rs`, `cost_check/diag.rs`, `zed-codegen/src/atom_table.rs`), `@after` (`effects/{demand_cone_state,par_bool_diag,idempotent_ops}.rs`), `@retry` (`ports_consume/facets.rs`, `effects/idempotent_ops.rs`).<br>**Registered in `zed-types` + FFI plan model only (`1`):** `@thread` (`zed-codegen/src/ffi_call/plan_types.rs::ForeignExecutionModel::DedicatedThread`; parsed/reserved as surface AST annotation in `zed-check`).<br>**Registered in `zed-types`; parsed/reserved in Rust `zed-check` (`5`):** `@durable`, `@target` (distinct from enforced `target::has_intrinsic` / `target::intrinsics` queries in §3), `@require`, `@recovery`, `@concurrency`. |

*Note on additional enforced annotations:* Beyond the `24` prelude facets and `35` language-defined facts in the table above, `zed-check` also parses and enforces specialized surface/FFI/specification annotations documented in their respective chapters: `@pure`, `@total`, `@erased`, `@grants`, `@onAbort`, `@idempotentWrite` (alias of `@idempotent` on external-write declarations, plus `@foreign(idempotentWrite: true)` in `effects/idempotent_ast.rs`), `@packed`, `@align`, `@wireLayout`, `@monotone`, and `@orderIndependent` (`crates/zed-check/src/{descent,effects,erased,ffi,fix_check,order_facet,ports_consume,taint}/`).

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
| **Attached & derived facts (`58` registry names)** | All `24` prelude facets (`::units`, `::precision`, `::taint`, `::associative`, `::cost`, ...) + `34` `LANG_FACTS` (`::timeout`, `::export`, ...) | **Static classification & stage checking** (`classify_double_colon_read`, `unit_check/user_facet.rs::UserFacetChecker::check_read_stage` rejecting runtime reads of `#evidence` facets, `zed-stage/src/bta/shape.rs::HintFacetRead`, and domain passes in `zed-check/src/{unit_check,taint,inexact,cost_check,obligations,ports_consume}/`); not lowered as general runtime `Expr::ReadFacet` values in `elab`. |
| **Collection level metadata (`10` built-in names)** | `::domain`, `::card`, `::len`, `::u8`, `::chars`, `::codepoints`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd` | **Classified & statically tracked** in `introspect/queries.rs`, `cost_check/` (`::len`, `::card`), and `taint/transfer.rs` (`::len`, `::card`, `::domain`). At runtime in `elab`, loop/generation `::len` lowers via `elab/lower_gen.rs`, whereas general collection lengths/domains currently lower via method forms (`.len()`, `.count()`, `.domain()`) and string-view `::` reads (`::u8`, `::chars`, `::codepoints`, `::nfc`–`::nfkd`) are static classification entries only (not yet runtime `Expr::ReadFacet` ZIR ops). |
| **Loop / generation frame reads (`2`)** | `loop::len`, `loop::frames` (and `with bound(k)`) | **Enforced & lowered end-to-end** across `zed-check/src/gen/facet_check.rs`, `elab/lower_gen.rs`, `elab/lower_gen/resume.rs`, and `elab/kernel_bridge_flow/gen_loop.rs`. |
| **Target intrinsic queries (`2`)** | `target::has_intrinsic("<id>")`, `target::intrinsics` | **Enforced & staged/lowered end-to-end** (`crates/zed-check/src/intrinsics.rs` requiring `@equivalent`, `elab/lower_intrinsic.rs`, `zed-stage/src/intrinsics_stage.rs`, `zed-codegen/src/intrinsics*.rs`). |

---

## 4. Physical Units Algebra

### 4.1 Vector Space Model and Decidable Inference

A physical unit grades any numeric carrier (`int`, fixed-width integers, `rat`, floating-point formats, fixed-point formats, quantized numbers, and the normed division algebras in [Numerics and Approximation](./05-numerics-and-approx.md)). Mathematically, a unit is an element of the vector space $\mathbb{Q}^n$ over declared coordinates (base names and scaled names), paired with an optional **kind** atom, an optional **point offset**, or a **logarithmic base**.

- The dimensionless unit `1` (also accepted as `""`) is the zero vector $\mathbf{0} \in \mathbb{Q}^n$.
- Rational exponents are first-class (`sqrt` of `m^3` yields `m^(3/2)`; noise density `V/Hz^(1/2)`).
- **Alias expansion vs scaled coordinates:** An alias (factor `1`, `piPower: 0`, `offset: 0`) expands recursively to its definition before comparing vectors (`N m`, `J`, `W s`, and `kg m^2/s^2` are identical). A scaled name (`km`, `h`, `kB`) remains its own coordinate, so `km + m` is rejected; conversion is explicit via `.to(...)` (or lossless argument rescaling, §4.7).
- **Generic unit inference:** A polymorphic function such as `sq(x) = x * x` introduces unit variables (`u -> u^2`). Checking solves linear equations over $\mathbb{Q}$ in the exponent vectors via Gaussian elimination, yielding a unique most-general solution (particular solution plus kernel basis as fresh unit variables). Unit checking is decidable in polynomial time and uses no lattice structure.

#### Per-Operator Transfer Rules (Linear Units)

| Operation | Operand Unit Requirement | Result Unit |
|---|---|---|
| `a * b`, `a / b`, `a div b` | Any non-point, non-log units $u, v$ | $u + v$ (for `*`) or $u - v$ (for `/`, `div`); kinds handled per §4.9 |
| `x ^ e` | Compile-time `int`, `rat`, or decimal literal `e` (read as exact decimal); otherwise both operands in `1` (no kind) | $e \cdot u$ |
| `sqrt(x)` | Non-point, non-log unit $u$ | $\frac{1}{2} u$ (no kind) |
| `+`, `-`, `min`, `max`, `mod`, `floatMod`, `gcd`, `hypot`, `clamp` | Identical unit vectors and identical kinds (point-unit rules in §4.10) | Shared unit and kind |
| `fma(a, b, c)` | Same as `a * b + c` | Unit of `a * b + c` |
| `==`, `!=`, `<`, `<=`, `>`, `>=` | Equal full base expansions and equal kinds (§4.11 exact cross-unit comparison) | `bool` (unitless) |
| Unary `-`, `abs`, `floor`, `ceil`, `round`, `trunc`, `awayFromZero`, `T(x)` | Non-point for `-`, `abs`; any linear unit for rounding & casts | Same unit and kind |
| `shl(x, k)`, `shr(x, k)` | `k` in `1` (no kind) | Same unit and kind as `x` |
| `bitAnd`, `bitOr`, `bitXor`, `popcount`, bitwise ops | All operands in `1` (no kind) | `1` (no kind) |
| `sin`, `cos`, `tan` | `1` or `rad` (no kind) | `1` (no kind) |
| `asin`, `acos`, `atan` | `1` (no kind) | `rad` |
| `atan2(y, x)` | Equal non-point, non-log units and kinds | `rad` |
| `exp`, `sinh`, `cosh`, `tanh`, `log1p`, `expm1` | `1` (no kind) (or `log(u)` for `exp`, §4.12) | `1` (or `u` for `exp(log(u))`) |
| `log`, `log2`, `log10` | Non-point unit $u$ with no kind | `log(u)`, `log2(u)`, `log10(u)` (§4.12; `1` when $u = 1$) |
| Reduction `>< (+)` | Elements of uniform unit $u$ | $u$ |
| Reduction `>< (*)` | Elements in `1` unless level length is a compile-time constant $k$ | `1` (or $u^k$ for constant length $k$) |

Unannotated numeric literals and unitless values carry no unit fact; they act as `1` (no kind) everywhere except when meeting a value carrying `assumedUnits(u)` (§4.6). On a value that already has a unit fact (including `1`), `with units(t)` checks equality rather than assigning (`(d / d) with units("%")` is rejected, offering `(d / d).to("%")`).

### 4.2 `UnitText` Grammar

The argument to `units(...)`, `assumedUnits(...)`, and `.to(...)` must be a compile-time string matching the `UnitText` grammar:

```zed
type NonzeroDigit = Utf8String matching grammar { "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" };

type Nonzero = Utf8String matching grammar { "0"* NonzeroDigit digit* };

type UnitSym = Utf8String matching grammar { "°" alpha* | "%" | "℃" | "′" | "″" | "'" | "\"" };

type UnitName = Utf8String matching grammar { alpha (alpha | digit | "_")* | UnitSym };

type UnitKind = Utf8String matching grammar { "#" alpha (alpha | digit | "_")* };

type UnitPower = Utf8String matching grammar { "-"? digit+ | "(" "-"? digit+ "/" Nonzero ")" };

type UnitFactor = Utf8String matching grammar { UnitName ("^" UnitPower)? };

type UnitProduct = Utf8String matching grammar { UnitFactor sep (" " | "*" | "·") };

type UnitDenom = Utf8String matching grammar { UnitFactor | "(" UnitProduct ")" };

type UnitLinear = Utf8String matching grammar { (UnitProduct | "1") ("/" UnitDenom)? };

type UnitLog = Utf8String matching grammar { ("log10" | "log2" | "log") "(" UnitLinear ")" };

type UnitText = Utf8String matching grammar { UnitLog | UnitLinear (" " UnitKind)? | UnitKind | "" };
```

*Normative grammar constraints:*
- Accepted examples: `"m^2 s^-1"`, `"kg m/s^2"`, `"J/(kg K)"`, `"m^(3/2)"`, `"1/s"`, `""`, `"μm"`, `"Å"`, `"kΩ"`, `"%"`, `"°C"`, `"N m #torque"`, `"#ratio"`, `"log(m)"`, `"log10(mol/L)"`, `"log2(1/s)"`, `"log(1)"`, `"char16"`.
- Rejected examples: `"J/kg K"` (multi-factor denominator must be parenthesized as `J/(kg K)`), `"m^1.5"` (write `m^(3/2)`), `"m / s"` (no spaces around `/`), `"m^(3/0)"` (zero denominator), `"m #"`, `"N m #torque #energy"` (at most one kind), `"log(m) s"`, `"log(N m #torque)"`, `"ln(m)"`, `"m2"` (digits never write implicit powers; rejected with `m^2` in the repair menu).
- `alpha` matches any Unicode letter (General Category `L`). Both `""` and `"1"` parse to the dimensionless unit printed as `1`.

### 4.3 Unit Declarations (`UnitDef` and `UnitSpelling`)

Every unit name must be declared at top level in scope by a compile-time-constant `UnitDef` or `UnitSpelling`:

```zed
struct UnitDef {
  name:     UnitName,
  unit:     UnitText | #base,
  factor:   rat = 1r,
  piPower:  int = 0,
  offset:   rat = 0r,
  ascii:    UnitName | #none = #none,
  symbols:  [UnitName] = [],
  words:    [UnitName] = [],
  prefixes: [UnitName] = [],
  law positive()        = factor > 0r,
  law baseIsOne()       = (unit == #base).implies(factor == 1r && piPower == 0 && offset == 0r),
  law pointUnprefixed() = (offset != 0r).implies(prefixes == []),
}

struct UnitSpelling { spelling: UnitName, means: UnitText }
```

- **Classification:**
  - `unit: #base` defines a new coordinate axis in $\mathbb{Q}^n$. (`unit` has no default so omitting a definition cannot silently mint a new coordinate.)
  - `factor == 1r && piPower == 0 && offset == 0r` with a `UnitText` defines an **alias** (expanded away before comparison; preserves any kind in `unit`).
  - `offset != 0r` defines a **point unit** (§4.10), which cannot declare `prefixes`.
  - Any other `UnitDef` defines a **scaled name** (remains its own coordinate; relates to its base only via `.to(...)` or lossless argument rescaling).
- **Binding convention:** Prelude declarations are bound to lowercase camelCase English names ending in `Unit` (e.g., `meterUnit`, `kelvinUnit`, `becquerelUnit`, `char16Unit`) so short symbols never collide with type variables (`K`, `J`) or local identifiers (`m`, `s`). Unit texts always reference symbols/spellings, never binding names.
- **Expansion and import coherence:** Alias expansion runs depth-first with memoized visited-set sharing in $O(\text{total declaration size})$. Cycles (e.g., `J` via `W` via `J`) are rejected, listing every declaration on the cycle. Importing two distinct `UnitDef` declarations for the same name with conflicting fields is rejected at the second import; diamond imports of one declaration are identical. A `UnitDef` inside a local block or depending on runtime values is rejected.

### 4.4 SI and IEC Prefixes, Spellings, and Unicode Rules

**Prefix table (normative):** Zed includes SI prefixes from yocto to yotta in steps of $10^3$, plus centi and deci (excluding deca, hecto, ronna, ronto, quetta, quecto), plus IEC 80000-13 binary prefixes (`Ki`–`Ei`):

| Symbol | ASCII | Name | Factor | | Symbol | ASCII | Name | Factor | | Binary | Name | Factor |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `y` | | yocto | $10^{-24}$ | | `k` | | kilo | $10^3$ | | `Ki` | kibi | $2^{10}$ |
| `z` | | zepto | $10^{-21}$ | | `M` | | mega | $10^6$ | | `Mi` | mebi | $2^{20}$ |
| `a` | | atto | $10^{-18}$ | | `G` | | giga | $10^9$ | | `Gi` | gibi | $2^{30}$ |
| `f` | | femto | $10^{-15}$ | | `T` | | tera | $10^{12}$ | | `Ti` | tebi | $2^{40}$ |
| `p` | | pico | $10^{-12}$ | | `P` | | peta | $10^{15}$ | | `Pi` | pebi | $2^{50}$ |
| `n` | | nano | $10^{-9}$ | | `E` | | exa | $10^{18}$ | | `Ei` | exbi | $2^{60}$ |
| `μ` (or `µ`) | `u` | micro | $10^{-6}$ | | `Z` | | zetta | $10^{21}$ | | | | |
| `m` | | milli | $10^{-3}$ | | `Y` | | yotta | $10^{24}$ | | | | |
| `c` | | centi | $10^{-2}$ | | | | | | | | | |
| `d` | | deci | $10^{-1}$ | | | | | | | | | |

**Spelling table generation (normative):**
1. A unit receives only the prefixes explicitly listed in its `prefixes` field (so the prelude generates `km`, `ms`, `MeV`, `KiB`, while avoiding spurious collisions like `cd` = candela vs centi-day, `Pa` = pascal vs peta-annum, or `ft`/`pt`/`yd`).
2. Each listed prefix generates two spelling forms:
   - Prefix symbol attached to every symbol (`name`, `symbols`) and `ascii` spelling (with micro accepted as U+03BC `μ`, U+00B5 `µ`, and ASCII `u`).
   - Lowercase prefix name attached without space/hyphen to each entry of `words`, once as written and once with the word's first letter capitalized (e.g., `micrometre`, `microMetre`, `micrometer`, `microMeter`, `kiloohm`, `kiloOhm`, `kibibyte`, `kibiByte`).
   - Prefix symbols never attach to words; prefix names never attach to symbols; prefixed names never take a second prefix; plurals (`metres`, `bytes`, `bits`, `codepoints`) are rejected with the singular in the repair menu.
3. **Whole-name lookup:** Every unit name is looked up whole in one prebuilt hash table ($O(\text{length})$ lookup; total table size linear in $(1+q)(s+2w)$). Names are never split heuristically into prefix + stem (so `min` is never milli-inch). Any spelling mapped to two distinct meanings is rejected, naming both declarations. The prelude table contains **948 collision-free entries** (877 physical + 71 information/text), verified by folding lookalike Unicode code points (`U+00B5`→`U+03BC`, `U+212B`→`U+00C5`, `U+2126`→`U+03A9`, `U+2103`→`°C`, `U+212A`/`U+039A`→`K`) and sorting in $O(t \log t)$.
4. **Unicode & ASCII parity:** Every non-ASCII unit symbol has an exact ASCII spelling (`u` for `μ` prefix, `Ang` for `Å`, `Ohm` for `Ω`, `deg` for `°`, `degC` for `°C`, `degK` for `°K`, `arcmin` / `'` for `′`, `arcsec` / `"` for `″`). Because Zed source is NFC-normalized ([Lexical Structure](../02-lexical-and-syntax/01-lexical-structure.md)), U+2126, U+212B, and U+212A normalize before lexing; U+2103 (`℃`) and U+2113 (`ℓ`) are declared in `symbols`. Greek capital Kappa (`Κ`, U+039A) is rejected with `K` in its repair menu. Eponymous units accept capitalized and accented spellings (`ampere`/`Ampere`/`ampère`/`Ampère`, all 8 writings of `angstrom`–`Ångström`, `röntgen`/`Röntgen`/`Roentgen`, `ørsted`/`Ørsted`/`Oersted`).

### 4.5 Complete Prelude Units Reference

Measured physical constants (dalton, solar mass, Planck units, hartree, Bohr radius) live in the constants library, not as units, because their values change with remeasurement. Imperial/US customary units (`ft`, `lb`, `mi`, `°F`) are omitted from the prelude and may be declared in user libraries via `UnitDef`. Decibels/nepers/bels are omitted because they require an explicit reference quantity (§4.12), leaving `B` unambiguously for byte.

| Symbol | ASCII & Words | Value Name | Definition | Prefixed Names | Source |
|---|---|---|---|---|---|
| `m` | `metre`, `meter` | `meterUnit` | `#base` | `fm` `pm` `nm` `μm` `mm` `cm` `dm` `km` | SI |
| `kg` | `kilogram`, `kiloGram` | `kilogramUnit` | `#base` | none | SI |
| `g` | `gram` | `gramUnit` | `1/1000 kg` | `pg` `ng` `μg` `mg` | SI |
| `s` | `second` | `secondUnit` | `#base` | `as` `fs` `ps` `ns` `μs` `ms` | SI |
| `A` | `ampere`, `Ampere`, `ampère`, `Ampère` | `ampereUnit` | `#base` | `fA` `pA` `nA` `μA` `mA` `kA` `MA` | SI |
| `K` | `kelvin`, `Kelvin`, `degK`, `°K` | `kelvinUnit`, `degreeKelvinUnit` | `#base` | `nK` `μK` `mK` | SI |
| `mol` | `mole` | `moleUnit` | `#base` | `fmol` `pmol` `nmol` `μmol` `mmol` `kmol` | SI |
| `cd` | `candela` | `candelaUnit` | `#base` | `mcd` | SI |
| `rad` | `radian` | `radianUnit` | `#base` | `nrad` `μrad` `mrad` | SI |
| `sr` | `steradian` | `steradianUnit` | `#base` | `μsr` `msr` | SI |
| `Hz` | `hertz`, `Hertz` | `hertzUnit` | `1/s` | `μHz` `mHz` `kHz` `MHz` `GHz` `THz` | SI |
| `N` | `newton`, `Newton` | `newtonUnit` | `kg m/s^2` | `pN` `nN` `μN` `mN` `kN` `MN` | SI |
| `Pa` | `pascal`, `Pascal` | `pascalUnit` | `N/m^2` | `μPa` `mPa` `kPa` `MPa` `GPa` | SI |
| `J` | `joule`, `Joule` | `jouleUnit` | `N m` | `nJ` `μJ` `mJ` `kJ` `MJ` `GJ` `TJ` `PJ` `EJ` | SI |
| `W` | `watt`, `Watt` | `wattUnit` | `J/s` | `pW` `nW` `μW` `mW` `kW` `MW` `GW` `TW` | SI |
| `C` | `coulomb`, `Coulomb` | `coulombUnit` | `A s` | `pC` `nC` `μC` `mC` | SI |
| `V` | `volt`, `Volt` | `voltUnit` | `W/A` | `nV` `μV` `mV` `kV` `MV` | SI |
| `F` | `farad`, `Farad` | `faradUnit` | `C/V` | `fF` `pF` `nF` `μF` `mF` | SI |
| `Ω` | `Ohm`, `ohm` | `ohmUnit` | `V/A` | `μΩ` `mΩ` `kΩ` `MΩ` `GΩ` | SI |
| `S` | `siemens`, `Siemens` | `siemensUnit` | `A/V` | `pS` `nS` `μS` `mS` | SI |
| `Wb` | `weber`, `Weber` | `weberUnit` | `V s` | `nWb` `μWb` `mWb` | SI |
| `T` | `tesla`, `Tesla` | `teslaUnit` | `Wb/m^2` | `fT` `pT` `nT` `μT` `mT` | SI |
| `H` | `henry`, `Henry` | `henryUnit` | `Wb/A` | `pH` `nH` `μH` `mH` | SI |
| `Bq` | `becquerel`, `Becquerel` | `becquerelUnit` | `1/s #activity` | `mBq` `kBq` `MBq` `GBq` `TBq` `PBq` | SI |
| `Gy` | `gray`, `Gray` | `grayUnit` | `J/kg #absorbedDose` | `μGy` `mGy` | SI |
| `Sv` | `sievert`, `Sievert` | `sievertUnit` | `J/kg #doseEquivalent` | `nSv` `μSv` `mSv` | SI |
| `kat` | `katal` | `katalUnit` | `mol/s` | `pkat` `nkat` `μkat` `mkat` | SI |
| `°C`, `℃` | `degC`, `celsius`, `Celsius` | `celsiusUnit` | `K`, offset `273.15` (point) | none | SI |
| `min` | `minute` | `minuteUnit` | `60 s` | none | SI |
| `h` | `hour` | `hourUnit` | `3600 s` | none | SI |
| `d` | `day` | `dayUnit` | `86400 s` | none | SI |
| `a`, `yr` | `annum`, `year` | `yearUnit` | `31557600 s` (Julian year) | `ka` `Ma` `Ga`, `kyr` `Myr` `Gyr` | IAU |
| `°` | `deg`, `degree` | `degreeUnit` | `π/180 rad` | none | SI |
| `′` | `arcmin`, `arcminute`, `'` | `arcminuteUnit` | `1/60 °` | none | SI |
| `″` | `arcsec`, `arcsecond`, `"` | `arcsecondUnit` | `1/60 ′` | none | SI |
| `mas` | `milliarcsecond`, `milliArcsecond` | `milliarcsecondUnit` | `1/1000 ″` | none | SI |
| `μas` | `uas`, `microarcsecond`, `microArcsecond` | `microarcsecondUnit` | `1/1000000 ″` | none | SI |
| `turn` | `turn` | `turnUnit` | `360 °` | none | Common |
| `%` | `percent` | `percentUnit` | `1/100 #ratio` | none | SI |
| `ha` | `hectare` | `hectareUnit` | `10^4 m^2` | none | SI |
| `L`, `l`, `ℓ` | `litre`, `liter` | `literUnit` | `1/1000 m^3` | `nL` `μL` `mL` `cL` `dL` | SI |
| `t` | `tonne` | `tonneUnit` | `1000 kg` | `kt` `Mt` `Gt` | SI |
| `eV` | `electronvolt` | `electronvoltUnit` | `1.602176634×10^-19 J` | `μeV` `meV` `keV` `MeV` `GeV` `TeV` `PeV` `EeV` | SI |
| `au` | `astronomicalUnit` | `astronomicalUnitUnit` | `149597870700 m` | none | IAU |
| `ly` | `lightyear` | `lightyearUnit` | `9460730472580800 m` | `kly` `Mly` `Gly` | IAU |
| `pc` | `parsec` | `parsecUnit` | `648000/π au` | `kpc` `Mpc` `Gpc` | IAU |
| `Å` | `Ang`, `angstrom`–`Ångström` (8 forms) | `angstromUnit` | `10^-10 m` | none | NIST 811 |
| `b` | `barn` | `barnUnit` | `10^-28 m^2` | `ab` `fb` `pb` `nb` `μb` `mb` | NIST 811 |
| `Ci` | `curie`, `Curie` | `curieUnit` | `3.7×10^10 Bq` | `pCi` `nCi` `μCi` `mCi` `kCi` | NIST 811 |
| `R` | `roentgen`, `Roentgen`, `röntgen`, `Röntgen` | `roentgenUnit` | `2.58×10^-4 C/kg` | `μR` `mR` | NIST 811 |
| `radiationRad` | | `radiationRadUnit` | `1/100 Gy` | none | NIST 811 |
| `rem` | | `remUnit` | `1/100 Sv` | `mrem` | NIST 811 |
| `D` | `debye`, `Debye` | `debyeUnit` | `10^-21/299792458 C m` | none | IUPAC |
| `Jy` | `jansky`, `Jansky` | `janskyUnit` | `10^-26 W/(m^2 Hz)` | `nJy` `μJy` `mJy` | IAU |
| `erg` | | `ergUnit` | `10^-7 J` | none | CGS |
| `dyn` | `dyne` | `dyneUnit` | `10^-5 N` | none | CGS |
| `P` | `poise`, `Poise` | `poiseUnit` | `1/10 Pa s` | `cP` | CGS |
| `St` | `stokes`, `Stokes` | `stokesUnit` | `10^-4 m^2/s` | `cSt` | CGS |
| `Gal` | `galileo`, `Galileo` | `galileoUnit` | `1/100 m/s^2` | `μGal` `mGal` | CGS |
| `G` | `gauss`, `Gauss` | `gaussUnit` | `10^-4 T` | `μG` `mG` `kG` | CGS |
| `Mx` | `maxwell`, `Maxwell` | `maxwellUnit` | `10^-8 Wb` | none | CGS |
| `Oe` | `oersted`, `Oersted`, `ørsted`, `Ørsted` | `oerstedUnit` | `250/π A/m` | `kOe` | CGS |
| `bar` | | `barUnit` | `10^5 Pa` | `mbar` `kbar` `Mbar` | NIST 811 |
| `atm` | `atmosphere` | `atmosphereUnit` | `101325 Pa` | none | NIST 811 |
| `Torr` | `torr` | `torrUnit` | `101325/760 Pa` | `μTorr` `mTorr` | NIST 811 |
| `mmHg` | | `millimeterOfMercuryUnit` | `133.322387415 Pa` | none | NIST 811 |
| *(spelling)* | `micron` | `micronUnit` | `μm` | none | NIST 811 |
| *(spelling)* | `fermi`, `Fermi` | `fermiUnit` | `fm` | none | NIST 811 |
| *(spelling)* | `kilohm` | `kilohmUnit` | `kΩ` | none | NIST 811 |
| *(spelling)* | `megohm` | `megohmUnit` | `MΩ` | none | NIST 811 |
| *(word)* | `darcy`, `Darcy` | `darcyUnit` | `9.869233×10^-13 m^2` | none | Common |
| *(word)* | `svedberg`, `Svedberg` | `svedbergUnit` | `10^-13 s` | none | Common |
| `B` | `byte` | `byteUnit` | `#base` | `kB`–`YB`, `KiB`–`EiB` | IEC |
| `bit` | | `bitUnit` | `1/8 B` | `kbit`–`Tbit`, `Kibit`–`Tibit` | IEC |
| `codepoint` | | `codepointUnit` | `#base` | none | Unicode |
| `char16` | | `char16Unit` | `#base` | none | Unicode |

### 4.6 Information, Text, and `assumedUnits(u)`

**Information and text units (normative):**
- Information is its own dimension with base `B` (`byte`) and scaled `bit = 1/8 B`. Ambiguous or colliding spellings `KB`, `Kb`, `Mb`, `Gb`, `bytes`, `bits` are undeclared (`Mb` offers `Mbit` and `MB`; `KB` offers `kB` and `KiB`).
- On `int`, explicit `(n with units("bit")).to("B")` rounds up to $\lceil n/8 \rceil$ whole bytes (`(3 with units("bit")).to("B")` is `1 B`). Because rounding up is lossy when $n \bmod 8 \neq 0$, **it is never applied implicitly** (§4.7). Every other `int` conversion (`GB` to `GiB`, `bit` to `kB`) requires an exact integer ratio. On `rat` and floats, all information conversions are exact (`3 bit` = `3/8 B`).
- Text defines three incompatible count units: `B` for UTF-8 bytes (`s::u8`, `s::char8`, `U8String`), `char16` for UTF-16 code units (`s::chars`), and `codepoint` for Unicode scalar values (`s::codepoints`, default `s::len` on `Utf8String`/`Utf16String`/`Utf32String`). `char` and `chars` are rejected with `char16` and `codepoint` in the menu. Ordinary arrays remain keyed in `1`.
- Prelude `Bytes` is `(int[0..<len] with assumedUnits("B")) -> u8`, so `fs::bytes[path]::len`, `utf8(s)::len`, and `randomBytes(n)::len` carry `B`.

**`assumedUnits(u)` (normative):** `assumedUnits(u)` is a spelling of `units(u)` with a one-bit assumption flag ($O(1)$ per operand) permitting unitless numbers to be read in `u`. Writing both `units(u)` and `assumedUnits(u)` on one declaration is rejected. `assumedUnits(u)` is legal in **exactly three positions** and rejected everywhere else:
1. **Parameter or struct field:** `b: int with assumedUnits("B")`. Inside the body, `b` has unit `B`; unitless arguments bind as `B`; arguments with another unit rescale losslessly (§4.7).
2. **Morphism key type (parenthesized):** `(int[0..<len] with assumedUnits("B")) -> u8`. Bare integer keys (`s::u8[0]`) read in `B`; keys with convertible units rescale losslessly.
3. **Result type:** `f(...) -> int with assumedUnits("B")` (including `::len` of unit-keyed views). A unitless number meeting the result as the other operand of `+`, `-`, `min`, `max`, `==`, `<`/`<=`/`>`/`>=`, `clamp` bounds, range bounds, or a `len` domain refinement is read in `u` (`s::len > 3`, `0..<s::u8::len`, `Utf8String[len 1..=80]`). The assumption bit persists through `+`, `-`, `min`, `max`, `clamp`, unary `-`, `abs`, range keys, `*`/`div` by a unitless number, and name bindings; all other operations drop the assumption bit while keeping the unit.

A value that *already carries* a unit fact interacts with an assumed-unit value by the strict unit rules (`s::len > (3 with units("B"))` and `s::u8::len + (1 with units("kB"))` are rejected). Function subtyping requires a parameter typed `assumedUnits(u)` to be satisfied by a function accepting `units(u)` or `assumedUnits(u)`, whereas a parameter typed `units(u)` accepts only `units(u)`.

### 4.7 Exact, Lossless Argument Rescaling

When an argument carrying unit `v != u` is passed to a parameter, field, morphism key, or annotation argument declared with `units(u)` or `assumedUnits(u)`, the checker rescales `v` to `u` **if and only if** the conversion is exact and lossless:

- Exact integer/rational/float ratio matching `.to(u)` rules (§4.9–§4.10), computed once at compile time (zero runtime cost on constants; one multiply plus optional offset add at runtime).
- **Never implicit when lossy:** Passing `3 with units("bit")` to `int with assumedUnits("B")` is rejected (offering explicit `(3 with units("bit")).to("B")`), whereas `16 with units("bit")` (`2 B`) and `@stack(bytes: 1 with units("Gbit"))` (`125000000 B`) rescale losslessly.
- **Never implicit across kinds:** Passing `J` to `N m #torque` is rejected (offering `.to("N m #torque")`).
- **Never implicit into a point unit from a non-point unit:** Passing `K` to `°C` is rejected (offering `.to("°C")`), whereas `20.0 with units("°C")` passed to `K` rescales to `293.15 K`.
- A parameter declared `units(u)` rejects a unitless argument (offering `assumedUnits(u)` on the parameter or `with units(u)` on the argument). A parameter whose unit is a unit variable never rescales.

This exact lossless argument rescaling is the **sole implicit rescaling** in Zed; arithmetic (`km + m`), return values, and bindings remain strict.

### 4.8 Angles and Kinds

**Angles:** `rad` and `sr` are independent `#base` coordinates (`rad/s != Hz`, `rad^2 != sr`, `N m/rad != J`). Because `.to` never alters exponent vectors, `θ.to("1")` is rejected; removing radians requires explicit division (`r * θ / (1.0 with units("rad"))`, `ω / (2.0 * pi with units("rad"))`). Degrees (`°`), arcminutes (`′`), arcseconds (`″`), `mas`, `μas`, and `turn` are scaled names of `rad`.

**Kinds:** A kind is an interned atom `#name` trailing a unit text (`"N m #torque"`, `"1/s #activity"`, `"#ratio"`), needing no prior declaration and checked in $O(1)$. Prelude kinds: `Bq` (`#activity`), `Gy` (`#absorbedDose`), `Sv` (`#doseEquivalent`), `%` (`#ratio`). Five normative rules govern kinds:
1. Two units are equal iff both their expanded exponent vectors and their kinds are equal (no kind equals only no kind). Thus `J` vs `N m #torque`, `Hz` vs `Bq`, and `Gy` vs `Sv` are rejected under `+`, `-`, `min`, `max`, `==`, and ordering comparisons.
2. `*` and `/` with an operand in `1` (no kind) or `#ratio` preserve the other operand's kind (`2.0 * dose` remains `#absorbedDose`). Every other `*`, `/`, `^`, and `sqrt` drops the kind (producing a new un-kinded quantity). Unary `-`, `abs`, rounding functions, and numeric casts preserve the kind.
3. `.to(t)` is the sole operation that introduces, changes, or drops a kind: `(force * arm).to("N m #torque")`, `(energy / mass).to("Gy")`, `(50r with units("%")).to("1")`.
4. `exp`, hyperbolic functions, `log`/`log2`/`log10`, and trigonometric functions reject non-empty kinds (`log(p.to("1"))`).
5. Shortest-form printing (§4.12) considers only aliases carrying the exact same kind.

### 4.9 Explicit Conversions (`.to(t)`)

`x.to(t)` requires `t` to be a compile-time `UnitText` whose full base-expanded exponent vector equals `x`'s expanded vector (otherwise rejected with the missing ratio). The exact factor is computed symbolically as $r \cdot \pi^k \cdot \prod p_i^{q_i}$ ($r \in \mathbb{Q}_{>0}$, $k \in \mathbb{Z}$, $q_i \in \mathbb{Q}$):
- On `rat`: the exact factor must be rational ($k = 0$ and all $q_i \in \mathbb{Z}$); `(1r with units("pc")).to("m")` and `km^(1/2)`→`m^(1/2)` are rejected, naming the irrational factor.
- On `int`: the exact factor must also be an integer (except `bit`→`B`, which yields $\lceil n/8 \rceil$); `m`→`km` is rejected, offering conversion to `rat` first.
- On floats: the exact composite ratio is computed symbolically and rounded **once** to the target format before multiplying.

### 4.10 Affine Point Units

A unit with `offset != 0r` (`°C`, offset `273.15 K`) represents an affine reading rather than a linear magnitude. Four normative rules apply ($O(1)$ per operation):
1. **Reading − Reading:** Subtracting two readings in the same point unit yields a difference in the underlying linear unit (`°C - °C` → `K`), canceling offsets exactly.
2. **Reading ± Difference (and Difference + Reading):** Adding or subtracting a difference in the underlying linear unit (after alias expansion, e.g., `K`, `degK`, `°K`) yields a reading in the point unit, dividing by the point unit's scale factor if non-unit. Scaled names (`mK`) do not convert implicitly.
3. **Forbidden linear operations:** `reading + reading`, `-reading`, `abs(reading)`, and any product, quotient, power, or `sqrt` involving a point unit are rejected (offering `t.to("K")`). Unit variables cannot instantiate to a point unit inside a product.
4. **Comparisons & extrema:** Two readings in point units sharing one underlying linear unit compare via `==`, `!=`, `<`, `<=`, `>`, `>=` (and `min`/`max` when in one point unit) by removing offsets and scaling exactly. Comparing a reading against a non-point unit (`°C > K`) is rejected (offering `t.to("K") > x` first, then `t > x.to("°C")`) because `K` is ambiguous between an absolute reading and a difference.

### 4.11 Exact Cross-Unit Comparisons

`==`, `!=`, `<`, `<=`, `>`, and `>=` on two operands of **one numeric type** whose units share equal full base expansions and equal kinds compare the exact physical quantities without mutating either operand's unit:
- If one unit is an exact integer multiple of the other, both compare in the finer unit (`m` vs `km` compares in `m`; `B` vs `bit` compares in `bit`). Otherwise both reduce to scale `1` (`GiB` vs `GB` compares in `B`).
- On `int` and `rat`: compare $x \cdot p$ vs $y \cdot q$ (where $p/q$ is the reduced ratio) in exact compile-time-sized arithmetic. Thus `(7 with units("bit")) < (1 with units("B"))` is `true` even though `(7 with units("bit")).to("B")` rounds up to `1 B`.
- On floats: compare exact products using one `fma` error-free transformation when $p, q$ are exact in the format and neither overflows/underflows (ordering equal rounded products by their exact FMA residuals), falling back to exact significand-and-exponent integer products. NaN propagates per IEEE 754.
- **Four rejections:** (1) irrational ratios (`deg` vs `rad`, `pc` vs `m`) are rejected on all numeric types, offering explicit `.to(...)` on either side; (2) differing kinds are rejected; (3) point reading vs non-point value is rejected; (4) mismatched numeric types (`int` vs `f64`) are rejected, offering `f64(x)` only when `x`'s static domain fits losslessly (`±2^53` for `f64`), else comparing in `rat`.

### 4.12 Logarithmic Units

`log(x)`, `log2(x)`, and `log10(x)` on a non-point unit `u` with no kind produce logarithmic units `log(u)`, `log2(u)`, and `log10(u)` (base $b \in \{e, 2, 10\}$ paired with exponent vector $u$; `log_b(1)` normalizes to `1`). Six normative rules enforce invariance under unit rescaling ($\log_b(k x) = \log_b(x) + \log_b(k)$):
1. `log_b(u) + log_b(w)` → `log_b(u w)`; `log_b(u) - log_b(w)` → `log_b(u/w)`; `± 1` keeps `log_b(u)`; unary `-` yields `log_b(1/u)`.
2. Multiplication by a compile-time `int`, `rat`, or decimal literal `k` gives `log_b(u^k)`; division by `k` gives `log_b(u^(1/k))`. Scaling by a runtime value is rejected.
3. Comparisons (`==`..`>=`), `min`, `max` require matching logarithmic units; rounding functions preserve the logarithmic unit. Comparing `log(m)` with bare `0.0` is rejected (write `y > log(1.0 with units("m"))`).
4. `exp(y)` maps `log(u)`→`u`; `2.0^y` maps `log2(u)`→`u`; `10.0^y` maps `log10(u)`→`u`. Base mismatches are rejected with matching base or `.to(...)` in the menu.
5. Products/quotients of two logarithmic units, powers, `abs`, `sqrt`, nested logs, and unit-variable instantiation to a logarithmic unit are rejected.
6. `.to` converts between logarithmic units of the same base-expanded dimension by adding $\log_b(\text{ratio})$ and scaling by $\log_{b_2}(b_1)$ (exact single rounding on floats; irrational terms rejected on `rat`).

### 4.13 Canonical Printing, $O(d \log d)$ Shortest Form, and String Formatting

- **Written preservation:** Values retain their written unit expression through `*`/`/` cancellation for diagnostic derivations.
- **Canonical base form:** Aliases expanded, scaled names and kind preserved; positive-exponent names in Unicode code-point order (or `1`), then `/` and negative-exponent names (parenthesized if $>1$), bare integer powers, parenthesized rational powers, trailing `#kind`. Single scaled names carrying their own declaration's kind print bare (`%`, `kBq`).
- **$O(d \log d)$ single-alias shortest form:** Diagnostics print base form followed in parentheses by the shortest form if distinct (`kg m^2/s^2 (J)`). Because general minimum-factor alias decomposition is NP-hard, Zed searches exactly over the base form, $A^p$, and $A^p b^q$ (one alias $A$ of the same kind, one base/scaled coordinate $b$, nonzero $p, q \in \mathbb{Q}$). Ties break by: base form first, then prelude priority (`N`, `J`, `W`, `Pa`, `Hz`, `C`, `V`, `Ω`, `F`, `S`, `Wb`, `T`, `H`, `kat`), then program aliases in code-point order, then `b` in code-point order. Normalized direction vectors and 1-coordinate-deleted directions are indexed once in a hash-consed unique-representation treap per kind ($O(\sum s \log s)$ build, $O(d \log d)$ query per unit of support $d$).
- **Byte printing:** Diagnostic byte counts print in `B` followed in parentheses by the unique decimal or binary prefixed byte unit giving the smallest integer $\ge 1$ when exact (`8388608 B (8 MiB)`, `125000000 B (125 MB)`, `1536 B`). No tie is possible because $1000^a \neq 1024^b$ for all $a, b \ge 1$.
- **String interpolation (`"${x}"`):** Formats the number, one space, and its unit (`"3 m"`, `"25 %"`, `"23 B"`), omitting the space before angular `°`, `′`, and `″` per SI Brochure §5.4.3. Unitless values and `1` with no kind print bare; `"${x without units("m")}"` strips the unit explicitly.

---

## 5. Ordering and Level Facets

- **`order(...)`** is a `#semantic`, `removable: true` level facet governing traversal, indexing, and reduction order on keyed collections. Unlike `units` and `taint`, `order(...)` participates in typing but **not** in value equality (`==` ignores collection order; see [Values and Equality](../03-core-calculus-and-semantics/02-values-and-equality.md) and [Collections and Remapping](../03-core-calculus-and-semantics/03-collections-and-remapping.md)). Conflicting orders on a join are rejected unless reconciled explicitly.
- **`names(...)`** is a `#hint`, `removable: true` level facet attaching human-readable axis names to collection and tensor levels ([Numerics and Approximation §8.4](./05-numerics-and-approx.md#84-tensors-shapes-level-units-and-layout)).

---

## 6. Information-Flow Security, Capabilities, and Provenance

### 6.1 Taint Noninterference and `@sanitizer`

Zed enforces **noninterference up to declared sanitizers and resource channels** through the prelude `taint` semantic facet:

1. **Lattice:** The prelude defines `#clean < #untrusted`. Programs may extend this finite lattice with custom labels (e.g., `#pii`, `#secret`, `#tenantA`). Literals and values computed solely from literals carry `#clean`. Every value read from an external port (CLI arguments, environment, `stdin`, files, network sockets, child stdout) carries `#untrusted`.
2. **Total graph transfer (normative):** Because control flow in Zed is represented as data-flow selection in RVSDG ZIR, implicit flows require no separate program-counter label. For every operation, the result's taint is at least the lattice join of:
   - every operand value;
   - the selector of an `if` or `match` scrutinee;
   - the lookup key of an indexing or membership operation;
   - the **domain taint** of every collection operand (recording the taint of predicates in `where`, key functions in `rekey`/`group`, and lengths/bounds — so `::card`, `::len`, `::domain`, and `k in m::domain` inherit the taint of a `where` over tainted values even when surviving entries are `#clean`);
   - failure atoms in union results (so `parse(s) is #syntaxError` carries the taint of `s`).
   No user facet may replace or weaken this transfer rule. **Dead-branch exclusion:** Taint joins range strictly over live (non-pruned) branches after compile-time `GuardSelect` pruning and call-site specialization reach quiescence in `CompileDag` (so a statically excluded branch that touches `#untrusted` data does not taint the specialized callee or caller; secret-conditioned `@cryptosafe` branches stay live via `ctselect`).
3. **Sinks and `@sanitizer`:** Standard-library sinks interpreting text as code (SQL query text, markup templates, compiled regex patterns, child process executable paths) demand `Utf8String with taint(#clean)`, while structured parameter slots (bound SQL parameters, escaping template slots) accept any taint. Only a function annotated `@sanitizer` may return a value with lower taint than its input; every `@sanitizer` is indexed and counted as an auditable trust point in the compiler's obligations report.
4. **Zero-overhead erasure:** Taint has no runtime representation; clean programs compile to identical ZIR. Outside `@cryptosafe` functions, timing and termination channels are outside the noninterference guarantee.

### 6.2 Structural Capabilities and Grants

Ports are the **only** ambient authority in Zed ([Ports, Capabilities, and Code Units](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md)). No port is accessible by bare name:
- `main` receives CLI arguments, standard streams, and environment through its argument; elsewhere `main::args` requires `port(MainArgs)` and `main::files` requires `port(Files)`.
- All other ports (`now()`, `randomBytes(n)`, `spawn`, `connect`, etc.) are checked statically across the **live (post-pruning, post-specialization)** call graph against the build's permitted port set and explicit importer `grants`. A dependency cannot reach any foreign library, store, or port not granted by its importer, and statically pruned dead branches do not require grants for ports they can never execute.
- Child process execution (`spawn`) never invokes a shell, eliminating shell command injection by construction.
- Content-addressed declarations and cryptographic dependency pins (`zed.pins`) form the build trust boundary.

### 6.3 Four-Face Provenance Engine

One unified dependency-and-provenance graph powers four compiler/tooling views:
1. **Debugger lineage:** Exact origin query ("which inputs, sanitizers, and operations produced this value"). Exceptional values always carry origin; per-record lineage beyond exceptions is opt-in with sampling.
2. **Compliance and taint audit:** Exact reachability queries ("can `#pii` reach any network port?") with zero may-alias false negatives.
3. **Incremental recompilation:** Fine-grained invalidation via content-addressed ZIR nodes ([Interleaved Check and Partial Evaluation](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md)).
4. **Semantic delta review:** Structural diff across code changes reporting affected nodes, types, taint flows, and cost classes (accepting equivalence claims only with verified certificates).

---

## 7. `@cryptosafe`: Constant-Time Execution and Return Wiping

`@cryptosafe(#secret)` (accepting one or more taint-lattice elements) enforces **sequential constant-time execution** and **automatic memory/register wiping on return** for every value whose taint is at or above any listed secret label.

### 7.1 Protected Leakage Model

For any two executions of a `@cryptosafe` call with identical public inputs and identical public entry process state (heap layout, stack pointer, CPU data-independent-timing mode), while secret bytes vary arbitrarily, the following **four observations** must be completely independent of secrets (even if a `@sanitizer` lowers taint for the caller, inside the `@cryptosafe` call the timing check continues treating its output as secret):

1. Every direct or indirect branch taken.
2. Every memory address read or written, and the count and byte size of every allocation.
3. Every operand of any instruction absent from the target CPU's data-independent-timing (DIT) instruction table (e.g., hardware division everywhere; target-dependent shifts, multiplies, or floating-point instructions).
4. Whether and where execution traps, terminates early, or performs a port operation.

Checking is context-sensitive across all transitive callees reached with a secret (callees need no separate annotation). Indirect calls through a function value whose target set is not a known finite set are rejected. Runtime primitives implemented in Rust may receive secrets only if listed in the audited constant-time runtime table; all others are rejected.

### 7.2 Three Automatic Branch-Free Transformations

Each automatic rewrite emits an informational build note identifying the site:

1. **Side-by-side secret selection (`ctselect`).** An `if` or `match` with a secret selector — where every `match` payload has a statically fixed size, arms perform no port I/O, trap, or recursion, and all allocations have public sizes — evaluates **all arms** and chooses the result via `ctselect` (never lowered to a branch):
   - Each arm is compiled and safety-checked **without** path facts implied by the secret selector, so runtime guards (bounds, cast, or divisor checks) remain active and non-chosen arms cannot trap or read out of bounds. Static demands relying solely on secret selector facts (e.g., parameter refinements or struct invariants) are rejected because no runtime guard replaces them.
   - The arm's *output type* retains the selector's facts so failure atoms from kept guards that cannot fire in the chosen arm are dropped (the discarded arm's failure atom is carried in a branch-free flag word and discarded by `ctselect`).
   - Non-taken `match` arms execute on the canonical least value of each payload type (if one exists and its layout allows public-address reads; otherwise rejected with *"Secret selection that cannot be made branch-free"*).
   - Reference-held values of statically fixed layout are selected word-by-word down to unboxed words into freshly allocated public-sized blocks, releasing both arms' blocks unconditionally so neither addresses nor reference counts leak secrets.
2. **Full-scan collection & Boolean operators.** `==`, `!=`, `<`, `<=`, `>`, `>=` on collections/tuples/structs, `in`, `.contains`, `.all(p)`, `.any(p)`, `.find(p)`, `&&`, and `||` with a secret operand scan every element/field/operand unconditionally without pointer-equality or hash-digest shortcuts, selecting results with `ctselect`.
3. **Padded loops with secret stops.** A loop with a **public bound** whose `break;` or `until` condition reads a secret (no port I/O, no recursion/stop, public-sized allocations only) is rewritten into a **padded loop** executing every iteration up to the public bound (`::frames` is rejected inside `@cryptosafe`; secret stops are never turned into loop counts):
   - Secret `break;` must stand at top level of the loop body as `if c { break; };` and secret `until` as `until c;`; nested secret `break;` forms are rejected with the top-level statement form as repair.
   - Branch-free flags track checkpoint reachability (`checkpoint_1 = active`, `checkpoint_{k+1} = checkpoint_k && !fired_k`, `stepCompleted = active && !anyBreak`).
   - Primed state updates commit via `ctselect(stepCompleted, x', x)` (preserving prior state on `break;`). Step-local bindings commit via `ctselect(reached_y, y, #skippedByBreak)` where `reached_y` holds if active and either `stepCompleted` holds or `y` belongs to the upstream decision closure $U_k$ of a reached checkpoint ([Generations and Recursion](../03-core-calculus-and-semantics/04-generations-and-recursion.md)). Inactive iterations leave held results unchanged; `::len` counts active iterations.
   - Every result field (and `::len`) becomes secret and must have statically fixed size.

### 7.3 Rejected Secret Operations and Fixed-Layout Binary Exception

All other secret-dependent leakage vectors are rejected, naming the secret, its provenance, and the offending operation:
- Secret-indexed lookup, `with` update, `patch`, `splice`, or secret-keyed set/map/`rekey`/`group` (repair offers an explicit full scan, e.g., `(0..<256).map(j -> if j == b { sbox[j] } else { 0 }) >< (+)` — never applied silently due to $O(n)$ cost).
- Loops without a public bound, `while` loops with secret conditions, and unbounded `fix`/recursion (repair: public `while` bound + top-level secret `break;`).
- Secret allocations, secret-sized/keyed `@memoized` tables, cross-wave reuse, and `Utf8String`/`Utf16String` of secret code points (variable byte width leaks code-point ranges).
- Operations without DIT target lowerings: non-constant `div`/`mod`, `/` (float/`rat`), `rat` arithmetic (GCD timing), `^` with secret exponent, floating-point arithmetic and float conversions, and `int` values not statically proved within 128 bits (arbitrary-precision heap allocation). Repairs offer prelude `ctDivRem` or fixed-width integer types.
- Port operations, traps, and foreign calls with secret arguments (unless the foreign function is explicitly annotated `@cryptosafe`, which enters at grade `Assumed` and is refused by `--strict`).
- Struct-grammar parses of secret bytes, **except** fixed-layout binary grammars where every field (recursively) is an unrefined full-width integer (`u8`–`u128`, `i8`–`i128`) at a public offset or a constant-`length` repetition of such items (no literals, refinements, floats, choices, `terminated`, or field-dependent lengths). These compile directly to fixed-offset loads, shifts, and masks so success depends solely on public input length.

### 7.4 Compiler, Backend Preservation, and Hardware DIT

To prevent downstream compiler passes from reintroducing secret-dependent branches (the classic constant-time preservation hazard):
1. **ZIR invariants:** Every ZIR value carries its secret bit. The e-graph forbids rules that introduce branches, lookups, or non-DIT instructions on secrets or delete `wipe` nodes; partial evaluation never tabulates or case-splits on secrets; folds over secrets never short-circuit at absorbing zeros (`0 * x`, `false && x`). The constant-time verifier re-runs after **every** ZIR pass; a failure is an internal compiler error naming the pass.
2. **Backend register & `ctselect` lowering:**
   - Secret floats live in general-purpose integer registers as bit patterns; secret vectors live as 16-byte `i8x16` chunks (avoiding non-constant-time float moves/selects such as x86-64 `movsd`/`movapd`/`andpd`/`orpd` or AArch64 `fmov` GPR→FPR).
   - `ctselect` lowers to `select_spectre_guard` (`cmov`/`csel`) in GPRs and byte-vector `bitselect` masks for vectors (never Cranelift's vector/float `select_spectre_guard`, which may branch). Boundary float bitcasts use DIT instructions (`movd`/`movq`/`pextrw`/`pinsrw` on x86-64; `umov` and zeroed-vector `insertlane`→`bitcast`→`extractlane` on AArch64).
   - `div`/`mod` of a secret by a compile-time constant is lowered directly by Zed (in all optimization modes and at all integer widths up to `i128`) to constant-time Barrett/Granlund–Montgomery high-half multiplication, shifts, and masks (synthesizing 128-bit high-half products from four unsigned 64-bit multiplies when `umulhi`/`smulhi` is unavailable).
3. **Final machine-code audit:** Before emission, a final verifier walks machine instructions (mapped back to ZIR secret bits via source-location provenance), confirming zero secret-dependent branches, addresses, or off-table instructions and verifying that every planned `wipe` call survives intact.
4. **Hardware DIT activation:** On AArch64 targets supporting DIT, `@cryptosafe` entry sets `PSTATE.DIT`, restores it after foreign calls, and resets on return. On x86-64, builds report whether Intel DOIT (`IA32_UARCH_MISC_CTL`) is present/on, present/off, or pre-Ice-Lake/pre-Gracemont; at startup, binaries containing `@cryptosafe` code probe the host and emit the *"Data-independent timing off"* warning if DOIT is present and disabled.

### 7.5 Return Wiping and Explicit Non-Guarantees

**Wiping on return:** Every stack slot, heap buffer, and register that held a secret during a `@cryptosafe` call is zeroed before return (with zeroing barriers preserved through machine code). No secret may outlive the call inside a larger shared buffer: returned slices/views of secret buffers are copied into exact-sized blocks so the parent buffer is wiped; `@memoized` arenas holding secrets must terminate with the call; partial evaluation never embeds secrets in read-only data segments.

**Explicit non-guarantees** (documented in every build's `@cryptosafe` report):
- Speculative/transient execution side channels (the model is sequential).
- Physical channels: frequency/voltage scaling, power, and electromagnetic emanations.
- Targets whose CPU vendor publishes no DIT instruction specification.
- Copies outside process control: OS suspend/hibernation images, VM snapshots, kernel-saved registers/buffers, and alternate-stack signal frames (frames on the call's own stack are wiped).
- Secrets held in caller registers/frames outside `@cryptosafe`, foreign code bodies, and abnormal process aborts inside the call.

---

## 8. Architectural Layer and Crate Mapping

| Feature Area | Architectural Layer | Primary Workspace Crates |
|---|---|---|
| Core `Facet`/`Lattice` structs, `::` dispatch, `order`, `units` algebra, `taint` lattice | `R3` (`order`), `R6` (`R6-01a`, `R6-01b`) | `zed-types`, `zed-domains`, `zed-check` |
| `assumedUnits`, `.to(...)`, affine point units, log units, $O(d \log d)$ treap printer, `inexact` | `R6` (`R6-01a`, `R6-01b`) | `zed-types`, `zed-num`, `zed-ds`, `zed-diag` |
| Capability/grant checking, provenance graph, `@sanitizer` accounting | `R2`/`R5` (grants/provenance), `R6` (`R6-01b`) | `zed-resolve`, `zed-check`, `zed-zir` |
| `@cryptosafe` branch-free rewrites, padded loops, ZIR/CLIF/machine-code DIT audit & wiping | `R6` (facet rules), `R7`–`R9` (backend audit & wiping) | `zed-check`, `zed-opt`, `zed-codegen`, `zed-verify` |
