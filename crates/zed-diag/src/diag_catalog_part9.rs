//! Offline diagnostic rule catalog (part 9): remaining physical unit checks,
//! value cycles, `where` refinements, opt-in optimization remarks (`R_OPT_*`),
//! and advisory warnings (`W_*`).

#![forbid(unsafe_code)]

use crate::diag_catalog::RuleExplain;
use crate::model::Severity;
use crate::repair::RepairSafety;

const ERR: Severity = Severity::Error;
const WARN: Severity = Severity::Warning;
const REMARK: Severity = Severity::Remark;
const PRES: RepairSafety = RepairSafety::BehaviorPreserving;
const LOCAL: RepairSafety = RepairSafety::LocalControlOrFallback;
const API: RepairSafety = RepairSafety::ApiChanging;
const PREC: RepairSafety = RepairSafety::PrecisionOrOrderRelaxing;
const WAIVER: RepairSafety = RepairSafety::ProofWaiver;

const SPEC_UNIT_1: &str =
    "design/04-type-system-and-verification/04-facets-units-and-security-part2.md §4.1";
const SPEC_UNIT_7: &str =
    "design/04-type-system-and-verification/04-facets-units-and-security-part2.md §4.7";
const SPEC_UNIT_10: &str =
    "design/04-type-system-and-verification/04-facets-units-and-security-part2.md §4.10";
const SPEC_FACET_2: &str =
    "design/04-type-system-and-verification/04-facets-units-and-security.md §2.2";
const SPEC_DIAG_1: &str =
    "design/04-type-system-and-verification/07-diagnostics-and-repairs.md §1.1";
const SPEC_DIAG_7: &str = "design/04-type-system-and-verification/07-diagnostics-and-repairs.md §7";
const SPEC_ORDER_3: &str =
    "design/03-core-calculus-and-semantics/03-collections-and-remapping.md §3.3";
const SPEC_CONS_3: &str =
    "design/06-tooling-and-architecture/04-consistency-and-invariants.md §4.3";
const SPEC_DOM_1: &str = "design/04-type-system-and-verification/02-domains-and-solvers.md §1.2";
const SPEC_OBL_1: &str = "design/04-type-system-and-verification/06-contracts-and-proofs.md §1.1";
const SPEC_OBL_2: &str = "design/04-type-system-and-verification/06-contracts-and-proofs.md §2.2";
const SPEC_APPROX_1: &str = "design/04-type-system-and-verification/05-numerics-and-approx.md §4.1";
const SPEC_COST_2: &str = "design/04-type-system-and-verification/06-contracts-and-proofs.md §6.2";
const SPEC_INEXACT: &str = "design/04-type-system-and-verification/05-numerics-and-approx.md §3.2";
const SPEC_OPT_4: &str = "design/05-compilation-and-runtime/03-optimization-and-certs.md §4.1";
const SPEC_OPT_6: &str = "design/05-compilation-and-runtime/03-optimization-and-certs.md §6.4";
const SPEC_CG_1: &str = "design/05-compilation-and-runtime/04-codegen-and-targets.md §1.2";
const SPEC_ZIR_10: &str = "design/05-compilation-and-runtime/01-zir-and-memory.md §1.10";
const SPEC_ZIR_24: &str = "design/05-compilation-and-runtime/01-zir-and-memory.md §2.4";
const SPEC_RT_31: &str = "design/05-compilation-and-runtime/05-runtime-and-parallelism.md §3.1";
const SPEC_RT_35: &str = "design/05-compilation-and-runtime/05-runtime-and-parallelism.md §3.5";
const SPEC_REACT_2: &str =
    "design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md §2";
const SPEC_REACT_5: &str =
    "design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md §5";
const SPEC_REACT_8: &str =
    "design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md §8.1";
const SPEC_PROOFS_4: &str = "design/04-type-system-and-verification/06-contracts-and-proofs.md §4";
const SPEC_IDEMP_4: &str =
    "design/05-compilation-and-runtime/09-perceus-resources-and-idempotency.md §4";
const SPEC_FUTAMURA_1: &str =
    "design/05-compilation-and-runtime/08-inverse-futamura-and-live-evolution.md §1";
const SPEC_GRAMMAR_1: &str = "design/02-lexical-and-syntax/02-grammar-and-surface.md §1";

pub(crate) const RULES_PART9: &[RuleExplain] = &[
    RuleExplain {
        code: "E_UNIT_LOSSY_INT_SCALE",
        title: "Non-integral unit scaling factor on `int` carrier",
        severity: ERR,
        summary: "Converting or rescaling an `int` physical quantity by a non-integer factor (such as `cm` to `m` or `°C` to `°F`) would silently truncate.",
        spec_ref: SPEC_UNIT_10,
        bad_example: "(5 with units(\"cm\")).to(\"m\")",
        good_example: "Cast to exact `rat` first: `rat(5 with units(\"cm\")).to(\"m\")`.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_UNIT_MISMATCH",
        title: "Incompatible physical units in operation",
        severity: ERR,
        summary: "Operands carry incompatible physical dimensions, angle kinds, point offsets, or logarithmic bases.",
        spec_ref: SPEC_UNIT_1,
        bad_example: "(1.0 with units(\"m\")) + (2.0 with units(\"s\"))",
        good_example: "Align dimensions or convert compatible units with `.to(...)`.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_UNIT_POLYMORPHIC_ERROR",
        title: "Polymorphic unit unification or instantiation failure",
        severity: ERR,
        summary: "Dimension polymorphism could not unify inconsistent unit constraints across a polymorphic function call.",
        spec_ref: SPEC_UNIT_1,
        bad_example: "same_unit(1.0 with units(\"m\"), 2.0 with units(\"s\"))",
        good_example: "Pass arguments with unifying dimensions or convert explicitly with `.to(...)`.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_UNIT_RESCALE_REJECTED",
        title: "Implicit argument unit rescaling rejected",
        severity: ERR,
        summary: "Implicit argument rescaling applies only to exact lossless linear ratios; non-linear or lossy rescaling requires explicit `.to(...)`.",
        spec_ref: SPEC_UNIT_7,
        bad_example: "Passing an `int` in `mm` to a parameter expecting `int` in `m`.",
        good_example: "Convert explicitly via `rat(x).to(\"m\")` or match the parameter unit.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_UNIT_USER_FACET_LAW",
        title: "User unit facet violated law, kind-ceiling, or read-stage rule",
        severity: ERR,
        summary: "A custom `UnitDef` or user unit facet violated dimensional linearity, kind constraints, or compile-time constancy.",
        spec_ref: SPEC_FACET_2,
        bad_example: "Non-constant runtime factor in a `UnitDef` declaration.",
        good_example: "Define `UnitDef` scaling factors as positive compile-time constants.",
        typical_safety: API,
    },
    RuleExplain {
        code: "E_UNKNOWN_DIAG_CODE",
        title: "Unknown diagnostic rule code queried",
        severity: ERR,
        summary: "The diagnostic rule identifier passed to `zedc explain` does not exist in the permanent catalog.",
        spec_ref: SPEC_DIAG_7,
        bad_example: "zedc explain E_NONEXISTENT_SENTINEL",
        good_example: "Run `zedc explain list` to inspect all permanent diagnostic codes.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_UNPROVED_KEY_ORDER",
        title: "`sliceByKey` called without a statically proved compatible key order",
        severity: ERR,
        summary: "Range-slicing a sequence by key requires a statically tracked compatible `order(...)` relation.",
        spec_ref: SPEC_ORDER_3,
        bad_example: "unsorted_seq.sliceByKey(10..=20)",
        good_example: "Sort first (`xs.sort(asc k).sliceByKey(10..=20)`) or attach a verified `order` facet.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_VACUOUS_PRECONDITION",
        title: "Contract precondition is statically unsatisfiable (vacuous)",
        severity: ERR,
        summary: "Contradictory bounds on a contract or `@ensure` precondition have zero satisfying inputs, making the contract vacuously true.",
        spec_ref: SPEC_OBL_1,
        bad_example: "Precondition requiring both `x > 10` and `x < 5`.",
        good_example: "Relax contradictory constraints so at least one concrete witness satisfies the premise.",
        typical_safety: API,
    },
    RuleExplain {
        code: "E_VALUE_CYCLE",
        title: "Cyclic static Tier-1 value-declaration dependency",
        severity: ERR,
        summary: "Top-level or block-local non-function value bindings depend cyclically on one another (DDG Tier 1 forbids value cycles).",
        spec_ref: SPEC_CONS_3,
        bad_example: "a = b + 1; b = a + 1;",
        good_example: "Break the dependency cycle or model iterative transitions with `loop` generations.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_WHERE_ALWAYS_FAILING",
        title: "`x.refine(p)` predicate is statically refuted for all inputs",
        severity: ERR,
        summary: "The refinement predicate in `.refine(p)` can never hold for any value in `x`'s domain.",
        spec_ref: SPEC_DOM_1,
        bad_example: "(x: int[0..=5]).refine(v -> v > 10)",
        good_example: "Fix the contradictory domain bound or refinement predicate.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_WHERE_FORWARD_REF",
        title: "Forward reference inside `where` refinement list",
        severity: ERR,
        summary: "A `where` refinement on a parameter, struct field, or interface member may reference only earlier parameters or fields.",
        spec_ref: SPEC_DOM_1,
        bad_example: "f(a: int where a < b, b: int) -> int = a;",
        good_example: "f(a: int, b: int where a < b) -> int = a;",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_WHERE_INVALID_PREDICATE",
        title: "Invalid `where` refinement predicate",
        severity: ERR,
        summary: "A `where` refinement predicate is non-boolean, impure, or uses an invalid divisor/modulus.",
        spec_ref: SPEC_DOM_1,
        bad_example: "x: int where x mod 0 == 0",
        good_example: "x: int where x mod 2 == 0",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_WHERE_REFINEMENT_UNPROVED",
        title: "Refined subtype predicate could not be statically proved",
        severity: ERR,
        summary: "The argument's domain constraints do not entail the target `where` refinement predicate.",
        spec_ref: SPEC_DOM_1,
        bad_example: "Passing arbitrary `x: int` to `f(x: int where x mod 2 == 0)`.",
        good_example: "Guard with `if x mod 2 == 0 { f(x) } else { ... }` or call `x.refine(v -> v mod 2 == 0)`.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "R_OPT_BILINEAR",
        title: "Opt-in remark: bilinear loop/kernel fusion outcome",
        severity: REMARK,
        summary: "Reports whether a bilinear reduction or kernel matched specialized fusion lowering (advisory remark only).",
        spec_ref: SPEC_OPT_4,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Inspect the remark detail to verify whether bilinear fusion fired.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_BOUNDS",
        title: "Opt-in remark: proof-driven bounds-check elimination",
        severity: REMARK,
        summary: "Reports how many array or slice bounds checks were statically discharged via domain proofs (advisory remark only).",
        spec_ref: SPEC_CG_1,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Refine index intervals (`int[0..<n]`) to discharge remaining bounds traps.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_CONTIFY",
        title: "Opt-in remark: tail-lambda contification outcome",
        severity: REMARK,
        summary: "Reports local tail-position lambdas contified into direct jumps without closure allocation (advisory remark only).",
        spec_ref: SPEC_ZIR_10,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Keep helper lambdas in tail position to enable zero-allocation contification.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_PAR_FORK",
        title: "Opt-in remark: static operand-level fork-join planning",
        severity: REMARK,
        summary: "Reports pure sub-DAG operand fork points admitted or coarsened by the static parallel planner (advisory remark only).",
        spec_ref: SPEC_RT_35,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Keep independent sub-expressions pure to enable automatic fork-join scheduling.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_PLACEMENT",
        title: "Opt-in remark: deterministic polynomial placement summary",
        severity: REMARK,
        summary: "Reports the compiler's static placement and target-schedule classification for a function (advisory remark only).",
        spec_ref: SPEC_RT_31,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Inspect placement metadata to verify expected CPU/SIMD/GPU scheduling.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_REACTIVE_HOIST",
        title: "Opt-in remark: trap-safe `InitOnce`/loop-invariant hoisting",
        severity: REMARK,
        summary: "Reports invariant ZIR subgraphs safely hoisted out of reactive waves or loops (advisory remark only).",
        spec_ref: SPEC_REACT_5,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Ensure invariant subexpressions are pure or proved `t_min >= 1` for unguarded hoisting.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_REACTIVE_STAGE",
        title: "Opt-in remark: five-tier `ChangeStratum` reactive staging plan",
        severity: REMARK,
        summary: "Reports `ChangeStratum` classifications (`Static`, `InitOnce`, `LoopInvariant`, `WaveReactive`, `Dynamic`) for reactive nodes.",
        spec_ref: SPEC_REACT_2,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Inspect stratum classifications to confirm hot wave expressions stay minimal.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_REC_FUSE",
        title: "Opt-in remark: recursive fold/map fusion outcome",
        severity: REMARK,
        summary: "Reports fused recursive `.map`/`.fold` pipelines eliminating intermediate heap structures (advisory remark only).",
        spec_ref: SPEC_OPT_4,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Chain `.map` directly into `.fold` to deforest intermediate nodes.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_RETAINED_PORT",
        title: "Opt-in remark: retained-mode cross-port staging outcome",
        severity: REMARK,
        summary: "Reports port bindings admitted to retained handle-table patching vs. immediate mode (advisory remark only).",
        spec_ref: SPEC_REACT_8,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Keep retained port handles clean and bounded for zero-allocation warm waves.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_REUSE",
        title: "Opt-in remark: Perceus `RC=1` in-place reuse analysis",
        severity: REMARK,
        summary: "Reports Perceus static/dynamic `TryReuse` hits and allocation sites eligible for in-place update (advisory remark only).",
        spec_ref: SPEC_ZIR_24,
        bad_example: "Enabled via `--remarks=reuse` or `--remarks=all`.",
        good_example: "Avoid aliasing collections in error fallbacks (`else #outOfBounds -> []`) so `RC=1` reuse fires.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_TAILCALL",
        title: "Opt-in remark: tail-call elimination outcome",
        severity: REMARK,
        summary: "Reports self- and mutual-tail-calls lowered into constant-stack loops or sibling tail jumps (advisory remark only).",
        spec_ref: SPEC_DIAG_1,
        bad_example: "Enabled via `--remarks=tailcall` or `--remarks=all`.",
        good_example: "Place recursive calls in direct tail position for `O(1)` stack space.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_TRMC",
        title: "Opt-in remark: tail-recursion-modulo-cons optimization",
        severity: REMARK,
        summary: "Reports constructors rewritten via tail-recursion-modulo-cons into constant-stack loops (advisory remark only).",
        spec_ref: SPEC_OPT_4,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Structure recursive list/tree builders with a single trailing recursive constructor field.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "R_OPT_VECTORIZE",
        title: "Opt-in remark: SIMD auto-vectorization and predicated-tail lowering",
        severity: REMARK,
        summary: "Reports loops lowered into SIMD lanes with masked tails or explains why vectorization was skipped (advisory remark only).",
        spec_ref: SPEC_OPT_6,
        bad_example: "Enabled via `--remarks=all` or `--remarks=opt`.",
        good_example: "Keep inner numeric loops contiguous, pure, and free of loop-carried dependencies.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "W_APPROX_BUDGET_UNVERIFIED",
        title: "Declaration-level `@approx` budget could not be lowered statically",
        severity: WARN,
        summary: "Advisory warning emitted when an `@approx` annotation could not be lowered into the symbolic error verifier in non-strict mode.",
        spec_ref: SPEC_APPROX_1,
        bad_example: "@approx(absErr: 1e-4) on a non-analytic helper function.",
        good_example: "Restrict `@approx` to verifiable analytic kernels or narrow input domains.",
        typical_safety: PREC,
    },
    RuleExplain {
        code: "W_APPROX_PREFER_UNSATISFIABLE",
        title: "`@approx` `prefer:` format cannot satisfy tolerance; fell back to strict carrier",
        severity: WARN,
        summary: "The requested `prefer:` format exceeded the stated error bound, so the compiler preserved soundness by retaining the wider carrier.",
        spec_ref: SPEC_APPROX_1,
        bad_example: "@approx(absErr: 1e-8, prefer: #f16) f(x: f64[0.0..=1.0]) -> f64 = sin(x);",
        good_example: "Widen the tolerance or select a wider `prefer:` format (`#f32`).",
        typical_safety: PREC,
    },
    RuleExplain {
        code: "W_DEPRECATED",
        title: "Reference to `@deprecated` declaration",
        severity: WARN,
        summary: "Calling or referencing a `@deprecated(use: replacement)` item emits an advisory warning paired with a behavior-preserving migration repair.",
        spec_ref: SPEC_DIAG_1,
        bad_example: "Calling `old_fn(x)` when `@deprecated(use: new_fn)` is attached.",
        good_example: "Migrate to `new_fn(x)` (or apply `zedc check --fix-plan`).",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "W_DEPRECATED_FILTER",
        title: "Deprecated `.filter` collection method",
        severity: WARN,
        summary: "`.filter` is deprecated in favor of canonical `.where`; a behavior-preserving repair rewrites `.filter` to `.where`.",
        spec_ref: SPEC_ORDER_3,
        bad_example: "xs.filter(x -> x > 0)",
        good_example: "xs.where(x -> x > 0)",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "W_EQUIV_MISSING_INPUTS",
        title: "`@equivalent` switch omits `inputs:` differential generator",
        severity: WARN,
        summary: "In non-strict mode, `@equivalent` without an `inputs:` generator warns that runtime crossover verification is unconfigured.",
        spec_ref: SPEC_COST_2,
        bad_example: "@equivalent if n < 32 { small(xs) } else { big(xs) }",
        good_example: "Attach `inputs: gen_xs` or supply a formal equivalence proof.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "W_INEXACT_EQ",
        title: "Exact `==`/`!=` comparison on an inexact floating-point value",
        severity: WARN,
        summary: "Comparing values carrying `inexact`, `#approx`, or `#quantized` with `==` or `!=` is fragile under rounding drift.",
        spec_ref: SPEC_INEXACT,
        bad_example: "(0.1 + 0.2) == 0.3",
        good_example: "Use exact `rat` or an explicit tolerance (`abs(a - b) <= tol`).",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "W_INEXACT_MAP_KEY",
        title: "Inexact floating-point value used as collection key",
        severity: WARN,
        summary: "Keying a `Map` or `Set` by a rounded or approximate floating-point value can split logically equal keys.",
        spec_ref: SPEC_INEXACT,
        bad_example: "Map((0.1 + 0.2, 1))",
        good_example: "Key collections by exact `int`, `rat`, or quantized integer buckets.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "W_INEXACT_ROUNDED_EQ",
        title: "Exact equality on a rounded inexact expression",
        severity: WARN,
        summary: "Upstream floating-point rounding can push a value across a halfway tie before `round(...) == k`.",
        spec_ref: SPEC_INEXACT,
        bad_example: "round(x * 100.0) == 3",
        good_example: "Compute the scaled value in exact `rat` before rounding or comparing.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "W_OBLIGATION_WAIVER",
        title: "Unchecked `@assume` trust waiver active",
        severity: WARN,
        summary: "An `@assume(reason: \"...\")` discharges an obligation without proof (advisory warning in default mode, rejected under `--strict`).",
        spec_ref: SPEC_OBL_2,
        bad_example: "@assume(reason: \"trusted\") p",
        good_example: "Replace `@assume` with a verified `proof { ... }` or runtime refinement guard.",
        typical_safety: WAIVER,
    },
    RuleExplain {
        code: "W_UNACCOUNTED_CHECK",
        title: "Binary contains runtime trap check with no matching unproved obligation",
        severity: WARN,
        summary: "Proof reconciliation detected a redundant or orphaned runtime check that has no matching open obligation.",
        spec_ref: SPEC_PROOFS_4,
        bad_example: "Stale lowering retaining a bounds check already proved discharged.",
        good_example: "Reconcile ZIR obligations against lowered traps and prune redundant checks.",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "W_WHERE_MATCH_EMPTY",
        title: "`for ... where match` has no matching arms",
        severity: WARN,
        summary: "A `for ... where match` comprehension has no matching arms or only unreachable arms and always evaluates to `[]`.",
        spec_ref: SPEC_ORDER_3,
        bad_example: "for x in xs where match x { }",
        good_example: "Add at least one matching arm or replace the empty comprehension with `[]`.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_EOP_NON_IDEMPOTENT_COMBINATOR",
        title: "EOP retry/repeat/hedge combinator invoked on non-idempotent external write",
        severity: ERR,
        summary: "Effect-oriented retry, repeat, or hedge combinators require operations proved pure or `idempotentWrite == true`.",
        spec_ref: SPEC_IDEMP_4,
        bad_example: "retry(schedule, () -> ledger.debit(id, amt))",
        good_example: "Mark an idempotent port operation `@idempotent` or supply an explicit idempotency key.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_ORIGIN_OPAQUE",
        title: "Opaque `Origin` token compared or matched directly",
        severity: ERR,
        summary: "Sequence `Origin` tokens preserve element provenance without exposing raw addresses to `==`, ordering, or `match`.",
        spec_ref: SPEC_ORDER_3,
        bad_example: "if o1 == o2 { ... }",
        good_example: "Key collections by explicit semantic IDs or compare sequence indices instead of `Origin`.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_RT_COMPILE_REFUSED",
        title: "Runtime `compile` specialization refused",
        severity: ERR,
        summary: "Dynamic `compile` failed pre-splice verification, capability containment, or work/memory budget limits.",
        spec_ref: SPEC_FUTAMURA_1,
        bad_example: "compile(unverified_zir, workLimit: 0)",
        good_example: "Grant `EvalCap` and supply verified pure ZIR within the configured work and memory limits.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_SYM_FLOAT_LAWS",
        title: "Symbolic algebraic simplification requested on strict IEEE float without opt-in",
        severity: ERR,
        summary: "Strict IEEE 754 floating-point arithmetic is non-associative and forbids silent real-field algebraic rewrites.",
        spec_ref: SPEC_INEXACT,
        bad_example: "simplify(((x: f64) -> (x + 1.0) - 1.0)::zir)",
        good_example: "Use exact `rat` / `int` or explicitly opt into `@approx` error-bounded simplification.",
        typical_safety: PREC,
    },
    RuleExplain {
        code: "E_TYPED_HOLE",
        title: "Unfilled typed expression or type-annotation hole `?`",
        severity: ERR,
        summary: "A typed hole `?` reports its expected type and subtype-filtered in-scope candidate repairs while failing compilation closed.",
        spec_ref: SPEC_DIAG_1,
        bad_example: "f(x: int) -> int = ?;",
        good_example: "Replace `?` with a type-checked expression or `zedc query --holes --json` repair candidate.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_USER_GRAMMAR_INVALID",
        title: "Invalid or non-bijective user `grammar` declaration",
        severity: ERR,
        summary: "A struct `grammar` failed static PEG well-formedness, emission-disjointness, or round-trip bijectivity checks.",
        spec_ref: SPEC_GRAMMAR_1,
        bad_example: "struct Bad grammar { a: int b: int }",
        good_example: "Separate adjacent fields with unambiguous literal delimiters so `parse(v.serialize) == v`.",
        typical_safety: LOCAL,
    },
];
