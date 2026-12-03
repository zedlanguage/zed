//! Top-level associative combiner synthesizer orchestrating direct monoids,
//! semiring-affine recurrences, multi-accumulator tupling, coupled matrix scans,
//! `ScanFSM` finite-state transition tables, float canonical trees, and
//! Unlifted-Carrier Rule enforcement (`R3-02b2`).

use zed_domains::Bound;
use zed_syntax::ast::{BinOp, Expr, ExprId};
use zed_types::{TypeArena, TypeId};
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, ScanAlgebraicProof, ScanDirection, ScanExecutionStrategy,
    ScanIdentity, ScanMonoidOp, ScanPlan, ScanScalarCarrier, canonical_monoid_identity,
    is_exact_associative_monoid, is_valid_monoid_pair,
};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::{OrderDir, SeqOrderFact, contains_control_or_discarded_stmt};
use crate::scan::CheckedScanPlan;
use crate::scan::affine::{analyze_semiring_affine, recognize_direct_monoid};
use crate::scan::ast_util::{
    AccRef, LocalSubst, extract_min_max_callee, is_acc_ref, peel_block_bindings, resolve_alias,
};
use crate::scan::carrier::{finite_state_cardinality, scalar_carrier_of_type};
use crate::scan::order_prop::{ScanOrderInputs, derive_scan_output_order, int_type_bounds};
use crate::scan::tupling::{extract_multi_slot_schema, synthesize_tupled_or_matrix};

/// Explicit execution strategy tag passed as the optional 3rd argument to `scan`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScanStrategyOverride {
    /// `#parallel` — demands exact Blelloch parallel lowering (`E_SCAN_NON_ASSOCIATIVE` if unproved).
    Parallel,
    /// `#canonicalTree` — deterministic balanced binary-tree scan (bit-identical floats).
    CanonicalTree,
    /// `#sequential` — strict left-to-right scan.
    Sequential,
}

/// Concrete reason why exact parallel Blelloch combiner synthesis could not discharge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScanRefusalReason {
    /// IEEE 754 floating-point `+`/`*` is non-associative under rounding.
    FloatNonAssociative,
    /// Step recurrence is non-linear (degree `>= 2`, e.g., `acc * acc` or `acc ^ 2`).
    NonLinearRecurrence,
    /// Multi-accumulator step couples distinct slots non-linearly (e.g., `a * b`).
    NonLinearCoupling,
    /// Step applies a non-associative operator (`div`, `mod`, `/`) to `acc`.
    NonAssociativeOp,
    /// Step applies an opaque function or non-affine control flow to `acc`.
    OpaqueAccTransform,
    /// Step body contains early `return`, port `push`, local `decl`, or discarded stmt.
    ControlFlowInStep,
    /// Receiver, seed, or step body can produce failure atoms (Unlifted-Carrier Rule).
    UnliftedAtoms,
    /// Accumulator carrier is not an exact monoid/semiring/FSM carrier.
    UnsupportedCarrier,
    /// 1-arg `scan` step has no finite canonical identity element.
    MissingIdentity,
}

impl ScanRefusalReason {
    /// Concise human-readable description used in diagnostics.
    #[must_use]
    pub const fn summary(self) -> &'static str {
        match self {
            Self::FloatNonAssociative => "IEEE floating-point arithmetic is not associative",
            Self::NonLinearRecurrence => "recurrence has degree >= 2 in accumulator",
            Self::NonLinearCoupling => "multi-accumulator coupling is non-linear across slots",
            Self::NonAssociativeOp => "operator applied to accumulator is not associative",
            Self::OpaqueAccTransform => {
                "step applies an opaque or non-affine transform to accumulator"
            }
            Self::ControlFlowInStep => "step body contains control-flow or effectful statements",
            Self::UnliftedAtoms => "failure atoms present in receiver, seed, or step callback",
            Self::UnsupportedCarrier => {
                "accumulator carrier has no associative monoid representation"
            }
            Self::MissingIdentity => "combiner lacks a finite canonical identity element",
        }
    }
}

/// Input context for [`synthesize_scan_combiner`].
#[derive(Clone, Copy, Debug)]
pub struct ScanSynthCtx {
    /// Inclusive or exclusive prefix scan direction.
    pub direction: ScanDirection,
    /// Pure (atom-stripped) accumulator type.
    pub acc_ty: TypeId,
    /// Pure (atom-stripped) element type.
    pub elem_ty: TypeId,
    /// Pure (atom-stripped) initial seed type (or `elem_ty` for 1-arg scan).
    pub seed_ty: TypeId,
    /// Step expression handle (lambda, `OpFunc`, or named function).
    pub step_expr: Option<ExprId>,
    /// `true` iff receiver, seed, or callback carries failure atoms.
    pub has_atoms: bool,
    /// `true` iff output sequence length is statically `<= 1`.
    pub output_trivial: bool,
    /// Optional explicit `#parallel` / `#canonicalTree` / `#sequential` override.
    pub strategy_override: Option<ScanStrategyOverride>,
}

struct SynthResult {
    combiner: AssociativeCombiner,
    identity: ScanIdentity,
    exact_assoc: bool,
    direct_homomorphism: bool,
    commutative: bool,
    idempotent: bool,
    order_inputs: ScanOrderInputs,
    refusal: Option<ScanRefusalReason>,
    rationale: String,
}

/// Synthesizes a validated [`CheckedScanPlan`] for a prefix scan call.
#[must_use]
pub fn synthesize_scan_combiner(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: ScanSynthCtx,
) -> CheckedScanPlan {
    if ctx.has_atoms {
        let msg = "Unlifted-Carrier Rule: failure atoms present in scan input, seed, or step body";
        let mut res = fallback_result(
            &env.arena,
            ctx,
            ScanRefusalReason::UnliftedAtoms,
            msg.into(),
            true,
        );
        res.order_inputs.seed_bounds = int_type_bounds(&env.arena, ctx.seed_ty);
        return finalize_scan_plan(ctx, res);
    }
    let raw = synthesize_pure_step(env, inputs, ctx);
    let mut res = enforce_tree_homomorphism_soundness(&env.arena, ctx, raw);
    res.order_inputs.has_atoms = false;
    res.order_inputs.output_trivial = ctx.output_trivial;
    res.order_inputs.seed_bounds = int_type_bounds(&env.arena, ctx.seed_ty);
    finalize_scan_plan(ctx, res)
}

fn finalize_scan_plan(ctx: ScanSynthCtx, res: SynthResult) -> CheckedScanPlan {
    let output_order = derive_scan_output_order(&res.combiner, &res.order_inputs);
    let (mono_nd, strict_inc) = match &output_order {
        SeqOrderFact::Ordered(rel) if rel.dir == OrderDir::Asc => (true, rel.strict),
        _ => (false, false),
    };
    let strategy = select_strategy(&res, ctx.strategy_override);
    let proof = ScanAlgebraicProof {
        associative: res.exact_assoc,
        commutative: res.commutative,
        idempotent: res.idempotent,
        has_identity: !identity_has_missing(&res.identity),
        monotone_non_decreasing: mono_nd,
        strictly_increasing: strict_inc,
    };
    let plan = ScanPlan::new(ctx.direction, res.combiner, strategy, res.identity, proof);
    CheckedScanPlan {
        plan,
        output_order,
        refusal: res.refusal,
        rationale: res.rationale,
        explicit_strategy: ctx.strategy_override.is_some(),
    }
}

fn enforce_tree_homomorphism_soundness(
    arena: &TypeArena,
    ctx: ScanSynthCtx,
    res: SynthResult,
) -> SynthResult {
    let is_fb = matches!(
        res.combiner,
        AssociativeCombiner::Single(AtomicCombiner::SequentialFallback { .. })
    );
    if is_fb || res.direct_homomorphism {
        return res;
    }
    if !res.exact_assoc {
        let r = res
            .refusal
            .unwrap_or(ScanRefusalReason::FloatNonAssociative);
        let msg = format!(
            "{}; canonical tree scan requires direct `acc op x`",
            r.summary()
        );
        return fallback_result(arena, ctx, r, msg, ctx.has_atoms);
    }
    if ctx.strategy_override == Some(ScanStrategyOverride::CanonicalTree) {
        let msg = "canonical tree scan requires direct homogeneous `acc op x`".into();
        return fallback_result(
            arena,
            ctx,
            ScanRefusalReason::OpaqueAccTransform,
            msg,
            ctx.has_atoms,
        );
    }
    res
}

fn select_strategy(res: &SynthResult, ov: Option<ScanStrategyOverride>) -> ScanExecutionStrategy {
    let is_fb = matches!(
        res.combiner,
        AssociativeCombiner::Single(AtomicCombiner::SequentialFallback { .. })
    );
    let can_tree = !is_fb && res.direct_homomorphism;
    match ov {
        Some(ScanStrategyOverride::Sequential) => ScanExecutionStrategy::SequentialLeftToRight,
        Some(ScanStrategyOverride::CanonicalTree) if can_tree => {
            ScanExecutionStrategy::CanonicalTreeScan
        }
        Some(ScanStrategyOverride::Parallel) if res.exact_assoc => {
            ScanExecutionStrategy::BlellochParallel
        }
        _ if res.exact_assoc => ScanExecutionStrategy::BlellochParallel,
        _ if can_tree => ScanExecutionStrategy::CanonicalTreeScan,
        _ => ScanExecutionStrategy::SequentialLeftToRight,
    }
}

fn synthesize_pure_step(env: &TypeEnv, inputs: &CheckInputs<'_>, ctx: ScanSynthCtx) -> SynthResult {
    let Some(step_expr) = ctx.step_expr else {
        return fallback_result(
            &env.arena,
            ctx,
            ScanRefusalReason::OpaqueAccTransform,
            "missing step expression".into(),
            false,
        );
    };
    match inputs.ast.expr(step_expr) {
        Some(Expr::OpFunc(op)) => synth_op_func(env, ctx, *op),
        Some(Expr::Name(_)) => synth_named_step(env, inputs, ctx, step_expr),
        Some(Expr::Lambda { params, body }) if params.len() == 2 => {
            synth_lambda_step(env, inputs, ctx, params[0], params[1], *body)
        }
        _ => fb(
            &env.arena,
            ctx,
            ScanRefusalReason::OpaqueAccTransform,
            "step expression is not an analyzable 2-argument lambda, operator, or prelude monoid",
        ),
    }
}

fn same_scalar_carrier(arena: &TypeArena, elem_ty: TypeId, carrier: ScanScalarCarrier) -> bool {
    elem_ty == arena.never || scalar_carrier_of_type(arena, elem_ty) == Some(carrier)
}

fn synth_op_func(env: &TypeEnv, ctx: ScanSynthCtx, op: BinOp) -> SynthResult {
    let Some(carrier) = scalar_carrier_of_type(&env.arena, ctx.acc_ty) else {
        return fb(
            &env.arena,
            ctx,
            ScanRefusalReason::UnsupportedCarrier,
            "operator function applied to unsupported accumulator carrier",
        );
    };
    let mop = match op {
        BinOp::Add => Some(ScanMonoidOp::Add),
        BinOp::Mul => Some(ScanMonoidOp::Mul),
        BinOp::And => Some(ScanMonoidOp::And),
        BinOp::Or => Some(ScanMonoidOp::Or),
        BinOp::Concat => Some(ScanMonoidOp::Concat),
        _ => None,
    };
    let Some(mop) = mop.filter(|&m| is_valid_monoid_pair(m, carrier)) else {
        let msg = format!(
            "operator `{}` is not a valid scan monoid over {carrier:?}",
            op.as_str()
        );
        return fb(&env.arena, ctx, ScanRefusalReason::NonAssociativeOp, msg);
    };
    let direct_hom = same_scalar_carrier(&env.arena, ctx.elem_ty, carrier);
    let bounds = int_type_bounds(&env.arena, ctx.elem_ty);
    direct_monoid_result(mop, carrier, bounds, false, direct_hom)
}

fn synth_named_step(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: ScanSynthCtx,
    step_expr: ExprId,
) -> SynthResult {
    if let Some(mop) = extract_min_max_callee(inputs, step_expr)
        && let Some(carrier) = scalar_carrier_of_type(&env.arena, ctx.acc_ty)
        && is_valid_monoid_pair(mop, carrier)
    {
        let direct_hom = same_scalar_carrier(&env.arena, ctx.elem_ty, carrier);
        let bounds = int_type_bounds(&env.arena, ctx.elem_ty);
        return direct_monoid_result(mop, carrier, bounds, false, direct_hom);
    }
    fb(
        &env.arena,
        ctx,
        ScanRefusalReason::OpaqueAccTransform,
        "named function step is opaque to static associative combiner synthesis",
    )
}

fn synth_lambda_step(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: ScanSynthCtx,
    acc_param: zed_syntax::ast::Param,
    elem_param: zed_syntax::ast::Param,
    body: ExprId,
) -> SynthResult {
    if contains_control_or_discarded_stmt(inputs.ast, body) {
        return fb(
            &env.arena,
            ctx,
            ScanRefusalReason::ControlFlowInStep,
            "step lambda contains early return, push, nested decl, or discarded statement",
        );
    }
    let acc_ref = AccRef {
        def: env.binder_def(acc_param.name, acc_param.span),
    };
    if let Some(slots) = extract_multi_slot_schema(&env.arena, ctx.acc_ty) {
        return match synthesize_tupled_or_matrix(env, inputs, body, acc_ref, &slots) {
            Ok(tup) => SynthResult {
                combiner: tup.combiner,
                identity: tup.identity,
                exact_assoc: tup.exact_assoc,
                direct_homomorphism: false,
                commutative: tup.commutative,
                idempotent: tup.idempotent,
                order_inputs: ScanOrderInputs::default(),
                refusal: (!tup.exact_assoc).then_some(ScanRefusalReason::FloatNonAssociative),
                rationale: tup.rationale,
            },
            Err(r) => finite_state_cardinality(&env.arena, ctx.acc_ty)
                .map_or_else(|| fb(&env.arena, ctx, r, r.summary()), fsm_result),
        };
    }
    let elem_ref = AccRef {
        def: env.binder_def(elem_param.name, elem_param.span),
    };
    synth_scalar_lambda(env, inputs, ctx, acc_ref, elem_ref, body)
}

fn synth_scalar_lambda(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: ScanSynthCtx,
    acc_ref: AccRef,
    elem_ref: AccRef,
    body: ExprId,
) -> SynthResult {
    let mut subst = LocalSubst::default();
    let tail = peel_block_bindings(env, inputs, body, acc_ref, &mut subst);
    let mut failure_reason = ScanRefusalReason::UnsupportedCarrier;
    if let Some(carrier) = scalar_carrier_of_type(&env.arena, ctx.acc_ty) {
        if let Some(dm) = recognize_direct_monoid(inputs, tail, acc_ref, carrier, &subst) {
            let rhs_bounds = dm
                .rhs_expr
                .and_then(|e| env.expr_types.get(e.0).copied())
                .and_then(|t| int_type_bounds(&env.arena, t));
            let direct_hom = same_scalar_carrier(&env.arena, ctx.elem_ty, carrier)
                && !dm.negated_rhs
                && dm.rhs_expr.is_some_and(|rhs| {
                    is_acc_ref(inputs, resolve_alias(inputs, rhs, &subst), elem_ref)
                });
            return direct_monoid_result(dm.op, carrier, rhs_bounds, dm.negated_rhs, direct_hom);
        }
        match analyze_semiring_affine(inputs, tail, acc_ref, carrier, &subst) {
            Ok(Some(am)) => {
                let b_bounds = am
                    .b_expr
                    .and_then(|e| env.expr_types.get(e.0).copied())
                    .and_then(|t| int_type_bounds(&env.arena, t));
                return SynthResult {
                    combiner: AssociativeCombiner::Single(AtomicCombiner::AffineLinear {
                        semiring: am.semiring,
                        carrier,
                    }),
                    identity: ScanIdentity::AffineIdentity(am.semiring),
                    exact_assoc: true,
                    direct_homomorphism: false,
                    commutative: false,
                    idempotent: false,
                    order_inputs: ScanOrderInputs {
                        rhs_bounds: b_bounds,
                        affine_const_a: am.const_a,
                        ..ScanOrderInputs::default()
                    },
                    refusal: None,
                    rationale: format!(
                        "synthesized exact {:?} semiring-affine pair-composition monoid over {carrier:?}",
                        am.semiring
                    ),
                };
            }
            Ok(None) => failure_reason = ScanRefusalReason::OpaqueAccTransform,
            Err(r) => failure_reason = r,
        }
    }
    finite_state_cardinality(&env.arena, ctx.acc_ty).map_or_else(
        || fb(&env.arena, ctx, failure_reason, failure_reason.summary()),
        fsm_result,
    )
}

fn direct_monoid_result(
    op: ScanMonoidOp,
    carrier: ScanScalarCarrier,
    rhs_bounds: Option<(Bound, Bound)>,
    negated_rhs: bool,
    direct_homomorphism: bool,
) -> SynthResult {
    use ScanMonoidOp as Op;
    let assoc = is_exact_associative_monoid(op, carrier);
    let idempotent = matches!(
        op,
        Op::Min | Op::Max | Op::And | Op::Or | Op::BitAnd | Op::BitOr
    );
    let rationale = if assoc {
        format!("synthesized exact associative direct monoid {op:?} over {carrier:?}")
    } else {
        format!("IEEE {carrier:?} {op:?} is non-associative; dispatching to canonical tree scan")
    };
    SynthResult {
        combiner: AssociativeCombiner::Single(AtomicCombiner::DirectMonoid { op, carrier }),
        identity: canonical_monoid_identity(op, carrier),
        exact_assoc: assoc,
        direct_homomorphism,
        commutative: op != Op::Concat,
        idempotent,
        order_inputs: ScanOrderInputs {
            rhs_bounds,
            negated_rhs,
            ..ScanOrderInputs::default()
        },
        refusal: (!assoc).then_some(ScanRefusalReason::FloatNonAssociative),
        rationale,
    }
}

fn fsm_result(states: u32) -> SynthResult {
    SynthResult {
        combiner: AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { states }),
        identity: ScanIdentity::FsmIdentity { states },
        exact_assoc: true,
        direct_homomorphism: false,
        commutative: false,
        idempotent: false,
        order_inputs: ScanOrderInputs::default(),
        refusal: None,
        rationale: format!("lifted finite-state accumulator (|S| = {states}) to ScanFSM"),
    }
}

fn fb(
    arena: &TypeArena,
    ctx: ScanSynthCtx,
    reason: ScanRefusalReason,
    msg: impl Into<String>,
) -> SynthResult {
    fallback_result(arena, ctx, reason, msg.into(), false)
}

fn fallback_result(
    arena: &TypeArena,
    ctx: ScanSynthCtx,
    reason: ScanRefusalReason,
    rationale: String,
    has_atoms: bool,
) -> SynthResult {
    let carrier = scalar_carrier_of_type(arena, ctx.acc_ty).unwrap_or(ScanScalarCarrier::Int);
    SynthResult {
        combiner: AssociativeCombiner::Single(AtomicCombiner::SequentialFallback { carrier }),
        identity: ScanIdentity::NoIdentity,
        exact_assoc: false,
        direct_homomorphism: false,
        commutative: false,
        idempotent: false,
        order_inputs: ScanOrderInputs {
            has_atoms,
            output_trivial: ctx.output_trivial,
            ..ScanOrderInputs::default()
        },
        refusal: Some(reason),
        rationale,
    }
}

fn identity_has_missing(root: &ScanIdentity) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match id {
            ScanIdentity::NoIdentity => return true,
            ScanIdentity::Tuple(elems) => stack.extend(elems.iter()),
            _ => {}
        }
    }
    false
}
