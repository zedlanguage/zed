//! Surface method checking (`scan`, `scanLeft`, `scanInclusive`, `scanExclusive`),
//! bidirectional accumulator-lambda expectations, strategy-tag enforcement, and
//! `OrderTable` / `ScanTable` registration (`R3-02b2`).

use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::CallArg;
use zed_types::{TypeId, extract_atoms, without_atoms};
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, ScanDirection, ScanExecutionStrategy, ScanIdentity,
};

use crate::calls::{CallSite, ResolvedCallArg};
use crate::coll_seq::require_finite;
use crate::diag::E_ARITY_MISMATCH;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::{array_len_bounds, extract_order_coll_shape, preserve_array_len_type};
use crate::remap::{extract_call_arg_exprs, wrap_atoms};
use crate::scan::CheckedScanPlan;
use crate::scan::carrier::{
    allowed_fsm_atoms_of_acc, choose_plan_acc_type, compute_output_elem_type,
    is_pure_bare_atom_set, widen_scan_acc_type,
};
use crate::scan::check_ty::{
    StepCheckReq, check_scan_step, parse_strategy_arg, peek_init_acc_type,
    scan_body_has_failure_atoms,
};
use crate::scan::diag::{
    missing_identity_diag, non_associative_strategy_diag, unlifted_atoms_diag,
};
use crate::scan::synth::{
    ScanRefusalReason, ScanStrategyOverride, ScanSynthCtx, synthesize_scan_combiner,
};

/// Surface prefix-scan method spelling mapped to its [`ScanDirection`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScanMethodKind {
    /// `xs.scan(...)` — inclusive prefix scan.
    Scan,
    /// `xs.scanLeft(...)` — inclusive left-to-right prefix scan.
    ScanLeft,
    /// `xs.scanInclusive(...)` — explicit inclusive prefix scan.
    ScanInclusive,
    /// `xs.scanExclusive(...)` — exclusive prefix scan (`y[0] = init`).
    ScanExclusive,
}

impl ScanMethodKind {
    /// Returns the ZIR [`ScanDirection`] for this method spelling.
    #[must_use]
    pub const fn direction(self) -> ScanDirection {
        match self {
            Self::Scan | Self::ScanLeft | Self::ScanInclusive => ScanDirection::Inclusive,
            Self::ScanExclusive => ScanDirection::Exclusive,
        }
    }

    /// Returns the canonical surface method name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Scan => "scan",
            Self::ScanLeft => "scanLeft",
            Self::ScanInclusive => "scanInclusive",
            Self::ScanExclusive => "scanExclusive",
        }
    }
}

/// Parses a surface method name into a [`ScanMethodKind`].
#[must_use]
pub fn parse_scan_method_name(name: &str) -> Option<ScanMethodKind> {
    match name {
        "scan" => Some(ScanMethodKind::Scan),
        "scanLeft" => Some(ScanMethodKind::ScanLeft),
        "scanInclusive" => Some(ScanMethodKind::ScanInclusive),
        "scanExclusive" => Some(ScanMethodKind::ScanExclusive),
        _ => None,
    }
}

/// Computes bidirectional expected parameter types for prefix-scan methods so
/// unannotated `(acc, x) -> ...` lambdas receive accurate accumulator and element types.
pub(crate) fn expected_scan_method_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    let mname = inputs.interner.resolve(method)?;
    let _ = parse_scan_method_name(mname)?;
    let pure = without_atoms(&mut env.arena, recv_ty?);
    let shape = extract_order_coll_shape(&mut env.arena, pure)?;
    let any = env.arena.any;
    match args.len() {
        1 => {
            let acc_ty = widen_scan_acc_type(&mut env.arena, shape.val, true);
            Some(vec![env.arena.func([acc_ty, shape.val], any)])
        }
        2 | 3 => {
            let acc_ty = args[0]
                .value
                .map_or(any, |e| peek_init_acc_type(env, inputs, e, shape.val));
            let fn_ty = env.arena.func([acc_ty, shape.val], any);
            if args.len() == 2 {
                Some(vec![any, fn_ty])
            } else {
                Some(vec![any, fn_ty, any])
            }
        }
        _ => None,
    }
}

/// Checks a built-in prefix-scan method call (`scan`, `scanLeft`, `scanInclusive`,
/// `scanExclusive`), returning `None` if `site.callee_name` is not a scan method
/// or the receiver is not a collection.
pub(crate) fn try_check_scan_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(site.callee_name)?;
    let kind = parse_scan_method_name(mname)?;
    let recv = args.first()?;
    let atoms_r = extract_atoms(&mut env.arena, recv.ty);
    let pure_r = without_atoms(&mut env.arena, recv.ty);
    let shape = extract_order_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, inputs.interner, kind.as_str(), pure_r, site.span);

    let rest = &args[1..];
    let Some(parsed_args) = parse_scan_call_args(env, inputs, kind, site, rest) else {
        return Some(env.arena.array(shape.val));
    };

    let checked_step = resolve_seed_and_step(
        env,
        inputs,
        kind,
        shape.val,
        parsed_args.init_arg,
        parsed_args.step_arg,
        parsed_args.step_expr,
    );
    let all_atoms = env.arena.union([atoms_r, checked_step.atoms]);
    let has_atoms = all_atoms != env.arena.never || checked_step.body_fail_atoms;
    let output_trivial =
        array_len_bounds(&env.arena, pure_r).is_some_and(|(_, hi)| hi <= Int::one());

    let checked = synthesize_scan_combiner(
        env,
        inputs,
        ScanSynthCtx {
            direction: kind.direction(),
            acc_ty: checked_step.plan_acc_ty,
            elem_ty: checked_step.pure_elem,
            seed_ty: checked_step.raw_seed_ty,
            step_expr: parsed_args.step_expr,
            has_atoms,
            output_trivial,
            strategy_override: parsed_args.strategy_override,
        },
    );
    emit_scan_diagnostics(
        env,
        inputs,
        &checked,
        ScanDiagContext {
            call_span: site.span,
            step_span: parsed_args.step_arg.span,
            strategy_span: parsed_args.strategy_span,
            strategy_override: parsed_args.strategy_override,
            is_one_arg: parsed_args.is_one_arg,
            has_atoms,
        },
    );

    env.orders
        .set_expr_fact(site.call_id, checked.output_order.clone());
    env.orders.mark_array_derived(site.call_id);
    env.scans.record_plan(site.call_id, checked);

    let out_elem = compute_output_elem_type(
        &mut env.arena,
        kind.direction(),
        checked_step.raw_seed_ty,
        checked_step.pure_step_ret,
    );
    let out_arr = preserve_array_len_type(&mut env.arena, pure_r, out_elem);
    Some(wrap_atoms(env, out_arr, all_atoms))
}

struct ParsedScanArgs {
    is_one_arg: bool,
    init_arg: Option<ResolvedCallArg>,
    step_arg: ResolvedCallArg,
    step_expr: Option<zed_syntax::ast::ExprId>,
    strategy_override: Option<ScanStrategyOverride>,
    strategy_span: Option<Span>,
}

fn parse_scan_call_args(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    kind: ScanMethodKind,
    site: CallSite,
    rest: &[ResolvedCallArg],
) -> Option<ParsedScanArgs> {
    if rest.is_empty() || rest.len() > 3 {
        let msg = format!(
            "`{}` expects 1 to 3 arguments, found {}",
            kind.as_str(),
            rest.len()
        );
        push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(E_ARITY_MISMATCH, site.span, msg),
        );
        return None;
    }
    let (_, arg_exprs) = extract_call_arg_exprs(inputs.ast, site.call_id);
    let is_one_arg = rest.len() == 1;
    let (init_arg, step_arg, step_expr_idx) = if is_one_arg {
        (None, rest[0], 0usize)
    } else {
        let perm = env
            .arrow_shapes
            .indirect_call_arg_order
            .get(&site.call_id)
            .map(Vec::as_slice);
        let idx = crate::elab::call_reorder::written_index_for_slot(perm, 1);
        (Some(rest[0]), rest[1], idx)
    };
    let step_expr = arg_exprs.get(step_expr_idx).copied();
    let (strategy_override, strategy_span) = if rest.len() == 3 {
        (parse_strategy_arg(env, inputs, rest[2]), Some(rest[2].span))
    } else {
        (None, None)
    };
    Some(ParsedScanArgs {
        is_one_arg,
        init_arg,
        step_arg,
        step_expr,
        strategy_override,
        strategy_span,
    })
}

struct ResolvedScanStep {
    pure_elem: TypeId,
    raw_seed_ty: TypeId,
    pure_step_ret: TypeId,
    plan_acc_ty: TypeId,
    atoms: TypeId,
    body_fail_atoms: bool,
}

fn resolve_seed_and_step(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    kind: ScanMethodKind,
    elem_ty: TypeId,
    init_arg: Option<ResolvedCallArg>,
    step_arg: ResolvedCallArg,
    step_expr: Option<zed_syntax::ast::ExprId>,
) -> ResolvedScanStep {
    let elem_atoms = extract_atoms(&mut env.arena, elem_ty);
    let pure_elem = without_atoms(&mut env.arena, elem_ty);
    let (seed_atoms, raw_seed_ty, is_atom_fsm_seed) = match init_arg {
        Some(a) if is_pure_bare_atom_set(&env.arena, a.ty) => (env.arena.never, a.ty, true),
        Some(a) => (
            extract_atoms(&mut env.arena, a.ty),
            without_atoms(&mut env.arena, a.ty),
            false,
        ),
        None => (env.arena.never, pure_elem, false),
    };
    let acc_ty = widen_scan_acc_type(&mut env.arena, raw_seed_ty, init_arg.is_none());
    let (fn_atoms, step_ret_ty) = check_scan_step(
        env,
        inputs,
        StepCheckReq {
            kind,
            raw_seed_ty,
            acc_ty,
            elem_ty,
            step_arg,
            step_expr,
        },
    );
    let is_atom_fsm_ret = is_atom_fsm_seed && is_pure_bare_atom_set(&env.arena, step_ret_ty);
    let (ret_atoms, pure_step_ret) = if is_atom_fsm_ret {
        (env.arena.never, step_ret_ty)
    } else {
        (
            extract_atoms(&mut env.arena, step_ret_ty),
            without_atoms(&mut env.arena, step_ret_ty),
        )
    };
    let plan_acc_ty = choose_plan_acc_type(&mut env.arena, raw_seed_ty, pure_step_ret, acc_ty);
    let allowed_fsm = allowed_fsm_atoms_of_acc(&mut env.arena, plan_acc_ty);
    let body_fail_atoms =
        step_expr.is_some_and(|se| scan_body_has_failure_atoms(env, inputs.ast, se, allowed_fsm));
    let atoms = env
        .arena
        .union([elem_atoms, seed_atoms, fn_atoms, ret_atoms]);
    ResolvedScanStep {
        pure_elem,
        raw_seed_ty,
        pure_step_ret,
        plan_acc_ty,
        atoms,
        body_fail_atoms,
    }
}

struct ScanDiagContext {
    call_span: Span,
    step_span: Span,
    strategy_span: Option<Span>,
    strategy_override: Option<ScanStrategyOverride>,
    is_one_arg: bool,
    has_atoms: bool,
}

/// Returns `true` iff `root` provides a finite initial seed value directly in
/// the accumulator state carrier (rejecting `NoIdentity` as well as lifted
/// function/matrix/FSM monoid identities that do not inhabit `State`).
fn has_state_carrier_identity(root: &ScanIdentity) -> bool {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match id {
            ScanIdentity::NoIdentity
            | ScanIdentity::AffineIdentity(_)
            | ScanIdentity::MatrixIdentity { .. }
            | ScanIdentity::FsmIdentity { .. } => return false,
            ScanIdentity::Tuple(elems) => stack.extend(elems.iter()),
            ScanIdentity::IntZero
            | ScanIdentity::IntOne
            | ScanIdentity::IntMinusOne
            | ScanIdentity::RatZero
            | ScanIdentity::RatOne
            | ScanIdentity::BoolTrue
            | ScanIdentity::BoolFalse
            | ScanIdentity::FloatNegZero
            | ScanIdentity::FloatOne
            | ScanIdentity::FloatPosInf
            | ScanIdentity::FloatNegInf
            | ScanIdentity::EmptyStr
            | ScanIdentity::EmptyBytes
            | ScanIdentity::EmptyArray => {}
        }
    }
    true
}

fn emit_scan_diagnostics(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    checked: &CheckedScanPlan,
    ctx: ScanDiagContext,
) {
    if ctx.is_one_arg && !has_state_carrier_identity(&checked.plan.identity) {
        let diag = missing_identity_diag(ctx.call_span, ctx.step_span, &checked.rationale);
        push_constrained_diag(env, inputs.interner, diag);
    }
    let Some(strat) = ctx.strategy_override else {
        return;
    };
    let sspan = ctx.strategy_span.unwrap_or(ctx.call_span);
    match strat {
        ScanStrategyOverride::Parallel
            if checked.plan.strategy != ScanExecutionStrategy::BlellochParallel =>
        {
            let diag = if ctx.has_atoms || checked.refusal == Some(ScanRefusalReason::UnliftedAtoms)
            {
                unlifted_atoms_diag(ctx.call_span, sspan, &checked.rationale)
            } else {
                let refusal = checked
                    .refusal
                    .unwrap_or(ScanRefusalReason::OpaqueAccTransform);
                let allow_tree = !matches!(
                    checked.plan.combiner,
                    AssociativeCombiner::Single(AtomicCombiner::SequentialFallback { .. })
                );
                non_associative_strategy_diag(
                    ctx.call_span,
                    sspan,
                    refusal,
                    &checked.rationale,
                    allow_tree,
                )
            };
            push_constrained_diag(env, inputs.interner, diag);
        }
        ScanStrategyOverride::CanonicalTree
            if matches!(
                checked.plan.combiner,
                AssociativeCombiner::Single(AtomicCombiner::SequentialFallback { .. })
            ) =>
        {
            let refusal = checked
                .refusal
                .unwrap_or(ScanRefusalReason::OpaqueAccTransform);
            let diag = non_associative_strategy_diag(
                ctx.call_span,
                sspan,
                refusal,
                &checked.rationale,
                false,
            );
            push_constrained_diag(env, inputs.interner, diag);
        }
        _ => {}
    }
}
