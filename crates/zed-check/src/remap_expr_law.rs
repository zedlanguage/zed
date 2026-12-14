//! Remap Conservation Law verification, injectivity witness discharge,
//! reducer checking, and `§6.3` level-name propagation for surface `Expr::Remap`.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::WitnessDetail;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, RemapClause};
use zed_types::{TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};
use zed_zir::{LineageTransform, RemapMoveKind};

use crate::diag::{E_TYPE_MISMATCH, invalid_op_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::elab::lower_as_into_fold::ReducerOp;
use crate::env::TypeEnv;
use crate::group::{LevelNameSource, propagate_level_names};
use crate::infer::CheckInputs;
use crate::remap::{ConservationOutcome, check_truncate_conservation, classify_cert_outcome};
use crate::remap_expr::{RemapFinishState, RemapReducerKind};
use crate::remap_lit::{LiteralInverseCheck, check_literal_map_inverse, synthesize_identity_cert};
use crate::witness::{
    InjectivityCertificate, KeyMapCheckResult, WitnessContext, build_collision_diag,
    check_key_map_exprs,
};

pub(crate) struct RemapLawOutcome {
    pub(crate) move_kind: RemapMoveKind,
    pub(crate) lineage: LineageTransform,
    pub(crate) cert: Option<InjectivityCertificate>,
    pub(crate) may_collide: bool,
    pub(crate) residue_in_indices: Vec<usize>,
}

pub(crate) fn check_remap_reducer(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    red_expr: Option<ExprId>,
    red_ty: Option<TypeId>,
    out_val_ty: TypeId,
    span: Span,
    bubbled: &mut TypeId,
) -> (Option<RemapReducerKind>, TypeId) {
    let Some(re) = red_expr else {
        return (None, out_val_ty);
    };
    if let Some(Expr::OpFunc(op)) = inputs.ast.expr(re) {
        let monoid = match op {
            BinOp::Add => Some(ReducerOp::Add),
            BinOp::Mul => Some(ReducerOp::Mul),
            BinOp::Concat => Some(ReducerOp::Concat),
            BinOp::And => Some(ReducerOp::And),
            BinOp::Or => Some(ReducerOp::Or),
            _ => None,
        };
        if let Some(mop) = monoid {
            check_monoid_carrier(env, inputs.interner, *op, mop, out_val_ty, span);
            return (Some(RemapReducerKind::Monoid(mop)), out_val_ty);
        }
    }
    let rty = red_ty.unwrap_or(env.arena.any);
    let pure_r = without_atoms(&mut env.arena, rty);
    let ra = extract_atoms(&mut env.arena, rty);
    if ra != env.arena.never {
        *bubbled = env.arena.union([*bubbled, ra]);
    }
    if let Some(TypeNode::Fn { params, ret }) = env.arena.get(pure_r).cloned()
        && params.len() == 2
        && is_subtype(&env.arena, out_val_ty, params[0]).unwrap_or(false)
        && is_subtype(&env.arena, out_val_ty, params[1]).unwrap_or(false)
    {
        *bubbled = env.arena.union([*bubbled, env.empty_ty]);
        return (Some(RemapReducerKind::CustomFn), ret);
    }
    let diag = DiagDoc::error(
        E_TYPE_MISMATCH,
        span,
        "remap reduction operator after `><` must be a monoid operator (`+`, `*`, `++`, `&&`, `||`) or binary function `(T, T) -> T`",
    );
    push_constrained_diag(env, inputs.interner, diag);
    (None, out_val_ty)
}

fn check_monoid_carrier(
    env: &mut TypeEnv,
    interner: &Interner,
    op: BinOp,
    mop: ReducerOp,
    val_ty: TypeId,
    span: Span,
) {
    if val_ty == env.arena.never || val_ty == env.arena.any {
        return;
    }
    let ok = match mop {
        ReducerOp::Add | ReducerOp::Mul => {
            let num = env.arena.union([
                env.arena.int_ty,
                env.arena.rat_ty,
                env.arena.f64_ty,
                env.arena.f32_ty,
            ]);
            is_subtype(&env.arena, val_ty, num).unwrap_or(false)
        }
        ReducerOp::And | ReducerOp::Or => {
            is_subtype(&env.arena, val_ty, env.arena.bool_ty).unwrap_or(false)
        }
        ReducerOp::Concat => {
            let arr_any = env.arena.array(env.arena.any);
            let seq = env
                .arena
                .union([env.arena.str_ty, env.arena.bytes_ty, arr_any]);
            is_subtype(&env.arena, val_ty, seq).unwrap_or(false)
        }
    };
    if !ok {
        let d = invalid_op_diag(
            &env.arena,
            interner,
            span,
            op.as_str(),
            &[val_ty],
            "monoid reduction operator does not match leaf value carrier type",
        );
        push_constrained_diag(env, interner, d);
    }
}

pub(crate) fn discharge_remap_law(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    r: &RemapClause,
    st: &RemapFinishState,
    reducer: Option<RemapReducerKind>,
) -> RemapLawOutcome {
    let out_exprs: Vec<ExprId> = r.out_keys.iter().map(|lv| lv.expr).collect();
    if reducer.is_some() {
        return discharge_reduced_remap(env, inputs, r, st, &out_exprs);
    }
    if out_exprs.len() < st.in_key_tys.len()
        && !uses_val_binder(inputs.ast, inputs.resolved, &out_exprs, st.val_def)
        && is_literal_key_prefix(inputs.ast, inputs.resolved, &out_exprs, &st.key_defs)
    {
        return discharge_unreduced_truncate(env, inputs, st, out_exprs.len());
    }
    discharge_repack_or_widen(env, inputs, r, st, &out_exprs)
}

fn discharge_reduced_remap(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    r: &RemapClause,
    st: &RemapFinishState,
    out_exprs: &[ExprId],
) -> RemapLawOutcome {
    let in_n = st.in_key_tys.len();
    let out_n = out_exprs.len();
    let kept_levels = u32::try_from(out_n).unwrap_or(u32::MAX);
    let wctx = build_witness_ctx(env, inputs, r, st);
    if out_n < in_n {
        let tail: Vec<usize> = (out_n..in_n).collect();
        if let KeyMapCheckResult::Certified(cert) =
            check_key_map_exprs(&wctx, out_exprs, &tail, st.span, inputs.source)
        {
            return RemapLawOutcome {
                move_kind: RemapMoveKind::Truncate { reduced: true },
                lineage: LineageTransform::Truncate { kept_levels },
                cert: Some(cert),
                may_collide: false,
                residue_in_indices: tail,
            };
        }
    }
    let all_in: Vec<usize> = (0..in_n).collect();
    let cert = match check_key_map_exprs(&wctx, out_exprs, &all_in, st.span, inputs.source) {
        KeyMapCheckResult::Certified(c) => Some(c),
        _ => Some(synthesize_identity_cert()),
    };
    RemapLawOutcome {
        move_kind: RemapMoveKind::Truncate { reduced: true },
        lineage: LineageTransform::Truncate { kept_levels },
        cert,
        may_collide: false,
        residue_in_indices: all_in,
    }
}

fn is_literal_key_prefix(
    ast: &zed_syntax::ast::AstArena,
    resolved: &ResolvedUnit,
    out_exprs: &[ExprId],
    key_defs: &[Option<zed_resolve::DefId>],
) -> bool {
    out_exprs.len() <= key_defs.len()
        && out_exprs.iter().zip(key_defs.iter()).all(|(&eid, &kdef)| {
            kdef.is_some_and(|kd| {
                matches!(ast.expr(eid), Some(zed_syntax::ast::Expr::Name(_)))
                    && resolved.expr_resolution(eid) == Some(&Resolution::Single(kd))
            })
        })
}

fn discharge_unreduced_truncate(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    st: &RemapFinishState,
    out_n: usize,
) -> RemapLawOutcome {
    let kept_ty = st.in_key_tys.first().copied().unwrap_or(env.arena.any);
    let mut all_singleton = true;
    for &dropped_ty in &st.in_key_tys[out_n..] {
        if matches!(
            check_truncate_conservation(
                env,
                inputs.interner,
                inputs.source,
                kept_ty,
                dropped_ty,
                false,
                st.span,
            ),
            ConservationOutcome::Rejected
        ) {
            all_singleton = false;
        }
    }
    let kept_levels = u32::try_from(out_n).unwrap_or(u32::MAX);
    RemapLawOutcome {
        move_kind: RemapMoveKind::Truncate { reduced: false },
        lineage: LineageTransform::Truncate { kept_levels },
        cert: all_singleton.then(synthesize_identity_cert),
        may_collide: !all_singleton,
        residue_in_indices: Vec::new(),
    }
}

fn discharge_repack_or_widen(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    r: &RemapClause,
    st: &RemapFinishState,
    out_exprs: &[ExprId],
) -> RemapLawOutcome {
    let in_n = st.in_key_tys.len();
    let out_n = out_exprs.len();
    let wctx = build_witness_ctx(env, inputs, r, st);
    match check_key_map_exprs(&wctx, out_exprs, &[], st.span, inputs.source) {
        KeyMapCheckResult::Certified(cert) => {
            let may_collide = matches!(
                classify_cert_outcome(cert.clone()),
                ConservationOutcome::BubblesCollision(_)
            );
            let (move_kind, lineage) = classify_move(in_n, out_n, &cert);
            RemapLawOutcome {
                move_kind,
                lineage,
                cert: Some(cert),
                may_collide,
                residue_in_indices: Vec::new(),
            }
        }
        KeyMapCheckResult::Collision { diag, .. } | KeyMapCheckResult::Refused { diag, .. } => {
            if out_exprs.len() == 1
                && uses_val_binder(inputs.ast, inputs.resolved, out_exprs, st.val_def)
            {
                return check_value_inversion(env, inputs, r.source, st.span);
            }
            push_constrained_diag(env, inputs.interner, diag);
            let move_kind = if out_n > in_n {
                RemapMoveKind::Widen
            } else {
                RemapMoveKind::Repack
            };
            RemapLawOutcome {
                move_kind,
                lineage: LineageTransform::Preserve,
                cert: None,
                may_collide: true,
                residue_in_indices: Vec::new(),
            }
        }
    }
}

fn check_value_inversion(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    source: ExprId,
    span: Span,
) -> RemapLawOutcome {
    match check_literal_map_inverse(inputs.ast, inputs.resolved, inputs.interner, source) {
        LiteralInverseCheck::ExhaustiveBijective { cert, .. } => RemapLawOutcome {
            move_kind: RemapMoveKind::Repack,
            lineage: LineageTransform::Preserve,
            cert: Some(cert),
            may_collide: false,
            residue_in_indices: Vec::new(),
        },
        LiteralInverseCheck::LiteralCollision(col) => {
            let diag = build_collision_diag(span, &col, inputs.interner, inputs.source);
            push_constrained_diag(env, inputs.interner, diag);
            RemapLawOutcome {
                move_kind: RemapMoveKind::Repack,
                lineage: LineageTransform::Preserve,
                cert: None,
                may_collide: true,
                residue_in_indices: Vec::new(),
            }
        }
        LiteralInverseCheck::Dynamic => RemapLawOutcome {
            move_kind: RemapMoveKind::Repack,
            lineage: LineageTransform::Preserve,
            cert: None,
            may_collide: true,
            residue_in_indices: Vec::new(),
        },
    }
}

fn build_witness_ctx<'a>(
    env: &'a TypeEnv,
    inputs: &'a CheckInputs<'a>,
    r: &RemapClause,
    st: &RemapFinishState,
) -> WitnessContext<'a> {
    let key_params: Vec<(SymId, Option<DefId>, TypeId)> = r
        .key_binders
        .iter()
        .zip(&st.key_defs)
        .zip(&st.in_key_tys)
        .map(|((b, &d), &ty)| (b.name.unwrap_or(SymId(0)), d, ty))
        .collect();
    WitnessContext {
        ast: inputs.ast,
        resolved: inputs.resolved,
        interner: inputs.interner,
        arena: &env.arena,
        key_params,
        value_param: r.val_binder.name.map(|s| (s, st.val_def)),
        injective_fns: env.remaps.injective_fns.clone(),
        unique_fields: env.remaps.unique_fields.clone(),
    }
}

fn classify_move(
    in_n: usize,
    out_n: usize,
    cert: &InjectivityCertificate,
) -> (RemapMoveKind, LineageTransform) {
    if out_n > in_n || matches!(cert.witness.detail, WitnessDetail::Residue { .. }) {
        return (RemapMoveKind::Widen, LineageTransform::Widen);
    }
    if let WitnessDetail::Permutation { order } = &cert.witness.detail {
        let lin = if LineageTransform::is_valid_bijection(order) {
            LineageTransform::Repack(order.clone())
        } else {
            LineageTransform::Widen
        };
        return (RemapMoveKind::Repack, lin);
    }
    (RemapMoveKind::Repack, LineageTransform::Preserve)
}

fn uses_val_binder(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    roots: &[ExprId],
    val_def: Option<DefId>,
) -> bool {
    let Some(vd) = val_def else {
        return false;
    };
    let mut stack: Vec<ExprId> = roots.to_vec();
    while let Some(eid) = stack.pop() {
        let Some(e) = ast.expr(eid) else {
            continue;
        };
        match e {
            Expr::Name(_) if resolved.expr_resolution(eid) == Some(&Resolution::Single(vd)) => {
                return true;
            }
            Expr::Unary { operand, .. }
            | Expr::Field {
                receiver: operand, ..
            }
            | Expr::SafeField {
                receiver: operand, ..
            }
            | Expr::ReadFacet {
                receiver: operand, ..
            }
            | Expr::Annotated { expr: operand, .. } => stack.push(*operand),
            Expr::Binary { lhs, rhs, .. }
            | Expr::InfixCall { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Expr::Tuple(xs) | Expr::Array(xs) => stack.extend(xs.iter().copied()),
            Expr::Call { callee, args } => {
                stack.push(*callee);
                stack.extend(args.iter().filter_map(|a| a.value));
            }
            Expr::MethodCall { receiver, args, .. } => {
                stack.push(*receiver);
                stack.extend(args.iter().filter_map(|a| a.value));
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn compute_remap_level_names(
    ast: &AstArena,
    interner: &Interner,
    r: &RemapClause,
    reducer: Option<RemapReducerKind>,
) -> Vec<String> {
    let mut sources = Vec::with_capacity(r.out_keys.len() + 1);
    for lv in &r.out_keys {
        if let Some(lbl) = lv.label {
            sources.push(LevelNameSource::Explicit(
                interner.resolve_or_empty(lbl).to_string(),
            ));
        } else if let Some(Expr::Name(sym)) = ast.expr(lv.expr)
            && r.key_binders.iter().any(|b| b.name == Some(*sym))
        {
            sources.push(LevelNameSource::SourceBinder(
                interner.resolve_or_empty(*sym).to_string(),
            ));
        } else {
            sources.push(LevelNameSource::Unnamed);
        }
    }
    let val_name = r.val_binder.name.map(|s| interner.resolve_or_empty(s));
    if let Some(lbl) = r.val_label {
        sources.push(LevelNameSource::Explicit(
            interner.resolve_or_empty(lbl).to_string(),
        ));
    } else if let Some(red) = reducer {
        let op_s = match red {
            RemapReducerKind::Monoid(ReducerOp::Add) => "+",
            RemapReducerKind::Monoid(ReducerOp::Mul) => "*",
            RemapReducerKind::Monoid(ReducerOp::Concat) => "++",
            RemapReducerKind::Monoid(ReducerOp::And) => "&&",
            RemapReducerKind::Monoid(ReducerOp::Or) => "||",
            RemapReducerKind::CustomFn => "reduce",
        };
        sources.push(LevelNameSource::ReductionOp {
            op: op_s.to_string(),
            leaf: val_name.map(str::to_string),
        });
    } else if let Some(Expr::Name(sym)) = ast.expr(r.out_val)
        && r.val_binder.name == Some(*sym)
    {
        sources.push(LevelNameSource::SourceBinder(
            interner.resolve_or_empty(*sym).to_string(),
        ));
    } else {
        sources.push(LevelNameSource::Unnamed);
    }
    propagate_level_names(&sources)
}
