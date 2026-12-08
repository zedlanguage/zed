//! Indirect named/mixed call slot resolution, bidirectional indirect argument
//! typing, and overload-name disambiguation (`R9-04c` Bucket `A7`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, Label, RepairOption, RepairSafety};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, OverloadSetId};
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};
use zed_types::{TypeId, TypeNode, is_subtype};

use crate::arrow_names::sites::{call_ast_args, check_call_arg_arrow_compat, resolve_expr_shape};
use crate::arrow_names::slots::{assign_named_slots, emit_slot_error_diag};
use crate::arrow_names::{
    ArrowNameShape, E_AMBIGUOUS_OVERLOAD, arrow_name_mismatch_diag, check_arrow_name_compat,
    shape_from_fn_sig,
};
use crate::calls::{CallSite, ResolvedCallArg};
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;
use crate::rec::peel_mu_head;
use crate::repairs::push_verified;
use crate::ufcs::MatchedCandidate;

/// Resolves slot assignments for a single-arrow indirect call (`cb(b: 2, a: 1)`),
/// recording `indirect_call_arg_order` when reordered and checking higher-order
/// parameter arrow shapes.
#[expect(
    clippy::too_many_arguments,
    reason = "indirect call slot resolution needs env, inputs, call id, callee expr, callee name, param types, args, and span"
)]
pub(crate) fn resolve_indirect_arrow_slots(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    callee_expr: Option<ExprId>,
    callee_name: SymId,
    param_tys: &[TypeId],
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<Vec<usize>> {
    let callee_shape = callee_expr
        .map(|ce| resolve_expr_shape(env, inputs, ce))
        .unwrap_or(ArrowNameShape::None);
    let (param_names, param_shapes, ret_shape) = match &callee_shape {
        ArrowNameShape::Arrow {
            param_names,
            param_shapes,
            ret_shape,
        } => (
            param_names.as_deref(),
            Some(param_shapes.as_ref()),
            Some(ret_shape.as_ref().clone()),
        ),
        _ => (None, None, None),
    };
    let defaults = vec![false; param_tys.len()];
    let assigned = match assign_named_slots(param_names, &defaults, args, false) {
        Ok(s) => s,
        Err(err) => {
            emit_slot_error_diag(
                env,
                inputs.interner,
                callee_name,
                param_names,
                false,
                &err,
                span,
            );
            return None;
        }
    };
    let slot_to_arg: Vec<usize> = assigned.into_iter().flatten().collect();
    if slot_to_arg.len() != param_tys.len() {
        return None;
    }
    check_indirect_ho_shapes(env, inputs, call_id, param_shapes, &slot_to_arg, args);
    if let Some(rsh) = ret_shape
        && !rsh.is_none()
    {
        env.arrow_shapes.expr_shapes.insert(call_id, rsh);
    }
    record_indirect_reorder(env, call_id, &slot_to_arg);
    Some(slot_to_arg)
}

fn check_indirect_ho_shapes(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    param_shapes: Option<&[ArrowNameShape]>,
    slot_to_arg: &[usize],
    args: &[ResolvedCallArg],
) {
    let Some(pshapes) = param_shapes else {
        return;
    };
    let ast_args = call_ast_args(inputs.ast, call_id);
    for (slot, &arg_idx) in slot_to_arg.iter().enumerate() {
        if let Some(exp) = pshapes.get(slot)
            && !exp.is_none()
        {
            check_call_arg_arrow_compat(
                env,
                inputs,
                call_id,
                ast_args,
                arg_idx,
                0,
                exp,
                args[arg_idx].span,
                None,
            );
        }
    }
}

fn record_indirect_reorder(env: &mut TypeEnv, call_id: ExprId, slot_to_arg: &[usize]) {
    if !slot_to_arg.iter().enumerate().any(|(slot, &a)| slot != a) {
        return;
    }
    let mut arg_to_slot = vec![0usize; slot_to_arg.len()];
    for (slot, &arg_idx) in slot_to_arg.iter().enumerate() {
        arg_to_slot[arg_idx] = slot;
    }
    env.arrow_shapes
        .indirect_call_arg_order
        .insert(call_id, arg_to_slot);
}

/// Matches labeled/punned call arguments against a single known callable's parameter slice in `O(K)`.
#[must_use]
pub(crate) fn match_labeled_sig_arg_types(
    params: &[crate::env::ParamSig],
    args: &[CallArg],
    any_ty: TypeId,
) -> Vec<TypeId> {
    let idx_map: Option<zed_hash::FastHashMap<SymId, usize>> = (params.len() > 16).then(|| {
        params
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name, i))
            .collect()
    });
    let mut assigned = vec![false; params.len()];
    let mut next_pos = 0usize;
    args.iter()
        .map(|arg| match arg.label {
            Some(lbl) => {
                let slot = idx_map.as_ref().map_or_else(
                    || params.iter().position(|p| p.name == lbl),
                    |m| m.get(&lbl).copied(),
                );
                match slot {
                    Some(slot) => {
                        assigned[slot] = true;
                        params[slot].ty
                    }
                    None => any_ty,
                }
            }
            None => {
                while next_pos < assigned.len() && assigned[next_pos] {
                    next_pos += 1;
                }
                if next_pos < params.len() {
                    assigned[next_pos] = true;
                    let ty = params[next_pos].ty;
                    next_pos += 1;
                    ty
                } else {
                    any_ty
                }
            }
        })
        .collect()
}

/// Computes bidirectional expected parameter types for indirect named/mixed calls.
#[must_use]
pub(crate) fn expected_indirect_call_arg_types(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    callee_expr: ExprId,
    callee_ty: TypeId,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    let TypeNode::Fn { params, .. } = env.arena.get(peel_mu_head(&env.arena, callee_ty))? else {
        return None;
    };
    let callee_shape = resolve_expr_shape(env, inputs, callee_expr);
    let names = callee_shape.arrow_param_names()?;
    if names.len() != params.len() {
        return None;
    }
    let large_index: Option<zed_hash::FastHashMap<SymId, usize>> =
        (names.len() > 16).then(|| names.iter().enumerate().map(|(i, &n)| (n, i)).collect());
    let mut assigned = vec![false; params.len()];
    let mut next_pos = 0usize;
    let mut out = Vec::with_capacity(args.len());
    for arg in args {
        let ty = match arg.label {
            Some(lbl) => {
                let slot = match large_index {
                    Some(ref m) => m.get(&lbl).copied(),
                    None => names.iter().position(|&n| n == lbl),
                };
                match slot {
                    Some(slot) => {
                        assigned[slot] = true;
                        params[slot]
                    }
                    None => env.arena.any,
                }
            }
            None => {
                while next_pos < assigned.len() && assigned[next_pos] {
                    next_pos += 1;
                }
                if next_pos < params.len() {
                    assigned[next_pos] = true;
                    let t = params[next_pos];
                    next_pos += 1;
                    t
                } else {
                    env.arena.any
                }
            }
        };
        out.push(ty);
    }
    Some(out)
}

/// Filters/ranks value-position overload candidates using expected [`ArrowNameShape`].
#[expect(
    clippy::too_many_arguments,
    reason = "overload value disambiguation needs env, inputs, expr id, sym, set, expected params/ret, and span"
)]
pub(crate) fn try_select_overload_arm_by_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expr_id: ExprId,
    sym: SymId,
    set_id: OverloadSetId,
    exp_params: &[TypeId],
    exp_ret: TypeId,
    span: Span,
) -> Option<Result<DefId, bool>> {
    let exp_shape = env.arrow_shapes.expected_expr_shape(expr_id)?.clone();
    let ArrowNameShape::Arrow {
        ref param_names,
        ref param_shapes,
        ref ret_shape,
    } = exp_shape
    else {
        return None;
    };
    if param_names.is_none()
        && param_shapes.iter().all(ArrowNameShape::is_none)
        && ret_shape.is_none()
    {
        return None;
    }
    let exp_names = param_names.as_deref();
    let wild = env.arrow_shapes.wild_sym;
    let mut compat: Vec<(DefId, Vec<SymId>)> = Vec::new();
    let mut overlap_mismatch = None;
    for &d in inputs.resolved.overload_candidates(set_id) {
        let Some(sig) = env.fn_sigs.get(&d) else {
            continue;
        };
        if !sig_matches_arrow_types(&env.arena, sig, exp_params, exp_ret) {
            continue;
        }
        let cshape = shape_from_fn_sig(sig, env);
        match check_arrow_name_compat(&cshape, &exp_shape, wild) {
            Ok(()) => compat.push((sig.def_id, sig.params.iter().map(|p| p.name).collect())),
            Err(mm) => overlap_mismatch = Some(mm),
        }
    }
    select_or_diagnose_overload_shape(
        env,
        inputs.interner,
        sym,
        span,
        exp_names,
        &compat,
        overlap_mismatch,
    )
}

fn sig_matches_arrow_types(
    arena: &zed_types::TypeArena,
    sig: &FnSig,
    exp_params: &[TypeId],
    exp_ret: TypeId,
) -> bool {
    sig.params.len() == exp_params.len()
        && exp_params
            .iter()
            .zip(&sig.params)
            .all(|(&ep, p)| is_subtype(arena, ep, p.ty).unwrap_or(false))
        && is_subtype(arena, sig.ret_ty, exp_ret).unwrap_or(false)
}

fn select_or_diagnose_overload_shape(
    env: &mut TypeEnv,
    interner: &Interner,
    sym: SymId,
    span: Span,
    exp_names: Option<&[SymId]>,
    compat: &[(DefId, Vec<SymId>)],
    overlap_mismatch: Option<crate::arrow_names::ArrowNameMismatch>,
) -> Option<Result<DefId, bool>> {
    if compat.is_empty() {
        if let Some(mm) = overlap_mismatch {
            let d = arrow_name_mismatch_diag(interner, &mm, span, None);
            push_constrained_diag(env, interner, d);
            return Some(Err(true));
        }
        return None;
    }
    if compat.len() == 1 {
        return Some(Ok(compat[0].0));
    }
    if let Some(en) = exp_names {
        let exact: Vec<DefId> = compat
            .iter()
            .filter(|(_, names)| names.as_slice() == en)
            .map(|(d, _)| *d)
            .collect();
        if exact.len() == 1 {
            return Some(Ok(exact[0]));
        }
    }
    let name = interner.resolve(sym).unwrap_or("?");
    push_constrained_diag(
        env,
        interner,
        DiagDoc::error(
            E_AMBIGUOUS_OVERLOAD,
            span,
            format!("ambiguous overloaded function `{name}` for expected parameter names"),
        ),
    );
    Some(Err(true))
}

/// Emits `E_AMBIGUOUS_OVERLOAD` with label-insertion repairs when `minimal`
/// candidates match a positional/mixed call but differ in parameter names.
pub(crate) fn try_emit_ambiguous_overload_by_names(
    env: &mut TypeEnv,
    interner: &Interner,
    source: Option<&str>,
    site: CallSite,
    args: &[ResolvedCallArg],
    minimal: &[&MatchedCandidate],
) -> bool {
    let pos_count = args.iter().take_while(|a| a.label.is_none()).count();
    let skip_recv = usize::from(site.callee_expr.is_none());
    if minimal.len() < 2 || pos_count <= skip_recv {
        return false;
    }
    if minimal.iter().any(|c| {
        c.sig.is_prelude
            || c.sig.params.iter().any(|p| {
                interner
                    .resolve(p.name)
                    .is_some_and(|s| s.starts_with("__zed_"))
            })
    }) {
        return false;
    }
    let prefix_len = pos_count - skip_recv;
    if !candidates_differ_in_names(minimal, skip_recv, prefix_len) {
        return false;
    }
    let cname = interner.resolve(site.callee_name).unwrap_or("?");
    let mut doc = DiagDoc::error(
        E_AMBIGUOUS_OVERLOAD,
        site.span,
        format!(
            "ambiguous call to `{cname}`: multiple overloads match; label arguments to disambiguate"
        ),
    );
    let mut repairs = Vec::new();
    for cand in minimal {
        add_candidate_disambig(
            interner,
            source,
            site.span,
            cname,
            cand,
            &args[skip_recv..pos_count],
            skip_recv,
            prefix_len,
            &mut doc,
            &mut repairs,
        );
    }
    doc.repairs = repairs;
    push_constrained_diag(env, interner, doc);
    true
}

fn candidates_differ_in_names(
    minimal: &[&MatchedCandidate],
    skip_recv: usize,
    prefix_len: usize,
) -> bool {
    let first: Vec<SymId> = minimal[0]
        .sig
        .params
        .iter()
        .skip(skip_recv)
        .take(prefix_len)
        .map(|p| p.name)
        .collect();
    minimal[1..].iter().any(|c| {
        let cur: Vec<SymId> = c
            .sig
            .params
            .iter()
            .skip(skip_recv)
            .take(prefix_len)
            .map(|p| p.name)
            .collect();
        cur != first
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "overload disambiguation repair builder needs interner, source, span, callee name, candidate, positional args, slice bounds, doc, and repairs"
)]
fn add_candidate_disambig(
    interner: &Interner,
    source: Option<&str>,
    site_span: Span,
    cname: &str,
    cand: &MatchedCandidate,
    pos_args: &[ResolvedCallArg],
    skip_recv: usize,
    prefix_len: usize,
    doc: &mut DiagDoc,
    repairs: &mut Vec<RepairOption>,
) {
    let pnames: Vec<&str> = cand
        .sig
        .params
        .iter()
        .skip(skip_recv)
        .take(prefix_len)
        .map(|p| interner.resolve(p.name).unwrap_or("?"))
        .collect();
    doc.labels.push(Label::secondary(
        cand.sig.span,
        format!("candidate `{cname}({})`", pnames.join(", ")),
    ));
    let edits: Vec<zed_diag::TextEdit> = pos_args
        .iter()
        .zip(pnames.iter())
        .map(|(a, pn)| zed_diag::TextEdit {
            span: Span::new(a.span.file, a.span.start, a.span.start),
            replacement: format!("{pn}: "),
        })
        .collect();
    if !edits.is_empty() {
        let opt = RepairOption::multi(
            format!("pass named arguments `{}`", pnames.join(", ")),
            edits,
        )
        .with_safety(RepairSafety::LocalControlOrFallback);
        push_verified(repairs, opt, source, site_span);
    }
}
