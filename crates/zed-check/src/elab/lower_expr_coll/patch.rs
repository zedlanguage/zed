//! Canonical RVSDG ZIR lowering for `O(|Delta| log n)` `m.patch(delta)` plus
//! shared [`PrimOp::CollPatch`] emission and [`PatchPlan`]/[`SplicePlan`]
//! attachment helpers (`design/03-04 §4.5`, `R4-01b/patch-splice`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{DisplayExpr, Expr, ExprId};
use zed_zir::{
    COLL_PATCH_FLAG_MAP, COLL_PATCH_FLAG_MAY_UPDATE, COLL_PATCH_FLAG_RANKED, ConstVal,
    DynamicPatchSpec, EdgeFact, NodeId, ParamSpec, PatchDomainPrune, PatchOpKind, PatchPlan,
    PatchTargetKind, PrimOp, RegionId, RegionKind, SplicePlan, ValueId, ZirType,
};

use crate::elab::lower_expr_step::ZirLowerer;

/// Pre-interned edit & failure atom symbols looked up once per lowering site.
#[derive(Clone, Copy)]
pub(super) struct PatchAtoms {
    pub(super) set: SymId,
    pub(super) insert: SymId,
    pub(super) delete: SymId,
    pub(super) update: SymId,
    pub(super) exists: SymId,
    pub(super) missing: SymId,
    pub(super) oob: SymId,
}

impl PatchAtoms {
    pub(super) fn lookup(ctx: &ZirLowerer<'_>) -> Self {
        let g = |s| ctx.interner.get(s).unwrap_or(SymId(u32::MAX));
        Self {
            set: g("set"),
            insert: g("insert"),
            delete: g("delete"),
            update: g("update"),
            exists: g("exists"),
            missing: g("missing"),
            oob: g("outOfBounds"),
        }
    }
}

pub(super) fn emit_is_patch_failure(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    val: ValueId,
    atoms: PatchAtoms,
    span: Span,
) -> ValueId {
    let is_ex = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.exists), &[val], bool_f(), span);
    let is_ms = ctx.emit_prim(reg, PrimOp::AtomIs(atoms.missing), &[val], bool_f(), span);
    ctx.emit_prim(reg, PrimOp::Or, &[is_ex, is_ms], bool_f(), span)
}

pub(super) fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

pub(super) fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

pub(super) fn emit_int(ctx: &mut ZirLowerer<'_>, reg: RegionId, n: i64, span: Span) -> ValueId {
    ctx.emit_const(reg, ConstVal::Int(Int::from(n)), int_f(), span)
}

pub(super) fn emit_atom(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    sym: SymId,
    span: Span,
) -> ValueId {
    ctx.emit_const(
        reg,
        ConstVal::Atom(sym),
        EdgeFact::typed(ZirType::Atom(Some(sym))),
        span,
    )
}

/// Emits a guarded `for idx in 0..limit` `Theta` loop updating a single state
/// value `init_acc`, returning the final `acc` (or `init_acc` when `limit <= 0`).
pub(super) fn emit_counted_theta<F>(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    limit: ValueId,
    init_acc: ValueId,
    acc_fact: &EdgeFact,
    span: Span,
    mut body_fn: F,
) -> ValueId
where
    F: FnMut(&mut ZirLowerer<'_>, RegionId, ValueId, ValueId) -> ValueId,
{
    let zero = emit_int(ctx, reg, 0, span);
    let has_any = ctx.emit_prim(reg, PrimOp::Lt, &[zero, limit], bool_f(), span);
    let (br_skip, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_skip, &[init_acc]);

    let (br_run, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (th_rid, tparams) = ctx.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(acc_fact.clone())],
    );
    let (idx, acc) = (tparams[0], tparams[1]);
    let next_acc = body_fn(ctx, th_rid, idx, acc);
    let one = emit_int(ctx, th_rid, 1, span);
    let next_idx = ctx.emit_prim(th_rid, PrimOp::Add, &[idx, one], int_f(), span);
    let cont = ctx.emit_prim(th_rid, PrimOp::Lt, &[next_idx, limit], bool_f(), span);
    ctx.set_region_results(th_rid, &[cont, next_idx, next_acc]);

    let th_res = ctx.builder.emit_theta(
        br_run,
        th_rid,
        &[zero, init_acc],
        &[int_f(), acc_fact.clone()],
        span,
    );
    let outs = ctx.try_zir(th_res, (NodeId(0), Vec::new())).1;
    let out_acc = outs.get(1).copied().unwrap_or(init_acc);
    ctx.set_region_results(br_run, &[out_acc]);

    ctx.emit_gamma(reg, has_any, &[], &[br_skip, br_run], acc_fact, span)
}

/// Conservatively determines in `O(|delta AST|)` iterative time whether the
/// delta argument of a `.patch`/`.splice` call may contain `#update(closure)`.
pub(super) fn delta_expr_may_update(ctx: &ZirLowerer<'_>, call_eid: ExprId) -> bool {
    let delta_arg = match ctx.ast.expr(call_eid) {
        Some(Expr::MethodCall { args, .. }) => args.first(),
        Some(Expr::Call { args, .. }) => args.get(1),
        _ => None,
    };
    let Some(root) = delta_arg.and_then(|a| a.value) else {
        return true;
    };
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        match ctx.ast.expr(eid) {
            Some(Expr::Display(DisplayExpr::Empty)) => {}
            Some(Expr::Display(DisplayExpr::Map(pairs))) => {
                for &(_, v) in pairs {
                    stack.push(v);
                }
            }
            Some(Expr::Array(items)) | Some(Expr::Display(DisplayExpr::Set(items))) => {
                stack.extend_from_slice(items);
            }
            Some(Expr::Atom(sym)) => {
                if ctx.interner.resolve(*sym) != Some("delete") {
                    return true;
                }
            }
            Some(Expr::Call { callee, .. }) => {
                let is_pure_edit = matches!(
                    ctx.ast.expr(*callee),
                    Some(Expr::Atom(sym))
                        if matches!(ctx.interner.resolve(*sym), Some("set" | "insert"))
                );
                if !is_pure_edit {
                    return true;
                }
            }
            _ => return true,
        }
    }
    false
}

/// Emits a single `O(|Delta| log n)` [`PrimOp::CollPatch`] node passing
/// `(coll, delta, flags_const, set_a, insert_a, delete_a, update_a, exists_a, missing_a, oob_a)`.
pub(super) fn emit_coll_patch_node(
    ctx: &mut ZirLowerer<'_>,
    coll_v: ValueId,
    delta_v: ValueId,
    flags: u32,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let reg = ctx.cur_region;
    let atoms = PatchAtoms::lookup(ctx);
    let flags_v = emit_int(ctx, reg, i64::from(flags), span);
    let set_v = emit_atom(ctx, reg, atoms.set, span);
    let ins_v = emit_atom(ctx, reg, atoms.insert, span);
    let del_v = emit_atom(ctx, reg, atoms.delete, span);
    let upd_v = emit_atom(ctx, reg, atoms.update, span);
    let ex_v = emit_atom(ctx, reg, atoms.exists, span);
    let ms_v = emit_atom(ctx, reg, atoms.missing, span);
    let oob_v = emit_atom(ctx, reg, atoms.oob, span);
    ctx.emit_prim(
        reg,
        PrimOp::CollPatch,
        &[
            coll_v, delta_v, flags_v, set_v, ins_v, del_v, upd_v, ex_v, ms_v, oob_v,
        ],
        fact,
        span,
    )
}

/// Attaches a validated dynamic [`PatchPlan`] or [`SplicePlan`] to `ctx.builder`.
#[expect(
    clippy::too_many_arguments,
    reason = "plan attachment records op kind, target, version edges, delta flags, and span"
)]
pub(super) fn attach_dynamic_patch_plan(
    ctx: &mut ZirLowerer<'_>,
    op_kind: PatchOpKind,
    target_kind: PatchTargetKind,
    coll_v: ValueId,
    delta_v: ValueId,
    out_v: ValueId,
    may_update: bool,
    check_oob: bool,
    span: Span,
) {
    let base_ty = ctx
        .builder
        .module()
        .edge_fact(coll_v)
        .map_or(ZirType::Unknown, |f| f.ty.clone());
    let (key_ty, val_ty) = match (&target_kind, base_ty) {
        (PatchTargetKind::RankArray, ZirType::Array(v)) => (ZirType::Int, *v),
        (PatchTargetKind::RankArray, _) => (ZirType::Int, ZirType::Unknown),
        (_, ZirType::Map(k, v)) => (*k, *v),
        (_, ZirType::Function { params, results }) => (
            params.first().cloned().unwrap_or(ZirType::Unknown),
            results.first().cloned().unwrap_or(ZirType::Unknown),
        ),
        _ => (ZirType::Unknown, ZirType::Unknown),
    };
    let is_map_or_fn = matches!(
        target_kind,
        PatchTargetKind::Map | PatchTargetKind::FunctionOverride
    );
    let domain_prune = PatchDomainPrune {
        may_emit_exists: op_kind == PatchOpKind::Patch && is_map_or_fn,
        may_emit_missing: is_map_or_fn,
        may_emit_oob: target_kind == PatchTargetKind::RankArray && check_oob,
    };
    let mut spec = DynamicPatchSpec::new(delta_v);
    spec.may_contain_insert = op_kind == PatchOpKind::Splice || is_map_or_fn;
    spec.may_contain_delete = op_kind == PatchOpKind::Splice || is_map_or_fn;
    spec.may_contain_update = may_update;
    spec.keys_statically_in_domain = target_kind == PatchTargetKind::RankArray && !check_oob;
    if coll_v != out_v && coll_v != delta_v && out_v != delta_v {
        spec = spec.with_version_edges(coll_v, out_v);
    }
    if op_kind == PatchOpKind::Splice {
        let plan = SplicePlan::new(
            target_kind,
            key_ty,
            val_ty,
            None,
            domain_prune,
            Vec::new(),
            None,
            span,
            ctx.interner,
        )
        .with_dynamic_delta(spec, ctx.interner);
        ctx.builder.attach_splice_plan(plan);
    } else {
        let plan = PatchPlan::new(
            PatchOpKind::Patch,
            target_kind,
            key_ty,
            val_ty,
            None,
            domain_prune,
            Vec::new(),
            None,
            span,
            ctx.interner,
        )
        .with_dynamic_delta(spec, ctx.interner);
        ctx.builder.attach_patch_plan(plan);
    }
}

/// Emits `O(|Delta| log(n / |Delta| + 1))` ZIR for dynamic `m.patch(delta)` (`MapPatch`).
pub(super) fn emit_map_patch(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    map_v: ValueId,
    delta_v: ValueId,
    ranked: bool,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    if ctx.cur_fn_has_fuel {
        return super::patch_fuel::emit_map_patch_fueled(ctx, map_v, delta_v, ranked, fact, span);
    }
    let may_update = delta_expr_may_update(ctx, eid);
    let mut flags = COLL_PATCH_FLAG_MAP;
    if ranked {
        flags |= COLL_PATCH_FLAG_RANKED;
    }
    if may_update {
        flags |= COLL_PATCH_FLAG_MAY_UPDATE;
    }
    let out_v = emit_coll_patch_node(ctx, map_v, delta_v, flags, fact, span);
    attach_dynamic_patch_plan(
        ctx,
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        map_v,
        delta_v,
        out_v,
        may_update,
        false,
        span,
    );
    out_v
}
