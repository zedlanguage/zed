//! Structured `Theta`/`Gamma`/`Apply` RVSDG lowering for dynamic RVSDG-keyed
//! `PatchPlan` and `SplicePlan` descriptors (`F-15`).
//!
//! Emits genuine iterative delta loops over `(key, op_tag, value)` runtime
//! delta arrays with sticky `IsAnyAtom` preservation, domain-pruned failure
//! atom guards (`#exists`, `#missing`, `#outOfBounds`), and direct `Apply` of
//! `DynamicPatchSpec::update_lambda` when provided.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{CostHint, EdgeFact, ZirType};
use crate::ir::{ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId};
use crate::patch::{PatchOpKind, PatchPlan, PatchTargetKind};
use crate::patch_dynamic::DynamicPatchSpec;
use crate::patch_dynamic_lower_rank::emit_dyn_rank_step;
use crate::patch_dynamic_lower_seq::emit_dyn_seq_step;
use crate::patch_lower::{LowerAtoms, collection_type, elem_val_fact, pure_fact, result_fact};
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact, pure_int_fact};

pub(crate) struct DynLowerCtx<'a> {
    pub(crate) plan: &'a PatchPlan,
    pub(crate) spec: DynamicPatchSpec,
    pub(crate) coll_fact: EdgeFact,
    pub(crate) out_fact: EdgeFact,
    pub(crate) val_fact: EdgeFact,
    pub(crate) delta_fact: EdgeFact,
    pub(crate) entry_fact: EdgeFact,
    pub(crate) atoms: &'a LowerAtoms,
    pub(crate) span: Span,
}

impl DynLowerCtx<'_> {
    pub(crate) fn step_specs(&self) -> [ParamSpec; 4] {
        [
            ParamSpec::new(self.out_fact.clone()),
            ParamSpec::new(pure_int_fact()),
            ParamSpec::new(pure_int_fact()),
            ParamSpec::new(pure_int_fact()),
        ]
    }
}

/// Emits a structurally valid, Perceus-RC-balanced RVSDG driver taking
/// `(target, delta_batch) -> result` for a dynamic `PatchPlan` / `SplicePlan`.
pub(crate) fn emit_dynamic_patch_driver(
    a: &mut ZirAppender<'_>,
    plan: &PatchPlan,
    spec: DynamicPatchSpec,
    atoms: &LowerAtoms,
    interner: &mut Interner,
) -> FuncId {
    let fn_name = interner.intern(match plan.op_kind {
        PatchOpKind::Patch => "__zed_dyn_patch_driver",
        PatchOpKind::Splice => "__zed_dyn_splice_driver",
    });
    let coll_ty = collection_type(plan, atoms);
    let coll_fact = pure_fact(coll_ty.clone(), CostHint::Linear);
    let out_fact = result_fact(plan, &coll_ty, atoms);
    let val_fact = elem_val_fact(plan, atoms);
    let entry_ty = ZirType::Tuple(vec![plan.key_ty.clone(), ZirType::Int, plan.val_ty.clone()]);
    let entry_fact = pure_fact(entry_ty.clone(), CostHint::Constant(1));
    let delta_fact = pure_fact(ZirType::Array(Box::new(entry_ty)), CostHint::Linear);
    let target_sym = interner.intern("target");
    let delta_sym = interner.intern("delta");
    let (fid, body, pvals) = a.begin_function(
        fn_name,
        &[
            ParamSpec::named(target_sym, coll_fact.clone()),
            ParamSpec::named(delta_sym, delta_fact.clone()),
        ],
        true,
        plan.span,
    );
    let ctx = DynLowerCtx {
        plan,
        spec,
        coll_fact,
        out_fact,
        val_fact,
        delta_fact,
        entry_fact,
        atoms,
        span: plan.span,
    };
    let res = match spec.max_dynamic_edits.and_then(|n| i64::try_from(n).ok()) {
        Some(max) => crate::patch_lower::emit_bounded_loop(
            a,
            body,
            &pvals,
            &ctx,
            max,
            interner.intern("invalidLimit"),
        ),
        None => emit_delta_loop_wrapper(a, body, pvals[0], pvals[1], &ctx),
    };
    a.set_region_results(body, &[res]);
    fid
}

pub(crate) fn emit_delta_loop_wrapper(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    target: ValueId,
    delta: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let dlen = a.emit_prim(reg, PrimOp::ArrayLen, &[delta], pure_int_fact(), sp);
    let zero = a.emit_int(reg, 0, sp);
    let has_work = a.emit_prim(reg, PrimOp::Lt, &[zero, dlen], pure_bool_fact(), sp);
    let specs = [
        ParamSpec::new(ctx.out_fact.clone()),
        ParamSpec::new(ctx.delta_fact.clone()),
    ];
    let (br_empty, pe) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_empty, &[pe[0]]);

    let (br_run, pr) = a.create_region(RegionKind::GammaBranch, &specs);
    let looped = emit_delta_theta(a, br_run, pr[0], pr[1], ctx);
    a.set_region_results(br_run, &[looped]);

    a.emit_gamma(
        reg,
        has_work,
        &[target, delta],
        &[br_empty, br_run],
        std::slice::from_ref(&ctx.out_fact),
        sp,
    )[0]
}

fn emit_delta_theta(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    target: ValueId,
    delta: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let init_i = a.emit_int(reg, 0, sp);
    let th_specs = [
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(ctx.out_fact.clone()),
        ParamSpec::new(ctx.delta_fact.clone()),
    ];
    let (body, p) = a.create_region(RegionKind::ThetaBody, &th_specs);
    let (idx_v, cur_v, delta_v) = (p[0], p[1], p[2]);
    let entry = a.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[delta_v, idx_v],
        ctx.entry_fact.clone(),
        sp,
    );
    let key = a.emit_prim(body, PrimOp::TupleGet(0), &[entry], pure_int_fact(), sp);
    let tag = a.emit_prim(body, PrimOp::TupleGet(1), &[entry], pure_int_fact(), sp);
    let val = a.emit_prim(body, PrimOp::TupleGet(2), &[entry], pure_int_fact(), sp);

    let next_cur = match ctx.plan.target_kind {
        PatchTargetKind::Map => emit_dyn_map_step(a, body, cur_v, key, tag, val, ctx),
        PatchTargetKind::RankArray => emit_dyn_rank_step(a, body, cur_v, key, tag, val, ctx),
        PatchTargetKind::Seq => emit_dyn_seq_step(a, body, cur_v, key, tag, val, ctx),
        PatchTargetKind::FunctionOverride => cur_v,
    };
    let one = a.emit_int(body, 1, sp);
    let next_i = a.emit_prim(body, PrimOp::Add, &[idx_v, one], pure_int_fact(), sp);
    let dlen = a.emit_prim(body, PrimOp::ArrayLen, &[delta_v], pure_int_fact(), sp);
    let cont = a.emit_prim(body, PrimOp::Lt, &[next_i, dlen], pure_bool_fact(), sp);
    a.set_region_results(body, &[cont, next_i, next_cur, delta_v]);

    let out_facts = [
        pure_int_fact(),
        ctx.out_fact.clone(),
        ctx.delta_fact.clone(),
    ];
    a.emit_theta(reg, body, &[init_i, target, delta], &out_facts, sp)
        .1[1]
}

pub(crate) fn emit_dyn_update_val(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    old_v: ValueId,
    payload: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    if let Some(fid) = ctx.spec.update_lambda {
        a.emit_apply_direct(reg, fid, &[old_v, payload], ctx.val_fact.clone(), ctx.span)
    } else {
        a.emit_prim(
            reg,
            PrimOp::Add,
            &[old_v, payload],
            ctx.val_fact.clone(),
            ctx.span,
        )
    }
}

/// Dispatches `tag ∈ {0=Set, 1=Insert, 2=Delete, 3=Update}` across four unique
/// branch regions each accepting `(cur, key_or_pos, tag, val)`.
#[expect(
    clippy::too_many_arguments,
    reason = "4-way op_tag dispatch threads appender, region, 4 operands, ctx, and 4 branches"
)]
pub(crate) fn emit_tag_dispatch(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    tag: ValueId,
    val: ValueId,
    ctx: &DynLowerCtx<'_>,
    branches: [RegionId; 4],
) -> ValueId {
    let sp = ctx.span;
    let out_f = std::slice::from_ref(&ctx.out_fact);
    let spec4 = ctx.step_specs();

    let (br_non_set, p1) = a.create_region(RegionKind::GammaBranch, &spec4);
    let (br_non_ins, p2) = a.create_region(RegionKind::GammaBranch, &spec4);
    let two = a.emit_int(br_non_ins, 2, sp);
    let is_del = a.emit_prim(br_non_ins, PrimOp::Eq, &[p2[2], two], pure_bool_fact(), sp);
    let del_or_upd = a.emit_gamma(
        br_non_ins,
        is_del,
        &[p2[0], p2[1], p2[2], p2[3]],
        &[branches[3], branches[2]],
        out_f,
        sp,
    )[0];
    a.set_region_results(br_non_ins, &[del_or_upd]);

    let one = a.emit_int(br_non_set, 1, sp);
    let is_ins = a.emit_prim(br_non_set, PrimOp::Eq, &[p1[2], one], pure_bool_fact(), sp);
    let non_set_res = a.emit_gamma(
        br_non_set,
        is_ins,
        &[p1[0], p1[1], p1[2], p1[3]],
        &[br_non_ins, branches[1]],
        out_f,
        sp,
    )[0];
    a.set_region_results(br_non_set, &[non_set_res]);

    let zero = a.emit_int(reg, 0, sp);
    let is_set = a.emit_prim(reg, PrimOp::Eq, &[tag, zero], pure_bool_fact(), sp);
    a.emit_gamma(
        reg,
        is_set,
        &[cur, key, tag, val],
        &[br_non_set, branches[0]],
        out_f,
        sp,
    )[0]
}

fn emit_dyn_map_step(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    tag: ValueId,
    val: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let bspecs = ctx.step_specs();
    let (br_set, ps) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let set_v = a.emit_prim(
        br_set,
        PrimOp::MapSet,
        &[ps[0], ps[1], ps[3]],
        ctx.out_fact.clone(),
        sp,
    );
    a.set_region_results(br_set, &[set_v]);

    let (br_ins, pi) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let ins_v = if ctx.spec.may_contain_insert {
        emit_dyn_map_insert(a, br_ins, pi[0], pi[1], pi[3], ctx)
    } else {
        pi[0]
    };
    a.set_region_results(br_ins, &[ins_v]);

    let (br_del, pd) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let del_v = if ctx.spec.may_contain_delete {
        emit_dyn_map_del_or_upd(a, br_del, pd[0], pd[1], pd[3], false, ctx)
    } else {
        pd[0]
    };
    a.set_region_results(br_del, &[del_v]);

    let (br_upd, pu) = a.create_region(RegionKind::GammaBranch, &bspecs);
    let upd_v = if ctx.spec.may_contain_update {
        emit_dyn_map_del_or_upd(a, br_upd, pu[0], pu[1], pu[3], true, ctx)
    } else {
        pu[0]
    };
    a.set_region_results(br_upd, &[upd_v]);

    emit_tag_dispatch(
        a,
        reg,
        cur,
        key,
        tag,
        val,
        ctx,
        [br_set, br_ins, br_del, br_upd],
    )
}

fn emit_dyn_map_insert(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    val: ValueId,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let has = a.emit_prim(reg, PrimOp::MapContains, &[cur, key], pure_bool_fact(), sp);
    let specs = [
        ParamSpec::new(ctx.out_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_abs, pa) = a.create_region(RegionKind::GammaBranch, &specs);
    let ok = a.emit_prim(
        br_abs,
        PrimOp::MapSet,
        &[pa[0], pa[1], pa[2]],
        ctx.out_fact.clone(),
        sp,
    );
    a.set_region_results(br_abs, &[ok]);

    let (br_pres, pp) = a.create_region(RegionKind::GammaBranch, &specs);
    let old = a.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[pp[0], pp[1]],
        ctx.val_fact.clone(),
        sp,
    );
    let pres_out = emit_sticky_guard(
        a,
        br_pres,
        pp[0],
        pp[1],
        old,
        pp[2],
        ctx,
        |a, br, m, k, _, _| {
            let ex = a.emit_const(
                br,
                ConstVal::Atom(ctx.atoms.exists),
                atom_fact(ctx.atoms.exists),
                sp,
            );
            a.emit_prim(br, PrimOp::MapSet, &[m, k, ex], ctx.out_fact.clone(), sp)
        },
    );
    a.set_region_results(br_pres, &[pres_out]);
    a.emit_gamma(
        reg,
        has,
        &[cur, key, val],
        &[br_abs, br_pres],
        std::slice::from_ref(&ctx.out_fact),
        sp,
    )[0]
}

fn emit_dyn_map_del_or_upd(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    val: ValueId,
    is_update: bool,
    ctx: &DynLowerCtx<'_>,
) -> ValueId {
    let sp = ctx.span;
    let has = a.emit_prim(reg, PrimOp::MapContains, &[cur, key], pure_bool_fact(), sp);
    let specs = [
        ParamSpec::new(ctx.out_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_abs, pa) = a.create_region(RegionKind::GammaBranch, &specs);
    let abs_out = if ctx.plan.domain_prune.may_emit_missing {
        let miss = a.emit_const(
            br_abs,
            ConstVal::Atom(ctx.atoms.missing),
            atom_fact(ctx.atoms.missing),
            sp,
        );
        a.emit_prim(
            br_abs,
            PrimOp::MapSet,
            &[pa[0], pa[1], miss],
            ctx.out_fact.clone(),
            sp,
        )
    } else {
        pa[0]
    };
    a.set_region_results(br_abs, &[abs_out]);

    let (br_pres, pp) = a.create_region(RegionKind::GammaBranch, &specs);
    let old = a.emit_prim(
        br_pres,
        PrimOp::MapGet,
        &[pp[0], pp[1]],
        ctx.val_fact.clone(),
        sp,
    );
    let pres_out = emit_sticky_guard(
        a,
        br_pres,
        pp[0],
        pp[1],
        old,
        pp[2],
        ctx,
        |a, br, m, k, ov, pv| {
            if is_update {
                let nv = emit_dyn_update_val(a, br, ov, pv, ctx);
                a.emit_prim(br, PrimOp::MapSet, &[m, k, nv], ctx.out_fact.clone(), sp)
            } else {
                a.emit_prim(br, PrimOp::MapRemove, &[m, k], ctx.out_fact.clone(), sp)
            }
        },
    );
    a.set_region_results(br_pres, &[pres_out]);
    a.emit_gamma(
        reg,
        has,
        &[cur, key, val],
        &[br_abs, br_pres],
        std::slice::from_ref(&ctx.out_fact),
        sp,
    )[0]
}

#[expect(
    clippy::too_many_arguments,
    reason = "sticky guard helper threads appender, region, cur, key, old_val, payload, ctx, and builder"
)]
pub(crate) fn emit_sticky_guard<F>(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur: ValueId,
    key: ValueId,
    old: ValueId,
    payload: ValueId,
    ctx: &DynLowerCtx<'_>,
    build_normal: F,
) -> ValueId
where
    F: FnOnce(&mut ZirAppender<'_>, RegionId, ValueId, ValueId, ValueId, ValueId) -> ValueId,
{
    let sp = ctx.span;
    let is_atom = a.emit_prim(reg, PrimOp::IsAnyAtom, &[old], pure_bool_fact(), sp);
    let specs = [
        ParamSpec::new(ctx.out_fact.clone()),
        ParamSpec::new(pure_int_fact()),
        ParamSpec::new(ctx.val_fact.clone()),
        ParamSpec::new(pure_int_fact()),
    ];
    let (br_ok, po) = a.create_region(RegionKind::GammaBranch, &specs);
    let ok_res = build_normal(a, br_ok, po[0], po[1], po[2], po[3]);
    a.set_region_results(br_ok, &[ok_res]);

    let (br_sticky, ps) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_sticky, &[ps[0]]);
    a.emit_gamma(
        reg,
        is_atom,
        &[cur, key, old, payload],
        &[br_ok, br_sticky],
        std::slice::from_ref(&ctx.out_fact),
        sp,
    )[0]
}
