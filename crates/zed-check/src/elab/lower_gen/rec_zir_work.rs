//! Non-recursive constant-stack `Theta` work-stack driver for general
//! [`RecShapeGraph`] `.fold` and `.map` plans.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::rec_fold::elab_shape::{AbortAtomCheck, RecShapeGraph};

use super::rec_zir_work_enter::build_enter_op_branch;
use super::rec_zir_work_ops::{
    build_alg_op_branch, build_arr_collect_branch, build_map_collect_branch,
    build_rebuild_op_branch, emit_frame, emit_i64,
};

pub(super) const OP_ENTER: i64 = 0;
pub(super) const OP_REBUILD: i64 = 1;
pub(super) const OP_APPLY_ALG: i64 = 2;
pub(super) const OP_ARR_COLLECT: i64 = 3;
pub(super) const OP_MAP_COLLECT: i64 = 4;

pub(super) type StepEnv = (
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
);

pub(super) struct WorkTypes {
    pub(super) int_f: EdgeFact,
    pub(super) bool_f: EdgeFact,
    pub(super) unk_f: EdgeFact,
    pub(super) frame_f: EdgeFact,
    pub(super) work_f: EdgeFact,
    pub(super) res_f: EdgeFact,
    pub(super) cbs_f: EdgeFact,
    pub(super) abort_f: EdgeFact,
    pub(super) any_abort: bool,
}

impl WorkTypes {
    fn new(shape: &RecShapeGraph, ret_fact: &EdgeFact) -> Self {
        let fn_ty = ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![ZirType::Unknown],
        };
        let frame_ty = ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::Int,
            ZirType::Unknown,
            ZirType::Unknown,
        ]);
        let any_abort = shape.members.iter().any(|m| m.abort_atoms.is_some())
            || shape.mapper_aborts.iter().any(Option::is_some);
        let abort_f = if any_abort {
            ret_fact.clone()
        } else {
            EdgeFact::typed(ZirType::Int)
        };
        Self {
            int_f: EdgeFact::typed(ZirType::Int),
            bool_f: EdgeFact::typed(ZirType::Bool),
            unk_f: EdgeFact::unknown(),
            frame_f: EdgeFact::typed(frame_ty.clone()),
            work_f: EdgeFact::typed(ZirType::Array(Box::new(frame_ty))),
            res_f: EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
            cbs_f: EdgeFact::typed(ZirType::Array(Box::new(fn_ty))),
            abort_f,
            any_abort,
        }
    }

    pub(super) fn step_facts(&self) -> [EdgeFact; 4] {
        [
            self.work_f.clone(),
            self.res_f.clone(),
            self.bool_f.clone(),
            self.abort_f.clone(),
        ]
    }
}

pub(super) fn emit_general_shape_driver_call(
    ctx: &mut ZirLowerer<'_>,
    shape: &RecShapeGraph,
    method: SymId,
    recv_val: ValueId,
    callables_arr: ValueId,
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let wt = WorkTypes::new(shape, ret_fact);
    let params = [
        ParamSpec::new(wt.unk_f.clone()),
        ParamSpec::new(wt.cbs_f.clone()),
    ];
    let (driver_fid, body, p) = ctx.builder.begin_function(method, &params, false, span)?;
    let (root_val, cbs_val) = (p[0], p[1]);
    let zero = emit_i64(ctx, body, 0, &wt, span);
    let work0 = init_driver_work_stack(ctx, body, shape, root_val, zero, &wt, span);
    let res0 = ctx.emit_prim(body, PrimOp::ArrayMake, &[], wt.res_f.clone(), span);
    let aborted0 = ctx.emit_const(body, ConstVal::Bool(false), wt.bool_f.clone(), span);
    let abort_val0 = ctx.emit_const(body, ConstVal::Int(Int::from(0)), wt.abort_f.clone(), span);

    let theta_body = build_work_theta_body(ctx, shape, &wt, span)?;
    let loop_facts = [
        wt.work_f.clone(),
        wt.res_f.clone(),
        wt.cbs_f.clone(),
        wt.bool_f.clone(),
        wt.abort_f.clone(),
    ];
    let theta_res = ctx.builder.emit_theta(
        body,
        theta_body,
        &[work0, res0, cbs_val, aborted0, abort_val0],
        &loop_facts,
        span,
    );
    let (_, loop_out) = ctx.try_zir(theta_res, (zed_zir::NodeId(0), Vec::new()));
    let final_val = extract_driver_result(ctx, body, &loop_out, zero, &wt, ret_fact, span);
    ctx.set_region_results(body, &[final_val]);
    Ok(ctx.emit_apply(
        ctx.cur_region,
        ApplyTarget::Direct(driver_fid),
        &[recv_val, callables_arr],
        ret_fact,
        span,
    ))
}

fn init_driver_work_stack(
    ctx: &mut ZirLowerer<'_>,
    body: RegionId,
    shape: &RecShapeGraph,
    root_val: ValueId,
    zero: ValueId,
    wt: &WorkTypes,
    span: Span,
) -> ValueId {
    let root_node = shape
        .members
        .get(shape.root_member as usize)
        .map_or(0, |m| m.root_node);
    let enter_fr = emit_frame(
        ctx,
        body,
        OP_ENTER,
        i64::from(root_node),
        root_val,
        zero,
        wt,
        span,
    );
    if shape.is_fold {
        let alg_fr = emit_frame(
            ctx,
            body,
            OP_APPLY_ALG,
            i64::from(shape.root_member),
            zero,
            zero,
            wt,
            span,
        );
        ctx.emit_prim(
            body,
            PrimOp::ArrayMake,
            &[alg_fr, enter_fr],
            wt.work_f.clone(),
            span,
        )
    } else {
        ctx.emit_prim(
            body,
            PrimOp::ArrayMake,
            &[enter_fr],
            wt.work_f.clone(),
            span,
        )
    }
}

fn extract_driver_result(
    ctx: &mut ZirLowerer<'_>,
    body: RegionId,
    loop_out: &[ValueId],
    zero: ValueId,
    wt: &WorkTypes,
    ret_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if wt.any_abort {
        let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let ok_v = ctx.emit_prim(
            br_ok,
            PrimOp::ArrayGet,
            &[loop_out[1], zero],
            ret_fact.clone(),
            span,
        );
        ctx.set_region_results(br_ok, &[ok_v]);
        let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(br_err, &[loop_out[4]]);
        ctx.emit_gamma(body, loop_out[3], &[], &[br_ok, br_err], ret_fact, span)
    } else {
        ctx.emit_prim(
            body,
            PrimOp::ArrayGet,
            &[loop_out[1], zero],
            ret_fact.clone(),
            span,
        )
    }
}

fn build_work_theta_body(
    ctx: &mut ZirLowerer<'_>,
    shape: &RecShapeGraph,
    wt: &WorkTypes,
    span: Span,
) -> Result<RegionId, ElabError> {
    let specs = [
        ParamSpec::new(wt.work_f.clone()),
        ParamSpec::new(wt.res_f.clone()),
        ParamSpec::new(wt.cbs_f.clone()),
        ParamSpec::new(wt.bool_f.clone()),
        ParamSpec::new(wt.abort_f.clone()),
    ];
    let (tb, tp) = ctx.create_region(RegionKind::ThetaBody, &specs);
    let (work, res, cbs, _, prev_abort_v) = (tp[0], tp[1], tp[2], tp[3], tp[4]);

    let pair_f = EdgeFact::typed(ZirType::Tuple(vec![
        wt.work_f.ty.clone(),
        wt.frame_f.ty.clone(),
    ]));
    let popped = ctx.emit_prim(tb, PrimOp::ArrayPop, &[work], pair_f, span);
    let work_rest = ctx.emit_prim(tb, PrimOp::TupleGet(0), &[popped], wt.work_f.clone(), span);
    let frame = ctx.emit_prim(tb, PrimOp::TupleGet(1), &[popped], wt.frame_f.clone(), span);
    let op = ctx.emit_prim(tb, PrimOp::TupleGet(0), &[frame], wt.int_f.clone(), span);
    let id = ctx.emit_prim(tb, PrimOp::TupleGet(1), &[frame], wt.int_f.clone(), span);
    let val = ctx.emit_prim(tb, PrimOp::TupleGet(2), &[frame], wt.unk_f.clone(), span);
    let aux = ctx.emit_prim(tb, PrimOp::TupleGet(3), &[frame], wt.unk_f.clone(), span);

    let step_env = (work_rest, res, cbs, id, val, aux, prev_abort_v);
    let br_enter = build_enter_op_branch(ctx, shape, step_env, wt, span)?;
    let br_rebuild = build_rebuild_op_branch(ctx, shape, step_env, wt, span)?;
    let br_alg = build_alg_op_branch(ctx, shape, step_env, wt, span)?;
    let br_arr = build_arr_collect_branch(ctx, step_env, wt, span);
    let br_map = build_map_collect_branch(ctx, step_env, wt, span);

    let gamma_res = ctx.builder.emit_gamma(
        tb,
        op,
        &[],
        &[br_enter, br_rebuild, br_alg, br_arr, br_map],
        &wt.step_facts(),
        span,
    );
    let (_, step_out) = ctx.try_zir(gamma_res, (zed_zir::NodeId(0), Vec::new()));
    let zero = emit_i64(ctx, tb, 0, wt, span);
    let wlen = ctx.emit_prim(tb, PrimOp::ArrayLen, &[step_out[0]], wt.int_f.clone(), span);
    let has_more = ctx.emit_prim(tb, PrimOp::Gt, &[wlen, zero], wt.bool_f.clone(), span);
    let not_aborted = ctx.emit_prim(tb, PrimOp::Not, &[step_out[2]], wt.bool_f.clone(), span);
    let cont = ctx.emit_prim(
        tb,
        PrimOp::And,
        &[not_aborted, has_more],
        wt.bool_f.clone(),
        span,
    );
    ctx.set_region_results(
        tb,
        &[
            cont,
            step_out[0],
            step_out[1],
            cbs,
            step_out[2],
            step_out[3],
        ],
    );
    Ok(tb)
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks mid-tour failure atom predicate and splits push vs immediate abort"
)]
pub(super) fn emit_maybe_abort_push(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    work: ValueId,
    res: ValueId,
    val: ValueId,
    chk: &AbortAtomCheck,
    wt: &WorkTypes,
    span: Span,
) -> [ValueId; 4] {
    let is_abort = emit_abort_pred(ctx, reg, val, chk, wt, span);
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let f_b = ctx.emit_const(br_ok, ConstVal::Bool(false), wt.bool_f.clone(), span);
    let z_a = ctx.emit_const(br_ok, ConstVal::Int(Int::from(0)), wt.abort_f.clone(), span);
    let pushed = ctx.emit_prim(
        br_ok,
        PrimOp::ArrayPush,
        &[res, val],
        wt.res_f.clone(),
        span,
    );
    ctx.set_region_results(br_ok, &[work, pushed, f_b, z_a]);

    let (br_ab, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let t_b = ctx.emit_const(br_ab, ConstVal::Bool(true), wt.bool_f.clone(), span);
    ctx.set_region_results(br_ab, &[work, res, t_b, val]);

    let g_res = ctx
        .builder
        .emit_gamma(reg, is_abort, &[], &[br_ok, br_ab], &wt.step_facts(), span);
    let (_, g) = ctx.try_zir(g_res, (zed_zir::NodeId(0), vec![work, res, is_abort, val]));
    [g[0], g[1], g[2], g[3]]
}

fn emit_abort_pred(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    val: ValueId,
    chk: &AbortAtomCheck,
    wt: &WorkTypes,
    span: Span,
) -> ValueId {
    let is_any = ctx.emit_prim(reg, PrimOp::IsAnyAtom, &[val], wt.bool_f.clone(), span);
    match chk {
        AbortAtomCheck::AnyAtom => is_any,
        AbortAtomCheck::SpecificAtoms(tags) => {
            let (br_no, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            let f_b = ctx.emit_const(br_no, ConstVal::Bool(false), wt.bool_f.clone(), span);
            ctx.set_region_results(br_no, &[f_b]);
            let (br_yes, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
            let mut acc = ctx.emit_const(br_yes, ConstVal::Bool(false), wt.bool_f.clone(), span);
            for &t in tags {
                let hit = ctx.emit_prim(br_yes, PrimOp::AtomIs(t), &[val], wt.bool_f.clone(), span);
                acc = ctx.emit_prim(br_yes, PrimOp::Or, &[acc, hit], wt.bool_f.clone(), span);
            }
            ctx.set_region_results(br_yes, &[acc]);
            ctx.emit_gamma(reg, is_any, &[], &[br_no, br_yes], &wt.bool_f, span)
        }
    }
}
