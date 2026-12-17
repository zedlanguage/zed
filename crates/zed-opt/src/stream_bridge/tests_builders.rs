//! ZIR stream-pipeline test builders for `UMP-8D` unit tests.

use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
};

use super::types::StreamTerminalKind;

pub(super) fn sp() -> Span {
    Span::synthetic()
}

pub(super) fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

pub(super) fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

pub(super) fn fa_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

pub(super) fn emit_stage_where(
    mb: &mut ModuleBuilder,
    parent: RegionId,
    src: ValueId,
    len_op: PrimOp,
    get_op: PrimOp,
    threshold: i64,
) -> ValueId {
    let (_, c0) = mb
        .emit_const(parent, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, c1) = mb
        .emit_const(parent, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, len) = mb
        .emit_prim(parent, len_op, &[src], fi(), sp())
        .ok()
        .unwrap();
    let (_, empty_arr) = mb
        .emit_prim(parent, PrimOp::ArrayMake, &[], fa_int(), sp())
        .ok()
        .unwrap();
    let (_, non_empty) = mb
        .emit_prim(parent, PrimOp::Lt, &[c0, len], fb(), sp())
        .ok()
        .unwrap();

    let (b_empty, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let _ = mb.set_region_results(b_empty, &[empty_arr]);

    let (b_non, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let (body, ps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fa_int())],
        )
        .ok()
        .unwrap();
    let (_, elem) = mb
        .emit_prim(body, get_op, &[src, ps[0]], fi(), sp())
        .ok()
        .unwrap();
    let (_, th) = mb
        .emit_const(body, ConstVal::Int(Int::from(threshold)), fi(), sp())
        .ok()
        .unwrap();
    let (_, pred) = mb
        .emit_prim(body, PrimOp::Gt, &[elem, th], fb(), sp())
        .ok()
        .unwrap();

    let (g_f, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let _ = mb.set_region_results(g_f, &[ps[1]]);
    let (g_t, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let (_, pushed) = mb
        .emit_prim(g_t, PrimOp::ArrayPush, &[ps[1], elem], fa_int(), sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(g_t, &[pushed]);
    let (_, g_outs) = mb
        .emit_gamma(body, pred, &[], &[g_f, g_t], &[fa_int()], sp())
        .ok()
        .unwrap();

    let (_, next_i) = mb
        .emit_prim(body, PrimOp::Add, &[ps[0], c1], fi(), sp())
        .ok()
        .unwrap();
    let (_, cont) = mb
        .emit_prim(body, PrimOp::Lt, &[next_i, len], fb(), sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(body, &[cont, next_i, g_outs[0]]);

    let (_, t_outs) = mb
        .emit_theta(b_non, body, &[c0, empty_arr], &[fi(), fa_int()], sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(b_non, &[t_outs[1]]);
    let (_, out) = mb
        .emit_gamma(parent, non_empty, &[], &[b_empty, b_non], &[fa_int()], sp())
        .ok()
        .unwrap();
    out[0]
}

pub(super) fn emit_stage_where_map(
    mb: &mut ModuleBuilder,
    parent: RegionId,
    src: ValueId,
    len_op: PrimOp,
    get_op: PrimOp,
    threshold: i64,
    scale: i64,
) -> ValueId {
    let (_, c0) = mb
        .emit_const(parent, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, c1) = mb
        .emit_const(parent, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, len) = mb
        .emit_prim(parent, len_op, &[src], fi(), sp())
        .ok()
        .unwrap();
    let (_, empty_arr) = mb
        .emit_prim(parent, PrimOp::ArrayMake, &[], fa_int(), sp())
        .ok()
        .unwrap();
    let (_, non_empty) = mb
        .emit_prim(parent, PrimOp::Lt, &[c0, len], fb(), sp())
        .ok()
        .unwrap();

    let (b_empty, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let _ = mb.set_region_results(b_empty, &[empty_arr]);

    let (b_non, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let (body, ps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fa_int())],
        )
        .ok()
        .unwrap();
    let (_, elem) = mb
        .emit_prim(body, get_op, &[src, ps[0]], fi(), sp())
        .ok()
        .unwrap();
    let (_, th) = mb
        .emit_const(body, ConstVal::Int(Int::from(threshold)), fi(), sp())
        .ok()
        .unwrap();
    let (_, pred) = mb
        .emit_prim(body, PrimOp::Ge, &[elem, th], fb(), sp())
        .ok()
        .unwrap();

    let (g_f, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let _ = mb.set_region_results(g_f, &[ps[1]]);
    let (g_t, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let (_, k) = mb
        .emit_const(g_t, ConstVal::Int(Int::from(scale)), fi(), sp())
        .ok()
        .unwrap();
    let (_, mapped) = mb
        .emit_prim(g_t, PrimOp::Mul, &[elem, k], fi(), sp())
        .ok()
        .unwrap();
    let (_, pushed) = mb
        .emit_prim(g_t, PrimOp::ArrayPush, &[ps[1], mapped], fa_int(), sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(g_t, &[pushed]);
    let (_, g_outs) = mb
        .emit_gamma(body, pred, &[], &[g_f, g_t], &[fa_int()], sp())
        .ok()
        .unwrap();

    let (_, next_i) = mb
        .emit_prim(body, PrimOp::Add, &[ps[0], c1], fi(), sp())
        .ok()
        .unwrap();
    let (_, cont) = mb
        .emit_prim(body, PrimOp::Lt, &[next_i, len], fb(), sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(body, &[cont, next_i, g_outs[0]]);

    let (_, t_outs) = mb
        .emit_theta(b_non, body, &[c0, empty_arr], &[fi(), fa_int()], sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(b_non, &[t_outs[1]]);
    let (_, out) = mb
        .emit_gamma(parent, non_empty, &[], &[b_empty, b_non], &[fa_int()], sp())
        .ok()
        .unwrap();
    out[0]
}

pub(super) fn emit_stage_map(
    mb: &mut ModuleBuilder,
    parent: RegionId,
    src: ValueId,
    len_op: PrimOp,
    get_op: PrimOp,
    delta: i64,
) -> ValueId {
    let (_, c0) = mb
        .emit_const(parent, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, c1) = mb
        .emit_const(parent, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, len) = mb
        .emit_prim(parent, len_op, &[src], fi(), sp())
        .ok()
        .unwrap();
    let (_, empty_arr) = mb
        .emit_prim(parent, PrimOp::ArrayMake, &[], fa_int(), sp())
        .ok()
        .unwrap();
    let (_, non_empty) = mb
        .emit_prim(parent, PrimOp::Lt, &[c0, len], fb(), sp())
        .ok()
        .unwrap();

    let (b_empty, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let _ = mb.set_region_results(b_empty, &[empty_arr]);

    let (b_non, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let (body, ps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fa_int())],
        )
        .ok()
        .unwrap();
    let (_, elem) = mb
        .emit_prim(body, get_op, &[src, ps[0]], fi(), sp())
        .ok()
        .unwrap();
    let (_, dv) = mb
        .emit_const(body, ConstVal::Int(Int::from(delta)), fi(), sp())
        .ok()
        .unwrap();
    let (_, mapped) = mb
        .emit_prim(body, PrimOp::Add, &[elem, dv], fi(), sp())
        .ok()
        .unwrap();
    let (_, pushed) = mb
        .emit_prim(body, PrimOp::ArrayPush, &[ps[1], mapped], fa_int(), sp())
        .ok()
        .unwrap();
    let (_, next_i) = mb
        .emit_prim(body, PrimOp::Add, &[ps[0], c1], fi(), sp())
        .ok()
        .unwrap();
    let (_, cont) = mb
        .emit_prim(body, PrimOp::Lt, &[next_i, len], fb(), sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(body, &[cont, next_i, pushed]);

    let (_, t_outs) = mb
        .emit_theta(b_non, body, &[c0, empty_arr], &[fi(), fa_int()], sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(b_non, &[t_outs[1]]);
    let (_, out) = mb
        .emit_gamma(parent, non_empty, &[], &[b_empty, b_non], &[fa_int()], sp())
        .ok()
        .unwrap();
    out[0]
}

pub(super) fn emit_consumer_fold(
    mb: &mut ModuleBuilder,
    parent: RegionId,
    src: ValueId,
    len_op: PrimOp,
    get_op: PrimOp,
) -> ValueId {
    let (_, c0) = mb
        .emit_const(parent, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, c1) = mb
        .emit_const(parent, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, len) = mb
        .emit_prim(parent, len_op, &[src], fi(), sp())
        .ok()
        .unwrap();
    let (_, non_empty) = mb
        .emit_prim(parent, PrimOp::Lt, &[c0, len], fb(), sp())
        .ok()
        .unwrap();

    let (b_empty, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let _ = mb.set_region_results(b_empty, &[c0]);

    let (b_non, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let (body, ps) = mb
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(fi()), ParamSpec::new(fi())],
        )
        .ok()
        .unwrap();
    let (_, elem) = mb
        .emit_prim(body, get_op, &[src, ps[0]], fi(), sp())
        .ok()
        .unwrap();
    let (_, sum) = mb
        .emit_prim(body, PrimOp::Add, &[ps[1], elem], fi(), sp())
        .ok()
        .unwrap();
    let (_, next_i) = mb
        .emit_prim(body, PrimOp::Add, &[ps[0], c1], fi(), sp())
        .ok()
        .unwrap();
    let (_, cont) = mb
        .emit_prim(body, PrimOp::Lt, &[next_i, len], fb(), sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(body, &[cont, next_i, sum]);

    let (_, t_outs) = mb
        .emit_theta(b_non, body, &[c0, c0], &[fi(), fi()], sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(b_non, &[t_outs[1]]);
    let (_, out) = mb
        .emit_gamma(parent, non_empty, &[], &[b_empty, b_non], &[fi()], sp())
        .ok()
        .unwrap();
    out[0]
}

pub(super) fn emit_consumer_sc(
    mb: &mut ModuleBuilder,
    parent: RegionId,
    src: ValueId,
    len_op: PrimOp,
    get_op: PrimOp,
    term: StreamTerminalKind,
    target: i64,
) -> Vec<ValueId> {
    let (_, c0) = mb
        .emit_const(parent, ConstVal::Int(Int::from(0_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, c1) = mb
        .emit_const(parent, ConstVal::Int(Int::from(1_i64)), fi(), sp())
        .ok()
        .unwrap();
    let (_, len) = mb
        .emit_prim(parent, len_op, &[src], fi(), sp())
        .ok()
        .unwrap();
    let (_, non_empty) = mb
        .emit_prim(parent, PrimOp::Lt, &[c0, len], fb(), sp())
        .ok()
        .unwrap();

    let init_b = matches!(term, StreamTerminalKind::All | StreamTerminalKind::None);
    let (_, init_flag) = mb
        .emit_const(parent, ConstVal::Bool(init_b), fb(), sp())
        .ok()
        .unwrap();
    let is_find = term == StreamTerminalKind::Find;
    let init_accs: Vec<ValueId> = if is_find {
        vec![init_flag, c0]
    } else {
        vec![init_flag]
    };
    let out_facts: Vec<EdgeFact> = if is_find {
        vec![fb(), fi()]
    } else {
        vec![fb()]
    };

    let (b_empty, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let _ = mb.set_region_results(b_empty, &init_accs);

    let (b_non, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
    let mut param_specs = vec![ParamSpec::new(fi()), ParamSpec::new(fb())];
    let mut theta_facts = vec![fi(), fb()];
    if is_find {
        param_specs.push(ParamSpec::new(fi()));
        theta_facts.push(fi());
    }
    let (body, ps) = mb
        .create_region(RegionKind::ThetaBody, &param_specs)
        .ok()
        .unwrap();
    let (_, elem) = mb
        .emit_prim(body, get_op, &[src, ps[0]], fi(), sp())
        .ok()
        .unwrap();
    let (_, tv) = mb
        .emit_const(body, ConstVal::Int(Int::from(target)), fi(), sp())
        .ok()
        .unwrap();
    let (_, pred) = mb
        .emit_prim(body, PrimOp::Eq, &[elem, tv], fb(), sp())
        .ok()
        .unwrap();
    let (_, next_i) = mb
        .emit_prim(body, PrimOp::Add, &[ps[0], c1], fi(), sp())
        .ok()
        .unwrap();
    let (_, in_b) = mb
        .emit_prim(body, PrimOp::Lt, &[next_i, len], fb(), sp())
        .ok()
        .unwrap();

    match term {
        StreamTerminalKind::Any => {
            let (_, not_h) = mb
                .emit_prim(body, PrimOp::Not, &[pred], fb(), sp())
                .ok()
                .unwrap();
            let (_, cont) = mb
                .emit_prim(body, PrimOp::And, &[not_h, in_b], fb(), sp())
                .ok()
                .unwrap();
            let _ = mb.set_region_results(body, &[cont, next_i, pred]);
        }
        StreamTerminalKind::All => {
            let (_, cont) = mb
                .emit_prim(body, PrimOp::And, &[pred, in_b], fb(), sp())
                .ok()
                .unwrap();
            let _ = mb.set_region_results(body, &[cont, next_i, pred]);
        }
        StreamTerminalKind::None => {
            let (_, ok) = mb
                .emit_prim(body, PrimOp::Not, &[pred], fb(), sp())
                .ok()
                .unwrap();
            let (_, cont) = mb
                .emit_prim(body, PrimOp::And, &[ok, in_b], fb(), sp())
                .ok()
                .unwrap();
            let _ = mb.set_region_results(body, &[cont, next_i, ok]);
        }
        StreamTerminalKind::Find => {
            let (_, not_h) = mb
                .emit_prim(body, PrimOp::Not, &[pred], fb(), sp())
                .ok()
                .unwrap();
            let (_, cont) = mb
                .emit_prim(body, PrimOp::And, &[not_h, in_b], fb(), sp())
                .ok()
                .unwrap();
            let (gf, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
            let _ = mb.set_region_results(gf, &[ps[2]]);
            let (gt, _) = mb.create_region(RegionKind::GammaBranch, &[]).ok().unwrap();
            let _ = mb.set_region_results(gt, &[elem]);
            let (_, sel) = mb
                .emit_gamma(body, pred, &[], &[gf, gt], &[fi()], sp())
                .ok()
                .unwrap();
            let _ = mb.set_region_results(body, &[cont, next_i, pred, sel[0]]);
        }
        StreamTerminalKind::Fold | StreamTerminalKind::StreamPlanFused => {}
    }

    let mut theta_ins = vec![c0];
    theta_ins.extend_from_slice(&init_accs);
    let (_, t_outs) = mb
        .emit_theta(b_non, body, &theta_ins, &theta_facts, sp())
        .ok()
        .unwrap();
    let _ = mb.set_region_results(b_non, &t_outs[1..]);
    let (_, out) = mb
        .emit_gamma(parent, non_empty, &[], &[b_empty, b_non], &out_facts, sp())
        .ok()
        .unwrap();
    out
}
