//! Part E of negative-guard unit tests closing remaining `extract_body.rs`
//! short-circuit regions (`bind_extra`, `try_else_seq_get`, `lower_prim`, `lower_gamma`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, ModuleBuilder, ModuleRcPlan, NodeId, NodeKind, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirType,
};

use super::extract_body::BodyLowerCtx;
use crate::proof_opts::{ModuleOptPlan, analyze_module_opts};

fn sp() -> Span {
    Span::synthetic()
}

fn mk_ctx<'a>(
    zir: &'a zed_zir::ZirModule,
    opt: &'a ModuleOptPlan,
    obody_regs: &'a FastHashSet<RegionId>,
    aliases: &'a FastHashMap<ValueId, ValueId>,
    vars: (ValueId, Option<ValueId>, Option<ValueId>, u32),
    extra_vals: &'a mut Vec<ValueId>,
) -> BodyLowerCtx<'a> {
    let (i_val, j_val, prev_row, base_params) = vars;
    BodyLowerCtx {
        zir,
        opt,
        obody_regs,
        aliases,
        i_val,
        j_val,
        prev_row,
        cur_row: prev_row,
        base_params,
        a_seq: None,
        b_seq: None,
        extra_vals,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    }
}

fn emit_else_bad_cases(
    b: &mut ModuleBuilder,
    ir: RegionId,
    ip0: ValueId,
    ip1: ValueId,
) -> (Vec<RegionId>, Vec<ValueId>, NodeId, RegionId) {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (eb_1p, ep1) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])
        .expect("e1");
    b.set_region_results(eb_1p, &[ep1[0]]).expect("e1r");
    let (eb_neg, _) = b.create_region(RegionKind::ElseBody, &[]).expect("en");
    let (_, nv) = b
        .emit_prim(eb_neg, PrimOp::Neg, &[ip0], int_f.clone(), sp())
        .expect("nv");
    b.set_region_results(eb_neg, &[nv]).expect("enr");
    let (eb_add, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ea");
    let (_, av) = b
        .emit_prim(eb_add, PrimOp::Add, &[ip0, ip1], int_f.clone(), sp())
        .expect("av");
    b.set_region_results(eb_add, &[av]).expect("ear");
    let (h0, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("h0");
    let (_, hz) = b
        .emit_const(h0, ConstVal::Int(Int::from(0)), int_f.clone(), sp())
        .expect("hz");
    b.set_region_results(h0, &[hz]).expect("h0r");
    let out = std::slice::from_ref(&int_f);
    let (_, e1) = b
        .emit_else_handle(ir, eb_1p, &[], Some(h0), &[], out, sp())
        .expect("eh1");
    let (_, e2) = b
        .emit_else_handle(ir, eb_1p, &[], Some(h0), &[ip0], out, sp())
        .expect("eh2");
    let (_, e3) = b
        .emit_else_handle(ir, eb_neg, &[], Some(h0), &[], out, sp())
        .expect("eh3");
    let (e4_n, e4) = b
        .emit_else_handle(ir, eb_add, &[], Some(h0), &[], out, sp())
        .expect("eh4");
    let (_, e5) = b
        .emit_else_handle(ir, eb_add, &[], Some(h0), &[], out, sp())
        .expect("eh5");
    (
        vec![eb_1p, eb_neg, eb_add],
        vec![e1[0], e2[0], e3[0], e4[0], e5[0]],
        e4_n,
        h0,
    )
}

#[test]
fn extract_body_else_extra_reuse_and_prim_short_circuits() {
    let mut intr = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            intr.intern("eb_else"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f),
                ParamSpec::new(arr_f.clone()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, c2m) = b
        .emit_const(
            root,
            ConstVal::Int(Int::from(2_000_000)),
            int_f.clone(),
            sp(),
        )
        .expect("c2m");
    let (ir, ip) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(arr_f),
            ],
        )
        .expect("ir");
    let (_, up) = b
        .emit_prim(ir, PrimOp::ArrayGet, &[ip[2], ip[1]], int_f.clone(), sp())
        .expect("up");
    let (_, big_rhs) = b
        .emit_prim(ir, PrimOp::Add, &[c2m, up], int_f.clone(), sp())
        .expect("br");
    let (mut regs, mut bad_vals, eh_b_n, h0) = emit_else_bad_cases(&mut b, ir, ip[0], ip[1]);
    let (_, bad_n) = b
        .emit_prim(ir, PrimOp::Neg, &[ip[2]], int_f.clone(), sp())
        .expect("bn");
    let (_, bad_al) = b
        .emit_prim(ir, PrimOp::Add, &[ip[2], ip[0]], int_f.clone(), sp())
        .expect("bl");
    let (_, bad_ar) = b
        .emit_prim(ir, PrimOp::Add, &[ip[0], ip[2]], int_f, sp())
        .expect("br2");
    bad_vals.extend([bad_n, bad_al, bad_ar, ip[2]]);
    b.set_region_results(ir, &[big_rhs]).expect("irr");
    b.set_region_results(root, &[ps[0]]).expect("rr");
    let mut m = b.finish();
    m.nodes.get_mut(eh_b_n).unwrap().kind = NodeKind::ElseHandle {
        body: RegionId(999),
        arms: IdSpan::EMPTY,
        default_arm: Some(h0),
    };
    let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
    regs.push(ir);
    let ob_regs: FastHashSet<_> = regs.into_iter().collect();
    let mut extras = vec![ps[0]];
    let env = FastHashMap::default();
    let aliases = FastHashMap::default();
    let mut ctx = mk_ctx(
        &m,
        &opt,
        &ob_regs,
        &aliases,
        (ip[0], Some(ip[1]), Some(ip[2]), 7),
        &mut extras,
    );
    assert!(ctx.lower_val(ps[0], &env).is_some());
    assert!(ctx.lower_val(ps[1], &env).is_some());
    assert!(ctx.lower_val(big_rhs, &env).is_some() && ctx.has_non_additive_dp_op);
    for v in bad_vals {
        assert!(ctx.lower_val(v, &env).is_none());
    }
}

fn emit_gamma_bad_cases(
    b: &mut ModuleBuilder,
    ir: RegionId,
    cond_ok: ValueId,
    ip0: ValueId,
    ip_bad: ValueId,
) -> (Vec<RegionId>, Vec<ValueId>, NodeId) {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (g1p, gp1) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("g1");
    b.set_region_results(g1p, &[gp1[0]]).expect("g1r");
    let (g0p, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    b.set_region_results(g0p, &[ip0]).expect("g0r");
    let (g_bad, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb");
    b.set_region_results(g_bad, &[ip_bad]).expect("gbr");
    let out = std::slice::from_ref(&int_f);
    let (_, g_tr) = b
        .emit_gamma(ir, cond_ok, &[ip0], &[g1p, g0p], out, sp())
        .expect("gt");
    let (gn_emp, g_emp) = b
        .emit_gamma(ir, cond_ok, &[], &[g0p, g0p], out, sp())
        .expect("ge");
    let (_, g_cnd) = b
        .emit_gamma(ir, ip_bad, &[], &[g0p, g0p], out, sp())
        .expect("gc");
    let (_, g_fwd) = b
        .emit_gamma(ir, cond_ok, &[ip_bad], &[g1p, g1p], out, sp())
        .expect("gf");
    let (_, g_ef) = b
        .emit_gamma(ir, cond_ok, &[], &[g_bad, g0p], out, sp())
        .expect("gef");
    let (_, g_tf) = b
        .emit_gamma(ir, cond_ok, &[], &[g0p, g_bad], out, sp())
        .expect("gtf");
    (
        vec![g1p, g0p, g_bad],
        vec![g_tr[0], g_emp[0], g_cnd[0], g_fwd[0], g_ef[0], g_tf[0]],
        gn_emp,
    )
}

#[test]
fn extract_body_gamma_short_circuits() {
    let mut intr = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(intr.intern("eb_gam"), &[ParamSpec::new(bool_f)], true, sp())
        .expect("fn");
    let (ir, ip) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f), ParamSpec::new(arr_f)],
        )
        .expect("ir");
    let (mut regs, bad_vals, gn_emp) = emit_gamma_bad_cases(&mut b, ir, ps[0], ip[0], ip[1]);
    b.set_region_results(ir, &[ip[0]]).expect("irr");
    b.set_region_results(root, &[ps[0]]).expect("rr");
    let mut m = b.finish();
    m.nodes.get_mut(gn_emp).unwrap().inputs = IdSpan::EMPTY;
    let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
    regs.push(ir);
    let ob_regs: FastHashSet<_> = regs.into_iter().collect();
    let mut extras = Vec::new();
    let env = FastHashMap::default();
    let aliases = FastHashMap::default();
    let mut ctx = mk_ctx(
        &m,
        &opt,
        &ob_regs,
        &aliases,
        (ip[0], None, None, 1),
        &mut extras,
    );
    for v in bad_vals {
        assert!(ctx.lower_val(v, &env).is_none());
    }
}
