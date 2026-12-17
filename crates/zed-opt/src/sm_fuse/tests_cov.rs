//! Comprehensive branch & edge-case coverage tests for `zed-opt::sm_fuse`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
};

use super::*;

fn base_facts() -> (Span, EdgeFact, EdgeFact, ZirType, EdgeFact) {
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        arr_ty.clone(),
        EdgeFact::typed(arr_ty),
    )
}

/// Tests guarded Gamma producer with forwarded Gamma params + guarded Gamma consumer
/// with `Gamma`-encoded `&&` early exit (non-empty `init_alive_region` & `alive_region`),
/// `1 + idx` commutative increment, `len > 0` init guard, `idx` exposed externally,
/// and nested `ElseHandle` (with `default_arm`) inside the consumer body.
#[test]
fn fuses_guarded_gamma_with_init_alive_region_and_else_handle() {
    let mut interner = Interner::new();
    let (sp, i_f, b_f, arr_ty, a_f) = base_facts();
    let mut b = ModuleBuilder::new();
    let (root, rp) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("root");
    let (n, lim) = (rp[0], rp[1]);
    let _fid = b
        .add_function(interner.intern("guarded_pipe"), root, true, sp)
        .expect("fn");
    let (_, zero) = b
        .emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, one) = b
        .emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, f_bool) = b
        .emit_const(root, ConstVal::Bool(false), b_f.clone(), sp)
        .expect("f");
    let (_, empty) = b
        .emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk");

    // Producer body with inner Gamma that takes forwarded input & has br_params.
    let (pb, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )
        .expect("pb");
    let (pi, parr) = (pp[0], pp[1]);
    let (_, cond_p) = b
        .emit_prim(pb, PrimOp::Lt, &[pi, lim], b_f.clone(), sp)
        .expect("cp");
    let (g0, g0p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("g0");
    let (_, p_alt) = b
        .emit_prim(g0, PrimOp::ArrayPush, &[parr, g0p[0]], a_f.clone(), sp)
        .expect("pa0");
    b.set_region_results(g0, &[p_alt, g0p[0]]).expect("g0r");
    let (g1, g1p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("g1");
    let (_, plus1) = b
        .emit_prim(g1, PrimOp::Add, &[g1p[0], one], i_f.clone(), sp)
        .expect("add");
    let (_, p_then) = b
        .emit_prim(g1, PrimOp::ArrayPush, &[parr, plus1], a_f.clone(), sp)
        .expect("pa1");
    b.set_region_results(g1, &[p_then, plus1]).expect("g1r");
    let (_, g_outs) = b
        .emit_gamma(
            pb,
            cond_p,
            &[pi],
            &[g0, g1],
            &[a_f.clone(), i_f.clone()],
            sp,
        )
        .expect("pg");
    let (_, pi2) = b
        .emit_prim(pb, PrimOp::Add, &[pi, one], i_f.clone(), sp)
        .expect("pinc");
    let (_, pcont) = b
        .emit_prim(pb, PrimOp::Lt, &[pi2, n], b_f.clone(), sp)
        .expect("plt");
    b.set_region_results(pb, &[pcont, pi2, g_outs[0]])
        .expect("pbr");

    // Guarded producer Gamma(0 < n, [br0, br1 { Theta }])
    let (_, p_guard) = b
        .emit_prim(root, PrimOp::Lt, &[zero, n], b_f.clone(), sp)
        .expect("pg");
    let (pbr0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("pbr0");
    b.set_region_results(pbr0, &[zero, empty]).expect("pbr0r");
    let (pbr1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("pbr1");
    let (_, pto) = b
        .emit_theta(pbr1, pb, &[zero, empty], &[i_f.clone(), a_f.clone()], sp)
        .expect("pt");
    b.set_region_results(pbr1, &[pto[0], pto[1]])
        .expect("pbr1r");
    let (_, p_outer) = b
        .emit_gamma(root, p_guard, &[], &[pbr0, pbr1], &[i_f.clone(), a_f], sp)
        .expect("pouter");
    let mid = p_outer[1];

    // Consumer with Gamma guard (len > 0 && lim > 0) -> non-empty init_alive_region!
    let (_, mlen) = b
        .emit_prim(root, PrimOp::ArrayLen, &[mid], i_f.clone(), sp)
        .expect("len");
    let (_, len_gt_0) = b
        .emit_prim(root, PrimOp::Gt, &[mlen, zero], b_f.clone(), sp)
        .expect("gt0");
    let (ig0, _) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("ig0");
    b.set_region_results(ig0, &[f_bool]).expect("ig0r");
    let (ig1, ig1p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("ig1");
    let (_, lim_pos) = b
        .emit_prim(ig1, PrimOp::Gt, &[ig1p[0], zero], b_f.clone(), sp)
        .expect("lpos");
    b.set_region_results(ig1, &[lim_pos]).expect("ig1r");
    let (_, c_guard_outs) = b
        .emit_gamma(
            root,
            len_gt_0,
            &[lim],
            &[ig0, ig1],
            std::slice::from_ref(&b_f),
            sp,
        )
        .expect("cg");
    let c_guard = c_guard_outs[0];

    // Consumer Theta: 1 + ci, ArrayGet inside ElseHandle, extra ElseHandle w/ default_arm,
    // Gamma-encoded `&&` early exit with non-empty br1, and ci exposed in root result.
    let (cb, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("cb");
    let (ci, csum) = (cp[0], cp[1]);
    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ehb");
    let (_, elem) = b
        .emit_prim(eh_body, PrimOp::ArrayGet, &[mid, ci], i_f.clone(), sp)
        .expect("get");
    b.set_region_results(eh_body, &[elem]).expect("ehbr");
    let (eh_def, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("ehd");
    b.set_region_results(eh_def, &[zero]).expect("ehdr");
    let (_, eh_out) = b
        .emit_else_handle(
            cb,
            eh_body,
            &[],
            Some(eh_def),
            &[],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("eh");

    // Second non-get ElseHandle with default arm so clone_node_kind(ElseHandle, Some(dr)) runs!
    let (eh2_b, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eh2b");
    let (_, s_add) = b
        .emit_prim(eh2_b, PrimOp::Add, &[csum, eh_out[0]], i_f.clone(), sp)
        .expect("sadd");
    b.set_region_results(eh2_b, &[s_add]).expect("eh2br");
    let (eh2_arm, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("eh2a");
    b.set_region_results(eh2_arm, &[csum]).expect("eh2ar");
    let (eh2_def, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("eh2d");
    b.set_region_results(eh2_def, &[csum]).expect("eh2dr");
    let (_, csum2_o) = b
        .emit_else_handle(
            cb,
            eh2_b,
            &[ElseArm {
                atom: interner.intern("err"),
                handler: eh2_arm,
            }],
            Some(eh2_def),
            &[],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("eh2");
    let csum2 = csum2_o[0];

    let (_, ci2) = b
        .emit_prim(cb, PrimOp::Add, &[one, ci], i_f.clone(), sp)
        .expect("cinc");
    let (_, in_b) = b
        .emit_prim(cb, PrimOp::Lt, &[ci2, mlen], b_f.clone(), sp)
        .expect("clt");
    let (cg0, _) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("cg0");
    b.set_region_results(cg0, &[f_bool]).expect("cg0r");
    let (cg1, cg1p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("cg1");
    let (_, alive_v) = b
        .emit_prim(cg1, PrimOp::Lt, &[cg1p[0], lim], b_f.clone(), sp)
        .expect("al");
    b.set_region_results(cg1, &[alive_v]).expect("cg1r");
    let (_, ccont_o) = b
        .emit_gamma(cb, in_b, &[csum2], &[cg0, cg1], &[b_f], sp)
        .expect("ccont");
    b.set_region_results(cb, &[ccont_o[0], ci2, csum2])
        .expect("cbr");

    let (cbr0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("cbr0");
    b.set_region_results(cbr0, &[zero, zero]).expect("cbr0r");
    let (cbr1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("cbr1");
    let (_, cto) = b
        .emit_theta(cbr1, cb, &[zero, zero], &[i_f.clone(), i_f.clone()], sp)
        .expect("ct");
    b.set_region_results(cbr1, &[cto[0], cto[1]])
        .expect("cbr1r");
    let (_, c_outer) = b
        .emit_gamma(
            root,
            c_guard,
            &[],
            &[cbr0, cbr1],
            &[i_f.clone(), i_f.clone()],
            sp,
        )
        .expect("couter");
    // Expose both c_outer[0] (idx!) and c_outer[1] (sum) -> exercises idx_exposed_externally.
    let (_, total) = b
        .emit_prim(root, PrimOp::Add, &[c_outer[0], c_outer[1]], i_f, sp)
        .expect("tot");
    b.set_region_results(root, &[total]).expect("rr");

    let mut module = b.finish();
    zed_zir::validate_module(&module).expect("pre valid");
    let res = fuse_state_machines(&mut module, &interner, &SmFuseConfig::default());
    assert_eq!(res.stats.intra_proc_fusions, 1);
    assert_eq!(res.stats.early_exit_short_circuits, 1);
}

/// Tests `PrimOp::And` init guard (`len > 0 && alive`) on guarded consumer,
/// plus inter-procedural early-exit short-circuiting.
#[test]
fn fuses_prim_and_init_guard_and_inter_proc_early_exit() {
    let mut interner = Interner::new();
    let (sp, i_f, b_f, arr_ty, a_f) = base_facts();
    let mut b = ModuleBuilder::new();

    // Producer fn
    let (pr, pp0) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pr");
    let p_fid = b
        .add_function(interner.intern("prod_ee"), pr, false, sp)
        .expect("pf");
    let (_, p0) = b
        .emit_const(pr, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, p1) = b
        .emit_const(pr, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, pmk) = b
        .emit_prim(pr, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk");
    let (pb, pbp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )
        .expect("pb");
    let (_, pa) = b
        .emit_prim(pb, PrimOp::ArrayPush, &[pbp[1], pbp[0]], a_f.clone(), sp)
        .expect("pu");
    let (_, pi2) = b
        .emit_prim(pb, PrimOp::Add, &[pbp[0], p1], i_f.clone(), sp)
        .expect("pi");
    let (_, pc) = b
        .emit_prim(pb, PrimOp::Lt, &[pi2, pp0[0]], b_f.clone(), sp)
        .expect("pc");
    b.set_region_results(pb, &[pc, pi2, pa]).expect("pbr");
    let (_, po) = b
        .emit_theta(pr, pb, &[p0, pmk], &[i_f.clone(), a_f.clone()], sp)
        .expect("pt");
    b.set_region_results(pr, &[po[1]]).expect("prr");

    // Consumer fn with PrimOp::And(0 < len, flag) guard & early-exit Theta
    let (cr, cp0) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::typed(None, arr_ty),
                ParamSpec::typed(None, ZirType::Bool),
            ],
        )
        .expect("cr");
    let c_fid = b
        .add_function(interner.intern("cons_ee"), cr, false, sp)
        .expect("cf");
    let (_, c0) = b
        .emit_const(cr, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, c1) = b
        .emit_const(cr, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, c10) = b
        .emit_const(cr, ConstVal::Int(Int::from(10)), i_f.clone(), sp)
        .expect("10");
    let (_, clen) = b
        .emit_prim(cr, PrimOp::ArrayLen, &[cp0[0]], i_f.clone(), sp)
        .expect("len");
    let (_, lt0) = b
        .emit_prim(cr, PrimOp::Lt, &[c0, clen], b_f.clone(), sp)
        .expect("lt0");
    let (_, cguard) = b
        .emit_prim(cr, PrimOp::And, &[cp0[1], lt0], b_f.clone(), sp)
        .expect("cg");
    let (cb, cbp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("cb");
    let (_, elem) = b
        .emit_prim(cb, PrimOp::ArrayGet, &[cp0[0], cbp[0]], i_f.clone(), sp)
        .expect("get");
    let (_, s2) = b
        .emit_prim(cb, PrimOp::Add, &[cbp[1], elem], i_f.clone(), sp)
        .expect("add");
    let (_, ci2) = b
        .emit_prim(cb, PrimOp::Add, &[cbp[0], c1], i_f.clone(), sp)
        .expect("inc");
    let (_, in_b) = b
        .emit_prim(cb, PrimOp::Lt, &[ci2, clen], b_f.clone(), sp)
        .expect("lt");
    let (_, al) = b
        .emit_prim(cb, PrimOp::Lt, &[s2, c10], b_f.clone(), sp)
        .expect("al");
    let (_, ccont) = b
        .emit_prim(cb, PrimOp::And, &[al, in_b], b_f.clone(), sp)
        .expect("and");
    b.set_region_results(cb, &[ccont, ci2, s2]).expect("cbr");
    let (cbr0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("cbr0");
    b.set_region_results(cbr0, &[c0, c0]).expect("cbr0r");
    let (cbr1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("cbr1");
    let (_, cto) = b
        .emit_theta(cbr1, cb, &[c0, c0], &[i_f.clone(), i_f.clone()], sp)
        .expect("ct");
    b.set_region_results(cbr1, &[cto[0], cto[1]])
        .expect("cbr1r");
    let (_, co) = b
        .emit_gamma(
            cr,
            cguard,
            &[],
            &[cbr0, cbr1],
            &[i_f.clone(), i_f.clone()],
            sp,
        )
        .expect("cg");
    b.set_region_results(cr, &[co[1]]).expect("crr");

    // Caller
    let (mr, mp) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Bool),
            ],
        )
        .expect("mr");
    let _m_fid = b
        .add_function(interner.intern("main_ee"), mr, true, sp)
        .expect("mf");
    let (_, po_call) = b
        .emit_apply(mr, ApplyTarget::Direct(p_fid), &[mp[0]], &[a_f], sp)
        .expect("pc");
    let (_, co_call) = b
        .emit_apply(
            mr,
            ApplyTarget::Direct(c_fid),
            &[po_call[0], mp[1]],
            &[i_f],
            sp,
        )
        .expect("cc");
    b.set_region_results(mr, &[co_call[0]]).expect("mrr");

    let mut module = b.finish();
    zed_zir::validate_module(&module).expect("pre valid");
    let res = fuse_state_machines(&mut module, &interner, &SmFuseConfig::default());
    assert_eq!(res.stats.inter_proc_fusions, 1);
    assert_eq!(res.stats.early_exit_short_circuits, 1);
}
