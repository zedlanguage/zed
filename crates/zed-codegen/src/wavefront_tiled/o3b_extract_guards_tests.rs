//! Targeted negative-guard unit tests for `wavefront_tiled/extract.rs` and `extract_body.rs`.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp, RegionKind,
    ZirType,
};

use super::extract::{
    has_no_conflicting_wavefront_plan, is_var_minus_one, is_var_plus_one, match_inner_j_loop,
    unwrap_inner_theta_and_pre,
};
use super::extract_body::BodyLowerCtx;
use crate::proof_opts::analyze_module_opts;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn extract_and_body_negative_guard_branches() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let str_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let p_i = ParamSpec::new(int_f.clone());
    let p_a = ParamSpec::new(arr_f.clone());
    let p_s = ParamSpec::new(str_arr);
    let (_, root, fps) = b
        .begin_function(
            it.intern("g"),
            &[p_i.clone(), p_a.clone(), p_s],
            false,
            sp(),
        )
        .expect("fn");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, c2) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), int_f.clone(), sp())
        .expect("c2");
    let (_, c1_p_i) = b
        .emit_prim(root, PrimOp::Add, &[c1, fps[0]], int_f.clone(), sp())
        .expect("c1pi");
    let (_, mul_v) = b
        .emit_prim(root, PrimOp::Mul, &[fps[0], c1], int_f.clone(), sp())
        .expect("mul");
    let (_, bad_unary) = b
        .emit_prim(root, PrimOp::Neg, &[fps[0], c1], int_f.clone(), sp())
        .expect("bu");
    let (_, bad_bin) = b
        .emit_prim(root, PrimOp::Add, &[fps[0]], int_f.clone(), sp())
        .expect("bb");
    let (_, bad_arr_get) = b
        .emit_prim(
            root,
            PrimOp::ArrayGet,
            &[fps[2], fps[0]],
            int_f.clone(),
            sp(),
        )
        .expect("bag");
    let (_, bad_idx_get) = b
        .emit_prim(root, PrimOp::ArrayGet, &[fps[1], c2], int_f.clone(), sp())
        .expect("big");
    let (_, arr_in_body) = b
        .emit_prim(root, PrimOp::ArrayMake, &[c1], arr_f.clone(), sp())
        .expect("aib");
    let (_, local_get) = b
        .emit_prim(
            root,
            PrimOp::ArrayGet,
            &[arr_in_body, fps[0]],
            int_f.clone(),
            sp(),
        )
        .expect("lg");
    let (tb, tps) = b
        .create_region(RegionKind::ThetaBody, &[p_i.clone(), p_a.clone()])
        .expect("tb");
    let (_, tj1) = b
        .emit_prim(tb, PrimOp::Add, &[c1, tps[0]], int_f.clone(), sp())
        .expect("tj1");
    let (_, tcond) = b
        .emit_prim(tb, PrimOp::Le, &[tj1, c2], bool_f, sp())
        .expect("tc");
    let (_, tset) = b
        .emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tps[1], tps[0], c1],
            arr_f.clone(),
            sp(),
        )
        .expect("ts");
    b.set_region_results(tb, &[tcond, tj1, tset]).expect("tbr");
    let (_, t_outs) = b
        .emit_theta(root, tb, &[c1, fps[1]], &[int_f.clone(), arr_f], sp())
        .expect("th");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    b.set_region_results(g0, &[c1]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[c2]).expect("g1r");
    let (g2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g2");
    b.set_region_results(g2, &[c1]).expect("g2r");
    let (_, g3_out) = b
        .emit_gamma(
            root,
            tcond,
            &[],
            &[g0, g1, g2],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("g3");
    let (eb, eps) = b
        .create_region(RegionKind::ElseBody, &[p_a, p_i])
        .expect("eb");
    let (_, eget) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[eps[0], eps[1]], int_f.clone(), sp())
        .expect("eg");
    b.set_region_results(eb, &[eget]).expect("ebr");
    let (eh1, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("eh1");
    b.set_region_results(eh1, &[c1]).expect("eh1r");
    let (eh2, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("eh2");
    b.set_region_results(eh2, &[c2]).expect("eh2r");
    let (_, e2_out) = b
        .emit_else_handle(
            root,
            eb,
            &[
                ElseArm {
                    atom: it.intern("a"),
                    handler: eh1,
                },
                ElseArm {
                    atom: it.intern("b"),
                    handler: eh2,
                },
            ],
            None,
            &[fps[1], fps[0]],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("e2");
    let (eb_bad, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ebb");
    b.set_region_results(eb_bad, &[mul_v]).expect("ebbr");
    let (_, ebad_out) = b
        .emit_else_handle(
            root,
            eb_bad,
            &[],
            Some(eh1),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("ebad");
    b.set_region_results(root, &[c1_p_i]).expect("rr");
    let m = b.finish();
    assert!(is_var_plus_one(&m, c1_p_i, fps[0]));
    assert!(!is_var_plus_one(&m, mul_v, fps[0]));
    assert!(!is_var_minus_one(&m, mul_v, fps[0]));
    assert!(!is_var_minus_one(&m, bad_bin, fps[0]));
    assert!(has_no_conflicting_wavefront_plan(&m, zed_zir::NodeId(999)));
    assert!(unwrap_inner_theta_and_pre(&m, fps[0]).is_none());
    assert!(unwrap_inner_theta_and_pre(&m, g3_out[0]).is_none());
    assert!(unwrap_inner_theta_and_pre(&m, t_outs[0]).is_none());
    assert!(unwrap_inner_theta_and_pre(&m, t_outs[1]).is_some());
    assert!(match_inner_j_loop(&m, t_outs[1]).is_some());
    let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
    let mut ob = FastHashSet::default();
    ob.insert(root);
    let mut extras = Vec::new();
    let mut ctx = BodyLowerCtx {
        zir: &m,
        opt: &opt,
        obody_regs: &ob,
        i_val: fps[0],
        j_val: Some(c2),
        prev_row: None,
        cur_row: None,
        base_params: 7,
        a_seq: None,
        b_seq: None,
        extra_vals: &mut extras,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    };
    let env = FastHashMap::default();
    for v in [
        zed_zir::ValueId(9999),
        bad_unary,
        bad_bin,
        bad_arr_get,
        bad_idx_get,
        local_get,
        g3_out[0],
        e2_out[0],
        ebad_out[0],
        t_outs[1],
    ] {
        assert!(ctx.lower_val(v, &env).is_none());
    }
}

#[test]
fn emit_family_and_extract_gamma_unwrap_guards() {
    use super::emit::lower_wavefront_tiled_2d_family_into_module;
    use super::extract::{ExtractedWavefront2DFamily, extract_wavefront_2d_families};
    use super::{TargetKind, WavefrontDispatchPolicy, detect_certified_wavefront_2d_thetas};
    use crate::OptLevel;
    use crate::loop_gen_body::{BodyInst, LoopBodyKind, LoopBodyProgram};

    // 1. Cover `emit.rs:170-171` (rt_tiled_2d_fid = None, parallel) and `emit.rs:182` (serial).
    let col0_prog = LoopBodyProgram::new(LoopBodyKind::Wavefront2D, 1, vec![BodyInst::Param(0)], 0)
        .expect("col0");
    let cell_prog = LoopBodyProgram::new(LoopBodyKind::Wavefront2D, 7, vec![BodyInst::Param(2)], 0)
        .expect("cell");
    let fam = ExtractedWavefront2DFamily {
        outer_theta: zed_zir::NodeId(0),
        inner_theta: zed_zir::NodeId(1),
        hi0_v: zed_zir::ValueId(0),
        hi1_v: zed_zir::ValueId(1),
        needs_last_col: false,
        a_seq: None,
        b_seq: None,
        extra_vals: Vec::new(),
        col0_body: col0_prog,
        cell_body: cell_prog,
        unboxed_proven: true,
    };
    let isa = crate::host_isa(OptLevel::Speed).expect("isa");
    let ob = cranelift_object::ObjectBuilder::new(
        isa,
        "o3b_fam_cov",
        cranelift_module::default_libcall_names(),
    )
    .expect("ob");
    let mut om = cranelift_object::ObjectModule::new(ob);
    let par_pol = WavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, false);
    let ser_pol = WavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, true);
    assert!(
        lower_wavefront_tiled_2d_family_into_module(&mut om, "fam_par", &fam, &par_pol, None)
            .is_ok()
    );
    assert!(
        lower_wavefront_tiled_2d_family_into_module(&mut om, "fam_ser", &fam, &ser_pol, None)
            .is_ok()
    );

    // 2. Cover duplicate/missing regions & nodes in `find_first_nested_theta` + `build_region_func_map`
    //    + `unwrap_inner_theta_and_pre` (Gamma guard arms) + `match_inner_j_loop` + `extract_body`.
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_i = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let (_, root, ps) = b
        .begin_function(
            it.intern("g"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(arr_i.clone()),
                ParamSpec::new(arr_i),
                ParamSpec::new(arr_f),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, c2) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), int_f.clone(), sp())
        .expect("c2");
    let (_, lt_v) = b
        .emit_prim(root, PrimOp::Lt, &[c1, ps[0]], bool_f.clone(), sp())
        .expect("lt");
    let (_, le2_v) = b
        .emit_prim(root, PrimOp::Le, &[c2, ps[0]], bool_f.clone(), sp())
        .expect("le2");
    let (_, le1_v) = b
        .emit_prim(root, PrimOp::Le, &[c1, ps[0]], bool_f.clone(), sp())
        .expect("le1");
    let mk_br = |b: &mut ModuleBuilder, ret_param: bool, empty_res: bool| {
        let (r, rp) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
            .expect("br");
        if !empty_res {
            let rv = if ret_param { rp[0] } else { c2 };
            b.set_region_results(r, &[rv]).expect("brr");
        }
        r
    };
    let bz_ok = mk_br(&mut b, true, false);
    let bz_bad = mk_br(&mut b, false, false);
    let br_empty = mk_br(&mut b, true, true);
    let br_idx0 = {
        let (r, rp) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
            .expect("b0");
        let (_, v0) = b
            .emit_prim(r, PrimOp::Add, &[rp[0], c1], int_f.clone(), sp())
            .expect("a0");
        b.set_region_results(r, &[v0]).expect("r0");
        r
    };
    // 2-output Gamma so index=1 exists but node kind is Gamma (not Theta) for `match_inner_j_loop:253`.
    let br_non_theta_idx1 = {
        let (r, rp) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
            .expect("b1");
        let (gb0, gp0) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
            .expect("gb0");
        b.set_region_results(gb0, &[gp0[0], gp0[0]]).expect("gb0r");
        let (_, g2) = b
            .emit_gamma(
                r,
                le1_v,
                &[rp[0]],
                &[gb0, gb0],
                &[int_f.clone(), int_f.clone()],
                sp(),
            )
            .expect("g2");
        b.set_region_results(r, &[g2[1]]).expect("r1");
        r
    };
    let (_, g_non_le) = b
        .emit_gamma(
            root,
            lt_v,
            &[ps[0]],
            &[bz_ok, br_idx0],
            &[int_f.clone()],
            sp(),
        )
        .expect("gnl");
    let (_, g_le2) = b
        .emit_gamma(
            root,
            le2_v,
            &[ps[0]],
            &[bz_ok, br_idx0],
            &[int_f.clone()],
            sp(),
        )
        .expect("gl2");
    let (_, g_bad_z) = b
        .emit_gamma(
            root,
            le1_v,
            &[ps[0]],
            &[bz_bad, br_idx0],
            &[int_f.clone()],
            sp(),
        )
        .expect("gbz");
    let (_, g_empty_r) = b
        .emit_gamma(
            root,
            le1_v,
            &[ps[0]],
            &[bz_ok, br_empty],
            &[int_f.clone()],
            sp(),
        )
        .expect("ger");
    let (_, g_idx0_r) = b
        .emit_gamma(
            root,
            le1_v,
            &[ps[0]],
            &[bz_ok, br_idx0],
            &[int_f.clone()],
            sp(),
        )
        .expect("gi0");
    let (_, g_non_th) = b
        .emit_gamma(
            root,
            le1_v,
            &[ps[0]],
            &[bz_ok, br_non_theta_idx1],
            &[int_f.clone()],
            sp(),
        )
        .expect("gnt");
    // 3-input Theta -> `unwrap_inner_theta_and_pre` line 231; 2-input Theta starting at 2 -> `match_inner_j_loop:257`.
    let (tb3, tp3) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone()); 3])
        .expect("tb3");
    b.set_region_results(tb3, &[le1_v, tp3[0], tp3[1], tp3[2]])
        .expect("tb3r");
    let (_, t3_outs) = b
        .emit_theta(
            root,
            tb3,
            &[c1, ps[0], c2],
            &[int_f.clone(), int_f.clone(), int_f.clone()],
            sp(),
        )
        .expect("t3");
    let (tb2, tp2) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone()); 2])
        .expect("tb2");
    b.set_region_results(tb2, &[le1_v, tp2[0], tp2[1]])
        .expect("tb2r");
    let (_, t2_outs) = b
        .emit_theta(
            root,
            tb2,
            &[c2, ps[0]],
            &[int_f.clone(), int_f.clone()],
            sp(),
        )
        .expect("t2");
    // Sequence body guards: [f64] get (line 85), conflicting b_seq (line 111), bad idx (line 115),
    // empty ElseHandle body (line 128) and empty fallback handler (line 151).
    let (_, jm1) = b
        .emit_prim(root, PrimOp::Sub, &[c2, c1], int_f.clone(), sp())
        .expect("jm1");
    let (_, f64_get) = b
        .emit_prim(root, PrimOp::ArrayGet, &[ps[3], jm1], int_f.clone(), sp())
        .expect("fg");
    let (_, b1_get) = b
        .emit_prim(root, PrimOp::ArrayGet, &[ps[1], jm1], int_f.clone(), sp())
        .expect("b1g");
    let (_, b2_get) = b
        .emit_prim(root, PrimOp::ArrayGet, &[ps[2], jm1], int_f.clone(), sp())
        .expect("b2g");
    let (_, odd_get) = b
        .emit_prim(root, PrimOp::ArrayGet, &[ps[1], c2], int_f.clone(), sp())
        .expect("og");
    let (eb_empty, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ebe");
    let (ef_empty, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("efe");
    let (_, eh_eb_empty) = b
        .emit_else_handle(
            root,
            eb_empty,
            &[],
            Some(ef_empty),
            &[],
            &[int_f.clone()],
            sp(),
        )
        .expect("ehe");
    let (eb_get, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ebg");
    b.set_region_results(eb_get, &[b1_get]).expect("ebgr");
    let (_, eh_ef_empty) = b
        .emit_else_handle(
            root,
            eb_get,
            &[],
            Some(ef_empty),
            &[],
            &[int_f.clone()],
            sp(),
        )
        .expect("ehf");
    b.set_region_results(root, &[g_non_le[0]]).expect("rr");
    let mut m = b.finish();
    // Corrupt one Gamma branch to self-loop + OOB RegionId(999) & OOB NodeId(999) for `wavefront_tiled.rs:263,266,270`.
    let mut m_dup = m.clone();
    m_dup.region_pool.push(root);
    m_dup.region_pool.push(zed_zir::RegionId(999));
    let start = (m_dup.region_pool.len() - 2) as u32;
    if let Some(reg) = m_dup.regions.get_mut(root) {
        reg.nodes.insert(0, zed_zir::NodeId(999));
        for &nid in &reg.nodes.clone() {
            if let Some(n) = m_dup.nodes.get_mut(nid) {
                if matches!(n.kind, zed_zir::NodeKind::Gamma { .. }) {
                    n.kind = zed_zir::NodeKind::Gamma {
                        branches: zed_zir::IdSpan { start, len: 2 },
                    };
                    break;
                }
            }
        }
    }
    m_dup.ddg_ranks.push(zed_zir::ValueDdgRank {
        value: t2_outs[0],
        version_rank: zed_zir::VersionRank::new(0, 1),
        edge_rank: zed_zir::DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 },
        source: None,
    });
    let _ = detect_certified_wavefront_2d_thetas(&m_dup);
    let opt_dup = analyze_module_opts(&m_dup, &ModuleRcPlan::default(), false);
    let _ = extract_wavefront_2d_families(&m_dup, &opt_dup);

    for v in [
        g_non_le[0],
        g_le2[0],
        g_bad_z[0],
        g_empty_r[0],
        g_idx0_r[0],
        t3_outs[1],
    ] {
        assert!(unwrap_inner_theta_and_pre(&m, v).is_none());
    }
    assert!(match_inner_j_loop(&m, g_non_th[0]).is_none());
    assert!(match_inner_j_loop(&m, t2_outs[1]).is_none());

    let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
    let mut ob_set = FastHashSet::default();
    ob_set.insert(root);
    let mut extras = Vec::new();
    let mut ctx = BodyLowerCtx {
        zir: &m,
        opt: &opt,
        obody_regs: &ob_set,
        i_val: ps[0],
        j_val: Some(c2),
        prev_row: None,
        cur_row: None,
        base_params: 7,
        a_seq: None,
        b_seq: None,
        extra_vals: &mut extras,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    };
    let env = FastHashMap::default();
    assert!(ctx.lower_val(b1_get, &env).is_some());
    for v in [f64_get, b2_get, odd_get, eh_eb_empty[0], eh_ef_empty[0]] {
        assert!(ctx.lower_val(v, &env).is_none());
    }
    let _ = &mut m;
}
