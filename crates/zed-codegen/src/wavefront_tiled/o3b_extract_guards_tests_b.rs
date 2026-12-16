//! Part B of negative-guard unit tests for `wavefront_tiled` (`emit`, `extract`, `extract_body`).

use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp, RegionKind, ZirType,
};

use super::emit::lower_wavefront_tiled_2d_family_into_module;
use super::extract::{
    ExtractedWavefront2DFamily, extract_wavefront_2d_families, match_inner_j_loop,
    unwrap_inner_theta_and_pre,
};
use super::extract_body::BodyLowerCtx;
use super::{TargetKind, WavefrontDispatchPolicy, detect_certified_wavefront_2d_thetas};
use crate::OptLevel;
use crate::loop_gen_body::{BodyInst, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest};
use crate::proof_opts::analyze_module_opts;

fn sp() -> Span {
    Span::synthetic()
}

fn mk_prog(param_count: u32, insts: Vec<BodyInst>) -> LoopBodyProgram {
    let digest = compute_loop_body_digest(
        LoopBodyKind::Wavefront2D,
        param_count,
        &insts,
        0,
        false,
        Digest::ZERO,
    );
    LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count,
        insts,
        result_slot: 0,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
        digest,
    }
}

#[test]
fn emit_family_and_extract_gamma_unwrap_guards() {
    // 1. Cover `emit.rs:170-171` (rt_tiled_2d_fid = None, parallel) and `emit.rs:182` (serial).
    let fam = ExtractedWavefront2DFamily {
        outer_theta: zed_zir::NodeId(0),
        inner_theta: zed_zir::NodeId(1),
        hi0_v: zed_zir::ValueId(0),
        hi1_v: zed_zir::ValueId(1),
        needs_last_col: false,
        a_seq: None,
        b_seq: None,
        extra_vals: Vec::new(),
        row0_body: None,
        col0_body: mk_prog(1, vec![BodyInst::Param(0)]),
        cell_body: mk_prog(7, vec![BodyInst::Param(2)]),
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
        lower_wavefront_tiled_2d_family_into_module(&mut om, None, "fam_par", par_pol, &fam)
            .is_ok()
    );
    assert!(
        lower_wavefront_tiled_2d_family_into_module(&mut om, None, "fam_ser", ser_pol, &fam)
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
        .emit_prim(root, PrimOp::Le, &[c1, ps[0]], bool_f, sp())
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
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gnl");
    let (_, g_le2) = b
        .emit_gamma(
            root,
            le2_v,
            &[ps[0]],
            &[bz_ok, br_idx0],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gl2");
    let (_, g_bad_z) = b
        .emit_gamma(
            root,
            le1_v,
            &[ps[0]],
            &[bz_bad, br_idx0],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gbz");
    let (_, g_empty_r) = b
        .emit_gamma(
            root,
            le1_v,
            &[ps[0]],
            &[bz_ok, br_empty],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("ger");
    let (_, g_idx0_r) = b
        .emit_gamma(
            root,
            le1_v,
            &[ps[0]],
            &[bz_ok, br_idx0],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gi0");
    let (_, g_non_th) = b
        .emit_gamma(
            root,
            le1_v,
            &[ps[0]],
            &[bz_ok, br_non_theta_idx1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gnt");
    let p3 = vec![ParamSpec::new(int_f.clone()); 3];
    let (tb3, tp3) = b.create_region(RegionKind::ThetaBody, &p3).expect("tb3");
    b.set_region_results(tb3, &[le1_v, tp3[0], tp3[1], tp3[2]])
        .expect("tb3r");
    let (_, _t3_outs) = b
        .emit_theta(
            root,
            tb3,
            &[c1, ps[0], c2],
            &[int_f.clone(), int_f.clone(), int_f.clone()],
            sp(),
        )
        .expect("t3");
    let p2 = vec![ParamSpec::new(int_f.clone()); 2];
    let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &p2).expect("tb2");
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
    let (c_reg, _) = b.create_region(RegionKind::ThetaBody, &[]).expect("creg");
    let (_, jm1) = b
        .emit_prim(c_reg, PrimOp::Sub, &[c2, c1], int_f.clone(), sp())
        .expect("jm1");
    let (_, f64_get) = b
        .emit_prim(c_reg, PrimOp::ArrayGet, &[ps[3], jm1], int_f.clone(), sp())
        .expect("fg");
    let (_, b1_get) = b
        .emit_prim(c_reg, PrimOp::ArrayGet, &[ps[1], jm1], int_f.clone(), sp())
        .expect("b1g");
    let (_, b2_get) = b
        .emit_prim(c_reg, PrimOp::ArrayGet, &[ps[2], jm1], int_f.clone(), sp())
        .expect("b2g");
    let (_, odd_get) = b
        .emit_prim(c_reg, PrimOp::ArrayGet, &[ps[1], c2], int_f.clone(), sp())
        .expect("og");
    let (eb_empty, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ebe");
    let (ef_empty, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("efe");
    let (_, eh_eb_empty) = b
        .emit_else_handle(
            c_reg,
            eb_empty,
            &[],
            Some(ef_empty),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("ehe");
    let (eb_get, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ebg");
    b.set_region_results(eb_get, &[b1_get]).expect("ebgr");
    let (_, eh_ef_empty) = b
        .emit_else_handle(c_reg, eb_get, &[], Some(ef_empty), &[], &[int_f], sp())
        .expect("ehf");
    b.set_region_results(c_reg, &[b1_get]).expect("cregr");
    b.set_region_results(root, &[g_non_le[0]]).expect("rr");
    let m = b.finish();

    let mut m_dup = m.clone();
    m_dup.region_pool.push(root);
    m_dup.region_pool.push(zed_zir::RegionId(999));
    let start = (m_dup.region_pool.len() - 2) as u32;
    if let Some(reg) = m_dup.regions.get_mut(root) {
        reg.nodes.insert(0, zed_zir::NodeId(999));
        for &nid in &reg.nodes.clone() {
            if let Some(n) = m_dup.nodes.get_mut(nid)
                && matches!(n.kind, zed_zir::NodeKind::Gamma { .. })
            {
                n.kind = zed_zir::NodeKind::Gamma {
                    branches: zed_zir::IdSpan { start, len: 2 },
                };
                break;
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

    for v in [g_non_le[0], g_le2[0], g_bad_z[0], g_empty_r[0], g_idx0_r[0]] {
        assert!(unwrap_inner_theta_and_pre(&m, v).is_none());
    }
    assert!(match_inner_j_loop(&m, g_non_th[0]).is_none());
    assert!(match_inner_j_loop(&m, t2_outs[1]).is_none());

    let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
    let mut ob_set = FastHashSet::default();
    ob_set.insert(c_reg);
    let mut extras = Vec::new();
    let mut ctx = BodyLowerCtx {
        zir: &m,
        opt: &opt,
        obody_regs: &ob_set,
        aliases: &FastHashMap::default(),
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
}
