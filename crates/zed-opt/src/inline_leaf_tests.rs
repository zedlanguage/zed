//! Unit tests for `inline_leaf.rs`.

use super::*;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    TierVariantEntry, ValueDdgRank, ZirAdKind, ZirAdSite, ZirFfiPrim, ZirForeignImport,
    ZirLinalgOp, ZirLinalgTag, ZirType, validate_module,
};

type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;
fn sp() -> Span {
    Span::new(
        zed_span::FileId(0),
        zed_span::BytePos(0),
        zed_span::BytePos(0),
    )
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn ps() -> ParamSpec {
    ParamSpec::new(fi())
}

fn build_leaf(with_default_else: bool, with_crypto: bool) -> TRes<(ZirModule, FuncId, FuncId)> {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let (lf, lr, lpv) = b.begin_function(intr.intern("leaf"), &[ps()], false, sp())?;
    let res = if with_default_else {
        let (body_r, bp) = b.create_region(RegionKind::ElseBody, &[ps()])?;
        b.set_region_results(body_r, &[bp[0]])?;
        let (arm_r, _) = b.create_region(RegionKind::ElseHandler, &[ps(), ps()])?;
        let (_, o) = b.emit_const(arm_r, ConstVal::Int(Int::from(1)), fi(), sp())?;
        b.set_region_results(arm_r, &[o])?;
        let (def_r, _) = b.create_region(RegionKind::ElseHandler, &[ps(), ps()])?;
        let (_, z) = b.emit_const(def_r, ConstVal::Int(Int::from(0)), fi(), sp())?;
        b.set_region_results(def_r, &[z])?;
        let arms = [ElseArm {
            atom: intr.intern("bad"),
            handler: arm_r,
        }];
        b.emit_else_handle(lr, body_r, &arms, Some(def_r), &[lpv[0]], &[fi()], sp())?
            .1[0]
    } else {
        let (_, one) = b.emit_const(lr, ConstVal::Int(Int::from(1)), fi(), sp())?;
        b.emit_prim(lr, PrimOp::Add, &[lpv[0], one], fi(), sp())?.1
    };
    b.set_region_results(lr, &[res])?;
    let (mf, mr, mpv) = b.begin_function(intr.intern("main"), &[ps()], true, sp())?;
    let (_, outs) = b.emit_apply(mr, ApplyTarget::Direct(lf), &[mpv[0]], &[fi()], sp())?;
    b.set_region_results(mr, &outs)?;
    b.set_entry(mf);
    let mut m = b.finish();
    if with_crypto {
        m.cryptosafe_funcs.push(mf);
    }
    Ok((m, lf, mf))
}

#[test]
fn inline_leaf_covers_else_default_ddg_skip_cryptosafe_and_special_guards() -> TRes {
    let (mut m, lf, mf) = build_leaf(true, false)?;
    validate_module(&m)?;
    assert!(leaf_inline_cost(&m, lf).is_some());
    assert!(leaf_inline_cost(&m, FuncId(999)).is_none());
    let rep = inline_small_leaf_calls(&mut m);
    assert_eq!((rep.calls_inlined, rep.callers_updated), (1, 1));

    let (mut m_ddg, _, _) = build_leaf(false, false)?;
    m_ddg.ddg_ranks.push(ValueDdgRank {
        value: ValueId(0),
        source: None,
        edge_rank: DdgEdgeRank::Tier1Static,
        version_rank: Default::default(),
    });
    assert_eq!(inline_small_leaf_calls(&mut m_ddg).calls_inlined, 0);

    let (mut m_cs, _, _) = build_leaf(false, true)?;
    assert_eq!(inline_small_leaf_calls(&mut m_cs).calls_inlined, 0);

    let (mut m_ad, leaf_ad, _) = build_leaf(false, false)?;
    m_ad.ad_sites.push(ZirAdSite {
        func: mf,
        primal_func: leaf_ad,
        kind: ZirAdKind::Vjp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
    assert!(leaf_inline_cost(&m_ad, leaf_ad).is_none());

    let (mut m_tv, leaf_tv, _) = build_leaf(false, false)?;
    m_tv.tier_variants.push(TierVariantEntry {
        base_func: leaf_tv,
        tier_idx: 0,
        variant_func: mf,
    });
    assert!(leaf_inline_cost(&m_tv, leaf_tv).is_none());
    assert!(leaf_inline_cost(&m_tv, mf).is_none());

    let (mut m_la, leaf_la, _) = build_leaf(false, false)?;
    let sym = Interner::new().intern("err");
    m_la.linalg_tags.push(ZirLinalgTag {
        func: leaf_la,
        op: ZirLinalgOp::MatmulDense {
            m: None,
            k: None,
            n: None,
            swizzle: None,
        },
        layout: None,
        dim_mismatch_atom: sym,
        singular_atom: sym,
    });
    assert!(leaf_inline_cost(&m_la, leaf_la).is_none());

    let (mut m_fi, leaf_fi, _) = build_leaf(false, false)?;
    m_fi.foreign_imports.push(ZirForeignImport {
        func: leaf_fi,
        library: "m".into(),
        symbol: "sin".into(),
        isolated: false,
        commutes_all: false,
        params: vec![],
        param_consumes: vec![],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    assert!(leaf_inline_cost(&m_fi, leaf_fi).is_none());

    let (mut m_e, leaf_e, _) = build_leaf(false, false)?;
    let body = m_e.funcs.get(leaf_e).unwrap().body;
    m_e.regions.get_mut(body).unwrap().results.clear();
    assert!(leaf_inline_cost(&m_e, leaf_e).is_none());
    m_e.regions.get_mut(body).unwrap().nodes.push(NodeId(999));
    m_e.regions.get_mut(body).unwrap().results.push(ValueId(0));
    assert!(leaf_inline_cost(&m_e, leaf_e).is_none());
    m_e.funcs.get_mut(leaf_e).unwrap().body = RegionId(999);
    assert!(leaf_inline_cost(&m_e, leaf_e).is_none());
    Ok(())
}

#[test]
fn inline_leaf_covers_arity_mismatch_invalid_regions_and_rollback() -> TRes {
    let (mut m, lf, _) = build_leaf(false, false)?;
    assert_eq!(
        collect_func_regions(&m, RegionId(999)),
        vec![(RegionId(999), 0)]
    );
    let lb = m.funcs.get(lf).unwrap().body;
    let saved = std::mem::take(&mut m.regions.get_mut(lb).unwrap().params);
    assert_eq!(inline_small_leaf_calls(&mut m).calls_inlined, 0);
    m.regions.get_mut(lb).unwrap().params = saved;
    m.regions.get_mut(lb).unwrap().results[0] = ValueId(9999);
    assert_eq!(inline_small_leaf_calls(&mut m).calls_inlined, 0);

    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let (lf2, lr, lpv) = b.begin_function(intr.intern("lf"), &[ps()], false, sp())?;
    let mut v = lpv[0];
    for _ in 0..10 {
        let (_, o) = b.emit_const(lr, ConstVal::Int(Int::from(1)), fi(), sp())?;
        v = b.emit_prim(lr, PrimOp::Add, &[v, o], fi(), sp())?.1;
    }
    b.set_region_results(lr, &[v])?;
    let (mf, mr, mpv) = b.begin_function(intr.intern("m"), &[ps()], true, sp())?;
    let mut mv = mpv[0];
    for _ in 0..30 {
        mv = b
            .emit_apply(mr, ApplyTarget::Direct(lf2), &[mv], &[fi()], sp())?
            .1[0];
    }
    b.set_region_results(mr, &[mv])?;
    b.set_entry(mf);
    let rep = inline_small_leaf_calls(&mut b.finish());
    assert!(rep.calls_inlined > 0 && rep.calls_inlined <= 30);

    // Cover self-recursion skip, Lambda/ParFork traversal, invalid nested Gamma branch, and invalid caller body.
    let mut intr2 = Interner::new();
    let mut b2 = ModuleBuilder::new();
    let (lf_s, lr_s, lp_s) = b2.begin_function(intr2.intern("self_rec"), &[ps()], false, sp())?;
    let (_, one_s) = b2.emit_const(lr_s, ConstVal::Int(Int::from(1)), fi(), sp())?;
    let (_, self_o) = b2.emit_apply(lr_s, ApplyTarget::Direct(lf_s), &[lp_s[0]], &[fi()], sp())?;
    let (_, add_s) = b2.emit_prim(lr_s, PrimOp::Add, &[self_o[0], one_s], fi(), sp())?;
    b2.set_region_results(lr_s, &[add_s])?;
    let (lam_r, lam_p) = b2.create_region(RegionKind::Lambda, &[ps()])?;
    let (_, lam_o) = b2.emit_apply(lam_r, ApplyTarget::Direct(lf_s), &[lam_p[0]], &[fi()], sp())?;
    b2.set_region_results(lam_r, &lam_o)?;
    let (pf_r, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pf_c) = b2.emit_const(pf_r, ConstVal::Int(Int::from(0)), fi(), sp())?;
    b2.set_region_results(pf_r, &[pf_c])?;
    let (mf2, mr2, mp2) = b2.begin_function(intr2.intern("caller2"), &[ps()], true, sp())?;
    let _ = b2.emit_lambda(mr2, lam_r, 1, 1, &[], fi(), sp())?;
    let (_, pf_o) = b2.emit_par_fork(
        mr2,
        zed_zir::ParForkEmitSpec {
            join_mode: zed_zir::JoinMode::All,
            fork_mode: zed_zir::ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[pf_r, pf_r],
            branch_quanta: vec![zed_zir::WorkQuantum::ZERO, zed_zir::WorkQuantum::ZERO],
            out_facts: &[fi(), fi()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;
    let (_, gc) = b2.emit_const(
        mr2,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, go) = b2.emit_gamma(mr2, gc, &[], &[pf_r, pf_r], &[fi()], sp())?;
    let (eb_r, ebp) = b2.create_region(RegionKind::ElseBody, &[ps()])?;
    b2.set_region_results(eb_r, &[ebp[0]])?;
    let (ea_r, _) = b2.create_region(RegionKind::ElseHandler, &[ps(), ps()])?;
    let (_, ea_c) = b2.emit_const(ea_r, ConstVal::Int(Int::from(2)), fi(), sp())?;
    b2.set_region_results(ea_r, &[ea_c])?;
    let (ed_r, _) = b2.create_region(RegionKind::ElseHandler, &[ps(), ps()])?;
    let (_, ed_c) = b2.emit_const(ed_r, ConstVal::Int(Int::from(3)), fi(), sp())?;
    b2.set_region_results(ed_r, &[ed_c])?;
    let (_, eo) = b2.emit_else_handle(
        mr2,
        eb_r,
        &[ElseArm {
            atom: intr2.intern("err"),
            handler: ea_r,
        }],
        Some(ed_r),
        &[mp2[0]],
        &[fi()],
        sp(),
    )?;
    let (ok_lf, ok_lr, ok_lp) = b2.begin_function(intr2.intern("ok_leaf"), &[ps()], false, sp())?;
    b2.set_region_results(ok_lr, &[ok_lp[0]])?;
    // Mismatched arity (2 args to 1-param leaf) hits inputs.len() != callee_reg.params.len() continue.
    let (_, mis_o) = b2.emit_apply(
        mr2,
        ApplyTarget::Direct(ok_lf),
        &[mp2[0], mp2[0]],
        &[fi()],
        sp(),
    )?;
    let (_, sum2) = b2.emit_prim(mr2, PrimOp::Add, &[pf_o[0], go[0]], fi(), sp())?;
    let (_, sum3) = b2.emit_prim(mr2, PrimOp::Add, &[sum2, eo[0]], fi(), sp())?;
    let (_, sum4) = b2.emit_prim(mr2, PrimOp::Add, &[sum3, mis_o[0]], fi(), sp())?;
    b2.set_region_results(mr2, &[sum4])?;
    b2.set_entry(mf2);
    let mut m2 = b2.finish();
    assert!(collect_func_regions(&m2, mr2).len() >= 6);
    assert_eq!(inline_small_leaf_calls(&mut m2).calls_inlined, 0);
    // Invalid entry causes validate_module(compacted) to fail and roll back cleanly (`None => (0, 0)`).
    let mut m_bad_val = build_leaf(false, false)?.0;
    m_bad_val.entry = Some(FuncId(999));
    assert_eq!(inline_small_leaf_calls(&mut m_bad_val).calls_inlined, 0);
    // Invalid nested Gamma branch inside leaf -> leaf_inline_cost hits `module.regions.get(rid)?` None.
    let mut m3 = build_leaf(true, false)?.0;
    // Non-matching foreign_imports entry covers the false branch of `fi.func == fid`.
    m3.foreign_imports.push(ZirForeignImport {
        func: FuncId(99),
        library: "m".into(),
        symbol: "sin".into(),
        isolated: false,
        commutes_all: false,
        params: vec![],
        param_consumes: vec![],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    assert!(leaf_inline_cost(&m3, FuncId(0)).is_some());
    // Cover ElseHandle default_arm in both leaf_inline_cost and collect_func_regions + budget cap.
    let mut m_def = m3.clone();
    let dreg = m_def
        .regions
        .iter_enumerated()
        .find(|(_, r)| r.kind == RegionKind::ElseHandler)
        .map(|(rid, _)| rid)
        .expect("else handler region");
    let lbody0 = m_def.funcs.get(FuncId(0)).unwrap().body;
    for &nid in &m_def.regions.get(lbody0).unwrap().nodes.clone() {
        if let Some(n) = m_def.nodes.get_mut(nid)
            && let NodeKind::ElseHandle {
                ref mut default_arm,
                ..
            } = n.kind
        {
            *default_arm = Some(dreg);
        }
    }
    assert!(leaf_inline_cost(&m_def, FuncId(0)).is_some());
    let _ = inline_small_leaf_calls(&mut m_def);
    let lbody = m3.funcs.get(FuncId(0)).unwrap().body;
    for &nid in &m3.regions.get(lbody).unwrap().nodes.clone() {
        if let Some(n) = m3.nodes.get_mut(nid)
            && let NodeKind::ElseHandle { ref mut body, .. } = n.kind
        {
            *body = RegionId(999);
        }
    }
    assert!(leaf_inline_cost(&m3, FuncId(0)).is_none());
    m3.funcs.get_mut(FuncId(1)).unwrap().body = RegionId(999);
    assert_eq!(inline_small_leaf_calls(&mut m3).calls_inlined, 0);
    // Cover per-caller MAX_INLINED_NODES_PER_FUNC budget cap + cryptosafe caller + ddg_ranks early return.
    let (mut m_cap, _, _) = build_leaf(false, false)?;
    let caller_reg = m_cap.funcs.get(FuncId(1)).unwrap().body;
    let call_nid0 = m_cap
        .regions
        .get(caller_reg)
        .unwrap()
        .nodes
        .iter()
        .copied()
        .find(|&n| {
            matches!(
                m_cap.nodes.get(n).map(|x| x.kind),
                Some(NodeKind::Apply { .. })
            )
        })
        .expect("apply node in caller");
    for _ in 0..300 {
        m_cap
            .regions
            .get_mut(caller_reg)
            .unwrap()
            .nodes
            .push(call_nid0);
    }
    let _ = inline_small_leaf_calls(&mut m_cap);
    let (mut m_cs, _, _) = build_leaf(false, false)?;
    m_cs.cryptosafe_funcs.push(FuncId(1));
    assert_eq!(inline_small_leaf_calls(&mut m_cs).calls_inlined, 0);
    let (mut m_ddg, _, _) = build_leaf(false, false)?;
    m_ddg.ddg_ranks.push(zed_zir::ValueDdgRank {
        value: ValueId(0),
        version_rank: zed_zir::VersionRank::new(0, 1),
        edge_rank: zed_zir::DdgEdgeRank::Tier1Static,
        source: None,
    });
    assert_eq!(inline_small_leaf_calls(&mut m_ddg).calls_inlined, 0);
    // Cover callee_fid == caller_fid skip, non-matching special-func loops, Gamma in leaf,
    // MAX_LEAF_INLINE_NODES overflow, and invalid callee_def/callee_reg guards.
    let self_costs = vec![Some(1usize); m2.funcs.len()];
    let _ = collect_inline_sites(&m2, &self_costs);
    let (mut m_sp, lf_sp, mf_sp) = build_leaf(false, false)?;
    m_sp.tier_variants.push(TierVariantEntry {
        base_func: FuncId(99),
        tier_idx: 0,
        variant_func: FuncId(98),
    });
    m_sp.linalg_tags.push(ZirLinalgTag {
        func: FuncId(99),
        op: ZirLinalgOp::MatmulDense {
            m: None,
            k: None,
            n: None,
            swizzle: None,
        },
        layout: None,
        dim_mismatch_atom: Interner::new().intern("e"),
        singular_atom: Interner::new().intern("e"),
    });
    m_sp.ad_sites.push(ZirAdSite {
        func: FuncId(99),
        primal_func: FuncId(98),
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    assert!(leaf_inline_cost(&m_sp, lf_sp).is_some());
    // Cover total_nodes > MAX_LEAF_INLINE_NODES return None.
    let lb_sp = m_sp.funcs.get(lf_sp).unwrap().body;
    let n0 = m_sp.regions.get(lb_sp).unwrap().nodes[0];
    for _ in 0..30 {
        m_sp.regions.get_mut(lb_sp).unwrap().nodes.push(n0);
    }
    assert!(leaf_inline_cost(&m_sp, lf_sp).is_none());
    // Cover Gamma inside leaf_inline_cost + variant_func match (base_func != fid).
    let (mut m_gm, lf_gm, mf_gm) = build_leaf(false, false)?;
    m_gm.tier_variants.push(TierVariantEntry {
        base_func: mf_gm,
        tier_idx: 1,
        variant_func: lf_gm,
    });
    assert!(leaf_inline_cost(&m_gm, lf_gm).is_none());
    m_gm.tier_variants.clear();
    let lb_gm = m_gm.funcs.get(lf_gm).unwrap().body;
    let br_start = m_gm.region_pool.len() as u32;
    m_gm.region_pool.push(lb_gm);
    let gnid = m_gm.nodes.push(zed_zir::Node {
        region: lb_gm,
        kind: NodeKind::Gamma {
            branches: zed_zir::IdSpan {
                start: br_start,
                len: 1,
            },
        },
        inputs: zed_zir::IdSpan { start: 0, len: 0 },
        outputs: zed_zir::IdSpan { start: 0, len: 0 },
    });
    m_gm.regions.get_mut(lb_gm).unwrap().nodes.push(gnid);
    // Cyclic Gamma hits MAX_LEAF_INLINE_NODES after traversing NodeKind::Gamma branch!
    assert!(leaf_inline_cost(&m_gm, lf_gm).is_none());
    // Cover collect_inline_sites callee_reg None guard directly.
    m_gm.funcs.get_mut(lf_gm).unwrap().body = RegionId(999);
    let _ = collect_inline_sites(&m_gm, &[Some(1), Some(1)]);
    let _ = mf_sp;
    Ok(())
}

#[test]
fn cov_intrinsic_vec_all_arches_and_tiers() -> Result<(), Box<dyn std::error::Error>> {
    use zed_zir::{CpuTierSpec, TargetArch as A, ZirModule, cpu_feat as f};
    let mk = |a, m, w, c| CpuTierSpec {
        name: "t".into(),
        arch: a,
        req_mask: m,
        vector_width_bits: w,
        ct_dit_active: c,
    };
    let ts = [
        mk(A::X86_64, 0, 128, false),
        mk(A::X86_64, f::AVX2 | f::FMA, 256, false),
        mk(A::X86_64, f::X86_V4_PLUS | f::AES | f::PCLMULQDQ, 512, true),
        mk(A::Aarch64, f::NEON, 128, true),
        mk(A::Aarch64, f::ARM_SVE2, 256, true),
        mk(A::ArmSoftfp, 0, 64, false),
        mk(A::ArmSoftfp, f::NEON, 128, false),
        mk(A::Wasm32, 0, 64, false),
        mk(A::Wasm32, f::WASM_SIMD128, 128, false),
        mk(A::Riscv64, 0, 64, false),
    ];
    for t in &ts {
        let _ = crate::simd_target_for_tier(t);
        let _ = crate::tier_wrapper_tile_and_unroll(t);
    }
    assert_eq!(crate::tier_wrapper_tile_and_unroll(&ts[2]), (64, 8));
    assert_eq!(crate::tier_wrapper_tile_and_unroll(&ts[1]), (32, 4));
    assert_eq!(crate::tier_wrapper_tile_and_unroll(&ts[5]), (8, 1));
    let mut m = ZirModule::new();
    let e = crate::SimdElemKind::I64;
    assert_eq!(
        crate::plan_multi_tier_vectorization(&m, None, e, false)?.len(),
        1
    );
    assert!(
        crate::plan_tier_vectorization(&m, &ts[0], None, e, true)?
            .loop_plan
            .is_none()
    );
    assert!(
        crate::plan_tier_vectorization(&m, &ts[2], None, e, true)?
            .loop_plan
            .is_some()
    );
    m.cpu_tiers = ts.to_vec();
    assert_eq!(
        crate::plan_multi_tier_vectorization(&m, None, e, false)?.len(),
        ts.len()
    );
    Ok(())
}
