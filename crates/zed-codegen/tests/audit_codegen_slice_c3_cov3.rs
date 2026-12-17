//! Coverage and soundness tests for `zed-codegen` Slice C3.

use std::path::Path;
use zed_codegen::{
    AffineSimdStripKernelSpec, AffineStripCombine, AffineStripElem, AotConfig, AtomTable,
    FuelLimits, JitConfig, JitModule, OptLevel, dump_affine_wavefront_simd_clif,
    emit_module_object,
    gpu::{GpuTarget, compile_gpu},
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, DomainSummary, EdgeFact, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ValueDdgRank, VersionRank, ZirType, plan_module_rc,
};

#[test]
fn gpu_wavefront_affine_overflow_and_tiled_family() -> Result<(), Box<dyn std::error::Error>> {
    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let int_f =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(0i64.into()),
            hi: Some(1000i64.into()),
        }));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));

    let mut bg = ModuleBuilder::new();
    let (fg, rg, _) = bg.begin_function(intr.intern("g"), &[], true, sp)?;
    let (_, cg) = bg.emit_const(rg, ConstVal::Int(1i64.into()), int_f.clone(), sp)?;
    bg.set_region_results(rg, &[cg])?;
    bg.set_entry(fg);
    let zg = bg.finish();
    assert!(
        compile_gpu(
            &zg,
            &intr,
            AtomTable::default(),
            GpuTarget::Cuda,
            false,
            Path::new("/tmp/zed_c3_err.ptx"),
            || Err("cert".to_owned()),
        )
        .is_err()
    );

    let ovf_spec = AffineSimdStripKernelSpec {
        dims: vec![2, 10_000_000_000],
        normal: vec![1, 1],
        deps: vec![vec![i32::MAX, 0]],
        weights: vec![1],
        cost_dep: None,
        combine: AffineStripCombine::MinPlus,
        elem: AffineStripElem::I64X2,
        symbol: "ovf".to_owned(),
    };
    assert!(dump_affine_wavefront_simd_clif(&ovf_spec).is_err());

    // Valid 2D wavefront family + matching ThetaLoopPlan compiled via BOTH JIT and AOT ObjectModule
    let mut b = ModuleBuilder::new();
    let (p_i, p_a) = (ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone()));
    let (fid, root, rps) = b.begin_function(
        intr.intern("wf"),
        &[
            p_a.clone(),
            p_a.clone(),
            p_a.clone(),
            p_i.clone(),
            p_i.clone(),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(0i64.into()), int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(1i64.into()), int_f.clone(), sp)?;
    let (ob, ops) = b.create_region(
        RegionKind::ThetaBody,
        &[p_i.clone(), p_a.clone(), p_a.clone(), p_a.clone()],
    )?;
    let (ib, ips) = b.create_region(RegionKind::ThetaBody, &[p_i.clone(), p_a.clone()])?;
    let (_, j1) = b.emit_prim(ib, PrimOp::Sub, &[ips[0], c1], int_f.clone(), sp)?;
    let (_, up) = b.emit_prim(ib, PrimOp::ArrayGet, &[ops[1], ips[0]], int_f.clone(), sp)?;
    let (_, lf) = b.emit_prim(ib, PrimOp::ArrayGet, &[ips[1], j1], int_f.clone(), sp)?;
    let (_, sm) = b.emit_prim(ib, PrimOp::Add, &[up, lf], int_f.clone(), sp)?;
    let (_, cn) = b.emit_prim(
        ib,
        PrimOp::ArraySet,
        &[ips[1], ips[0], sm],
        arr_f.clone(),
        sp,
    )?;
    let (_, jn) = b.emit_prim(ib, PrimOp::Add, &[ips[0], c1], int_f.clone(), sp)?;
    let (_, cj) = b.emit_prim(ib, PrimOp::Le, &[jn, rps[4]], bool_f.clone(), sp)?;
    b.set_region_results(ib, &[cj, jn, cn])?;
    let (_, pi_next) = b.emit_prim(ob, PrimOp::Add, &[ops[0], c1], int_f.clone(), sp)?;
    let (_, ci_v) = b.emit_prim(ob, PrimOp::Le, &[pi_next, rps[3]], bool_f, sp)?;
    let (_, c0_set) = b.emit_prim(
        ob,
        PrimOp::ArraySet,
        &[ops[2], c0, ops[0]],
        arr_f.clone(),
        sp,
    )?;
    let (_, in_outs) = b.emit_theta(ob, ib, &[c1, c0_set], &[int_f.clone(), arr_f.clone()], sp)?;
    let (_, last_v) = b.emit_prim(
        ob,
        PrimOp::ArrayGet,
        &[in_outs[1], rps[4]],
        int_f.clone(),
        sp,
    )?;
    let (_, col_out) = b.emit_prim(ob, PrimOp::ArrayPush, &[ops[3], last_v], arr_f.clone(), sp)?;
    b.set_region_results(ob, &[ci_v, pi_next, in_outs[1], ops[1], col_out])?;
    let (_, o_outs) = b.emit_theta(
        root,
        ob,
        &[c1, rps[0], rps[1], rps[2]],
        &[int_f, arr_f.clone(), arr_f.clone(), arr_f],
        sp,
    )?;
    b.set_region_results(root, &[o_outs[1]])?;
    let mut wz = b.finish();
    let topo = [
        rps[0], rps[1], rps[2], rps[3], rps[4], c0, c1, ops[0], ops[1], ops[2], ops[3], c0_set,
        ips[0], ips[1], j1, up, lf, sm, cn, jn, cj, in_outs[0], in_outs[1], pi_next, ci_v, last_v,
        col_out, o_outs[0], o_outs[1], o_outs[2], o_outs[3],
    ];
    for (idx, &v) in topo.iter().enumerate() {
        wz.ddg_ranks.push(ValueDdgRank {
            value: v,
            version_rank: VersionRank::new(0, idx as u64 + 1),
            edge_rank: DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 },
            source: None,
        });
    }

    let wrc = plan_module_rc(&wz)?;
    let atoms = AtomTable::from_interner(&mut intr);
    let _ = JitModule::compile(
        &wz,
        &wrc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let _ = emit_module_object(
        &wz,
        &wrc,
        None,
        Some(&intr),
        &AotConfig {
            atoms,
            ..AotConfig::default()
        },
    )?;
    Ok(())
}

#[test]
fn tail_return_call_stack_guard_match_gen_and_scalar_ret_edges()
-> Result<(), Box<dyn std::error::Error>> {
    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let int_f =
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval {
            lo: Some(0i64.into()),
            hi: Some(1000i64.into()),
        }));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let any_f = EdgeFact::unknown();

    // 1. tail_return_call: mutually recursive tail_f / tail_g (neither inlined) where tail_f has BOTH
    //    a non-tail recursive call (needs_stack_guard = true) AND a direct tail return_call to tail_g
    //    taking an Owned Str parameter (consumed via TupleMake in tail_g).
    let mut b = ModuleBuilder::new();
    let (fg, rg, gps) = b.begin_function(
        intr.intern("tail_g"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        sp,
    )?;
    let (ff, rf, fps) = b.begin_function(
        intr.intern("tail_f"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        sp,
    )?;
    let (_, g_c0) = b.emit_const(rg, ConstVal::Int(0i64.into()), int_f.clone(), sp)?;
    let (_, g_pos) = b.emit_prim(rg, PrimOp::Gt, &[gps[0], g_c0], bool_f.clone(), sp)?;
    let (gr_t, gt_ps) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
    )?;
    let (_, gt_v) = b.emit_apply(
        gr_t,
        ApplyTarget::Direct(ff),
        &[gt_ps[0], gt_ps[1]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(gr_t, &[gt_v[0]])?;
    let (gr_e, ge_ps) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
    )?;
    let (_, ge_tup) = b.emit_prim(
        gr_e,
        PrimOp::TupleMake,
        &[ge_ps[0], ge_ps[1]],
        any_f.clone(),
        sp,
    )?;
    b.set_region_results(gr_e, &[ge_tup])?;
    let (_, gg_out) = b.emit_gamma(
        rg,
        g_pos,
        &[gps[0], gps[1]],
        &[gr_e, gr_t],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(rg, &[gg_out[0]])?;

    let (_, c0) = b.emit_const(rf, ConstVal::Int(0i64.into()), int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(rf, ConstVal::Int(1i64.into()), int_f.clone(), sp)?;
    let (_, is_pos) = b.emit_prim(rf, PrimOp::Gt, &[fps[0], c0], bool_f.clone(), sp)?;
    let (rt, tps) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
    )?;
    let (_, nm1) = b.emit_prim(rt, PrimOp::Sub, &[tps[0], c1], int_f.clone(), sp)?;
    let (_, nt_rec_v) = b.emit_apply(
        rt,
        ApplyTarget::Direct(ff),
        &[nm1, tps[1]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    let (_, nt_tup) = b.emit_prim(rt, PrimOp::TupleMake, &[nt_rec_v[0], c1], any_f.clone(), sp)?;
    b.set_region_results(rt, &[nt_tup])?;
    let (re, eps) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
    )?;
    let (_, tc_v) = b.emit_apply(
        re,
        ApplyTarget::Direct(fg),
        &[eps[0], eps[1]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(re, &[tc_v[0]])?;
    let (_, g_out) = b.emit_gamma(
        rf,
        is_pos,
        &[fps[0], fps[1]],
        &[re, rt],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(rf, &[g_out[0]])?;

    // 2. scalar_ret: called helpers with dup record keys (line 215) & boxed record vals (line 227)
    let k0 = intr.intern("a");
    let k1 = intr.intern("b");
    let (f_dup, r_dup, dps) = b.begin_function(
        intr.intern("rec_dup"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, ak0) = b.emit_const(r_dup, ConstVal::Atom(k0), any_f.clone(), sp)?;
    let (_, rdup) = b.emit_prim(
        r_dup,
        PrimOp::RecordMake,
        &[ak0, dps[0], ak0, dps[0]],
        any_f.clone(),
        sp,
    )?;
    b.set_region_results(r_dup, &[rdup])?;
    let (f_box, r_box, bps) = b.begin_function(
        intr.intern("rec_box"),
        &[ParamSpec::new(str_f.clone())],
        false,
        sp,
    )?;
    let (_, bk0) = b.emit_const(r_box, ConstVal::Atom(k0), any_f.clone(), sp)?;
    let (_, bk1) = b.emit_const(r_box, ConstVal::Atom(k1), any_f.clone(), sp)?;
    let (_, rbox) = b.emit_prim(
        r_box,
        PrimOp::RecordMake,
        &[bk0, bps[0], bk1, bps[0]],
        any_f.clone(),
        sp,
    )?;
    b.set_region_results(r_box, &[rbox])?;
    let (_, r_sr, sr_ps) = b.begin_function(
        intr.intern("sr_caller"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f)],
        true,
        sp,
    )?;
    let (_, d_out) = b.emit_apply(
        r_sr,
        ApplyTarget::Direct(f_dup),
        &[sr_ps[0]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    let (_, b_out) = b.emit_apply(
        r_sr,
        ApplyTarget::Direct(f_box),
        &[sr_ps[1]],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    let (_, pair_out) = b.emit_prim(
        r_sr,
        PrimOp::TupleMake,
        &[d_out[0], b_out[0]],
        any_f.clone(),
        sp,
    )?;
    b.set_region_results(r_sr, &[pair_out])?;

    // 3. match_gen: 3-arm SwitchKind::Int on Bool scrutinee + forwarded UnboxedI64 -> BoxedWord param
    let (_, r_mg, mps) = b.begin_function(
        intr.intern("mg_edge"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, k_1) = b.emit_const(r_mg, ConstVal::Int(1i64.into()), int_f.clone(), sp)?;
    let (_, eq1) = b.emit_prim(r_mg, PrimOp::Eq, &[mps[0], k_1], bool_f.clone(), sp)?;
    let (rb1, bp1) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(any_f.clone()),
        ],
    )?;
    b.set_region_results(rb1, &[bp1[1]])?;
    let (rb_e1, bpe1) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(any_f.clone()),
        ],
    )?;
    let (_, k_2) = b.emit_const(rb_e1, ConstVal::Int(2i64.into()), int_f.clone(), sp)?;
    let (_, eq2) = b.emit_prim(rb_e1, PrimOp::Eq, &[bpe1[0], k_2], bool_f.clone(), sp)?;
    let (rb2, bp2) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(any_f.clone()),
        ],
    )?;
    b.set_region_results(rb2, &[bp2[1]])?;
    let (rb_e2, bpe2) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(any_f.clone()),
        ],
    )?;
    let (_, k_3) = b.emit_const(rb_e2, ConstVal::Int(3i64.into()), int_f.clone(), sp)?;
    let (_, eq3) = b.emit_prim(rb_e2, PrimOp::Eq, &[bpe2[0], k_3], bool_f.clone(), sp)?;
    let (rb3, bp3) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(any_f.clone()),
        ],
    )?;
    b.set_region_results(rb3, &[bp3[1]])?;
    let (rb_d, bpd) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(any_f.clone()),
        ],
    )?;
    b.set_region_results(rb_d, &[bpd[1]])?;
    let (_, g3) = b.emit_gamma(
        rb_e2,
        eq3,
        &[bpe2[0], bpe2[1]],
        &[rb_d, rb3],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(rb_e2, &[g3[0]])?;
    let (_, g2) = b.emit_gamma(
        rb_e1,
        eq2,
        &[bpe1[0], bpe1[1]],
        &[rb_e2, rb2],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(rb_e1, &[g2[0]])?;
    let (_, g1) = b.emit_gamma(
        r_mg,
        eq1,
        &[mps[0], mps[1]],
        &[rb_e1, rb1],
        std::slice::from_ref(&any_f),
        sp,
    )?;
    b.set_region_results(r_mg, &[g1[0]])?;

    // 4. match_gen: 3-arm SwitchKind::Atom on RecordField scrutinee (lines 309-345)
    let a0 = intr.intern("alpha");
    let a1 = intr.intern("beta");
    let a2 = intr.intern("gamma");
    let (_, r_ma, maps) = b.begin_function(
        intr.intern("mg_atom_rec"),
        &[ParamSpec::new(any_f.clone())],
        true,
        sp,
    )?;
    let (_, rfld) = b.emit_prim(r_ma, PrimOp::RecordGet(k0), &[maps[0]], any_f.clone(), sp)?;
    let (_, ka0) = b.emit_const(r_ma, ConstVal::Atom(a0), any_f.clone(), sp)?;
    let (_, ae1) = b.emit_prim(r_ma, PrimOp::Eq, &[rfld, ka0], bool_f.clone(), sp)?;
    let (ab1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, av1) = b.emit_const(ab1, ConstVal::Int(10i64.into()), int_f.clone(), sp)?;
    b.set_region_results(ab1, &[av1])?;
    let (ae_r1, aep1) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, ka1) = b.emit_const(ae_r1, ConstVal::Atom(a1), any_f.clone(), sp)?;
    let (_, ae2) = b.emit_prim(ae_r1, PrimOp::Eq, &[aep1[0], ka1], bool_f.clone(), sp)?;
    let (ab2, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, av2) = b.emit_const(ab2, ConstVal::Int(20i64.into()), int_f.clone(), sp)?;
    b.set_region_results(ab2, &[av2])?;
    let (ae_r2, aep2) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, ka2) = b.emit_const(ae_r2, ConstVal::Atom(a2), any_f.clone(), sp)?;
    let (_, ae3) = b.emit_prim(ae_r2, PrimOp::Eq, &[aep2[0], ka2], bool_f.clone(), sp)?;
    let (ab3, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, av3) = b.emit_const(ab3, ConstVal::Int(30i64.into()), int_f.clone(), sp)?;
    b.set_region_results(ab3, &[av3])?;
    let (ab_d, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(any_f.clone())])?;
    let (_, avd) = b.emit_const(ab_d, ConstVal::Int(40i64.into()), int_f.clone(), sp)?;
    b.set_region_results(ab_d, &[avd])?;
    let (_, ag3) = b.emit_gamma(
        ae_r2,
        ae3,
        &[aep2[0]],
        &[ab_d, ab3],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(ae_r2, &[ag3[0]])?;
    let (_, ag2) = b.emit_gamma(
        ae_r1,
        ae2,
        &[aep1[0]],
        &[ae_r2, ab2],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(ae_r1, &[ag2[0]])?;
    let (_, ag1) = b.emit_gamma(r_ma, ae1, &[rfld], &[ae_r1, ab1], &[int_f], sp)?;
    b.set_region_results(r_ma, &[ag1[0]])?;

    b.set_entry(ff);
    let z = b.finish();
    let rc = plan_module_rc(&z)?;
    let atoms = AtomTable::from_interner(&mut intr);
    let _ = JitModule::compile(
        &z,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let fl = FuelLimits::new().with_limit(ff, 64).with_limit(fg, 64);
    let _ = JitModule::compile_with_fuel(
        &z,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
        &fl,
    )?;
    Ok(())
}
