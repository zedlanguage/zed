//! Fourth targeted Slice B coverage suite (split to keep every file <= 500 LOC).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::linalg::{
    LinalgKernelOp, LinalgKernelPlan, StructuredKind, compile_linalg_kernel_jit,
};
use zed_codegen::wavefront_tiled::{
    WavefrontDispatchPolicy, WavefrontTileInputSpec, WavefrontTiled2DPlan,
    compile_wavefront_tiled_2d_jit, unswitch_wavefront_2d_interior_body,
};
use zed_codegen::{
    AtomTable, BodyBinOp, BodyInst, LoopBodyKind, LoopBodyProgram, OptLevel, dump_module_clif,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::HyperplaneSchedule;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, DomainSummary, EdgeFact, IntInterval, IntrinsicId,
    IntrinsicTag, ModuleBuilder, ParamSpec, RegionKind, TargetArch, TierVariantEntry, ZirLinalgOp,
    ZirLinalgTag, ZirStructuredKind, ZirType, cpu_feat, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

#[test]
fn slice_b_cov_linalg_dyn_structured_and_wavefront_unswitch() -> Res {
    for (idx, kind) in [
        StructuredKind::LowerTriangular,
        StructuredKind::UpperTriangular,
        StructuredKind::Symmetric,
    ]
    .into_iter()
    .enumerate()
    {
        let mm = LinalgKernelPlan::new(
            format!("dyn_smm_{idx}"),
            LinalgKernelOp::DynStructuredMatmul { kind },
        )?;
        let _jit_mm = compile_linalg_kernel_jit(&mm, OptLevel::Speed)?;

        let mv = LinalgKernelPlan::new(
            format!("dyn_smv_{idx}"),
            LinalgKernelOp::DynStructuredMatvec { kind },
        )?;
        let _jit_mv = compile_linalg_kernel_jit(&mv, OptLevel::Speed)?;
    }

    let spec = WavefrontTileInputSpec::default();
    assert_eq!(spec.extra_count, 0);
    let prog = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts: vec![
            BodyInst::Param(5),
            BodyInst::ConstInt(1),
            BodyInst::ConstInt(5),
            BodyInst::Bin(BodyBinOp::Eq, 0, 1),
            BodyInst::Bin(BodyBinOp::Ne, 0, 1),
            BodyInst::Bin(BodyBinOp::Add, 0, 2),
            BodyInst::Bin(BodyBinOp::Add, 2, 0),
            BodyInst::Param(2),
            BodyInst::Bin(BodyBinOp::And, 3, 7),
            BodyInst::Bin(BodyBinOp::Or, 4, 7),
            BodyInst::Bin(BodyBinOp::Add, 3, 4),
            BodyInst::Select {
                cond: 8,
                then_val: 5,
                else_val: 6,
            },
            BodyInst::Select {
                cond: 9,
                then_val: 11,
                else_val: 1,
            },
        ],
        result_slot: 12,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
        digest: Digest::ZERO,
    };
    let plan = unswitch_wavefront_2d_interior_body(&prog);
    assert!(plan.interior_body.is_some());
    assert!(plan.eliminated_selects >= 2);

    // Compile a WavefrontTiled2DPlan with the interior-unswitched body -> covers family_ir.rs:411-423.
    let wf_plan = WavefrontTiled2DPlan {
        symbol: "wf_unswitch_cov".to_owned(),
        schedule: HyperplaneSchedule::plan(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?,
        body: Some(prog),
        policy: WavefrontDispatchPolicy::default(),
        static_dims: None,
    };
    let _wf_jit = compile_wavefront_tiled_2d_jit(&wf_plan, OptLevel::Speed)?;
    Ok(())
}

#[test]
fn slice_b_cov2_slp_match_aot_and_dispatch_edges() -> Res {
    use zed_codegen::{AotConfig, emit_module_object};
    use zed_zir::PrimOp;

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let i_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i64::MIN), Int::from(i64::MAX)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::unknown();

    // 1. Two independent f64 Divs at different topo depths -> ssa_slp leftover pairing.
    let (rs, pss) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
    )?;
    let (_, d1) = mb.emit_prim(rs, PrimOp::Div, &[pss[0], pss[1]], f64_f.clone(), sp)?;
    let (_, t) = mb.emit_prim(rs, PrimOp::Add, &[pss[2], pss[3]], f64_f.clone(), sp)?;
    let (_, d2) = mb.emit_prim(rs, PrimOp::Div, &[t, pss[4]], f64_f.clone(), sp)?;
    let (_, sum) = mb.emit_prim(rs, PrimOp::Add, &[d1, d2], f64_f.clone(), sp)?;
    mb.set_region_results(rs, &[sum])?;
    let slp_fid = mb.add_function(interner.intern("slp_leftover_div"), rs, true, sp)?;

    // 2. Intrinsic edge cases: f32 copysign, wrong arity, wrong type, non-scalar intrinsic, cryptosafe lambda.
    let (r_cs32, p_cs32) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f32_f.clone())],
    )?;
    mb.set_region_results(r_cs32, &[p_cs32[0]])?;
    let cs32_fid = mb.add_function(interner.intern("f32_copysign"), r_cs32, true, sp)?;

    let (r_clz2, p_clz2) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(i_f.clone()), ParamSpec::new(i_f.clone())],
    )?;
    mb.set_region_results(r_clz2, &[p_clz2[0]])?;
    let clz2_fid = mb.add_function(interner.intern("clz_bad_arity"), r_clz2, true, sp)?;

    let (r_clzf, p_clzf) =
        mb.create_region(RegionKind::Function, &[ParamSpec::new(f64_f.clone())])?;
    mb.set_region_results(r_clzf, &[p_clzf[0]])?;
    let clzf_fid = mb.add_function(interner.intern("clz_bad_ty"), r_clzf, true, sp)?;

    let (r_aes, p_aes) = mb.create_region(RegionKind::Function, &[ParamSpec::new(i_f.clone())])?;
    mb.set_region_results(r_aes, &[p_aes[0]])?;
    let aes_fid = mb.add_function(interner.intern("aes_non_scalar"), r_aes, true, sp)?;

    // 3. Opposite-ownership tier dispatch (base returns owned param, t0 returns const 0 -> post_drops).
    let (r_own_b, p_own_b) =
        mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    mb.set_region_results(r_own_b, &[p_own_b[0]])?;
    let own_base = mb.add_function(interner.intern("own_base"), r_own_b, true, sp)?;

    let (r_own_0, _p_own_0) =
        mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    let (_, z0) = mb.emit_const(r_own_0, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    mb.set_region_results(r_own_0, &[z0])?;
    let own_t0 = mb.add_function(interner.intern("own_t0"), r_own_0, true, sp)?;

    let (r_own_1, p_own_1) =
        mb.create_region(RegionKind::Function, &[ParamSpec::new(unk.clone())])?;
    let (r_lam, p_lam) = mb.create_region(RegionKind::Lambda, &[ParamSpec::new(i_f.clone())])?;
    let (_, l_call) = mb.emit_apply(
        r_lam,
        ApplyTarget::Direct(aes_fid),
        &[p_lam[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    mb.set_region_results(r_lam, &[l_call[0]])?;
    let _ = mb.emit_lambda(r_own_1, r_lam, 1, 1, &[], unk.clone(), sp)?;
    let (_, has_f) = mb.emit_prim(
        r_own_1,
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
        &[],
        bool_f.clone(),
        sp,
    )?;
    let _ = has_f;
    mb.set_region_results(r_own_1, &[p_own_1[0]])?;
    let own_t1 = mb.add_function(interner.intern("own_t1"), r_own_1, true, sp)?;

    // 4. Caller exercising all intrinsic edge cases (tier-1 V3).
    let (rcall, pcall) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f32_f.clone()),
        ],
    )?;
    let (_, _) = mb.emit_apply(
        rcall,
        ApplyTarget::Direct(cs32_fid),
        &[pcall[2], pcall[2]],
        &[f32_f],
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        rcall,
        ApplyTarget::Direct(clz2_fid),
        &[pcall[0], pcall[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        rcall,
        ApplyTarget::Direct(clzf_fid),
        &[pcall[1]],
        &[f64_f],
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        rcall,
        ApplyTarget::Direct(aes_fid),
        &[pcall[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    mb.set_region_results(rcall, &[pcall[0]])?;
    let edge_caller = mb.add_function(interner.intern("edge_caller"), rcall, true, sp)?;

    // 5. Linalg Symmetric function for AOT emit_module_object -> covers lower_bridge.rs:171-172!
    let (r_la, p_la) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    mb.set_region_results(r_la, &[p_la[0]])?;
    let la_aot = mb.add_function(interner.intern("la_sym_aot"), r_la, true, sp)?;

    // 6. Gamma switch chain on RecordField (Atom scrutinee) -> covers match_gen.rs:306-309, 334-336!
    let field_tag = interner.intern("tag");
    let a0 = interner.intern("a0");
    let a1 = interner.intern("a1");
    let a2 = interner.intern("a2");
    let a3 = interner.intern("a3");
    let (rm, pm) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk)])?;
    let (_, fv) = mb.emit_prim(
        rm,
        PrimOp::RecordGet(field_tag),
        &[pm[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let atoms_list = [a0, a1, a2, a3];
    let mut cur_r = rm;
    let mut g_stack = Vec::new();
    for (idx, &sym) in atoms_list.iter().enumerate() {
        let (_, ca) = mb.emit_const(
            cur_r,
            ConstVal::Atom(sym),
            EdgeFact::typed(ZirType::Atom(Some(sym))),
            sp,
        )?;
        let (_, eq) = mb.emit_prim(cur_r, PrimOp::Eq, &[fv, ca], bool_f.clone(), sp)?;
        let (r_then, _) =
            mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
        let (_, v_hit) = mb.emit_const(
            r_then,
            ConstVal::Int(Int::from(idx as i64)),
            i_f.clone(),
            sp,
        )?;
        mb.set_region_results(r_then, &[v_hit])?;
        let (r_else, _) =
            mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])?;
        g_stack.push((cur_r, eq, r_then, r_else));
        cur_r = r_else;
    }
    let (_, v_def) = mb.emit_const(cur_r, ConstVal::Int(Int::from(-1)), i_f.clone(), sp)?;
    mb.set_region_results(cur_r, &[v_def])?;
    let mut prev_res = v_def;
    while let Some((pr, eq, r_then, r_else)) = g_stack.pop() {
        let (_, dummy) = mb.emit_const(pr, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
        let (_, g_out) = mb.emit_gamma(
            pr,
            eq,
            &[dummy],
            &[r_else, r_then],
            std::slice::from_ref(&i_f),
            sp,
        )?;
        prev_res = g_out[0];
        if pr != rm {
            mb.set_region_results(pr, &[prev_res])?;
        }
    }
    mb.set_region_results(rm, &[prev_res])?;
    let match_rec_fid = mb.add_function(interner.intern("match_rec_atom"), rm, true, sp)?;

    mb.set_entry(slp_fid);
    let mut zir = mb.finish();
    zir.intrinsics.push(IntrinsicTag {
        func: cs32_fid,
        id: IntrinsicId::MathCopysign,
    });
    zir.intrinsics.push(IntrinsicTag {
        func: clz2_fid,
        id: IntrinsicId::BitClz,
    });
    zir.intrinsics.push(IntrinsicTag {
        func: clzf_fid,
        id: IntrinsicId::BitClz,
    });
    zir.intrinsics.push(IntrinsicTag {
        func: aes_fid,
        id: IntrinsicId::CryptoAesEncRound,
    });
    zir.cryptosafe_funcs.push(edge_caller);
    zir.cpu_tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::X86_V3),
    ];
    zir.tier_variants.push(TierVariantEntry {
        base_func: own_base,
        tier_idx: 0,
        variant_func: own_t0,
    });
    zir.tier_variants.push(TierVariantEntry {
        base_func: own_base,
        tier_idx: 1,
        variant_func: own_t1,
    });
    zir.linalg_tags.push(ZirLinalgTag {
        func: la_aot,
        op: ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Symmetric,
            n: None,
            rhs_cols: None,
        },
        layout: None,
        dim_mismatch_atom: interner.intern("dimensionMismatch"),
        singular_atom: interner.intern("singularMatrix"),
    });

    let rc = plan_module_rc(&zir)?;
    let _clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    let aot = emit_module_object(&zir, &rc, None, Some(&interner), &AotConfig::default())?;
    assert!(!aot.bytes.is_empty());
    let _ = match_rec_fid;
    Ok(())
}
