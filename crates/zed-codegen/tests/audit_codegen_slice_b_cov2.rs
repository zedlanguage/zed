//! Second targeted Slice B coverage suite closing remaining `zed-codegen` regions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::approx_math::{
    ApproxDomain, ApproxFloatKind, ApproxMathError, ApproxMathOp, ApproxMathPlan, PolyEvalScheme,
    PwlTable, RemezFuncKind, compile_approx_kernel_jit, emit_approx_kernel_object,
    inspect_approx_kernel_codegen,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{
    AtomTable, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel, dump_module_clif,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, DomainSummary, EdgeFact, IntInterval, IntrinsicId,
    IntrinsicTag, ModuleBuilder, ParamSpec, RegionKind, TargetArch, TierVariantEntry, ZirLinalgOp,
    ZirLinalgTag, ZirStructuredKind, ZirType, cpu_feat, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

fn mk_approx(symbol: &str, op: ApproxMathOp) -> ApproxMathPlan {
    ApproxMathPlan {
        symbol: symbol.to_owned(),
        target: TargetKind::X86_64Avx2,
        op,
        is_cryptosafe: false,
        plan_digest: [0u8; 32],
    }
}

#[test]
fn slice_b_cov2_approx_emit_invalid_domains_and_entrypoints() -> Res {
    let bad_dom = ApproxDomain { lo: 2.0, hi: 1.0 };
    let good_dom = ApproxDomain::new(0.0, 1.0)?;

    let p_remez_bad_dom = mk_approx(
        "t_rbd",
        ApproxMathOp::RemezPoly {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: bad_dom,
            elide_range_reduction: true,
            degree: 2,
            coeffs_bits: vec![1.0_f64.to_bits()],
            scheme: PolyEvalScheme::Horner,
            proved_max_abs_err: 1e-6,
            proved_max_rel_err: 1e-6,
        },
    );
    assert!(matches!(
        compile_approx_kernel_jit(&p_remez_bad_dom, OptLevel::Speed),
        Err(ApproxMathError::InvalidDomain { .. })
    ));
    assert!(emit_approx_kernel_object(&p_remez_bad_dom, OptLevel::Speed).is_err());
    assert!(inspect_approx_kernel_codegen(&p_remez_bad_dom, OptLevel::Speed).is_err());

    let good_table = PwlTable {
        lo: 0.0,
        hi: 1.0,
        segments: 4,
        inv_step: 4.0,
        entries_f64: vec![0.0; 8],
        entries_f32: vec![0.0; 8],
    };
    let p_pwl_bad_dom = mk_approx(
        "t_pbd",
        ApproxMathOp::PwlLut {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: bad_dom,
            table: good_table.clone(),
            proved_max_abs_err: 1e-4,
        },
    );
    assert!(matches!(
        compile_approx_kernel_jit(&p_pwl_bad_dom, OptLevel::Speed),
        Err(ApproxMathError::InvalidDomain { .. })
    ));

    let mut bad_tbl_dom = good_table;
    bad_tbl_dom.lo = 2.0;
    bad_tbl_dom.hi = 1.0;
    let p_pwl_bad_tbl = mk_approx(
        "t_pbt",
        ApproxMathOp::PwlLut {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: good_dom,
            table: bad_tbl_dom,
            proved_max_abs_err: 1e-4,
        },
    );
    assert!(matches!(
        compile_approx_kernel_jit(&p_pwl_bad_tbl, OptLevel::Speed),
        Err(ApproxMathError::InvalidDomain { .. })
    ));
    Ok(())
}

#[test]
fn slice_b_cov2_intrinsics_v3_native_and_scc_overrides() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let i_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i64::MIN), Int::from(i64::MAX)),
    ));
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);

    let bit1_ops = [
        ("v3_clz", IntrinsicId::BitClz),
        ("v3_ctz", IntrinsicId::BitCtz),
        ("v3_bitrev", IntrinsicId::BitBitreverse),
    ];
    let bit2_ops = [
        ("v3_rotl", IntrinsicId::BitRotl),
        ("v3_rotr", IntrinsicId::BitRotr),
    ];
    let math1_ops = [
        ("v3_floor", IntrinsicId::MathFloor),
        ("v3_ceil", IntrinsicId::MathCeil),
        ("v3_trunc", IntrinsicId::MathTrunc),
        ("v3_round", IntrinsicId::MathRoundEven),
    ];
    let math2_ops = [
        ("v3_copysign", IntrinsicId::MathCopysign),
        ("v3_min", IntrinsicId::MathMinIeee),
        ("v3_max", IntrinsicId::MathMaxIeee),
    ];

    let mut tags = Vec::new();
    let mut call_fids = Vec::new();
    for (name, id) in bit1_ops {
        let (r, ps) = mb.create_region(RegionKind::Function, &[ParamSpec::new(i_f.clone())])?;
        mb.set_region_results(r, &[ps[0]])?;
        let fid = mb.add_function(interner.intern(name), r, true, sp)?;
        tags.push(IntrinsicTag { func: fid, id });
        call_fids.push((fid, 1, 0));
    }
    for (name, id) in bit2_ops {
        let (r, ps) = mb.create_region(
            RegionKind::Function,
            &[ParamSpec::new(i_f.clone()), ParamSpec::new(i_f.clone())],
        )?;
        mb.set_region_results(r, &[ps[0]])?;
        let fid = mb.add_function(interner.intern(name), r, true, sp)?;
        tags.push(IntrinsicTag { func: fid, id });
        call_fids.push((fid, 2, 0));
    }
    for (name, id) in math1_ops {
        let (r, ps) = mb.create_region(RegionKind::Function, &[ParamSpec::new(f64_f.clone())])?;
        mb.set_region_results(r, &[ps[0]])?;
        let fid = mb.add_function(interner.intern(name), r, true, sp)?;
        tags.push(IntrinsicTag { func: fid, id });
        call_fids.push((fid, 1, 1));
    }
    for (name, id) in math2_ops {
        let (r, ps) = mb.create_region(
            RegionKind::Function,
            &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
        )?;
        mb.set_region_results(r, &[ps[0]])?;
        let fid = mb.add_function(interner.intern(name), r, true, sp)?;
        tags.push(IntrinsicTag { func: fid, id });
        call_fids.push((fid, 2, 1));
    }
    let (r_f32, ps_f32) =
        mb.create_region(RegionKind::Function, &[ParamSpec::new(f32_f.clone())])?;
    mb.set_region_results(r_f32, &[ps_f32[0]])?;
    let f32_fid = mb.add_function(interner.intern("v3_floor_f32"), r_f32, true, sp)?;
    tags.push(IntrinsicTag {
        func: f32_fid,
        id: IntrinsicId::MathFloor,
    });

    // Base & tier-1 caller with X86_V3 mask so every Bit/Math intrinsic lowers natively!
    let mk_caller = |mb: &mut ModuleBuilder,
                     interner: &mut Interner,
                     name: &str|
     -> Result<zed_zir::FuncId, Box<dyn Error>> {
        let (rm, psm) = mb.create_region(
            RegionKind::Function,
            &[
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(f64_f.clone()),
                ParamSpec::new(f32_f.clone()),
            ],
        )?;
        let mut last_i = psm[0];
        let mut last_f = psm[1];
        for &(fid, arity, kind) in &call_fids {
            let args: Vec<_> = match (kind, arity) {
                (0, 1) => vec![last_i],
                (0, 2) => vec![last_i, psm[0]],
                (1, 1) => vec![last_f],
                _ => vec![last_f, psm[1]],
            };
            let out_f = if kind == 0 {
                i_f.clone()
            } else {
                f64_f.clone()
            };
            let (_, res) = mb.emit_apply(rm, ApplyTarget::Direct(fid), &args, &[out_f], sp)?;
            if kind == 0 {
                last_i = res[0];
            } else {
                last_f = res[0];
            }
        }
        let (_, _) = mb.emit_apply(
            rm,
            ApplyTarget::Direct(f32_fid),
            &[psm[2]],
            std::slice::from_ref(&f32_f),
            sp,
        )?;
        mb.set_region_results(rm, &[last_i])?;
        Ok(mb.add_function(interner.intern(name), rm, true, sp)?)
    };
    let base_fid = mk_caller(&mut mb, &mut interner, "v3_caller_base")?;
    let t0_fid = mk_caller(&mut mb, &mut interner, "v3_caller_t0")?;
    let t1_fid = mk_caller(&mut mb, &mut interner, "v3_caller_t1")?;

    // Mutual recursion pair for FuelSccPlan::from_overrides with two limits in same SCC.
    let (ra, psa) = mb.create_region(RegionKind::Function, &[ParamSpec::new(i_f.clone())])?;
    let (rb, psb) = mb.create_region(RegionKind::Function, &[ParamSpec::new(i_f.clone())])?;
    let fa_fid = mb.add_function(interner.intern("scc_a"), ra, true, sp)?;
    let fb_fid = mb.add_function(interner.intern("scc_b"), rb, true, sp)?;
    let (_, ra_out) = mb.emit_apply(
        ra,
        ApplyTarget::Direct(fb_fid),
        &[psa[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    mb.set_region_results(ra, &[ra_out[0]])?;
    let (_, rb_out) = mb.emit_apply(
        rb,
        ApplyTarget::Direct(fa_fid),
        &[psb[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    mb.set_region_results(rb, &[rb_out[0]])?;

    // Linalg bridge functions: Symmetric, fueled MatmulDense, and wrong-arity MatmulDense.
    let unk = EdgeFact::unknown();
    let (rl1, psl1) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    mb.set_region_results(rl1, &[psl1[0]])?;
    let l_sym = mb.add_function(interner.intern("la_sym_mm"), rl1, true, sp)?;

    let (rl2, psl2) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    mb.set_region_results(rl2, &[psl2[0]])?;
    let l_fueled = mb.add_function(interner.intern("la_fueled_mm"), rl2, true, sp)?;

    let (rl3, psl3) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk)])?;
    let (_, z) = mb.emit_const(rl3, ConstVal::Int(Int::from(0)), i_f, sp)?;
    mb.set_region_results(rl3, &[z])?;
    let _ = psl3;
    let l_bad_arity = mb.add_function(interner.intern("la_bad_arity"), rl3, true, sp)?;

    mb.set_entry(base_fid);
    let mut zir = mb.finish();
    zir.intrinsics.extend(tags);
    zir.cpu_tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::X86_V3),
    ];
    zir.tier_variants.push(TierVariantEntry {
        base_func: base_fid,
        tier_idx: 0,
        variant_func: t0_fid,
    });
    zir.tier_variants.push(TierVariantEntry {
        base_func: base_fid,
        tier_idx: 1,
        variant_func: t1_fid,
    });
    zir.linalg_tags.push(ZirLinalgTag {
        func: l_sym,
        op: ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::Symmetric,
            n: None,
            rhs_cols: None,
        },
        layout: None,
        dim_mismatch_atom: interner.intern("dim_mismatch"),
        singular_atom: interner.intern("singularMatrix"),
    });
    zir.linalg_tags.push(ZirLinalgTag {
        func: l_fueled,
        op: ZirLinalgOp::MatmulDense {
            m: None,
            k: None,
            n: None,
            swizzle: None,
        },
        layout: None,
        dim_mismatch_atom: interner.intern("dim_mismatch"),
        singular_atom: interner.intern("singularMatrix"),
    });
    zir.linalg_tags.push(ZirLinalgTag {
        func: l_bad_arity,
        op: ZirLinalgOp::MatmulDense {
            m: None,
            k: None,
            n: None,
            swizzle: None,
        },
        layout: None,
        dim_mismatch_atom: interner.intern("dim_mismatch"),
        singular_atom: interner.intern("singularMatrix"),
    });

    let base_fuel = FuelLimits::new()
        .with_limit(fa_fid, 20)
        .with_limit(fb_fid, 7)
        .with_limit(l_fueled, 16);
    let scc_plan = FuelSccPlan::build(&zir, &base_fuel);
    assert_eq!(scc_plan.scc_id_of(fa_fid), scc_plan.scc_id_of(fb_fid));
    assert!(scc_plan.effective_limit(fa_fid).is_some());
    let fuel_with_overrides = base_fuel.with_scc_plan(&scc_plan);

    let rc = plan_module_rc(&zir)?;
    let _clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    let jit = JitModule::compile_with_fuel(&zir, &rc, JitConfig::default(), &fuel_with_overrides)?;
    let mut rt = RtContext::default();
    let a = OwnedWord::int(42);
    let b = OwnedWord::f64(3.5);
    let c = OwnedWord::f64(1.5);
    let out = jit.call_func_owned(base_fid, &mut rt, &[&a, &b, &c])?;
    rt.heap.release(out)?;
    rt.heap.release(a)?;
    rt.heap.release(b)?;
    rt.heap.release(c)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
