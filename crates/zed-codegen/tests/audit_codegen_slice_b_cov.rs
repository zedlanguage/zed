//! Targeted Slice B coverage and edge-case verification for `zed-codegen`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::approx_math::{
    ApproxDomain, ApproxFloatKind, ApproxMathError, ApproxMathOp, ApproxMathPlan,
    BilinearKernelKind, NewtonFuncKind, NewtonStrategy, PolyEvalScheme, PwlTable, RemezFuncKind,
    compile_approx_kernel_jit,
};
use zed_codegen::quant_simd::{Int8DotMode, QuantKernelOp};
use zed_codegen::ssa_vec_backends::{
    X86IsaTier, active_x86_isa_tier, quant_isa_gate_ok, validate_quant_isa_gate,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::{AtomTable, FuelLimits, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, DomainSummary, EdgeFact, IntInterval, IntrinsicId,
    IntrinsicTag, ModuleBuilder, ParamSpec, RegionKind, TargetArch, TestIntervalSetSpec,
    TierVariantEntry, ZirInterval, ZirType, cpu_feat, emit_test_interval_set, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

fn mk_approx(symbol: &str, op: ApproxMathOp, is_cryptosafe: bool) -> ApproxMathPlan {
    ApproxMathPlan {
        symbol: symbol.to_owned(),
        target: TargetKind::X86_64Avx2,
        op,
        is_cryptosafe,
        plan_digest: [0u8; 32],
    }
}

#[test]
fn slice_b_cov_isa_gate_and_approx_math_errors() -> Res {
    assert_eq!(active_x86_isa_tier(0), X86IsaTier::BaselineSse2);
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V2_PLUS),
        X86IsaTier::V2Plus
    );
    assert_eq!(active_x86_isa_tier(cpu_feat::X86_V3), X86IsaTier::V3Avx2);
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V3_PLUS),
        X86IsaTier::V3Plus
    );
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V4_PLUS),
        X86IsaTier::V4Plus
    );
    let vnni_op = QuantKernelOp::Int8WideDot {
        mode: Int8DotMode::SignedSigned,
        require_hw_vnni_sdot: true,
    };
    assert!(!quant_isa_gate_ok(vnni_op, cpu_feat::SSSE3));
    assert!(validate_quant_isa_gate(vnni_op, cpu_feat::SSSE3).is_err());
    assert!(quant_isa_gate_ok(
        vnni_op,
        cpu_feat::SSSE3 | cpu_feat::AVX512VNNI
    ));
    assert!(validate_quant_isa_gate(vnni_op, cpu_feat::SSSE3 | cpu_feat::AVX512VNNI).is_ok());

    let dom = ApproxDomain::new(0.0, 1.0)?;
    let mk_remez = |coeffs_bits: Vec<u64>| ApproxMathOp::RemezPoly {
        func: RemezFuncKind::Exp,
        float_kind: ApproxFloatKind::F64,
        domain: dom,
        elide_range_reduction: true,
        degree: 2,
        coeffs_bits,
        scheme: PolyEvalScheme::Horner,
        proved_max_abs_err: 1e-6,
        proved_max_rel_err: 1e-6,
    };

    assert!(matches!(
        compile_approx_kernel_jit(
            &mk_approx("t_rc", mk_remez(vec![1.0_f64.to_bits()]), true),
            OptLevel::Speed
        ),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    assert!(matches!(
        compile_approx_kernel_jit(&mk_approx("t_re", mk_remez(vec![]), false), OptLevel::Speed),
        Err(ApproxMathError::SliceLengthMismatch {
            expected: 1,
            got: 0
        })
    ));
    assert!(matches!(
        compile_approx_kernel_jit(
            &mk_approx("t_rn", mk_remez(vec![f64::NAN.to_bits()]), false),
            OptLevel::Speed
        ),
        Err(ApproxMathError::InvalidBudget { .. })
    ));

    let good_table = PwlTable {
        lo: 0.0,
        hi: 1.0,
        segments: 4,
        inv_step: 4.0,
        entries_f64: vec![0.0; 8],
        entries_f32: vec![0.0; 8],
    };
    let mk_pwl = |table: PwlTable| ApproxMathOp::PwlLut {
        func: RemezFuncKind::Exp,
        float_kind: ApproxFloatKind::F64,
        domain: dom,
        table,
        proved_max_abs_err: 1e-4,
    };

    assert!(matches!(
        compile_approx_kernel_jit(
            &mk_approx("t_pc", mk_pwl(good_table.clone()), true),
            OptLevel::Speed
        ),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    let mut bad_seg = good_table.clone();
    bad_seg.segments = 0;
    assert!(matches!(
        compile_approx_kernel_jit(&mk_approx("t_ps", mk_pwl(bad_seg), false), OptLevel::Speed),
        Err(ApproxMathError::SliceLengthMismatch {
            expected: 4,
            got: 0
        })
    ));
    let mut bad_len = good_table.clone();
    bad_len.entries_f64.truncate(2);
    assert!(matches!(
        compile_approx_kernel_jit(&mk_approx("t_pl", mk_pwl(bad_len), false), OptLevel::Speed),
        Err(ApproxMathError::SliceLengthMismatch {
            expected: 8,
            got: 2
        })
    ));
    let mut bad_inv = good_table;
    bad_inv.inv_step = f64::INFINITY;
    assert!(matches!(
        compile_approx_kernel_jit(&mk_approx("t_pi", mk_pwl(bad_inv), false), OptLevel::Speed),
        Err(ApproxMathError::InvalidDomain { .. })
    ));

    let mk_newton = |iterations: u8, crypto: bool| {
        mk_approx(
            "t_ni",
            ApproxMathOp::NewtonRefine {
                func: NewtonFuncKind::Rcp,
                float_kind: ApproxFloatKind::F64,
                strategy: NewtonStrategy::Refined { iterations },
                proved_max_rel_err: 1e-6,
            },
            crypto,
        )
    };
    assert!(matches!(
        compile_approx_kernel_jit(&mk_newton(3, false), OptLevel::Speed),
        Err(ApproxMathError::InvalidBudget { .. })
    ));
    assert!(matches!(
        compile_approx_kernel_jit(&mk_newton(1, true), OptLevel::Speed),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    let bil_op = |approx_opt_in: bool| ApproxMathOp::Bilinear {
        kind: BilinearKernelKind::StrassenWinograd2x2F64,
        approx_opt_in,
    };
    assert!(matches!(
        compile_approx_kernel_jit(&mk_approx("t_bc", bil_op(true), true), OptLevel::Speed),
        Err(ApproxMathError::CryptosafeApproxForbidden)
    ));
    assert!(matches!(
        compile_approx_kernel_jit(&mk_approx("t_bs", bil_op(false), false), OptLevel::Speed),
        Err(ApproxMathError::StrictFloatBilinearForbidden { .. })
    ));
    Ok(())
}

#[test]
fn slice_b_cov_interval_set_prefix_and_bsearch() -> Res {
    let prefix_ivs = vec![
        ZirInterval { lo: 0, hi: 5 },
        ZirInterval { lo: 10, hi: 15 },
        ZirInterval { lo: 20, hi: 25 },
        ZirInterval { lo: 30, hi: 35 },
        ZirInterval { lo: 40, hi: 45 },
        ZirInterval { lo: 50, hi: 55 },
        ZirInterval { lo: 60, hi: 65 },
        ZirInterval { lo: 70, hi: 75 },
        ZirInterval { lo: 80, hi: 85 },
        ZirInterval {
            lo: 100_000,
            hi: 100_010,
        },
        ZirInterval {
            lo: 200_000,
            hi: 200_010,
        },
        ZirInterval {
            lo: 300_000,
            hi: 300_010,
        },
    ];
    let bsearch_ivs: Vec<ZirInterval> = (0_i64..12)
        .map(|k| ZirInterval {
            lo: k * 100_000,
            hi: k * 100_000 + 10,
        })
        .collect();

    for (ivs, probes) in [
        (
            prefix_ivs,
            vec![(3_i64, true), (7, false), (100_005, true), (150_000, false)],
        ),
        (
            bsearch_ivs,
            vec![
                (5_i64, true),
                (50_000, false),
                (500_005, true),
                (1_500_000, false),
            ],
        ),
    ] {
        for negated in [false, true] {
            let spec = TestIntervalSetSpec {
                intervals: ivs.clone(),
                negated,
                constant_time: false,
            };
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let mut mb = ModuleBuilder::new();
            let (rid, params) = mb.create_region(
                RegionKind::Function,
                &[ParamSpec {
                    name: None,
                    fact: EdgeFact::typed(ZirType::Int),
                }],
            )?;
            let (_, res) = emit_test_interval_set(&mut mb, rid, params[0], &spec, sp)?;
            mb.set_region_results(rid, &[res])?;
            let fid = mb.add_function(interner.intern("main"), rid, true, sp)?;
            mb.set_entry(fid);
            let zir = mb.finish();
            let rc = plan_module_rc(&zir)?;
            let _clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
            let jit = JitModule::compile(&zir, &rc, JitConfig::default())?;
            let mut rt = RtContext::default();
            for &(x, expected_in) in &probes {
                let arg = OwnedWord::int(x);
                let out = jit.call_func_owned(fid, &mut rt, &[&arg])?;
                let got = out.as_ref(&rt.heap)?.as_bool().unwrap_or(false);
                assert_eq!(got, expected_in ^ negated);
                rt.heap.release(out)?;
                rt.heap.release(arg)?;
            }
            assert_eq!(rt.heap.live_objects(), 0);
        }
    }
    Ok(())
}

#[test]
fn slice_b_cov_intrinsics_all_ops_and_fueled_tiers() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let i_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(i64::MIN), Int::from(i64::MAX)),
    ));
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let unk_f = EdgeFact::unknown();

    let bit1_ops = [
        ("i_clz", IntrinsicId::BitClz),
        ("i_ctz", IntrinsicId::BitCtz),
        ("i_bitrev", IntrinsicId::BitBitreverse),
    ];
    let bit2_ops = [
        ("i_rotl", IntrinsicId::BitRotl),
        ("i_rotr", IntrinsicId::BitRotr),
    ];
    let math1_ops = [
        ("m_floor", IntrinsicId::MathFloor),
        ("m_ceil", IntrinsicId::MathCeil),
        ("m_trunc", IntrinsicId::MathTrunc),
        ("m_round", IntrinsicId::MathRoundEven),
    ];
    let math2_ops = [
        ("m_copysign", IntrinsicId::MathCopysign),
        ("m_min", IntrinsicId::MathMinIeee),
        ("m_max", IntrinsicId::MathMaxIeee),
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
    let f32_fid = mb.add_function(interner.intern("m_floor_f32"), r_f32, true, sp)?;
    tags.push(IntrinsicTag {
        func: f32_fid,
        id: IntrinsicId::MathFloor,
    });
    let (r_mix, ps_mix) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f64_f.clone())],
    )?;
    mb.set_region_results(r_mix, &[ps_mix[1]])?;
    let mix_fid = mb.add_function(interner.intern("m_copysign_mix"), r_mix, true, sp)?;
    tags.push(IntrinsicTag {
        func: mix_fid,
        id: IntrinsicId::MathCopysign,
    });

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
    let (_, _) = mb.emit_apply(rm, ApplyTarget::Direct(f32_fid), &[psm[2]], &[f32_f], sp)?;
    let (_, _) = mb.emit_apply(
        rm,
        ApplyTarget::Direct(mix_fid),
        &[psm[2], last_f],
        &[f64_f],
        sp,
    )?;
    mb.set_region_results(rm, &[last_i])?;
    let caller_fid = mb.add_function(interner.intern("call_all_intrinsics"), rm, true, sp)?;

    // Multi-tier function with ownership mismatch (base borrows/drops, variant returns owned) + fuel.
    let (rb, psb) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk_f.clone())])?;
    let (_, z0) = mb.emit_const(rb, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    mb.set_region_results(rb, &[z0])?;
    let base_fid = mb.add_function(interner.intern("tier_fuel_base"), rb, true, sp)?;

    let (rt0, pst0) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk_f.clone())])?;
    mb.set_region_results(rt0, &[pst0[0]])?;
    let t0_fid = mb.add_function(interner.intern("tier_fuel_t0"), rt0, true, sp)?;

    let (rt1, _pst1) = mb.create_region(RegionKind::Function, &[ParamSpec::new(unk_f.clone())])?;
    let (_, z1) = mb.emit_const(rt1, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    mb.set_region_results(rt1, &[z1])?;
    let t1_fid = mb.add_function(interner.intern("tier_fuel_t1"), rt1, true, sp)?;

    // Mutual recursion pair with two different fuel limits to cover scc.rs .and_modify min().
    let (ra, psa) = mb.create_region(RegionKind::Function, &[ParamSpec::new(i_f.clone())])?;
    let (rb2, psb2) = mb.create_region(RegionKind::Function, &[ParamSpec::new(i_f.clone())])?;
    let fa_fid = mb.add_function(interner.intern("mut_a"), ra, true, sp)?;
    let fb_fid = mb.add_function(interner.intern("mut_b"), rb2, true, sp)?;
    let (_, ra_out) = mb.emit_apply(
        ra,
        ApplyTarget::Direct(fb_fid),
        &[psa[0]],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    mb.set_region_results(ra, &[ra_out[0]])?;
    let (_, rb_out) = mb.emit_apply(rb2, ApplyTarget::Direct(fa_fid), &[psb2[0]], &[i_f], sp)?;
    mb.set_region_results(rb2, &[rb_out[0]])?;
    let _ = psb;

    mb.set_entry(caller_fid);
    let mut zir = mb.finish();
    zir.intrinsics.extend(tags);
    zir.cpu_tiers = vec![
        CpuTierSpec::baseline(TargetArch::X86_64),
        CpuTierSpec::from_host_mask(TargetArch::X86_64, cpu_feat::POPCNT),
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
    let fuel = FuelLimits::new()
        .with_limit(base_fid, 64)
        .with_limit(fa_fid, 10)
        .with_limit(fb_fid, 5);

    let rc = plan_module_rc(&zir)?;
    let _clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    let jit = JitModule::compile_with_fuel(&zir, &rc, JitConfig::default(), &fuel)?;
    let mut rt = RtContext::default();
    let a = OwnedWord::int(7_i64);
    let b = OwnedWord::f64(2.5_f64);
    let c = OwnedWord::f64(1.25_f64);
    let out = jit.call_func_owned(caller_fid, &mut rt, &[&a, &b, &c])?;
    let out_tier = jit.call_func_owned(base_fid, &mut rt, &[&a])?;
    rt.heap.release(out)?;
    rt.heap.release(out_tier)?;
    rt.heap.release(a)?;
    rt.heap.release(b)?;
    rt.heap.release(c)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
