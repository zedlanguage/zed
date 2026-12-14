//! Pre-`v0.0.1` adversarial audit, regression, and coverage closure tests for
//! non-overlapping `zed-codegen` modules (`abi_dual`, `ssa_vec_backends/isa_gate`,
//! `jit_config`).

#![forbid(unsafe_code)]

use std::hint::black_box;
use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, check_scaling,
    check_scaling_allocating,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

use zed_codegen::abi_dual::{
    AbiBoundaryKind, BuildProfile, DualNicheContext, DualNicheKind, LoweringStrategy,
    classify_dual_niche, compute_layout_witness, seal_result_row,
};
use zed_codegen::simd::{SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode};
use zed_codegen::ssa_vec_backends::{
    X86IsaTier, active_x86_isa_tier, isa_tier_supported, validate_isa_tier_for_mask,
    validate_simd_isa_gate,
};
use zed_codegen::strategy::{TargetKind, TargetSpec};
use zed_codegen::{FuelLimits, JitConfig, JitModule};
use zed_intern::SymId;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ZirType, cpu_feat,
    plan_module_rc,
};

#[test]
fn abi_dual_niche_and_model_cover_all_variants_and_tags() {
    let profiles = [
        (BuildProfile::Speed, 1, LoweringStrategy::MonomorphizedSpeed),
        (
            BuildProfile::Fast,
            2,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
        (
            BuildProfile::Size,
            3,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
        (
            BuildProfile::Check,
            4,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
        (
            BuildProfile::Test,
            5,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
        (
            BuildProfile::Lsp,
            6,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
    ];
    for (p, tag, strat) in profiles {
        assert_eq!(p.tag(), tag);
        assert_eq!(p.lowering_strategy(), strat);
    }
    assert_eq!(LoweringStrategy::MonomorphizedSpeed.tag(), 1);
    assert_eq!(LoweringStrategy::LayoutPolymorphicWitness.tag(), 2);

    let bounds = [
        (AbiBoundaryKind::InternalSsa, 1, true),
        (AbiBoundaryKind::ExternalCAbi, 2, false),
        (AbiBoundaryKind::ForeignCall, 3, false),
        (AbiBoundaryKind::GenericWordAbi, 4, false),
    ];
    for (b, tag, internal) in bounds {
        assert_eq!(b.tag(), tag);
        assert_eq!(b.allows_internal_niche(), internal);
    }

    let kinds = [
        (DualNicheKind::NichedI64 { bare_atom_count: 1 }, 1),
        (DualNicheKind::NichedPtr { bare_atom_count: 1 }, 2),
        (DualNicheKind::NichedF64, 3),
        (DualNicheKind::UnboxedSingleton, 4),
        (DualNicheKind::UnboxedScalar, 5),
        (DualNicheKind::StandardWord, 6),
    ];
    for (k, tag) in kinds {
        assert_eq!(k.tag(), tag);
    }

    check_dual_niche_classification_and_witness();
}

fn check_dual_niche_classification_and_witness() {
    let nonneg =
        DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(i64::MAX)));
    let u_int = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(SymId(1)))]);
    let p_i64 = classify_dual_niche(&u_int, Some(&nonneg), DualNicheContext::default());
    assert_eq!(p_i64.kind, DualNicheKind::NichedI64 { bare_atom_count: 1 });

    let u_f64 = ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(SymId(2)))]);
    let p_f64 = classify_dual_niche(
        &u_f64,
        None,
        DualNicheContext {
            non_nan_proved: true,
            ..DualNicheContext::default()
        },
    );
    assert_eq!(p_f64.kind, DualNicheKind::NichedF64);

    let p_sing = classify_dual_niche(
        &ZirType::Int,
        Some(&nonneg),
        DualNicheContext {
            sole_singleton_wrapper: true,
            singleton_wrapper_tag: 9,
            ..DualNicheContext::default()
        },
    );
    assert_eq!(p_sing.kind, DualNicheKind::UnboxedSingleton);

    let p_ext = classify_dual_niche(
        &u_int,
        Some(&nonneg),
        DualNicheContext {
            boundary: AbiBoundaryKind::ExternalCAbi,
            ..DualNicheContext::default()
        },
    );
    assert_eq!(p_ext.kind, DualNicheKind::StandardWord);
    assert!(p_ext.abi_boundary_materializes_word);

    let row = seal_result_row(&u_int, Some(&nonneg), DualNicheContext::default());
    assert!(!row.requires_witness_table);

    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let w_fn = compute_layout_witness(&fn_ty, None);
    assert!(!w_fn.has_eq && !w_fn.has_cmp);
    let map_fn = ZirType::Map(Box::new(ZirType::Int), Box::new(fn_ty));
    let w_map = compute_layout_witness(&map_fn, None);
    assert!(!w_map.has_eq && !w_map.has_cmp);
}

#[test]
fn x86_isa_gate_covers_all_tiers_and_fail_closed_guards() {
    let tiers = [
        (
            X86IsaTier::BaselineSse2,
            cpu_feat::SSE2,
            128,
            "baseline",
            TargetKind::X86_64Avx2,
        ),
        (
            X86IsaTier::V2Plus,
            cpu_feat::X86_V2_PLUS,
            128,
            "v2+",
            TargetKind::X86_64Avx2,
        ),
        (
            X86IsaTier::V3Avx2,
            cpu_feat::X86_V3,
            256,
            "v3",
            TargetKind::X86_64Avx2,
        ),
        (
            X86IsaTier::V3Plus,
            cpu_feat::X86_V3_PLUS,
            256,
            "v3+",
            TargetKind::X86_64Avx2,
        ),
        (
            X86IsaTier::V4Plus,
            cpu_feat::X86_V4_PLUS,
            512,
            "v4+",
            TargetKind::X86_64Avx512,
        ),
    ];
    for (tier, mask, bits, slug, tk) in tiers {
        assert_eq!(tier.required_mask(), mask);
        assert_eq!(tier.vector_width_bits(), bits);
        assert_eq!(tier.slug(), slug);
        assert_eq!(tier.target_kind(), tk);
        let spec = tier.to_cpu_tier_spec(false);
        assert_eq!(spec.name, slug);
        assert_eq!(spec.vector_width_bits, bits);
        assert!(isa_tier_supported(tier, mask));
        assert!(validate_isa_tier_for_mask(tier, mask).is_ok());
    }

    check_x86_isa_active_tiers_and_simd_gates();
}

fn check_x86_isa_active_tiers_and_simd_gates() {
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
        active_x86_isa_tier(cpu_feat::X86_V3_PLUS | cpu_feat::AVX512F),
        X86IsaTier::V3Plus
    );
    assert_eq!(
        active_x86_isa_tier(cpu_feat::X86_V4_PLUS),
        X86IsaTier::V4Plus
    );
    assert!(validate_isa_tier_for_mask(X86IsaTier::V4Plus, cpu_feat::X86_V3_PLUS).is_err());

    let evl_plan = SimdKernelPlan::new(
        "test_evl",
        TargetKind::X86_64Avx512,
        SimdKernelOp::Axpy {
            elem: SimdElem::F64,
            tail: SimdTailMode::EvlPredicated,
        },
        false,
        true,
    );
    assert!(evl_plan.is_ok());
    if let Ok(plan) = evl_plan {
        assert!(validate_simd_isa_gate(&plan, X86IsaTier::V3Plus, cpu_feat::X86_V3_PLUS).is_err());
        assert!(validate_simd_isa_gate(&plan, X86IsaTier::V4Plus, cpu_feat::X86_V4_PLUS).is_ok());
    }

    let avx512_plan = SimdKernelPlan::new(
        "test_avx512",
        TargetKind::X86_64Avx512,
        SimdKernelOp::Axpy {
            elem: SimdElem::F64,
            tail: SimdTailMode::ScalarEpilogue,
        },
        false,
        true,
    );
    assert!(avx512_plan.is_ok());
    if let Ok(plan) = avx512_plan {
        assert!(validate_simd_isa_gate(&plan, X86IsaTier::V3Plus, cpu_feat::X86_V3_PLUS).is_err());
        assert!(validate_simd_isa_gate(&plan, X86IsaTier::V4Plus, cpu_feat::X86_V4_PLUS).is_ok());
    }
}

#[test]
fn jit_compile_for_target_executes_cleanly_with_zero_leaks() {
    let mut mb = ModuleBuilder::new();
    let fn_res = mb.begin_function(SymId(1), &[], true, Span::synthetic());
    assert!(fn_res.is_ok());
    let Ok((fid, rid, _)) = fn_res else { return };
    let node_res = mb.emit_const(
        rid,
        ConstVal::Int(Int::from(42)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    );
    assert!(node_res.is_ok());
    let Ok((_, out_v)) = node_res else { return };
    assert!(mb.set_region_results(rid, &[out_v]).is_ok());
    let module = mb.finish();
    let rc_plan = plan_module_rc(&module);
    assert!(rc_plan.is_ok());
    let Ok(rc_plan) = rc_plan else { return };

    let spec = TargetSpec::new(TargetKind::X86_64Avx2);
    let compiled = JitModule::compile_for_target(
        &module,
        &rc_plan,
        JitConfig::default(),
        Some(&FuelLimits::default()),
        &spec,
    );
    assert!(compiled.is_ok());
    let Ok(jit) = compiled else { return };

    let mut ctx = RtContext::default();
    let out = jit.call_func_owned(fid, &mut ctx, &[]);
    assert!(out.is_ok());
    let Ok(owned) = out else { return };
    assert_eq!(owned.as_int(), Some(42));
    assert_eq!(ctx.heap.live_objects(), 0);
}

fn build_tropical_i64_min_scan_module() -> Option<zed_zir::ZirModule> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (main_fid, root, _) = b.begin_function(SymId(11), &[], true, sp).ok()?;
    b.set_entry(main_fid);
    // Lambda `(acc, elem) -> i64::MIN` triggers `b = i64::MIN` in `blelloch_tropical_scan`.
    let params = [
        zed_zir::ParamSpec::new(int_f.clone()),
        zed_zir::ParamSpec::new(int_f.clone()),
    ];
    let (step_rid, _) = b.create_region(zed_zir::RegionKind::Lambda, &params).ok()?;
    let (_, min_v) = b
        .emit_const(
            step_rid,
            ConstVal::Int(Int::from(i64::MIN)),
            int_f.clone(),
            sp,
        )
        .ok()?;
    assert!(b.set_region_results(step_rid, &[min_v]).is_ok());

    let (_, v1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .ok()?;
    let (_, v2) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), int_f.clone(), sp)
        .ok()?;
    let (_, arr) = b
        .emit_prim(
            root,
            zed_zir::PrimOp::SeqMake,
            &[v1, v2],
            EdgeFact::unknown(),
            sp,
        )
        .ok()?;
    // PAR_SUMMARY_AFFINE_MAX_ADD (2 << 11) | SCAN_FLAG_HAS_INIT (1 << 4) | PARALLEL (1 << 2)
    let flags: i64 = (2 << 11) | (1 << 4) | (1 << 2);
    let (_, fl) = b
        .emit_const(root, ConstVal::Int(Int::from(flags)), int_f.clone(), sp)
        .ok()?;
    let (_, clo) = b
        .emit_lambda(root, step_rid, 2, 1, &[], EdgeFact::unknown(), sp)
        .ok()?;
    let (_, init) = b
        .emit_const(root, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .ok()?;
    let (_, scanned) = b
        .emit_prim(
            root,
            zed_zir::PrimOp::PrefixScan,
            &[arr, fl, clo, init],
            EdgeFact::unknown(),
            sp,
        )
        .ok()?;
    let (_, idx0) = b
        .emit_const(root, ConstVal::Int(Int::from(0)), int_f, sp)
        .ok()?;
    let (_, first) = b
        .emit_prim(
            root,
            zed_zir::PrimOp::ArrayGet,
            &[scanned, idx0],
            EdgeFact::unknown(),
            sp,
        )
        .ok()?;
    assert!(b.set_region_results(root, &[first]).is_ok());
    Some(b.finish())
}

#[test]
fn tropical_par_scan_i64_min_falls_back_without_panic_or_overflow() {
    let Some(module) = build_tropical_i64_min_scan_module() else {
        return;
    };
    let Ok(rc) = plan_module_rc(&module) else {
        return;
    };
    let jit = JitModule::compile(&module, &rc, JitConfig::default());
    assert!(jit.is_ok());
    let Ok(jit) = jit else { return };
    let mut ctx = RtContext::default();
    let out = jit.call_entry_owned(&mut ctx);
    assert!(out.is_ok());
    let Ok(owned) = out else { return };
    assert_eq!(owned.as_int(), Some(i64::MIN));
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn pmu_1x_to_8x_scaling_and_negative_control() {
    let nonneg =
        DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(i64::MAX)));
    let u_int = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(SymId(1)))]);

    // 1. Zero-allocation O(n) scaling: classify_dual_niche (4096 -> 32768)
    let r_niche = check_scaling(
        "abi_dual_classify_niche_4096_to_32768",
        4096,
        32768,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for _ in 0..n {
                let p = classify_dual_niche(
                    black_box(&u_int),
                    black_box(Some(&nonneg)),
                    DualNicheContext::default(),
                );
                acc = acc.wrapping_add(u64::from(p.kind.tag()));
            }
            black_box(acc)
        },
    );
    assert!(r_niche.is_ok(), "niche scaling failed: {r_niche:?}");
    if let Ok(rep) = r_niche {
        assert!(
            rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
                .is_ok()
        );
        assert!(rep.assert_bytes(BytesExpectation::ExpectZero).is_ok());
        assert!(rep.work_ratio <= PREFERRED_RATIO);
    }

    // 2. Allocating O(n) scaling: compute_layout_witness on Tuple of n Ints (1024 -> 8192)
    let r_wit = check_scaling_allocating(
        "abi_dual_layout_witness_1024_to_8192",
        1024,
        8192,
        |n| ZirType::Tuple(vec![ZirType::Int; n]),
        |ty| black_box(compute_layout_witness(black_box(ty), None).layout_digest),
    );
    assert!(r_wit.is_ok(), "witness scaling failed: {r_wit:?}");
    if let Ok(rep) = r_wit {
        assert!(
            rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
                .is_ok()
        );
        assert!(rep.assert_bytes(BytesExpectation::MustAllocate).is_ok());
        assert!(rep.work_ratio <= PREFERRED_RATIO);
        assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
    }

    // 3. Negative control: O(n^2) workload MUST be rejected
    let neg = check_scaling(
        "negative_control_quadratic_256_to_2048",
        256,
        2048,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(neg.is_err(), "quadratic negative control must fail");
}
