//! Direct unit tests for `ssa_vec_backends` covering `@cryptosafe` float SIMD
//! and `@approx` rejections, valid gated SIMD/quant/approx compilations,
//! `OptLevel::Fast` + non-exported helper dual planning, `emit_dwarf: false`
//! object lowering, and parameterized `verify_dual_strategy_and_emit_clif`.

#![forbid(unsafe_code)]

use std::error::Error;

use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ForkMode, FuncId, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec,
    RegionKind, WorkQuantum, ZirModule, ZirType, cpu_feat, plan_module_rc,
};

use super::{
    BackendKernelBundle, PreparedVecBackends, X86IsaTier, active_x86_isa_tier,
    compile_gated_approx_kernel, compile_gated_quant_kernel, compile_gated_simd_kernel,
    finalize_vec_backends, prepare_vec_backends, verify_dual_strategy_and_emit_clif,
};
use crate::approx_math::{
    ApproxBudget, ApproxDomain, ApproxFloatKind, BilinearKernelKind, PolyEvalScheme, RemezFuncKind,
    RemezSpec, plan_bilinear_kernel, select_remez_plan,
};
use crate::proof_opts::analyze_module_opts;
use crate::quant_simd::{
    FixedBinOp, FixedFormat, FixedOverflowMode, QuantKernelOp, QuantKernelPlan,
};
use crate::simd::{SimdElem, SimdKernelOp, SimdKernelPlan};
use crate::ssa_lower_ext::LowerExtState;
use crate::ssa_par_fork::ParForkAuditSummary;
use crate::strategy::TargetKind;
use crate::{
    AotConfig, JitConfig, JitModule, OptLevel, emit_module_object_with_backends, host_isa,
};

type TestRes = Result<(), Box<dyn Error>>;

fn module_with_param_and_helper(cryptosafe: bool) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (helper_fid, helper_body, helper_params) = b.begin_function(
        interner.intern("helper_id"),
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        false,
        sp,
    )?;
    b.set_region_results(helper_body, &[helper_params[0]])?;

    let (main_fid, main_body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(main_fid);
    let (_, c) = b.emit_const(
        main_body,
        ConstVal::Int(Int::from(5)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(main_body, &[c])?;
    let mut m = b.finish();
    if cryptosafe {
        m.cryptosafe_funcs.push(helper_fid);
        m.cryptosafe_funcs.push(main_fid);
    }
    Ok(m)
}

#[test]
fn ssa_vec_backends_cryptosafe_simd_approx_and_valid_gated_compiles() -> TestRes {
    let host_mask = zed_rt::host_cpu_feature_mask();
    let tier = active_x86_isa_tier(host_mask);

    let simd_i64 = SimdKernelPlan::new(
        "vb_simd_i64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::I64,
        },
        false,
        true,
    )?;
    let simd_f64 = SimdKernelPlan::new(
        "vb_simd_f64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::CanonicalTreeReduceSum {
            elem: SimdElem::F64,
        },
        false,
        true,
    )?;
    let quant_fixed = QuantKernelPlan::new(
        "vb_quant_fix",
        TargetKind::X86_64Avx2,
        QuantKernelOp::FixedSimdBinOp {
            format: FixedFormat::Q1_15,
            op: FixedBinOp::Add,
            overflow: FixedOverflowMode::WrappingExact,
        },
        true,
        true,
    )?;
    let approx_remez = select_remez_plan(
        "vb_approx_exp",
        RemezSpec {
            func: RemezFuncKind::Exp,
            float_kind: ApproxFloatKind::F64,
            domain: ApproxDomain::new(-0.2, 0.2)?,
            budget: ApproxBudget::Abs(1e-3),
            scheme: PolyEvalScheme::Estrin,
        },
        TargetKind::X86_64Avx2,
        false,
    )?;
    let bil_f64 = plan_bilinear_kernel(
        "vb_bil_f64",
        BilinearKernelKind::StrassenWinograd2x2F64,
        TargetKind::X86_64Avx2,
        true,
        false,
    )?;
    let bil_i64 = plan_bilinear_kernel(
        "vb_bil_i64",
        BilinearKernelKind::GaussComplexI64,
        TargetKind::X86_64Avx2,
        false,
        true,
    )?;

    // Valid gated compilations across SIMD, Quant, and Approx (including integer bilinear under cryptosafe).
    assert!(
        compile_gated_simd_kernel(
            &simd_i64,
            OptLevel::Fast,
            X86IsaTier::V4Plus,
            cpu_feat::SSE2
        )
        .is_err()
    );
    let _k_simd = compile_gated_simd_kernel(&simd_i64, OptLevel::Fast, tier, host_mask)?;
    let _k_quant = compile_gated_quant_kernel(&quant_fixed, OptLevel::Fast, tier, host_mask)?;
    let _k_approx =
        compile_gated_approx_kernel(&approx_remez, OptLevel::Fast, tier, host_mask, false)?;
    let _k_bil_i64 = compile_gated_approx_kernel(&bil_i64, OptLevel::Fast, tier, host_mask, true)?;
    assert!(compile_gated_approx_kernel(&bil_f64, OptLevel::Fast, tier, host_mask, true).is_err());

    // Cryptosafe module rejects float SIMD and float @approx, allows int SIMD + int bilinear.
    let cs_mod = module_with_param_and_helper(true)?;
    let cs_rc = plan_module_rc(&cs_mod)?;
    let bad_cs_simd = BackendKernelBundle {
        simd_plans: vec![simd_f64],
        requested_isa_tier: Some(X86IsaTier::BaselineSse2),
        feature_mask_override: Some(cpu_feat::SSE2),
        ..BackendKernelBundle::default()
    };
    assert!(
        JitModule::compile_with_backends(&cs_mod, &cs_rc, JitConfig::default(), &bad_cs_simd)
            .is_err()
    );

    let bad_cs_approx = BackendKernelBundle {
        approx_plans: vec![approx_remez],
        requested_isa_tier: Some(X86IsaTier::BaselineSse2),
        feature_mask_override: Some(cpu_feat::SSE2),
        ..BackendKernelBundle::default()
    };
    assert!(
        JitModule::compile_with_backends(&cs_mod, &cs_rc, JitConfig::default(), &bad_cs_approx)
            .is_err()
    );

    let ok_cs_bundle = BackendKernelBundle {
        simd_plans: vec![simd_i64],
        quant_plans: vec![quant_fixed],
        approx_plans: vec![bil_i64],
        requested_isa_tier: Some(X86IsaTier::BaselineSse2),
        feature_mask_override: Some(cpu_feat::SSE2),
        ..BackendKernelBundle::default()
    };
    let fast_jit_cfg = JitConfig {
        opt_level: OptLevel::Fast,
        ..JitConfig::default()
    };
    let jit = JitModule::compile_with_backends(&cs_mod, &cs_rc, fast_jit_cfg, &ok_cs_bundle)?;
    assert_eq!(jit.vec_backend_summary().simd_kernels_lowered, 1);

    let aot_no_dwarf = AotConfig {
        emit_dwarf: false,
        opt_level: OptLevel::Fast,
        ..AotConfig::default()
    };
    let (_obj, sum) = emit_module_object_with_backends(
        &cs_mod,
        &cs_rc,
        None,
        None,
        &aot_no_dwarf,
        &ok_cs_bundle,
    )?;
    assert_eq!(sum.quant_kernels_lowered, 1);

    // Parameterized function exercises CLIF stub & niche boundary emission in verify_dual_strategy_and_emit_clif.
    let mut poly = FastHashSet::default();
    poly.insert(FuncId(0));
    let mut exports = FastHashSet::default();
    exports.insert(FuncId(1));
    let arts = verify_dual_strategy_and_emit_clif(&cs_mod, &poly, &exports)?;
    assert!(arts.clif_artifacts.len() >= 2);

    // Duplicate SIMD symbol triggers lower_simd_plan_into_module error inside emit_bundle_kernels.
    let dup_simd_bundle = BackendKernelBundle {
        simd_plans: vec![
            SimdKernelPlan::new(
                "dup_sym",
                TargetKind::X86_64Avx2,
                SimdKernelOp::CanonicalTreeReduceSum {
                    elem: SimdElem::I64,
                },
                false,
                true,
            )?,
            SimdKernelPlan::new(
                "dup_sym",
                TargetKind::X86_64Avx2,
                SimdKernelOp::CanonicalTreeReduceSum {
                    elem: SimdElem::I64,
                },
                false,
                true,
            )?,
        ],
        requested_isa_tier: Some(X86IsaTier::BaselineSse2),
        feature_mask_override: Some(cpu_feat::SSE2),
        ..BackendKernelBundle::default()
    };
    assert!(
        JitModule::compile_with_backends(&cs_mod, &cs_rc, JitConfig::default(), &dup_simd_bundle)
            .is_err()
    );

    // Direct prepare_vec_backends error paths: bad ISA tier and @cryptosafe ParFork rejection.
    let isa = host_isa(OptLevel::Fast)?;
    let obj_b = ObjectBuilder::new(isa, "vb_err_probe", default_libcall_names())?;
    let mut clif = ObjectModule::new(obj_b);
    let opt = analyze_module_opts(&cs_mod, &cs_rc, false);
    let rest_funcs = FastHashMap::default();
    let mut ext = LowerExtState::build(&cs_mod, &cs_rc, &opt, &rest_funcs, None, &mut clif)?;
    let bad_tier = BackendKernelBundle {
        requested_isa_tier: Some(X86IsaTier::V4Plus),
        feature_mask_override: Some(cpu_feat::SSE2),
        ..BackendKernelBundle::default()
    };
    assert!(
        prepare_vec_backends(
            &cs_mod,
            &crate::proof_opts::analyze_module_opts(
                &cs_mod,
                &zed_zir::ModuleRcPlan::default(),
                false
            ),
            &mut clif,
            None,
            Some(&bad_tier),
            &mut ext
        )
        .is_err()
    );

    // Build a @cryptosafe module with parallel CancelOnFalse ParFork to exercise line 193.
    let mut pb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (pfid, pbody, _) = pb.begin_function(SymId(1), &[], true, sp)?;
    pb.set_entry(pfid);
    let (ra, _) = pb.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, va) = pb.emit_const(ra, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    pb.set_region_results(ra, &[va])?;
    let (rb, _) = pb.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, vb) = pb.emit_const(
        rb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    pb.set_region_results(rb, &[vb])?;
    let q = WorkQuantum::constant(200, 200, 0);
    let (_, pouts) = pb.emit_par_fork(
        pbody,
        ParForkEmitSpec {
            join_mode: JoinMode::CancelOnFalse,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[ra, rb],
            branch_quanta: vec![q, q],
            out_facts: &[EdgeFact::typed(ZirType::Bool)],
            spec_mem_headroom_pct: 0,
            cryptosafe: true,
        },
        sp,
    )?;
    pb.set_region_results(pbody, &[pouts[0]])?;
    let mut bad_cs_pf = pb.finish();
    bad_cs_pf.cryptosafe_funcs.push(pfid);
    assert!(
        prepare_vec_backends(
            &bad_cs_pf,
            &crate::proof_opts::analyze_module_opts(
                &bad_cs_pf,
                &zed_zir::ModuleRcPlan::default(),
                false
            ),
            &mut clif,
            None,
            None,
            &mut ext
        )
        .is_err()
    );

    // Direct finalize_vec_backends error path on invalid ZIR module (invalid entry FuncId).
    let mut bad_zir = ZirModule::new();
    bad_zir.entry = Some(FuncId(99));
    let prep = PreparedVecBackends {
        wavefront_2d_families: Default::default(),
        isa_tier: X86IsaTier::BaselineSse2,
        simd_kernels_lowered: 0,
        quant_kernels_lowered: 0,
        approx_kernels_lowered: 0,
        wavefront_certified_thetas: 0,
        wavefront_tiled_2d_kernels: 0,
        par_fork_audit: ParForkAuditSummary::default(),
    };
    assert!(finalize_vec_backends(&bad_zir, &clif, None, true, prep.clone()).is_err());
    let fallback = finalize_vec_backends(&bad_zir, &clif, None, false, prep)?;
    assert_eq!(
        (
            fallback.dual_niched_values,
            fallback.dual_witness_funcs,
            fallback.dual_exported_boundaries,
        ),
        (0, 0, 0)
    );
    Ok(())
}

#[test]
fn quant_pshufb_gate_requires_ssse3_bit_not_sse41_proxy() {
    use super::{quant_isa_gate_ok, validate_quant_isa_gate};
    use crate::intrinsics::{TargetIntrinsicLowering, target_intrinsic_lowering};
    use crate::quant_simd::LutQuantFormat;
    use zed_zir::{IntrinsicId, TargetArch};
    let lut = QuantKernelOp::QuantLutDot {
        format: LutQuantFormat::I4,
    };
    // Negative control: SSE4.1 without SSSE3 was previously accepted as a `pshufb` proxy.
    let sse41_only = cpu_feat::SSE2 | cpu_feat::SSE41;
    assert!(!quant_isa_gate_ok(lut, sse41_only));
    assert!(validate_quant_isa_gate(lut, sse41_only).is_err());
    for mask in [
        cpu_feat::SSE2 | cpu_feat::SSSE3,
        cpu_feat::X86_V3,
        cpu_feat::X86_V4,
    ] {
        assert!(quant_isa_gate_ok(lut, mask));
        assert!(validate_quant_isa_gate(lut, mask).is_ok());
    }
    let swz =
        |mask| target_intrinsic_lowering(TargetArch::X86_64, mask, IntrinsicId::SimdSwizzleU8x16);
    assert!(matches!(
        swz(cpu_feat::X86_V3),
        TargetIntrinsicLowering::NativeInst {
            clif_mnemonic: "pshufb",
            ..
        }
    ));
    assert_eq!(swz(sse41_only), TargetIntrinsicLowering::FallbackToZedBody);
}
