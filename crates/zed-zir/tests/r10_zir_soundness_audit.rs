//! Pre-`v0.0.1` adversarial soundness regression tests for `zed-zir`.
//!
//! Covers:
//! 1. `validate_theta_plan` enforcing `ThetaWavefrontSpec` invariants (non-empty
//!    non-zero normal, matching dependence vector ranks, causal `n · d_k >= 1`,
//!    and checked arithmetic against overflow).
//! 2. `QuantCodec::extract` overflow hardening and `QuantKernelPlan::validate`
//!    packing-width (`codes_per_word * code_bits <= 64`) check.
//! 3. `validate_module` FFI side-table invariants (`param_consumes.len() == params.len()`,
//!    `ret_refinement` `min <= max`, and duplicate `func` entries).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::ml_kernel::{
    KernelShape, MlKernelError, QuantCodec, QuantFormat, QuantKernelPlan, ReductionOrder,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, ThetaError, ThetaKeyOnlySplit,
    ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec, ThetaWavefrontSpec, ZirCExport, ZirError,
    ZirFfiPrim, ZirFfiRetRefinement, ZirForeignImport, ZirType, validate_module,
    validate_theta_plan,
};

type Res = Result<(), Box<dyn Error>>;

fn base_theta_plan(interner: &Interner) -> ThetaLoopPlan {
    ThetaLoopPlan::new(
        ThetaLoopKind::ForParallelFam,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(4),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        interner,
    )
}

#[test]
fn theta_wavefront_rejects_malformed_and_non_causal_schedules() {
    let interner = Interner::new();

    // Valid anti-diagonal wavefront: n = [1, 1], d in {[0, 1], [1, 0], [1, 1]}.
    let mut valid = base_theta_plan(&interner);
    valid.wavefront = Some(ThetaWavefrontSpec {
        normal: vec![1, 1],
        dependence_vectors: vec![vec![0, 1], vec![1, 0], vec![1, 1]],
    });
    assert!(validate_theta_plan(&valid).is_ok());

    // Empty normal must fail closed.
    let mut empty_norm = base_theta_plan(&interner);
    empty_norm.wavefront = Some(ThetaWavefrontSpec {
        normal: Vec::new(),
        dependence_vectors: Vec::new(),
    });
    assert!(matches!(
        validate_theta_plan(&empty_norm),
        Err(ThetaError::InvalidWavefront { .. })
    ));

    // Zero normal must fail closed.
    let mut zero_norm = base_theta_plan(&interner);
    zero_norm.wavefront = Some(ThetaWavefrontSpec {
        normal: vec![0, 0],
        dependence_vectors: vec![vec![1, 0]],
    });
    assert!(matches!(
        validate_theta_plan(&zero_norm),
        Err(ThetaError::InvalidWavefront { .. })
    ));

    // Rank mismatch between normal and dependence vector must fail closed.
    let mut bad_rank = base_theta_plan(&interner);
    bad_rank.wavefront = Some(ThetaWavefrontSpec {
        normal: vec![1, 1],
        dependence_vectors: vec![vec![1, 0, 0]],
    });
    assert!(matches!(
        validate_theta_plan(&bad_rank),
        Err(ThetaError::InvalidWavefront { .. })
    ));

    // Non-causal dependence vector (n · d == 0 or < 0) must fail closed.
    let mut non_causal = base_theta_plan(&interner);
    non_causal.wavefront = Some(ThetaWavefrontSpec {
        normal: vec![1, 0],
        dependence_vectors: vec![vec![0, 1]],
    });
    assert!(matches!(
        validate_theta_plan(&non_causal),
        Err(ThetaError::InvalidWavefront { .. })
    ));

    let mut backward = base_theta_plan(&interner);
    backward.wavefront = Some(ThetaWavefrontSpec {
        normal: vec![1, 1],
        dependence_vectors: vec![vec![-2, 1]],
    });
    assert!(matches!(
        validate_theta_plan(&backward),
        Err(ThetaError::InvalidWavefront { .. })
    ));

    // Extreme i64::MAX values must use checked/widened math without overflow panic.
    let mut extreme = base_theta_plan(&interner);
    extreme.wavefront = Some(ThetaWavefrontSpec {
        normal: vec![i64::MAX, i64::MAX],
        dependence_vectors: vec![vec![i64::MAX, i64::MIN]],
    });
    assert!(matches!(
        validate_theta_plan(&extreme),
        Err(ThetaError::InvalidWavefront { .. })
    ));
}

#[test]
fn quant_codec_extract_no_overflow_and_validate_packing_width() {
    // Extreme codes_per_word and zero_point must never panic in debug mode.
    let extreme_codec = QuantCodec {
        codes_per_word: u32::MAX,
        mask: 0x0F,
        zero_point: i64::MIN,
        lut: false,
    };
    let _ = extreme_codec.extract(&[0x1234_5678], usize::MAX);

    // Packing width codes_per_word * code_bits > 64 must be rejected by validate().
    let overpacked = QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(1),
        format: QuantFormat::I4,
        codec: QuantCodec {
            codes_per_word: 17, // 17 * 4 = 68 > 64 bits
            mask: 0x0F,
            zero_point: 8,
            lut: false,
        },
        shape: KernelShape::Gemv,
        block: 32,
        super_block: 0,
        lanes: 8,
        order: ReductionOrder::SequentialLeftToRight,
        row_parallel: true,
    };
    assert!(matches!(
        overpacked.validate(),
        Err(MlKernelError::InvalidCodec {
            format: QuantFormat::I4
        })
    ));

    // Valid I4 packing (16 * 4 = 64 <= 64) still passes.
    let valid_plan = QuantKernelPlan {
        codec: QuantCodec {
            codes_per_word: 16,
            mask: 0x0F,
            zero_point: 8,
            lut: false,
        },
        ..overpacked
    };
    assert!(valid_plan.validate().is_ok());
}

fn build_one_fn_module(
    interner: &mut Interner,
) -> Result<(ModuleBuilder, zed_zir::FuncId), ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, rid, _params) = b.begin_function(
        interner.intern("f"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f, sp)?;
    b.set_region_results(rid, &[c0])?;
    b.set_entry(fid);
    Ok((b, fid))
}

fn base_foreign_import(fid: zed_zir::FuncId) -> ZirForeignImport {
    ZirForeignImport {
        func: fid,
        library: "m".to_string(),
        symbol: "abs_i64".to_string(),
        isolated: false,
        commutes_all: false,
        params: vec![ZirFfiPrim::I64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    }
}

#[test]
fn validate_ffi_metadata_enforces_consumes_refinement_and_uniqueness() -> Res {
    let mut interner = Interner::new();

    // 1. Mismatched param_consumes length must be rejected.
    let (mut b1, f1) = build_one_fn_module(&mut interner)?;
    let mut bad_consumes = base_foreign_import(f1);
    bad_consumes.param_consumes = vec![false, true];
    b1.record_foreign_import(bad_consumes);
    assert!(matches!(
        validate_module(&b1.finish()),
        Err(ZirError::InvalidAttachedPlan {
            kind: "foreign_import",
            ..
        })
    ));

    // 2. Inverted ret_refinement (min > max) must be rejected.
    let (mut b2, f2) = build_one_fn_module(&mut interner)?;
    let mut bad_ref = base_foreign_import(f2);
    bad_ref.ret_refinement = Some(ZirFfiRetRefinement {
        min: Some(10),
        max: Some(5),
        non_empty: false,
        fail_atom: 0,
    });
    b2.record_foreign_import(bad_ref);
    assert!(matches!(
        validate_module(&b2.finish()),
        Err(ZirError::InvalidAttachedPlan {
            kind: "foreign_import",
            ..
        })
    ));

    // 3. Duplicate foreign_import for the same FuncId must be rejected.
    let (mut b3, f3) = build_one_fn_module(&mut interner)?;
    b3.record_foreign_import(base_foreign_import(f3));
    b3.record_foreign_import(base_foreign_import(f3));
    assert!(matches!(
        validate_module(&b3.finish()),
        Err(ZirError::InvalidAttachedPlan {
            kind: "foreign_import",
            ..
        })
    ));

    // 4. Duplicate c_export for the same FuncId must be rejected.
    let (mut b4, f4) = build_one_fn_module(&mut interner)?;
    let exp = ZirCExport {
        func: f4,
        c_symbol: "zed_f".to_string(),
        zed_name: "f".to_string(),
        arena_mode: false,
    };
    b4.record_c_export(exp.clone());
    b4.record_c_export(exp);
    assert!(matches!(
        validate_module(&b4.finish()),
        Err(ZirError::InvalidAttachedPlan {
            kind: "c_export",
            ..
        })
    ));

    // 5. Valid foreign_import with min <= max passes.
    let (mut b5, f5) = build_one_fn_module(&mut interner)?;
    let mut good = base_foreign_import(f5);
    good.ret_refinement = Some(ZirFfiRetRefinement {
        min: Some(0),
        max: Some(100),
        non_empty: false,
        fail_atom: 0,
    });
    b5.record_foreign_import(good);
    validate_module(&b5.finish())?;
    Ok(())
}
