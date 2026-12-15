//! Pre-`v0.0.1` adversarial soundness regression tests for `zed-stage`.
//!
//! Covers:
//! 1. `mix_module` (both `run_mix_pass` and `dce`) preserving `cryptosafe_funcs`,
//!    `memoized_funcs`, and `intrinsics` metadata instead of silently erasing them.
//! 2. BTA (`analyze_bta`), `mix_function`, and `project_rt_compile` honoring
//!    `module.cryptosafe_funcs` even when `seeds.cryptosafe_funcs` is empty.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::{
    BtaConfig, BtaSeeds, CompileCapabilityGrant, InputTaint, MixBudgetPolicy, MixConfig,
    MixResidualCache, RtCompileCache, RtCompileConfig, RtCompileRequest, SpecArg, StageLimits,
    StaticInput, analyze_bta, mix_function, mix_module, project_rt_compile,
};
use zed_zir::{ConstVal, EdgeFact, IntrinsicId, ModuleBuilder, ParamSpec, PrimOp, ZirType};

type Res = Result<(), Box<dyn Error>>;

#[test]
fn mix_preserves_cryptosafe_memoized_and_intrinsic_metadata() -> Res {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, params) = b.begin_function(
        interner.intern("crypto_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[params[0], c1], int_f, sp)?;
    b.set_region_results(rid, &[sum])?;
    b.set_entry(fid);
    b.record_cryptosafe(fid);
    b.record_memoized(fid);
    b.record_intrinsic(fid, IntrinsicId::BitPopcount);
    let module = b.finish();

    let seeds = BtaSeeds::default();
    let mut cache = MixResidualCache::default();
    let res = mix_module(
        &module,
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;

    assert!(
        !res.residual.residual_module.cryptosafe_funcs.is_empty(),
        "mix_module must preserve cryptosafe_funcs metadata"
    );
    assert!(
        !res.residual.residual_module.memoized_funcs.is_empty(),
        "mix_module must preserve memoized_funcs metadata"
    );
    assert!(
        !res.residual.residual_module.intrinsics.is_empty(),
        "mix_module must preserve intrinsics metadata"
    );
    Ok(())
}

#[test]
fn bta_mix_and_rt_compile_honor_module_cryptosafe_when_seeds_empty() -> Res {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, params) = b.begin_function(
        interner.intern("secret_op"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[params[0], c1], int_f, sp)?;
    b.set_region_results(rid, &[sum])?;
    b.set_entry(fid);
    // Marked @cryptosafe ONLY on the ZirModule, NOT in BtaSeeds!
    b.record_cryptosafe(fid);
    let module = b.finish();

    let empty_seeds = BtaSeeds::default();
    let bta = analyze_bta(&module, &empty_seeds, &interner, BtaConfig::default())?;
    let fsum = bta.func_summary(fid).ok_or("missing func summary")?;
    assert!(
        fsum.introduces_secret,
        "BTA must treat module.cryptosafe_funcs as secret-introducing even when seeds.cryptosafe_funcs is empty"
    );

    // mix_function must NOT specialize a module.cryptosafe_funcs target on static args!
    let mut cache = MixResidualCache::default();
    let mix_res = mix_function(
        &module,
        fid,
        &[SpecArg::Const(ConstVal::Int(Int::from(42)))],
        &empty_seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    assert_eq!(
        mix_res.stats.specialized_funcs, 0,
        "mix_function must not specialize a module.cryptosafe_funcs function"
    );

    // rt_compile project_rt_compile must reject static specialization of module.cryptosafe_funcs!
    let cfg = RtCompileConfig::default();
    let cap = CompileCapabilityGrant::new(1, "audit", cfg.limits);
    let static_inputs = [StaticInput::clean(SpecArg::Const(ConstVal::Int(
        Int::from(42),
    )))];
    let req = RtCompileRequest {
        pre_spec: &module,
        source_taint: InputTaint::Clean,
        target: Some(fid),
        static_inputs: &static_inputs,
        seeds: &empty_seeds,
        capability: Some(&cap),
        config: cfg,
    };
    let mut rt_cache = RtCompileCache::default();
    let proj = project_rt_compile(&req, &mut rt_cache, &mut cache, &mut interner);
    assert!(
        proj.is_err(),
        "project_rt_compile must reject static specialization of module.cryptosafe_funcs"
    );
    Ok(())
}

#[test]
fn mix_engine_abort_budget_and_erase_proofs_disabled() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let (f0, r0, p0) = mb.begin_function(
        interner.intern("work_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    mb.set_entry(f0);
    let (_, k1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, a1) = mb.emit_prim(r0, PrimOp::Add, &[p0[0], k1], int_f.clone(), sp)?;
    let (_, a2) = mb.emit_prim(r0, PrimOp::Add, &[a1, k1], int_f, sp)?;
    mb.set_region_results(r0, &[a2])?;
    let module = mb.finish();

    let mut cfg = MixConfig {
        erase_proofs: false,
        ..MixConfig::default()
    };
    let mut cache = MixResidualCache::default();
    let _ok = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        cfg,
        &mut cache,
    )?;

    cfg.limits = StageLimits {
        work_limit: 1,
        mem_limit_bytes: 1 << 20,
    };
    cfg.budget_policy = MixBudgetPolicy::AbortOnLimit;
    let err = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        cfg,
        &mut cache,
    );
    assert!(err.is_err());
    Ok(())
}
