//! Unit & integration tests for `R7-01/rt-compile` (`zed-stage::rt_compile`):
//! capability grants & revocation, `#untrusted` taint vs explicit `#clean`
//! sanitization, `#secret`/`@cryptosafe` rejection, content-addressed α-invariant
//! cache hits, FIFO/LRU bounded eviction, `StageLimits(W, M)` fallback vs
//! fail-closed errors, equivalence certification, and 1st/2nd/3rd Futamura
//! projections (`design/05-02 §3.2, §3.3, §3.6, §3.7`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType,
};

use zed_stage::bta::{BtaError, BtaSeeds};
use zed_stage::mix::{EquivConfig, EquivalenceMismatch, MixBudgetPolicy, MixError};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, CompileTargetSpec, EvictionPolicy, FallbackPolicy, FallbackReason,
    InputTaint, RtCompileCache, RtCompileConfig, RtCompileError, RtCompileOutcome,
    RtCompileRefusal, RtCompileRequest, RtOptLevel, SanitizedInput, StaticInput, TargetArch,
    TargetOs, compute_rt_compile_key, project_rt_compile,
};
use zed_stage::{MixResidualCache, SpecArg, StageError, StageLimits};

type TestRes = Result<(), Box<dyn Error>>;

/// Builds the 3-opcode RVSDG bytecode interpreter `interp(start_pc, acc)`
/// (`pc=0: acc*2; pc=1: acc+5; pc=2: acc-1`, loop while `pc < 3`) plus `main() = interp(0, 19) = 42`.
fn build_futamura_interpreter(
    interner: &mut Interner,
    interp_sym: &str,
    main_sym: &str,
) -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let interp_name = interner.intern(interp_sym);
    let (interp_fid, irid, _) = b.begin_function(
        interp_name,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, p_pc) = b.emit_load_param(irid, 0, int_f.clone(), sp)?;
    let (_, p_acc) = b.emit_load_param(irid, 1, int_f.clone(), sp)?;

    let (body, _) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, pc) = b.emit_load_param(body, 0, int_f.clone(), sp)?;
    let (_, acc) = b.emit_load_param(body, 1, int_f.clone(), sp)?;
    let (_, k0) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, is0) = b.emit_prim(body, PrimOp::Eq, &[pc, k0], bool_f.clone(), sp)?;

    let (br_not0, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, n0_pc) = b.emit_load_param(br_not0, 0, int_f.clone(), sp)?;
    let (_, n0_acc) = b.emit_load_param(br_not0, 1, int_f.clone(), sp)?;
    let (_, k1) = b.emit_const(br_not0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, is1) = b.emit_prim(br_not0, PrimOp::Eq, &[n0_pc, k1], bool_f.clone(), sp)?;

    let (br_2, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, a2) = b.emit_load_param(br_2, 0, int_f.clone(), sp)?;
    let (_, sub1) = b.emit_const(br_2, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, r2) = b.emit_prim(br_2, PrimOp::Sub, &[a2, sub1], int_f.clone(), sp)?;
    b.set_region_results(br_2, &[r2])?;

    let (br_1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, a1) = b.emit_load_param(br_1, 0, int_f.clone(), sp)?;
    let (_, add5) = b.emit_const(br_1, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, r1) = b.emit_prim(br_1, PrimOp::Add, &[a1, add5], int_f.clone(), sp)?;
    b.set_region_results(br_1, &[r1])?;

    let (_, inner_g) = b.emit_gamma(
        br_not0,
        is1,
        &[n0_acc],
        &[br_2, br_1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_not0, &inner_g)?;

    let (br_0, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, a0) = b.emit_load_param(br_0, 1, int_f.clone(), sp)?;
    let (_, mul2) = b.emit_const(br_0, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, r0) = b.emit_prim(br_0, PrimOp::Mul, &[a0, mul2], int_f.clone(), sp)?;
    b.set_region_results(br_0, &[r0])?;

    let (_, next_acc) = b.emit_gamma(
        body,
        is0,
        &[pc, acc],
        &[br_not0, br_0],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, step) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, lim) = b.emit_const(body, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    let (_, next_pc) = b.emit_prim(body, PrimOp::Add, &[pc, step], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_pc, lim], bool_f, sp)?;
    b.set_region_results(body, &[cont, next_pc, next_acc[0]])?;

    let (_, touts) = b.emit_theta(
        irid,
        body,
        &[p_pc, p_acc],
        &[int_f.clone(), int_f.clone()],
        sp,
    )?;
    b.set_region_results(irid, &[touts[1]])?;
    b.emit_return(irid, &[touts[1]], sp)?;

    let main_name = interner.intern(main_sym);
    let (main_fid, mrid, _) = b.begin_function(main_name, &[], true, sp)?;
    let (_, start0) = b.emit_const(mrid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, acc19) = b.emit_const(mrid, ConstVal::Int(Int::from(19)), int_f.clone(), sp)?;
    let (_, mres) = b.emit_apply(
        mrid,
        ApplyTarget::Direct(interp_fid),
        &[start0, acc19],
        &[int_f],
        sp,
    )?;
    b.set_region_results(mrid, &mres)?;
    b.emit_return(mrid, &mres, sp)?;
    b.set_entry(main_fid);
    Ok((b.finish(), interp_fid, main_fid))
}

fn build_pure_add_module(interner: &mut Interner) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("add_dyn");
    let (fid, rid, _) = b.begin_function(
        fname,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, p0) = b.emit_load_param(rid, 0, int_f.clone(), sp)?;
    let (_, p1) = b.emit_load_param(rid, 1, int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[p0, p1], int_f, sp)?;
    b.set_region_results(rid, &[sum])?;
    b.emit_return(rid, &[sum], sp)?;
    b.set_entry(fid);
    Ok((b.finish(), fid))
}

#[test]
fn rt_compile_capability_taint_secret_target_and_limits_fail_closed() -> TestRes {
    let mut interner = Interner::new();
    let (module, interp_fid, _) = build_futamura_interpreter(&mut interner, "interp", "main")?;
    let mut cache = RtCompileCache::default();
    let mut mix_cache = MixResidualCache::default();
    let seeds = BtaSeeds::default();
    let clean_inputs = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::dynamic(),
    ];

    // 1. Missing capability refuses fail-closed even under AllowInterpreterFallback.
    let req_no_cap = RtCompileRequest {
        pre_spec: &module,
        target: Some(interp_fid),
        static_inputs: &clean_inputs,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: None,
        config: RtCompileConfig::default(),
    };
    assert!(matches!(
        project_rt_compile(&req_no_cap, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::MissingCompilerCapability
        ))
    ));
    assert!(cache.is_empty());

    // 2. Revoked capability & blank issuer & grant-ceiling exceeded refuse fail-closed.
    let mut revoked = CompileCapabilityGrant::new(7, "runtime-host", StageLimits::default());
    revoked.revoke();
    let req_revoked = RtCompileRequest {
        capability: Some(&revoked),
        ..req_no_cap
    };
    assert!(matches!(
        project_rt_compile(&req_revoked, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::RevokedCompilerCapability { grant_id: 7 }
        ))
    ));

    let blank_issuer = CompileCapabilityGrant::new(8, "  ", StageLimits::default());
    let req_blank = RtCompileRequest {
        capability: Some(&blank_issuer),
        ..req_revoked
    };
    assert!(matches!(
        project_rt_compile(&req_blank, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::MissingCompilerCapability
        ))
    ));

    let small_cap = CompileCapabilityGrant::new(
        9,
        "runtime-host",
        StageLimits {
            work_limit: 100,
            mem_limit_bytes: 1024,
        },
    );
    let req_over_cap = RtCompileRequest {
        capability: Some(&small_cap),
        ..req_blank
    };
    assert!(matches!(
        project_rt_compile(&req_over_cap, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::CapabilityLimitsExceeded { .. }
        ))
    ));

    // 3. #untrusted static input & #untrusted source refuse fail-closed (NEVER fallback);
    //    explicit SanitizedInput::sanitize succeeds, empty sanitizer tag & secret sanitize refuse.
    let cap = CompileCapabilityGrant::new(1, "runtime-host", StageLimits::default());
    let untrusted_arg = StaticInput::untrusted(SpecArg::Const(ConstVal::Int(Int::from(0))));
    let untrusted_inputs = [untrusted_arg.clone(), StaticInput::dynamic()];
    let req_taint_arg = RtCompileRequest {
        pre_spec: &module,
        target: Some(interp_fid),
        static_inputs: &untrusted_inputs,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    assert!(matches!(
        project_rt_compile(&req_taint_arg, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(0) }
        ))
    ));

    let req_taint_src = RtCompileRequest {
        static_inputs: &clean_inputs,
        source_taint: InputTaint::Untrusted,
        ..req_taint_arg
    };
    assert!(matches!(
        project_rt_compile(&req_taint_src, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: None }
        ))
    ));

    assert!(matches!(
        SanitizedInput::sanitize(untrusted_arg.clone(), " \t "),
        Err(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: None }
        ))
    ));
    let secret_arg = StaticInput::secret(SpecArg::Const(ConstVal::Int(Int::from(0))));
    assert!(matches!(
        SanitizedInput::sanitize(secret_arg.clone(), "allowlist"),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: None }
        ))
    ));
    let sanitized = SanitizedInput::sanitize(untrusted_arg, "query_ast_validator")?;
    assert_eq!(sanitized.sanitizer_tag(), "query_ast_validator");
    let sanitized_inputs = [sanitized.into_static_input(), StaticInput::dynamic()];
    let req_sanitized = RtCompileRequest {
        static_inputs: &sanitized_inputs,
        source_taint: InputTaint::Clean,
        ..req_taint_src
    };
    let ok_san = project_rt_compile(&req_sanitized, &mut cache, &mut mix_cache, &mut interner)?;
    assert!(ok_san.is_compiled());

    // 4. #secret static input, #secret source, @cryptosafe target, and BtaSeeds param taints refuse!
    let secret_inputs = [secret_arg, StaticInput::dynamic()];
    let req_sec_arg = RtCompileRequest {
        static_inputs: &secret_inputs,
        ..req_sanitized
    };
    assert!(matches!(
        project_rt_compile(&req_sec_arg, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: Some(0) }
        ))
    ));
    let req_sec_src = RtCompileRequest {
        static_inputs: &clean_inputs,
        source_taint: InputTaint::Secret,
        ..req_sec_arg
    };
    assert!(matches!(
        project_rt_compile(&req_sec_src, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: None }
        ))
    ));

    let mut crypto_seeds = BtaSeeds::default();
    crypto_seeds.cryptosafe_funcs.insert(interp_fid);
    let req_crypto = RtCompileRequest {
        source_taint: InputTaint::Clean,
        seeds: &crypto_seeds,
        ..req_sec_src
    };
    assert!(matches!(
        project_rt_compile(&req_crypto, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: None }
        ))
    ));

    let mut sec_param_seeds = BtaSeeds::default();
    sec_param_seeds.secret_params.insert((interp_fid, 0));
    let req_sec_p = RtCompileRequest {
        seeds: &sec_param_seeds,
        ..req_crypto
    };
    assert!(matches!(
        project_rt_compile(&req_sec_p, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: Some(0) }
        ))
    ));

    let mut unt_param_seeds = BtaSeeds::default();
    unt_param_seeds.untrusted_params.insert((interp_fid, 0));
    let req_unt_p = RtCompileRequest {
        seeds: &unt_param_seeds,
        ..req_sec_p
    };
    assert!(matches!(
        project_rt_compile(&req_unt_p, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(0) }
        ))
    ));

    // 5. Invalid target, zero StageLimits, invalid ZIR, OOB FuncId, arity mismatch, & cache bounds.
    let bad_target_cfg = RtCompileConfig {
        target: CompileTargetSpec {
            target_id: "bad target\n".to_owned(),
            ..CompileTargetSpec::host_default()
        },
        ..RtCompileConfig::default()
    };
    let req_bad_tgt = RtCompileRequest {
        seeds: &seeds,
        config: bad_target_cfg,
        ..req_unt_p
    };
    assert!(matches!(
        project_rt_compile(&req_bad_tgt, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::InvalidTarget { .. }
        ))
    ));

    let zero_lim_cfg = RtCompileConfig::default().with_limits(StageLimits {
        work_limit: 0,
        mem_limit_bytes: 1024,
    });
    let req_zero_lim = RtCompileRequest {
        config: zero_lim_cfg,
        ..req_bad_tgt
    };
    assert!(matches!(
        project_rt_compile(&req_zero_lim, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::InvalidLimits { .. }
        ))
    ));

    let bad_zir = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    let req_bad_zir = RtCompileRequest {
        pre_spec: &bad_zir,
        target: None,
        static_inputs: &[],
        config: RtCompileConfig::default(),
        ..req_zero_lim
    };
    assert!(matches!(
        project_rt_compile(&req_bad_zir, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Stage(StageError::InvalidZir(_)))
    ));

    let req_oob_fn = RtCompileRequest {
        pre_spec: &module,
        target: Some(FuncId(99)),
        ..req_bad_zir
    };
    assert!(matches!(
        project_rt_compile(&req_oob_fn, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Mix(MixError::TargetFuncOutOfBounds { .. }))
    ));

    let too_many = [
        StaticInput::dynamic(),
        StaticInput::dynamic(),
        StaticInput::dynamic(),
    ];
    let req_arity = RtCompileRequest {
        target: Some(interp_fid),
        static_inputs: &too_many,
        ..req_oob_fn
    };
    assert!(matches!(
        project_rt_compile(&req_arity, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::StaticArgArityMismatch {
                expected: 2,
                got: 3
            }
        ))
    ));

    assert!(matches!(
        RtCompileCache::new(0, 1024, EvictionPolicy::Fifo),
        Err(RtCompileError::Refused(
            RtCompileRefusal::InvalidCacheBounds { .. }
        ))
    ));
    assert!(matches!(
        RtCompileCache::new(4, 0, EvictionPolicy::Lru),
        Err(RtCompileError::Refused(
            RtCompileRefusal::InvalidCacheBounds { .. }
        ))
    ));
    Ok(())
}

#[test]
fn rt_compile_content_addressed_cache_alpha_invariance_and_fifo_lru_eviction() -> TestRes {
    // 1. Alpha-invariant cache key across two interners with completely different symbol orders.
    let mut i1 = Interner::new();
    let _ = i1.intern("noise_a");
    let (m1, fid1, _) = build_futamura_interpreter(&mut i1, "interp", "main")?;

    let mut i2 = Interner::new();
    for k in ["z1", "z2", "z3", "z4"] {
        let _ = i2.intern(k);
    }
    let (m2, fid2, _) = build_futamura_interpreter(&mut i2, "interp", "main")?;

    let cap = CompileCapabilityGrant::new(1, "host", StageLimits::default());
    let seeds = BtaSeeds::default();
    let inputs0 = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::dynamic(),
    ];
    let mut cache = RtCompileCache::new(2, 1 << 20, EvictionPolicy::Lru)?;
    assert_eq!(cache.policy(), EvictionPolicy::Lru);
    let mut mix_cache = MixResidualCache::default();

    let r1 = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m1,
            target: Some(fid1),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut cache,
        &mut mix_cache,
        &mut i1,
    )?;
    let r2 = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m2,
            target: Some(fid2),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut cache,
        &mut mix_cache,
        &mut i2,
    )?;
    assert_eq!(r1.key(), r2.key());
    assert!(matches!(
        r1,
        RtCompileOutcome::Compiled {
            cache_hit: false,
            ..
        }
    ));
    assert!(matches!(
        r2,
        RtCompileOutcome::Compiled {
            cache_hit: true,
            ..
        }
    ));
    assert_eq!(cache.stats().hits, 1);
    assert_eq!(cache.stats().misses, 1);
    assert!(cache.lookup(&r1.key()).is_some());
    assert_eq!(r1.key().as_bytes(), r2.key().as_digest().as_bytes());

    // 2. Distinct target arch/os/opt, limits, opt_policy, and SpecArg kinds yield distinct keys.
    assert_eq!(
        CompileTargetSpec::default(),
        CompileTargetSpec::host_default()
    );
    assert_eq!(
        [
            TargetArch::X86_64.tag_str(),
            TargetArch::Aarch64.tag_str(),
            TargetArch::Riscv64.tag_str(),
            TargetArch::Wasm32.tag_str(),
        ],
        ["x86_64", "aarch64", "riscv64", "wasm32"]
    );
    assert_eq!(
        [
            TargetOs::Linux.tag_str(),
            TargetOs::Macos.tag_str(),
            TargetOs::Windows.tag_str(),
            TargetOs::Freestanding.tag_str(),
        ],
        ["linux", "macos", "windows", "freestanding"]
    );
    let d0 = Digest::from_bytes([1u8; 32]);
    let k_base = compute_rt_compile_key(
        d0,
        Some(fid1),
        &[
            SpecArg::Dynamic,
            SpecArg::Refined(d0),
            SpecArg::Closure(DefId(3)),
        ],
        &seeds,
        &RtCompileConfig::default(),
        &i1,
    );
    let alt_cfg = RtCompileConfig {
        target: CompileTargetSpec {
            arch: TargetArch::Aarch64,
            os: TargetOs::Freestanding,
            opt_level: RtOptLevel::Fast,
            enable_proof_opts: false,
            target_id: "aarch64-freestanding-fast".to_owned(),
        },
        mix_config: RtCompileConfig::default()
            .mix_config
            .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit),
        ..RtCompileConfig::default()
    };
    let k_alt = compute_rt_compile_key(
        d0,
        None,
        &[SpecArg::Const(ConstVal::Int(Int::from(7)))],
        &seeds,
        &alt_cfg,
        &i1,
    );
    assert_ne!(k_base, k_alt);

    // 3. Deterministic LRU eviction (`max_entries = 2`): insert k0, insert k1, touch k0 -> k1 evicted on k2!
    let inputs1 = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(1)))),
        StaticInput::dynamic(),
    ];
    let inputs2 = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(2)))),
        StaticInput::dynamic(),
    ];
    let k0 = r1.key();
    let k1 = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m1,
            target: Some(fid1),
            static_inputs: &inputs1,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut cache,
        &mut mix_cache,
        &mut i1,
    )?
    .key();
    assert_eq!(cache.ordered_keys(), vec![k1, k0]);
    // Touch k0 -> k0 becomes MRU head, k1 becomes LRU tail!
    assert!(cache.touch_and_get(&k0).is_some());
    assert_eq!(cache.ordered_keys(), vec![k0, k1]);
    let digest_before = cache.state_digest();
    let k2 = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m1,
            target: Some(fid1),
            static_inputs: &inputs2,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut cache,
        &mut mix_cache,
        &mut i1,
    )?
    .key();
    assert_eq!(cache.ordered_keys(), vec![k2, k0]);
    assert!(cache.lookup(&k1).is_none());
    assert_eq!(cache.drain_evicted(), vec![k1]);
    assert_ne!(digest_before, cache.state_digest());

    // 4. Re-inserting an existing key updates cleanly without spurious eviction, and
    //    a 3-entry LRU cache exercises head no-op, middle promotion, middle unlink,
    //    and head unlink deterministically.
    let existing = cache.lookup(&k0).ok_or("missing k0")?.clone();
    assert!(cache.insert(existing.clone()));
    assert_eq!(cache.len(), 2);
    assert!(cache.drain_evicted().is_empty());

    let mut lru3 = RtCompileCache::new(3, 1 << 20, EvictionPolicy::Lru)?;
    let mut e_a = existing.clone();
    e_a.key = k0;
    let mut e_b = existing.clone();
    e_b.key = k1;
    let mut e_c = existing;
    e_c.key = k2;
    let (ka, kb, kc) = (e_a.key, e_b.key, e_c.key);
    assert!(lru3.insert(e_a));
    assert!(lru3.insert(e_b.clone()));
    assert!(lru3.insert(e_c.clone()));
    assert_eq!(lru3.ordered_keys(), vec![kc, kb, ka]);
    // Touch MRU head (`kc` no-op) then promote middle (`kb` -> head).
    assert!(lru3.touch_and_get(&kc).is_some());
    assert_eq!(lru3.ordered_keys(), vec![kc, kb, ka]);
    assert!(lru3.touch_and_get(&kb).is_some());
    assert_eq!(lru3.ordered_keys(), vec![kb, kc, ka]);
    // Re-insert middle (`kc`) and re-insert head (`kc`) to exercise both non-tail unlinks.
    assert!(lru3.insert(e_c.clone()));
    assert_eq!(lru3.ordered_keys(), vec![kc, kb, ka]);
    assert!(lru3.insert(e_c));
    assert_eq!(lru3.ordered_keys(), vec![kc, kb, ka]);
    assert!(lru3.drain_evicted().is_empty());

    // Oversized entry skips WITHOUT evicting existing valid entries.
    let mut tiny_cache = RtCompileCache::new(4, 32, EvictionPolicy::Fifo)?;
    let out_over = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m1,
            target: Some(fid1),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut tiny_cache,
        &mut mix_cache,
        &mut i1,
    )?;
    assert!(matches!(
        out_over,
        RtCompileOutcome::Compiled {
            cached_in_table: false,
            ..
        }
    ));
    assert_eq!(tiny_cache.stats().oversized_skips, 1);
    assert!(tiny_cache.is_empty());

    // 5. FIFO ignores touch recency (`max_entries = 2`): touching oldest still evicts oldest.
    let mut fifo = RtCompileCache::new(2, 1 << 20, EvictionPolicy::Fifo)?;
    let _ = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m1,
            target: Some(fid1),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut fifo,
        &mut mix_cache,
        &mut i1,
    )?;
    let _ = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m1,
            target: Some(fid1),
            static_inputs: &inputs1,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut fifo,
        &mut mix_cache,
        &mut i1,
    )?;
    assert!(fifo.touch_and_get(&k0).is_some());
    let _ = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &m1,
            target: Some(fid1),
            static_inputs: &inputs2,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut fifo,
        &mut mix_cache,
        &mut i1,
    )?;
    assert_eq!(fifo.drain_evicted(), vec![k0]);
    Ok(())
}

#[test]
fn rt_compile_budget_fallback_no_progress_and_equivalence_cert() -> TestRes {
    let mut interner = Interner::new();
    let (module, interp_fid, _) = build_futamura_interpreter(&mut interner, "interp", "main")?;
    let cap = CompileCapabilityGrant::new(1, "host", StageLimits::default());
    let seeds = BtaSeeds::default();
    let mut cache = RtCompileCache::default();
    let mut mix_cache = MixResidualCache::default();
    let inputs0 = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::dynamic(),
    ];

    // 1. Tight work_limit -> graceful Fallback under AllowInterpreterFallback (0 cache pollution!),
    //    vs Err under FailClosed!
    let tight_w = RtCompileConfig {
        fallback_policy: FallbackPolicy::AllowInterpreterFallback,
        ..RtCompileConfig::default()
    }
    .with_limits(StageLimits {
        work_limit: 2,
        mem_limit_bytes: 1 << 20,
    });
    let fb_w = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &module,
            target: Some(interp_fid),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: tight_w.clone(),
        },
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(!fb_w.is_compiled());
    assert!(matches!(
        fb_w,
        RtCompileOutcome::Fallback {
            reason: FallbackReason::WorkLimitExceeded { limit: 2 },
            unspecialized_target: Some(fid),
            ..
        } if fid == interp_fid
    ));
    assert!(cache.is_empty());

    let strict_w = RtCompileConfig {
        fallback_policy: FallbackPolicy::FailClosed,
        ..tight_w
    };
    assert!(matches!(
        project_rt_compile(
            &RtCompileRequest {
                pre_spec: &module,
                target: Some(interp_fid),
                static_inputs: &inputs0,
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: strict_w,
            },
            &mut cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Mix(
            MixError::Stage(StageError::WorkLimitExceeded { limit: 2 })
                | MixError::Bta(BtaError::Stage(StageError::WorkLimitExceeded { limit: 2 }))
        ))
    ));

    // 2. Tight mem_limit_bytes -> graceful MemoryLimitExceeded fallback!
    let tight_m = RtCompileConfig::default().with_limits(StageLimits {
        work_limit: 100_000,
        mem_limit_bytes: 1,
    });
    let fb_m = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &module,
            target: Some(interp_fid),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: tight_m,
        },
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(matches!(
        fb_m,
        RtCompileOutcome::Fallback {
            reason: FallbackReason::MemoryLimitExceeded { limit: 1 },
            ..
        }
    ));

    // 3. No specialization progress on all-dynamic module -> NoSpecializationProgress fallback.
    let (add_mod, add_fid) = build_pure_add_module(&mut interner)?;
    let no_prog_cfg = RtCompileConfig {
        require_specialization_progress: true,
        fallback_policy: FallbackPolicy::AllowInterpreterFallback,
        ..RtCompileConfig::default()
    };
    let fb_np = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &add_mod,
            target: Some(add_fid),
            static_inputs: &[StaticInput::dynamic(), StaticInput::dynamic()],
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: no_prog_cfg,
        },
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(matches!(
        fb_np,
        RtCompileOutcome::Fallback {
            reason: FallbackReason::NoSpecializationProgress,
            ..
        }
    ));
    assert!(cache.is_empty());

    // 4. Whole-module equivalence verification succeeds cleanly, while partial static-arg
    //    domain narrowing with verify_equivalence == true fails closed (never silent None!).
    let eq_cfg = RtCompileConfig {
        verify_equivalence: true,
        equiv_config: EquivConfig::default(),
        ..RtCompileConfig::default()
    };
    let cert_out = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &add_mod,
            target: None,
            static_inputs: &[],
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: eq_cfg.clone(),
        },
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(matches!(
        cert_out,
        RtCompileOutcome::Compiled {
            equiv_cert: Some(_),
            ..
        }
    ));

    let partial_eq_err = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &module,
            target: Some(interp_fid),
            static_inputs: &inputs0,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: eq_cfg,
        },
        &mut cache,
        &mut mix_cache,
        &mut interner,
    );
    assert!(matches!(
        partial_eq_err,
        Err(RtCompileError::EquivalenceFailed(
            EquivalenceMismatch::UncertifiableDivergence { .. }
        ))
    ));
    Ok(())
}
