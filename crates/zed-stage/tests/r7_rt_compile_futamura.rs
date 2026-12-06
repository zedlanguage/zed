//! Second and third Futamura projection tests (`StagedCompilerHandle` &
//! `CompilerGeneratorHandle`) for `R7-01/rt-compile` (`design/05-02 §3.6(2)`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::ExprId;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp,
    RegionKind, ValueId, ZirModule, ZirType,
};

use zed_stage::StageLevel;
use zed_stage::bta::{BtaSeeds, HintFacetKind, HintFacetRead, ShapeReadKind, ShapeTrigger};
use zed_stage::mix::EquivConfig;
use zed_stage::rt_compile::{
    CompileCapabilityGrant, EvictionPolicy, FallbackPolicy, FallbackReason, InputTaint,
    RtCompileCache, RtCompileConfig, RtCompileError, RtCompileOutcome, RtCompileRefusal,
    RtCompileRequest, SecondProjectionRequest, StaticInput, compute_rt_compile_key,
    estimate_residual_bytes, hash_bta_seeds, project_rt_compile, rt_compile_second_projection,
    rt_compile_third_projection,
};
use zed_stage::{MixResidualCache, SpecArg, SpecMask, StageLimits, compile_unit_interleaved};

type TestRes = Result<(), Box<dyn Error>>;

fn build_interpreter(interner: &mut Interner) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let interp_name = interner.intern("interp");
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

    let main_name = interner.intern("main");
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
    Ok((b.finish(), interp_fid))
}

fn has_theta_node(module: &ZirModule, fid: FuncId) -> bool {
    module
        .funcs
        .get(fid)
        .and_then(|f| module.regions.get(f.body))
        .is_some_and(|r| {
            r.nodes.iter().any(|&nid| {
                matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Theta { .. })
                )
            })
        })
}

#[test]
fn rt_compile_second_and_third_futamura_projections() -> TestRes {
    let mut interner = Interner::new();
    let (module, interp_fid) = build_interpreter(&mut interner)?;
    let mut cap = CompileCapabilityGrant::new(1, "host", StageLimits::default());
    let no_self_cap =
        CompileCapabilityGrant::new(2, "host", StageLimits::default()).with_self_application(false);
    let seeds = BtaSeeds::default();
    let mask = SpecMask::from_indices(2, vec![0]);

    // 1. Self-application grant enforced on BOTH 2nd and 3rd projections.
    assert!(matches!(
        rt_compile_third_projection(Some(&no_self_cap), RtCompileConfig::default()),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SelfApplicationNotGranted
        ))
    ));
    assert!(matches!(
        rt_compile_third_projection(None, RtCompileConfig::default()),
        Err(RtCompileError::Refused(
            RtCompileRefusal::MissingCompilerCapability
        ))
    ));
    assert!(matches!(
        rt_compile_second_projection(
            &SecondProjectionRequest {
                interp_zir: &module,
                interp_func: interp_fid,
                program_mask: mask.clone(),
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&no_self_cap),
                config: RtCompileConfig::default(),
            },
            &interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SelfApplicationNotGranted
        ))
    ));

    // Wrong mask arity & @cryptosafe interpreter refused on 2nd projection.
    let bad_mask = SpecMask::from_indices(3, vec![0]);
    assert!(matches!(
        rt_compile_second_projection(
            &SecondProjectionRequest {
                interp_zir: &module,
                interp_func: interp_fid,
                program_mask: bad_mask,
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::StaticArgArityMismatch {
                expected: 2,
                got: 3
            }
        ))
    ));
    let mut crypto_seeds = BtaSeeds::default();
    crypto_seeds.cryptosafe_funcs.insert(interp_fid);
    assert!(matches!(
        rt_compile_second_projection(
            &SecondProjectionRequest {
                interp_zir: &module,
                interp_func: interp_fid,
                program_mask: mask.clone(),
                source_taint: InputTaint::Clean,
                seeds: &crypto_seeds,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: None }
        ))
    ));

    // 2. 3rd projection (`coge`) -> generates 2nd projection (`StagedCompilerHandle`) matching direct 2nd projection!
    let coge = rt_compile_third_projection(Some(&cap), RtCompileConfig::default())?;
    assert_ne!(coge.generator_digest(), Digest::ZERO);
    let req2 = SecondProjectionRequest {
        interp_zir: &module,
        interp_func: interp_fid,
        program_mask: mask,
        source_taint: InputTaint::Clean,
        seeds: &seeds,
        capability: Some(&cap),
        config: RtCompileConfig::default(),
    };
    let compiler_direct = rt_compile_second_projection(&req2, &interner)?;
    let compiler_from_coge = coge.generate_compiler(&req2, &interner)?;
    assert_eq!(
        compiler_direct.compiler_digest(),
        compiler_from_coge.compiler_digest()
    );
    assert_eq!(compiler_from_coge.interp_func(), interp_fid);
    assert_ne!(compiler_from_coge.interp_alpha_digest(), Digest::ZERO);
    assert_ne!(compiler_from_coge.bta_digest(), Digest::ZERO);
    assert_eq!(compiler_from_coge.program_mask().arity, 2);

    // 3. Dedicated compiler specializes program pc=0 -> eliminates Theta loop!
    let mut cache = RtCompileCache::default();
    let mut mix_cache = MixResidualCache::default();
    let compiled0 = compiler_from_coge.compile_program(
        &[
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(999)))),
        ],
        Some(&cap),
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    match &compiled0 {
        RtCompileOutcome::Compiled {
            residual,
            cache_hit,
            ..
        } => {
            assert!(!cache_hit);
            assert!(
                !has_theta_node(&residual.residual_module, interp_fid),
                "2nd/3rd Futamura projection must eliminate interpreter Theta loop"
            );
        }
        RtCompileOutcome::Fallback { .. } => return Err("expected compiled Futamura output".into()),
    }

    // Second compile with different non-relevant slot value hits the SAME masked cache key!
    let compiled0_hit = compiler_from_coge.compile_program(
        &[
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
            StaticInput::dynamic(),
        ],
        Some(&cap),
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert_eq!(compiled0.key(), compiled0_hit.key());
    assert!(matches!(
        compiled0_hit,
        RtCompileOutcome::Compiled {
            cache_hit: true,
            ..
        }
    ));

    // Tainted/secret/oversized-arity inputs and revoked/missing capabilities are rejected!
    assert!(matches!(
        compiler_from_coge.compile_program(
            &[
                StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
                StaticInput::untrusted(SpecArg::Const(ConstVal::Int(Int::from(1)))),
            ],
            Some(&cap),
            &mut cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(1) }
        ))
    ));
    assert!(matches!(
        compiler_from_coge.compile_program(
            &[
                StaticInput::secret(SpecArg::Const(ConstVal::Int(Int::from(0)))),
                StaticInput::dynamic(),
            ],
            Some(&cap),
            &mut cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: Some(0) }
        ))
    ));
    assert!(matches!(
        compiler_from_coge.compile_program(
            &[
                StaticInput::dynamic(),
                StaticInput::dynamic(),
                StaticInput::dynamic(),
            ],
            Some(&cap),
            &mut cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::StaticArgArityMismatch {
                expected: 2,
                got: 3
            }
        ))
    ));
    assert!(matches!(
        compiler_from_coge.compile_program(&[], None, &mut cache, &mut mix_cache, &mut interner),
        Err(RtCompileError::Refused(
            RtCompileRefusal::MissingCompilerCapability
        ))
    ));
    cap.revoke();
    assert!(matches!(
        compiler_from_coge.compile_program(
            &[
                StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
                StaticInput::dynamic(),
            ],
            Some(&cap),
            &mut cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::RevokedCompilerCapability { grant_id: 1 }
        ))
    ));
    Ok(())
}

#[test]
fn rt_compile_bta_seeds_key_isolation_and_interning_invariance() -> TestRes {
    let mut i1 = Interner::new();
    let _ = i1.intern("pad_a");
    let p1 = i1.intern("config.toml");
    let t1 = i1.intern("T");

    let mut i2 = Interner::new();
    let _ = i2.intern("pad_x");
    let _ = i2.intern("pad_y");
    let _ = i2.intern("pad_z");
    let t2 = i2.intern("T");
    let p2 = i2.intern("config.toml");
    assert_ne!(p1, p2);
    assert_ne!(t1, t2);

    let populate = |port_sym, target_sym| {
        let mut s = BtaSeeds::default();
        s.pinned_ports.insert(port_sym);
        s.static_params.insert((FuncId(0), 0), StageLevel(0));
        s.settled_values.insert(ValueId(1), StageLevel(0));
        s.untrusted_values.insert(ValueId(2));
        s.untrusted_params.insert((FuncId(0), 1));
        s.secret_values.insert(ValueId(3));
        s.secret_params.insert((FuncId(1), 0));
        s.cryptosafe_funcs.insert(FuncId(2));
        s.impure_funcs.insert(FuncId(3));
        s.hint_values.insert(ValueId(4));
        s.hint_nodes.insert(NodeId(5));
        s.proof_values.insert(ValueId(6));
        s.proof_nodes.insert(NodeId(7));
        s.stage_lifts.insert(NodeId(8), StageLevel(1));
        s.spec_masks
            .insert(FuncId(0), SpecMask::from_indices(2, vec![0]));
        s.func_defs.insert(FuncId(0), DefId(9));
        s.shape_triggers.push_trigger(ShapeTrigger {
            func_def: DefId(9),
            expr_id: ExprId(0),
            kind: ShapeReadKind::Shape,
            target_sym: Some(target_sym),
            param_slot: Some(0),
            span: Span::synthetic(),
        });
        s.shape_triggers.hint_reads.push(HintFacetRead {
            func_def: DefId(9),
            expr_id: ExprId(1),
            kind: HintFacetKind::Cost,
            span: Span::synthetic(),
        });
        s
    };

    let s1 = populate(p1, t1);
    let s2 = populate(p2, t2);
    assert_eq!(hash_bta_seeds(&s1, &i1), hash_bta_seeds(&s2, &i2));
    assert_ne!(
        hash_bta_seeds(&BtaSeeds::default(), &i1),
        hash_bta_seeds(&s1, &i1)
    );

    // Caching an unconstrained whole-module specialization MUST NEVER poison a
    // subsequent request with `@cryptosafe` seeds on the same `pre_spec`!
    let (interp, interp_fid) = build_interpreter(&mut i1)?;
    let cap = CompileCapabilityGrant::new(1, "host", StageLimits::default());
    let mut cache = RtCompileCache::default();
    let mut mix_cache = MixResidualCache::default();
    let plain_out = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &interp,
            target: None,
            static_inputs: &[],
            source_taint: InputTaint::Clean,
            seeds: &BtaSeeds::default(),
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut cache,
        &mut mix_cache,
        &mut i1,
    )?;
    let mut crypto_seeds = BtaSeeds::default();
    crypto_seeds.cryptosafe_funcs.insert(interp_fid);
    let crypto_out = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &interp,
            target: None,
            static_inputs: &[],
            source_taint: InputTaint::Clean,
            seeds: &crypto_seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &mut cache,
        &mut mix_cache,
        &mut i1,
    )?;
    assert_ne!(plain_out.key(), crypto_out.key());
    assert!(matches!(
        crypto_out,
        RtCompileOutcome::Compiled {
            cache_hit: false,
            ..
        }
    ));
    Ok(())
}

#[test]
fn rt_compile_round2_p0_key_admission_futamura_and_equiv_regressions() -> TestRes {
    let mut interner = Interner::new();
    let (interp, interp_fid) = build_interpreter(&mut interner)?;
    let cap =
        CompileCapabilityGrant::new(1, "host", StageLimits::default()).with_self_application(true);
    let seeds = BtaSeeds::default();
    let mut cache = RtCompileCache::default();
    let mut mix_cache = MixResidualCache::default();

    // P0-1a: `fallback_policy` MUST partition `opt_policy_digest` so FailClosed caching an
    // unchanged module NEVER causes AllowInterpreterFallback to return a stale cache hit!
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b_add = ModuleBuilder::new();
    let add_name = interner.intern("add_dyn");
    let (add_fid, arid, _) = b_add.begin_function(
        add_name,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, ax) = b_add.emit_load_param(arid, 0, int_f.clone(), sp)?;
    let (_, ay) = b_add.emit_load_param(arid, 1, int_f.clone(), sp)?;
    let (_, asum) = b_add.emit_prim(arid, PrimOp::Add, &[ax, ay], int_f.clone(), sp)?;
    b_add.set_region_results(arid, &[asum])?;
    b_add.emit_return(arid, &[asum], sp)?;
    let add_mod = b_add.finish();

    let cfg_fail_closed = RtCompileConfig {
        require_specialization_progress: true,
        fallback_policy: FallbackPolicy::FailClosed,
        ..RtCompileConfig::default()
    };
    let cfg_allow_fb = RtCompileConfig {
        require_specialization_progress: true,
        fallback_policy: FallbackPolicy::AllowInterpreterFallback,
        ..RtCompileConfig::default()
    };
    assert_ne!(
        cfg_fail_closed.opt_policy_digest(),
        cfg_allow_fb.opt_policy_digest()
    );
    let dyn2 = [StaticInput::dynamic(), StaticInput::dynamic()];
    let out_fc = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &add_mod,
            target: Some(add_fid),
            static_inputs: &dyn2,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: cfg_fail_closed,
        },
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(out_fc.is_compiled());
    let out_fb = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &add_mod,
            target: Some(add_fid),
            static_inputs: &dyn2,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: cfg_allow_fb,
        },
        &mut cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert_ne!(out_fc.key(), out_fb.key());
    assert!(matches!(
        out_fb,
        RtCompileOutcome::Fallback {
            reason: FallbackReason::NoSpecializationProgress,
            ..
        }
    ));

    // P0-1b & P0-1c: `equiv_config` (when `verify_equivalence == true`) and `bta.target_stage`
    // MUST partition `opt_policy_digest` and `RtCompileKey`.
    let mut cfg_eq1 = RtCompileConfig {
        verify_equivalence: true,
        equiv_config: EquivConfig {
            max_exhaustive_domain: 64,
            probe_ints: vec![0, 1],
            ..EquivConfig::default()
        },
        ..RtCompileConfig::default()
    };
    let mut cfg_eq2 = cfg_eq1.clone();
    cfg_eq2.equiv_config.max_exhaustive_domain = 2;
    let mut cfg_eq3 = cfg_eq1.clone();
    cfg_eq3.equiv_config.probe_ints = vec![0, 1, 7];
    assert_ne!(cfg_eq1.opt_policy_digest(), cfg_eq2.opt_policy_digest());
    assert_ne!(cfg_eq1.opt_policy_digest(), cfg_eq3.opt_policy_digest());
    cfg_eq1.mix_config.bta.target_stage = StageLevel(1);
    let mut cfg_stage0 = cfg_eq1.clone();
    cfg_stage0.mix_config.bta.target_stage = StageLevel(0);
    assert_ne!(cfg_eq1.opt_policy_digest(), cfg_stage0.opt_policy_digest());

    // P0-1d: `StagedCompilerHandle::compiler_digest` MUST incorporate `seeds` (e.g. `spec_masks`).
    let mut seeds_m1 = BtaSeeds::default();
    seeds_m1
        .spec_masks
        .insert(interp_fid, SpecMask::from_indices(2, vec![0]));
    let mut seeds_m2 = BtaSeeds::default();
    seeds_m2
        .spec_masks
        .insert(interp_fid, SpecMask::from_indices(2, vec![1]));
    let c1 = rt_compile_second_projection(
        &SecondProjectionRequest {
            interp_zir: &interp,
            interp_func: interp_fid,
            program_mask: SpecMask::from_indices(2, vec![0]),
            source_taint: InputTaint::Clean,
            seeds: &seeds_m1,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &interner,
    )?;
    let c2 = rt_compile_second_projection(
        &SecondProjectionRequest {
            interp_zir: &interp,
            interp_func: interp_fid,
            program_mask: SpecMask::from_indices(2, vec![0]),
            source_taint: InputTaint::Clean,
            seeds: &seeds_m2,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &interner,
    )?;
    assert_ne!(c1.compiler_digest(), c2.compiler_digest());

    // P0-2a: `seeds.secret_values` and `seeds.untrusted_values` on target param ValueIds AND
    // LoadParam outputs MUST fail closed in `validate_admission` (never silently skip!).
    let body_id = interp
        .funcs
        .get(interp_fid)
        .ok_or("missing interp func")?
        .body;
    let body_reg = interp.regions.get(body_id).ok_or("missing interp body")?;
    let p0_vid = body_reg.params[0];
    let lp0_out = body_reg
        .nodes
        .iter()
        .find_map(|&nid| match interp.nodes.get(nid)?.kind {
            NodeKind::LoadParam { index: 0 } => {
                interp.node_outputs(nid).and_then(|o| o.first().copied())
            }
            _ => None,
        })
        .ok_or("missing LoadParam 0")?;
    let clean_c0 = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(0)))),
        StaticInput::dynamic(),
    ];
    for (vid, is_secret) in [
        (p0_vid, true),
        (p0_vid, false),
        (lp0_out, true),
        (lp0_out, false),
    ] {
        let mut s = BtaSeeds::default();
        if is_secret {
            s.secret_values.insert(vid);
        } else {
            s.untrusted_values.insert(vid);
        }
        let err = project_rt_compile(
            &RtCompileRequest {
                pre_spec: &interp,
                target: Some(interp_fid),
                static_inputs: &clean_c0,
                source_taint: InputTaint::Clean,
                seeds: &s,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &mut cache,
            &mut mix_cache,
            &mut interner,
        );
        if is_secret {
            assert!(matches!(
                err,
                Err(RtCompileError::Refused(
                    RtCompileRefusal::SecretInputForbidden { index: Some(0) }
                ))
            ));
        } else {
            assert!(matches!(
                err,
                Err(RtCompileError::Refused(
                    RtCompileRefusal::TaintedStaticInput { index: Some(0) }
                ))
            ));
        }
    }

    // P0-2b: `target: None` MUST reject non-empty `static_inputs` (with taint checked first).
    assert!(matches!(
        project_rt_compile(
            &RtCompileRequest {
                pre_spec: &interp,
                target: None,
                static_inputs: &[StaticInput::untrusted(SpecArg::Const(ConstVal::Int(
                    Int::from(0)
                )))],
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &mut cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::TaintedStaticInput { index: Some(0) }
        ))
    ));
    assert!(matches!(
        project_rt_compile(
            &RtCompileRequest {
                pre_spec: &interp,
                target: None,
                static_inputs: &[StaticInput::clean(SpecArg::Const(ConstVal::Int(
                    Int::from(0)
                )))],
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &mut cache,
            &mut mix_cache,
            &mut interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::StaticArgArityMismatch {
                expected: 0,
                got: 1
            }
        ))
    ));

    // P0-2c: 2nd-projection OOB/secret/untrusted `program_mask` refusal & short-arg cache parity.
    let mut oob_mask = SpecMask::from_indices(2, vec![]);
    oob_mask.params.push(5);
    assert!(matches!(
        rt_compile_second_projection(
            &SecondProjectionRequest {
                interp_zir: &interp,
                interp_func: interp_fid,
                program_mask: oob_mask,
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::StaticArgArityMismatch {
                expected: 2,
                got: 6
            }
        ))
    ));
    let mut s_sec_slot = BtaSeeds::default();
    s_sec_slot.secret_values.insert(p0_vid);
    assert!(matches!(
        rt_compile_second_projection(
            &SecondProjectionRequest {
                interp_zir: &interp,
                interp_func: interp_fid,
                program_mask: SpecMask::from_indices(2, vec![0]),
                source_taint: InputTaint::Clean,
                seeds: &s_sec_slot,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &interner,
        ),
        Err(RtCompileError::Refused(
            RtCompileRefusal::SecretInputForbidden { index: Some(0) }
        ))
    ));
    // Uncanonical duplicate mask canonicalizes cleanly; `[Const(0)]` and `[Const(0), Dynamic]`
    // hit the EXACT SAME `RtCompileKey`!
    let mut dup_mask = SpecMask::from_indices(2, vec![0]);
    dup_mask.params.push(0);
    let c_canon = rt_compile_second_projection(
        &SecondProjectionRequest {
            interp_zir: &interp,
            interp_func: interp_fid,
            program_mask: dup_mask,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        },
        &interner,
    )?;
    assert_eq!(c_canon.program_mask().params, vec![0]);
    let mut c_cache = RtCompileCache::default();
    let short_out = c_canon.compile_program(
        &[StaticInput::clean(SpecArg::Const(ConstVal::Int(
            Int::from(0),
        )))],
        Some(&cap),
        &mut c_cache,
        &mut mix_cache,
        &mut interner,
    )?;
    let full_out = c_canon.compile_program(
        &clean_c0,
        Some(&cap),
        &mut c_cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert_eq!(short_out.key(), full_out.key());
    assert!(matches!(
        full_out,
        RtCompileOutcome::Compiled {
            cache_hit: true,
            ..
        }
    ));

    // P0-3: `verify_equivalence: true` on a real specialized multi-function module that spawns
    // non-exported `scale__mix_0` AND honors function-level security/impurity/pinned-port seeds!
    let src = "scale(k: int, x: int) -> int = (x * k + 0) * 1;\n\
               main(x: int) -> int = scale(3, x) + 1;\n";
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let mut multi_seeds = BtaSeeds::default();
    let port_sym = interner.intern("read_cfg");
    multi_seeds.pinned_ports.insert(port_sym);
    let scale_fid = elab
        .module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (interner.resolve(f.name) == Some("scale")).then_some(fid))
        .ok_or("missing scale")?;
    multi_seeds.secret_params.insert((scale_fid, 1));
    multi_seeds.untrusted_params.insert((scale_fid, 1));
    let mut eq_cache = RtCompileCache::default();
    let eq_out = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &elab.module,
            target: None,
            static_inputs: &[],
            source_taint: InputTaint::Clean,
            seeds: &multi_seeds,
            capability: Some(&cap),
            config: RtCompileConfig {
                verify_equivalence: true,
                ..RtCompileConfig::default()
            },
        },
        &mut eq_cache,
        &mut mix_cache,
        &mut interner,
    )?;
    match &eq_out {
        RtCompileOutcome::Compiled {
            residual,
            equiv_cert: Some(cert),
            ..
        } => {
            assert!(
                residual.residual_module.funcs.len() > elab.module.funcs.len(),
                "expected synthesized __mix_0 clone in multi-function residual"
            );
            assert!(cert.proofs.len() >= 2);
        }
        other => return Err(format!("expected certified multi-fn residual, got {other:?}").into()),
    }

    // P0-3b: `verify_equivalence: true` with `proof_nodes` erasure + `cryptosafe_funcs` +
    // `impure_funcs` + `untrusted_params` certifies cleanly via `verify_rt_projection_equivalence`!
    let mut bp = ModuleBuilder::new();
    let pf_name = interner.intern("proof_keep");
    let (pf_fid, pf_rid, _) =
        bp.begin_function(pf_name, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (proof_nid, _) = bp.emit_const(
        pf_rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, px) = bp.emit_load_param(pf_rid, 0, int_f.clone(), sp)?;
    bp.set_region_results(pf_rid, &[px])?;
    bp.emit_return(pf_rid, &[px], sp)?;
    let pf_mod = bp.finish();
    let mut pf_seeds = BtaSeeds::default();
    pf_seeds.proof_nodes.insert(proof_nid);
    pf_seeds.cryptosafe_funcs.insert(pf_fid);
    pf_seeds.impure_funcs.insert(pf_fid);
    pf_seeds.untrusted_params.insert((pf_fid, 0));
    let pf_out = project_rt_compile(
        &RtCompileRequest {
            pre_spec: &pf_mod,
            target: None,
            static_inputs: &[],
            source_taint: InputTaint::Clean,
            seeds: &pf_seeds,
            capability: Some(&cap),
            config: RtCompileConfig {
                verify_equivalence: true,
                ..RtCompileConfig::default()
            },
        },
        &mut eq_cache,
        &mut mix_cache,
        &mut interner,
    )?;
    assert!(matches!(
        pf_out,
        RtCompileOutcome::Compiled {
            ref stats,
            equiv_cert: Some(_),
            ..
        } if stats.erased_proof_nodes == 1
    ));

    // P1-1: Bounded `evicted_log` cap + constant payload accounting in `estimate_residual_bytes`.
    let RtCompileOutcome::Compiled {
        residual: r_sample, ..
    } = eq_out
    else {
        return Err("expected compiled sample".into());
    };
    let mut big_const_res = (*r_sample).clone();
    let base_bytes = estimate_residual_bytes(&big_const_res);
    let _ = big_const_res
        .residual_module
        .consts
        .push(ConstVal::Str("x".repeat(4096)));
    assert!(estimate_residual_bytes(&big_const_res) >= base_bytes + 4096);

    let mut tiny_log_cache = RtCompileCache::new(1, 1 << 20, EvictionPolicy::Fifo)?;
    let template = eq_cache
        .lookup(&eq_cache.ordered_keys()[0])
        .ok_or("missing template")?
        .clone();
    for i in 0u64..80 {
        let mut d = [0u8; 32];
        d[..8].copy_from_slice(&i.to_le_bytes());
        let key = compute_rt_compile_key(
            Digest::from_bytes(d),
            None,
            &[],
            &seeds,
            &RtCompileConfig::default(),
            &interner,
        );
        let mut e = template.clone();
        e.key = key;
        assert!(tiny_log_cache.insert(e));
    }
    let drained = tiny_log_cache.drain_evicted();
    assert_eq!(drained.len(), 64);
    Ok(())
}
