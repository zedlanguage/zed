//! Comprehensive edge-path and error-path tests for `R7-01/mix-eval` covering
//! `AbortOnLimit`, `UnresolvedHintGuard`, invalid ZIR, `SpecMask`, `dce` side-tables,
//! `eval_kernel` & `prim_fold` identities, `trick_emit` singleton/dynamic/refusal paths,
//! `local_hash` structured callees, `eval_zir` loops/int-Gamma/limits, and `rewrite` AST forms.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, Int};
use zed_span::{FileId, Span};
use zed_stage::{
    BtaSeeds, CacheInsertRequest, CanonicalSpecHash, MixBudgetPolicy, MixConfig, MixError,
    MixL1Key, MixResidualCache, SpecArg, SpecMask, StageError, StageLimits,
    compile_unit_interleaved, mix_function, mix_module, mix_staged_unit,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, KeyPath,
    ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, RegionKind, ValueKeyPath, ZirModule,
    ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn invalid_zir() -> ZirModule {
    let mut m = ZirModule::new();
    m.entry = Some(FuncId(99));
    m
}

fn build_static_theta_mod(
    iters: i64,
    interner: &mut Interner,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("loop_fn");
    let (_, rid, _) = b.begin_function(fname, &[], true, sp)?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (tb, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
    let (_, ti) = b.emit_load_param(tb, 0, int_f(), sp)?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(), sp)?;
    let (_, clim) = b.emit_const(tb, ConstVal::Int(Int::from(iters)), int_f(), sp)?;
    let (_, tn) = b.emit_prim(tb, PrimOp::Add, &[ti, c1], int_f(), sp)?;
    let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[tn, clim], bool_f(), sp)?;
    b.set_region_results(tb, &[tc, tn])?;
    let (_, tout) = b.emit_theta(rid, tb, &[c0], &[int_f()], sp)?;
    b.set_region_results(rid, &tout)?;
    Ok(b.finish())
}

#[test]
fn mix_abort_limits_invalid_zir_hint_guard_spec_mask_and_dce_paths() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut cache = MixResidualCache::default();

    // 1. Invalid ZIR rejected by mix_module & mix_function.
    let bad = invalid_zir();
    assert!(matches!(
        mix_module(
            &bad,
            &BtaSeeds::default(),
            &mut interner,
            MixConfig::default(),
            &mut cache
        ),
        Err(MixError::Stage(StageError::InvalidZir(_)))
    ));
    assert!(matches!(
        mix_function(
            &bad,
            FuncId(0),
            &[],
            &BtaSeeds::default(),
            &mut interner,
            MixConfig::default(),
            &mut cache
        ),
        Err(MixError::Stage(StageError::InvalidZir(_)))
    ));

    // 2. mix_staged_unit returns Ok(None) on un-elaborated (errored) unit, and fails on BTA/mix limits.
    let bad_unit = compile_unit_interleaved(
        FileId(0),
        "f(x: int) -> int = unknown_var;\n",
        &mut interner,
        StageLimits::default(),
    )?;
    assert!(mix_staged_unit(&bad_unit, &mut interner, MixConfig::default(), &mut cache)?.is_none());

    let ok_unit = compile_unit_interleaved(
        FileId(1),
        "add(a: int, b: int) -> int = a + b;\nmain() -> int = add(1, 2) + add(1, 2);\n",
        &mut interner,
        StageLimits::default(),
    )?;
    let tiny_bta = MixConfig::default().with_limits(StageLimits {
        work_limit: 1,
        mem_limit_bytes: 1024,
    });
    assert!(mix_staged_unit(&ok_unit, &mut interner, tiny_bta, &mut cache).is_err());

    // 3. Static Theta loop: AbortOnLimit W, AbortOnLimit M, and ResidualizeOnLimit mid-unroll continuation.
    let tmod = build_static_theta_mod(40, &mut interner)?;
    let abort_w = MixConfig::default()
        .with_limits(StageLimits {
            work_limit: 40,
            mem_limit_bytes: 1024 * 1024,
        })
        .with_budget_policy(MixBudgetPolicy::AbortOnLimit);
    assert!(matches!(
        mix_module(
            &tmod,
            &BtaSeeds::default(),
            &mut interner,
            abort_w,
            &mut cache
        ),
        Err(MixError::Stage(StageError::WorkLimitExceeded { .. }))
    ));
    assert!(matches!(
        mix_function(
            &tmod,
            FuncId(0),
            &[],
            &BtaSeeds::default(),
            &mut interner,
            abort_w,
            &mut cache
        ),
        Err(MixError::Stage(StageError::WorkLimitExceeded { .. }))
    ));
    assert!(matches!(
        mix_function(
            &tmod,
            FuncId(0),
            &[],
            &BtaSeeds::default(),
            &mut interner,
            tiny_bta,
            &mut cache
        ),
        Err(MixError::Bta(_))
    ));

    let abort_m = MixConfig::default()
        .with_limits(StageLimits {
            work_limit: 100_000,
            mem_limit_bytes: 600,
        })
        .with_budget_policy(MixBudgetPolicy::AbortOnLimit);
    assert!(matches!(
        mix_module(
            &tmod,
            &BtaSeeds::default(),
            &mut interner,
            abort_m,
            &mut cache
        ),
        Err(MixError::Stage(StageError::MemoryLimitExceeded { .. }))
    ));

    let res_w = MixConfig::default()
        .with_limits(StageLimits {
            work_limit: 55,
            mem_limit_bytes: 1024 * 1024,
        })
        .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit);
    let out_res = mix_module(
        &tmod,
        &BtaSeeds::default(),
        &mut interner,
        res_w,
        &mut cache,
    )?;
    validate_module(&out_res.residual.residual_module)?;
    assert!(out_res.stats.residualized_on_limit);

    // 4. UnresolvedHintGuard fail-closed error (exercises env::latch_err + engine early break)
    //    AND erase_proofs: false preservation.
    let mut bh = ModuleBuilder::new();
    let hn = interner.intern("hint_fail");
    let (_, hrid, _) = bh.begin_function(hn, &[ParamSpec::new(int_f())], true, sp)?;
    let (_, hp_x) = bh.emit_load_param(hrid, 0, int_f(), sp)?;
    // Out-of-range static Int scrutinee marked as hint -> enters static_hint_guards,
    // fails static_gamma_branch_index at mix time, and latches UnresolvedHintGuard.
    let (h_nid, hp_b) = bh.emit_const(hrid, ConstVal::Int(Int::from(99)), int_f(), sp)?;
    let (proof_nid, _) = bh.emit_const(hrid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (bf, _) = bh.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
    let (_, bfp) = bh.emit_load_param(bf, 0, int_f(), sp)?;
    bh.set_region_results(bf, &[bfp])?;
    let (bt, _) = bh.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
    let (_, btp) = bh.emit_load_param(bt, 0, int_f(), sp)?;
    bh.set_region_results(bt, &[btp])?;
    let (_, hg) = bh.emit_gamma(hrid, hp_b, &[hp_x], &[bf, bt], &[int_f()], sp)?;
    bh.set_region_results(hrid, &hg)?;
    let hmod = bh.finish();

    let mut hseeds = BtaSeeds::default();
    hseeds.hint_nodes.insert(h_nid);
    hseeds.proof_nodes.insert(proof_nid);
    assert!(matches!(
        mix_module(
            &hmod,
            &hseeds,
            &mut interner,
            MixConfig::default(),
            &mut cache
        ),
        Err(MixError::UnresolvedHintGuard { .. })
    ));

    let mut pseeds = BtaSeeds::default();
    pseeds.proof_nodes.insert(proof_nid);
    let no_erase = MixConfig {
        erase_proofs: false,
        ..MixConfig::default()
    };
    let out_ne = mix_module(&hmod, &pseeds, &mut interner, no_erase, &mut cache)?;
    assert_eq!(out_ne.stats.erased_proof_nodes, 0);

    // 5. mix_function with SpecMask + dce with ElseHandle(default_arm: None) + keypath skip.
    let mut b_sm = ModuleBuilder::new();
    let sm_n = interner.intern("masked");
    let (sm_fid, sm_rid, _) = b_sm.begin_function(
        sm_n,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        true,
        sp,
    )?;
    let (_, sp0) = b_sm.emit_load_param(sm_rid, 0, int_f(), sp)?;
    let (_, sp1) = b_sm.emit_load_param(sm_rid, 1, int_f(), sp)?;
    let (_, c9) = b_sm.emit_const(sm_rid, ConstVal::Int(Int::from(9)), int_f(), sp)?;
    let (_, _dead) = b_sm.emit_prim(sm_rid, PrimOp::Add, &[sp1, c9], int_f(), sp)?;
    let err_sym = interner.intern("e");
    let (eb, _) = b_sm.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f())])?;
    let (_, ebp) = b_sm.emit_load_param(eb, 0, int_f(), sp)?;
    b_sm.set_region_results(eb, &[ebp])?;
    let (eh, _) = b_sm.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, ehc) = b_sm.emit_const(eh, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    b_sm.set_region_results(eh, &[ehc])?;
    let (_, eo) = b_sm.emit_else_handle(
        sm_rid,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        None,
        &[sp0],
        &[int_f()],
        sp,
    )?;
    let (_, sum) = b_sm.emit_prim(sm_rid, PrimOp::Add, &[eo[0], sp1], int_f(), sp)?;
    b_sm.set_region_results(sm_rid, &[sum])?;
    let sm_mod = b_sm.finish();
    let mut sm_seeds = BtaSeeds::default();
    sm_seeds
        .spec_masks
        .insert(sm_fid, SpecMask::from_indices(2, vec![0]));
    let out_sm = mix_function(
        &sm_mod,
        sm_fid,
        &[
            SpecArg::Const(ConstVal::Int(Int::from(3))),
            SpecArg::Const(ConstVal::Int(Int::from(4))),
        ],
        &sm_seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out_sm.residual.residual_module)?;

    // Keypath skip in dce + tiny cache OOM.
    let mut kp_mod = sm_mod;
    kp_mod.keypaths.push(ValueKeyPath::root(
        zed_zir::ValueId(0),
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ));
    let out_kp = mix_module(
        &kp_mod,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out_kp.residual.residual_module)?;

    let mut tiny_cache = MixResidualCache::new(32);
    let k0 = MixL1Key::compute(
        FuncId(0),
        None,
        None,
        &[],
        zed_hash::Digest::ZERO,
        StageLimits::default(),
        &interner,
    );
    assert!(matches!(
        tiny_cache.insert(CacheInsertRequest {
            key: k0,
            canonical_hash: CanonicalSpecHash(zed_hash::Digest::ZERO),
            specialized_func: FuncId(0),
            surviving_params: vec![],
            folded_const: None,
            estimated_bytes: 1,
        }),
        Err(StageError::MemoryLimitExceeded { limit: 32 })
    ));
    Ok(())
}

#[test]
fn kernel_bridge_prim_fold_and_trick_emit_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));

    // 1. Remaining eval_kernel & prim_fold branches: Neg(Int), And(Bool), Pow(neg & overflow),
    //    F32 Eq (-> Bool), F32 unsupported prim, F32 3-arg prim, TupleMake, 0*x, true||b, x-2.
    let mut b = ModuleBuilder::new();
    let fn_n = interner.intern("prims_ext");
    let (_, rid, _) = b.begin_function(
        fn_n,
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f())],
        true,
        sp,
    )?;
    let (_, px) = b.emit_load_param(rid, 0, int_f(), sp)?;
    let (_, pb) = b.emit_load_param(rid, 1, bool_f(), sp)?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_f(), sp)?;
    let (_, cm1) = b.emit_const(rid, ConstVal::Int(Int::from(-1)), int_f(), sp)?;
    let (_, cbig) = b.emit_const(rid, ConstVal::Int(Int::from(1_000_000)), int_f(), sp)?;
    let (_, bt) = b.emit_const(rid, ConstVal::Bool(true), bool_f(), sp)?;
    let (_, bf) = b.emit_const(rid, ConstVal::Bool(false), bool_f(), sp)?;
    let (_, fa) = b.emit_const(rid, ConstVal::F32(CanonF32::new(1.0)), f32_f.clone(), sp)?;
    let (_, _neg_i) = b.emit_prim(rid, PrimOp::Neg, &[c2], int_f(), sp)?;
    let (_, _and_b) = b.emit_prim(rid, PrimOp::And, &[bt, bf], bool_f(), sp)?;
    let (_, _pow_neg) = b.emit_prim(rid, PrimOp::Pow, &[c2, cm1], int_f(), sp)?;
    let (_, _f32_eq) = b.emit_prim(rid, PrimOp::Eq, &[fa, fa], bool_f(), sp)?;
    let (_, _f32_bad) = b.emit_prim(rid, PrimOp::BitNot, &[fa], f32_f.clone(), sp)?;
    let (_, _f32_3) = b.emit_prim(rid, PrimOp::TupleMake, &[fa, fa, fa], f32_f, sp)?;
    let (_, _tup) = b.emit_prim(rid, PrimOp::TupleMake, &[c0, c2], tup_f, sp)?;
    let (_, z_left) = b.emit_prim(rid, PrimOp::Mul, &[c0, px], int_f(), sp)?;
    let (_, sub2) = b.emit_prim(rid, PrimOp::Sub, &[px, c2], int_f(), sp)?;
    let (_, or_l) = b.emit_prim(rid, PrimOp::Or, &[bt, pb], bool_f(), sp)?;
    let (_, and_l) = b.emit_prim(rid, PrimOp::And, &[bf, pb], bool_f(), sp)?;
    let (_, _and_res) = b.emit_prim(rid, PrimOp::And, &[or_l, and_l], bool_f(), sp)?;
    let (_, out_i) = b.emit_prim(rid, PrimOp::Add, &[z_left, sub2], int_f(), sp)?;
    b.set_region_results(rid, &[out_i])?;
    let m1 = b.finish();
    let mut cache = MixResidualCache::default();
    let o1 = mix_module(
        &m1,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&o1.residual.residual_module)?;

    // Pow overflow hits eval_kernel MemoryLimitExceeded & prim_fold budget latch under ResidualizeOnLimit.
    let mut b_ov = ModuleBuilder::new();
    let ov_n = interner.intern("pow_ov");
    let (_, orid, _) = b_ov.begin_function(ov_n, &[], true, sp)?;
    let (_, o2) = b_ov.emit_const(orid, ConstVal::Int(Int::from(2)), int_f(), sp)?;
    let (_, obig) = b_ov.emit_const(orid, ConstVal::Int(Int::from(1_000_000)), int_f(), sp)?;
    let (_, opow) = b_ov.emit_prim(orid, PrimOp::Pow, &[o2, obig], int_f(), sp)?;
    b_ov.set_region_results(orid, &[opow])?;
    let mov = b_ov.finish();
    let cfg_ov = MixConfig::default()
        .with_limits(StageLimits {
            work_limit: 50_000,
            mem_limit_bytes: 2048,
        })
        .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit);
    let o_ov = mix_module(
        &mov,
        &BtaSeeds::default(),
        &mut interner,
        cfg_ov,
        &mut cache,
    )?;
    assert!(o_ov.stats.residualized_on_limit);
    let _ = cbig;

    // 2. trick_emit: singleton domain (k==1) on PrimDispatch (const & dynamic 2nd arg) & Gamma,
    //    multi-arm (k==2) PrimDispatch with dynamic 2nd arg, and GammaScrutinee + Apply budget refusals.
    let sing_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(0)),
    ));
    let pair_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(1)),
    ));
    let mut bt_m = ModuleBuilder::new();
    let tn = interner.intern("tricks_cov");
    let (_, trid, _) = bt_m.begin_function(
        tn,
        &[
            ParamSpec::new(sing_f.clone()),
            ParamSpec::new(sing_f.clone()),
            ParamSpec::new(sing_f.clone()),
            ParamSpec::new(pair_f.clone()),
            ParamSpec::new(int_f()),
        ],
        true,
        sp,
    )?;
    let (_, s0) = bt_m.emit_load_param(trid, 0, sing_f.clone(), sp)?;
    let (_, s1) = bt_m.emit_load_param(trid, 1, sing_f.clone(), sp)?;
    let (_, s2) = bt_m.emit_load_param(trid, 2, sing_f, sp)?;
    let (_, p0) = bt_m.emit_load_param(trid, 3, pair_f, sp)?;
    let (_, dy) = bt_m.emit_load_param(trid, 4, int_f(), sp)?;
    let (_, k0) = bt_m.emit_const(trid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (_, eq_sing_const) = bt_m.emit_prim(trid, PrimOp::Eq, &[s0, k0], bool_f(), sp)?;
    let (_, eq_sing_dyn) = bt_m.emit_prim(trid, PrimOp::Eq, &[s1, dy], bool_f(), sp)?;
    let (_, eq_pair_dyn) = bt_m.emit_prim(trid, PrimOp::Eq, &[p0, dy], bool_f(), sp)?;
    let (gb0, _) = bt_m.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
    let (_, gb0p) = bt_m.emit_load_param(gb0, 0, int_f(), sp)?;
    bt_m.set_region_results(gb0, &[gb0p])?;
    let (gb1, _) = bt_m.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
    let (_, gb1p) = bt_m.emit_load_param(gb1, 0, int_f(), sp)?;
    bt_m.set_region_results(gb1, &[gb1p])?;
    let (_, g_sing) = bt_m.emit_gamma(trid, s2, &[dy], &[gb0, gb1], &[int_f()], sp)?;
    let (_, b1) = bt_m.emit_prim(
        trid,
        PrimOp::And,
        &[eq_sing_const, eq_sing_dyn],
        bool_f(),
        sp,
    )?;
    let (_, b2) = bt_m.emit_prim(trid, PrimOp::And, &[b1, eq_pair_dyn], bool_f(), sp)?;
    bt_m.set_region_results(trid, &[g_sing[0], b2])?;
    let m_tr = bt_m.finish();
    let o_tr = mix_module(
        &m_tr,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&o_tr.residual.residual_module)?;
    assert_eq!(o_tr.stats.tricks_applied, 4);

    // Refused GammaScrutinee & ApplyStaticParam tricks after a static Theta drains work budget
    // (BTA admits both tricks because BTA does not unroll Theta; mix burns work unrolling Theta
    // so admit_trick_budget fails on charge_work -> exercises trick_emit L73-83, L121, L189),
    // plus partially unrolled Theta residual fallback (theta_unroll L195-204),
    // plus out-of-range finite-domain Gamma arm residual fallback (trick_emit L399-404),
    // plus mix_staged_unit AbortOnLimit error propagation (mix.rs L306).
    let mut staged_ok = compile_unit_interleaved(
        FileId(902),
        "f(x: int) -> int = x + 1 + 2;\n",
        &mut interner,
        StageLimits::default(),
    )?;
    if let Some(elab) = staged_ok.elaborated.as_mut() {
        elab.module = build_static_theta_mod(25, &mut interner)?;
    }
    assert!(matches!(
        mix_staged_unit(
            &staged_ok,
            &mut interner,
            MixConfig::default()
                .with_limits(StageLimits {
                    work_limit: 40,
                    mem_limit_bytes: 64 * 1024,
                })
                .with_budget_policy(MixBudgetPolicy::AbortOnLimit),
            &mut cache,
        ),
        Err(MixError::Stage(StageError::WorkLimitExceeded { .. }))
    ));

    // Static Theta with Const(true) continue condition (no PrimOp fuel overhead):
    // hits finish_theta_unroll `Some(ConstVal::Bool(true))` residual fallback (theta_unroll L193-205).
    let mut b_inf = ModuleBuilder::new();
    let inf_n = interner.intern("inf_theta");
    let (_, inf_r, _) = b_inf.begin_function(inf_n, &[], true, sp)?;
    let (_, iz0) = b_inf.emit_const(inf_r, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (itb, _) = b_inf.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
    let (_, iti) = b_inf.emit_load_param(itb, 0, int_f(), sp)?;
    let (_, itrue) = b_inf.emit_const(itb, ConstVal::Bool(true), bool_f(), sp)?;
    b_inf.set_region_results(itb, &[itrue, iti])?;
    let (_, ito) = b_inf.emit_theta(inf_r, itb, &[iz0], &[int_f()], sp)?;
    b_inf.set_region_results(inf_r, &ito)?;
    let m_inf = b_inf.finish();
    let o_inf = mix_module(
        &m_inf,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default()
            .with_limits(StageLimits {
                work_limit: 40,
                mem_limit_bytes: 64 * 1024,
            })
            .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit),
        &mut cache,
    )?;
    validate_module(&o_inf.residual.residual_module)?;
    assert!(o_inf.stats.residualized_on_limit);

    let wide_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(-1), Int::from(0)),
    ));
    let mut b_ref = ModuleBuilder::new();
    let h_n = interner.intern("cal");
    let (hfid, hrid, _) = b_ref.begin_function(h_n, &[ParamSpec::new(int_f())], false, sp)?;
    let (_, hp) = b_ref.emit_load_param(hrid, 0, int_f(), sp)?;
    b_ref.set_region_results(hrid, &[hp])?;
    let r_n = interner.intern("refused_gamma");
    let (_, rrid, _) = b_ref.begin_function(
        r_n,
        &[ParamSpec::new(wide_f.clone()), ParamSpec::new(int_f())],
        true,
        sp,
    )?;
    let (_, rsel) = b_ref.emit_load_param(rrid, 0, wide_f, sp)?;
    let (_, rx) = b_ref.emit_load_param(rrid, 1, int_f(), sp)?;
    let (_, z0) = b_ref.emit_const(rrid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (tb, _) = b_ref.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
    let (_, ti) = b_ref.emit_load_param(tb, 0, int_f(), sp)?;
    let (_, c1) = b_ref.emit_const(tb, ConstVal::Int(Int::from(1)), int_f(), sp)?;
    let (_, cl) = b_ref.emit_const(tb, ConstVal::Int(Int::from(40)), int_f(), sp)?;
    let (_, tn) = b_ref.emit_prim(tb, PrimOp::Add, &[ti, c1], int_f(), sp)?;
    let (_, tc) = b_ref.emit_prim(tb, PrimOp::Lt, &[tn, cl], bool_f(), sp)?;
    b_ref.set_region_results(tb, &[tc, tn])?;
    let (_, to) = b_ref.emit_theta(rrid, tb, &[z0], &[int_f()], sp)?;
    let (rb0, _) = b_ref.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
    let (_, rb0p) = b_ref.emit_load_param(rb0, 0, int_f(), sp)?;
    b_ref.set_region_results(rb0, &[rb0p])?;
    let (rb1, _) = b_ref.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
    let (_, rb1p) = b_ref.emit_load_param(rb1, 0, int_f(), sp)?;
    b_ref.set_region_results(rb1, &[rb1p])?;
    let (_, rg) = b_ref.emit_gamma(rrid, rsel, &[rx], &[rb0, rb1], &[int_f()], sp)?;
    let (_, ra) = b_ref.emit_apply(rrid, ApplyTarget::Direct(hfid), &[rsel], &[int_f()], sp)?;
    let (_, rs1) = b_ref.emit_prim(rrid, PrimOp::Add, &[rg[0], ra[0]], int_f(), sp)?;
    let (_, rs2) = b_ref.emit_prim(rrid, PrimOp::Add, &[rs1, to[0]], int_f(), sp)?;
    b_ref.set_region_results(rrid, &[rs2])?;
    let m_ref = b_ref.finish();
    let mut ref_seeds = BtaSeeds::default();
    ref_seeds
        .spec_masks
        .insert(hfid, SpecMask::from_indices(1, vec![0]));
    // First run with plenty of work -> exercises arm -1 out-of-range fallback in step_trick_gamma_arm.
    let o_full = mix_module(
        &m_ref,
        &ref_seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&o_full.residual.residual_module)?;
    // Then sweep tight caps where BTA admits both tricks (work ~20) while mix unrolls Theta and
    // hits admit_trick_budget refusal on GammaScrutinee and ApplyStaticParam.
    for w_cap in [95u64, 120, 150, 180, 220, 260, 300] {
        let cfg_r = MixConfig::default()
            .with_limits(StageLimits {
                work_limit: w_cap,
                mem_limit_bytes: 64 * 1024,
            })
            .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit);
        let or = mix_module(&m_ref, &ref_seeds, &mut interner, cfg_r, &mut cache)?;
        validate_module(&or.residual.residual_module)?;
    }
    Ok(())
}

#[test]
fn mix_constant_folds_all_eight_str_prims() -> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let mut b = ModuleBuilder::new();
    let (_, rid, _) = b.begin_function(interner.intern("str_pe"), &[], true, sp)?;
    let (_, cp) = b.emit_const(rid, ConstVal::Int(Int::from(0x00E9)), int_f(), sp)?;
    let (_, s0) = b.emit_prim(rid, PrimOp::StrFromCodepoint, &[cp], str_f.clone(), sp)?;
    let (_, i0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(), sp)?;
    let (_, i1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f(), sp)?;
    let (_, ch) = b.emit_prim(rid, PrimOp::StrCharAt, &[s0, i0], str_f.clone(), sp)?;
    let (_, sl) = b.emit_prim(rid, PrimOp::StrSlice, &[ch, i0, i1], str_f.clone(), sp)?;
    let (_, ba) = b.emit_prim(rid, PrimOp::StrByteAt, &[sl, i0], int_f(), sp)?;
    let (_, cl) = b.emit_prim(rid, PrimOp::StrLen, &[sl], int_f(), sp)?;
    let (_, bl) = b.emit_prim(rid, PrimOp::StrByteLen, &[sl], int_f(), sp)?;
    let (_, bs) = b.emit_prim(rid, PrimOp::StrBytes, &[sl], bytes_f, sp)?;
    let (_, rt) = b.emit_prim(rid, PrimOp::StrFromBytes, &[bs], str_f, sp)?;
    let (_, rlen) = b.emit_prim(rid, PrimOp::StrLen, &[rt], int_f(), sp)?;
    let (_, sum1) = b.emit_prim(rid, PrimOp::Add, &[ba, cl], int_f(), sp)?;
    let (_, sum2) = b.emit_prim(rid, PrimOp::Add, &[sum1, bl], int_f(), sp)?;
    let (_, sum3) = b.emit_prim(rid, PrimOp::Add, &[sum2, rlen], int_f(), sp)?;
    b.set_region_results(rid, &[sum3])?;
    let m = b.finish();
    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &m,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out.residual.residual_module)?;
    let res_mod = &out.residual.residual_module;
    let remaining_str_ops = res_mod
        .nodes
        .values()
        .filter(|n| {
            matches!(
                n.kind,
                zed_zir::NodeKind::Prim(
                    PrimOp::StrFromCodepoint
                        | PrimOp::StrCharAt
                        | PrimOp::StrSlice
                        | PrimOp::StrByteAt
                        | PrimOp::StrLen
                        | PrimOp::StrByteLen
                        | PrimOp::StrBytes
                        | PrimOp::StrFromBytes
                )
            )
        })
        .count();
    assert_eq!(remaining_str_ops, 0, "all 8 Str* ops must fold away");
    let has_199 = res_mod.nodes.values().any(|n| {
        matches!(n.kind, zed_zir::NodeKind::Const(cid)
            if matches!(res_mod.consts.get(cid), Some(ConstVal::Int(v)) if *v == Int::from(199)))
    });
    assert!(has_199, "expected folded constant 199 (0xC3+1+2+1)");
    Ok(())
}
