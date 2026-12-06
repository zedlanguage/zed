//! Targeted soundness regressions for `R7-01/mix-eval`:
//! - Trick budget-refusal fallback emission & security-isolated Theta carry materialization.
//! - Cross-run cache `FuncId` isolation, callee identity hashing, and trapping const-body preservation.
//! - `mix_function` projected-parameter full-arity fallback for external callers & recursive widening.
//! - Airtight `MixResidualCache::insert` memory limit (`total_bytes <= M`) & metadata preservation.
//! - Equivalence verifier BTA-seed parity, full signature/domain/duplicate checks, `ElseHandle`
//!   forwarded params, splice outer-precedence preservation, and UTF-8 string rewrite safety.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::{
    BtaSeeds, CacheInsertRequest, CanonicalSpecHash, EquivConfig, EquivStatus, EquivalenceMismatch,
    MixBudgetPolicy, MixConfig, MixL1Key, MixResidualCache, SpecArg, StageError, StageLimits,
    apply_structural_rewrite, mix_function, mix_module, verify_mix_equivalence,
    verify_source_rewrite_equivalence,
};
use zed_zir::{
    ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval,
    ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

#[test]
fn trick_budget_refusal_emits_residual_and_isolated_theta_carry_materializes() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fin_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(7)),
    ));

    // 1. ApplyStaticParam & PrimDispatch tricks refused by tight M budget under ResidualizeOnLimit
    //    MUST fall back to valid residual Apply/Prim (never silently dropped!).
    let mut b = ModuleBuilder::new();
    let h_name = interner.intern("step");
    let (hfid, hrid, _) = b.begin_function(
        h_name,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        false,
        sp,
    )?;
    let (_, hp0) = b.emit_load_param(hrid, 0, int_fact(), sp)?;
    let (_, hp1) = b.emit_load_param(hrid, 1, int_fact(), sp)?;
    let (_, hs) = b.emit_prim(hrid, PrimOp::Add, &[hp0, hp1], int_fact(), sp)?;
    b.set_region_results(hrid, &[hs])?;

    let m_name = interner.intern("dispatch_tight");
    let (_, mrid, _) = b.begin_function(
        m_name,
        &[ParamSpec::new(fin_f.clone()), ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    let (_, sel) = b.emit_load_param(mrid, 0, fin_f, sp)?;
    let (_, x) = b.emit_load_param(mrid, 1, int_fact(), sp)?;
    let (_, c10) = b.emit_const(mrid, ConstVal::Int(Int::from(10)), int_fact(), sp)?;
    let (_, eq_out) = b.emit_prim(mrid, PrimOp::Eq, &[sel, c10], bool_fact(), sp)?;
    let (_, a_out) = b.emit_apply(
        mrid,
        ApplyTarget::Direct(hfid),
        &[sel, x],
        &[int_fact()],
        sp,
    )?;
    let (_, a_out2) = b.emit_apply(
        mrid,
        ApplyTarget::Direct(hfid),
        &[sel, a_out[0]],
        &[int_fact()],
        sp,
    )?;
    let (_, eq_out2) = b.emit_prim(mrid, PrimOp::Lt, &[sel, c10], bool_fact(), sp)?;
    let (_, both_b) = b.emit_prim(mrid, PrimOp::And, &[eq_out, eq_out2], bool_fact(), sp)?;
    b.set_region_results(mrid, &[a_out2[0], both_b])?;
    let mod1 = b.finish();

    let mut cache = MixResidualCache::default();
    let cfg = MixConfig::default()
        .with_limits(StageLimits {
            work_limit: 5_000,
            mem_limit_bytes: 2_200,
        })
        .with_budget_policy(MixBudgetPolicy::ResidualizeOnLimit);
    let out1 = mix_module(&mod1, &BtaSeeds::default(), &mut interner, cfg, &mut cache)?;
    validate_module(&out1.residual.residual_module)?;
    assert!(
        out1.bta.admitted_tricks.len() >= 2,
        "BTA must admit tricks before mix budget refusal"
    );
    assert!(
        out1.stats.residualized_on_limit,
        "tight M must trigger ResidualizeOnLimit during trick dispatch"
    );
    assert!(
        out1.residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Apply { .. })),
        "refused ApplyStaticParam trick must fall back to residual Apply"
    );

    // 2. Theta loop with security-isolated carried constant materializes cleanly (no ValueId(0)).
    let mut b2 = ModuleBuilder::new();
    let t_name = interner.intern("iso_theta");
    let (tfid, trid, _) = b2.begin_function(
        t_name,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    let (_, sec_p) = b2.emit_load_param(trid, 0, int_fact(), sp)?;
    let (_, lim_p) = b2.emit_load_param(trid, 1, int_fact(), sp)?;
    let (_, z0) = b2.emit_const(trid, ConstVal::Int(Int::from(0)), int_fact(), sp)?;

    let (tb, _) = b2.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_fact()),
            ParamSpec::new(int_fact()),
            ParamSpec::new(int_fact()),
        ],
    )?;
    let (_, ti) = b2.emit_load_param(tb, 0, int_fact(), sp)?;
    let (_, tsec) = b2.emit_load_param(tb, 1, int_fact(), sp)?;
    let (_, tlim) = b2.emit_load_param(tb, 2, int_fact(), sp)?;
    let (_, c1) = b2.emit_const(tb, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, ti_n) = b2.emit_prim(tb, PrimOp::Add, &[ti, c1], int_fact(), sp)?;
    let (_, tc) = b2.emit_prim(tb, PrimOp::Lt, &[ti_n, tlim], bool_fact(), sp)?;
    b2.set_region_results(tb, &[tc, ti_n, tsec, tlim])?;
    let (_, touts) = b2.emit_theta(
        trid,
        tb,
        &[z0, sec_p, lim_p],
        &[int_fact(), int_fact(), int_fact()],
        sp,
    )?;
    let (_, res) = b2.emit_prim(trid, PrimOp::Add, &[touts[0], touts[1]], int_fact(), sp)?;
    b2.set_region_results(trid, &[res])?;
    let mod2 = b2.finish();

    let mut seeds = BtaSeeds::default();
    seeds.secret_params.insert((tfid, 0));
    let out2 = mix_module(
        &mod2,
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    validate_module(&out2.residual.residual_module)?;
    Ok(())
}

#[test]
fn cross_run_cache_isolation_trapping_body_and_mix_function_fallback() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // 1. Cross-run shared MixResidualCache across two distinct modules never aliases FuncIds.
    let build_caller =
        |callee_name: &str, k: i64, interner: &mut Interner| -> Result<ZirModule, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let cn = interner.intern(callee_name);
            let (cfid, crid, _) = b.begin_function(
                cn,
                &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
                false,
                sp,
            )?;
            let (_, p0) = b.emit_load_param(crid, 0, int_fact(), sp)?;
            let (_, p1) = b.emit_load_param(crid, 1, int_fact(), sp)?;
            let (_, ck) = b.emit_const(crid, ConstVal::Int(Int::from(k)), int_fact(), sp)?;
            let (_, s1) = b.emit_prim(crid, PrimOp::Add, &[p0, p1], int_fact(), sp)?;
            let (_, s2) = b.emit_prim(crid, PrimOp::Add, &[s1, ck], int_fact(), sp)?;
            b.set_region_results(crid, &[s2])?;

            let mn = interner.intern("main");
            let (_, mrid, _) = b.begin_function(mn, &[ParamSpec::new(int_fact())], true, sp)?;
            let (_, mx) = b.emit_load_param(mrid, 0, int_fact(), sp)?;
            let (_, c5) = b.emit_const(mrid, ConstVal::Int(Int::from(5)), int_fact(), sp)?;
            let (_, r) = b.emit_apply(
                mrid,
                ApplyTarget::Direct(cfid),
                &[c5, mx],
                &[int_fact()],
                sp,
            )?;
            b.set_region_results(mrid, &r)?;
            Ok(b.finish())
        };
    let mod_a = build_caller("alpha", 1, &mut interner)?;
    let mod_b = build_caller("beta", 1, &mut interner)?;
    let mut shared_cache = MixResidualCache::default();
    let oa = mix_module(
        &mod_a,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut shared_cache,
    )?;
    let ob = mix_module(
        &mod_b,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut shared_cache,
    )?;
    validate_module(&oa.residual.residual_module)?;
    validate_module(&ob.residual.residual_module)?;

    // 2. Specialized callee containing trapping `1 / x` returning `42` MUST NOT fold away `Div`.
    let mut b_trap = ModuleBuilder::new();
    let tn = interner.intern("might_trap");
    let (tfid, trid, _) = b_trap.begin_function(
        tn,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        false,
        sp,
    )?;
    let (_, tp_static) = b_trap.emit_load_param(trid, 0, int_fact(), sp)?;
    let (_, tp_dyn) = b_trap.emit_load_param(trid, 1, int_fact(), sp)?;
    let (_, _trap) = b_trap.emit_prim(trid, PrimOp::Div, &[tp_static, tp_dyn], int_fact(), sp)?;
    let (_, c42) = b_trap.emit_const(trid, ConstVal::Int(Int::from(42)), int_fact(), sp)?;
    b_trap.set_region_results(trid, &[c42])?;
    let caller_n = interner.intern("call_trap");
    let (_, crid, _) = b_trap.begin_function(caller_n, &[ParamSpec::new(int_fact())], true, sp)?;
    let (_, cx) = b_trap.emit_load_param(crid, 0, int_fact(), sp)?;
    let (_, c1) = b_trap.emit_const(crid, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, cr) = b_trap.emit_apply(
        crid,
        ApplyTarget::Direct(tfid),
        &[c1, cx],
        &[int_fact()],
        sp,
    )?;
    b_trap.set_region_results(crid, &cr)?;
    let trap_mod = b_trap.finish();
    let out_trap = mix_module(
        &trap_mod,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut shared_cache,
    )?;
    validate_module(&out_trap.residual.residual_module)?;
    assert!(
        out_trap
            .residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Apply { .. })),
        "callee containing potentially trapping Div must not fold call site away to const 42"
    );

    // 3. `mix_function` projecting static param of a recursive function that also has external
    //    callers preserves full-arity fallback & validates cleanly.
    let mut b_rec = ModuleBuilder::new();
    let rn = interner.intern("rec_fn");
    let (rfid, rrid, _) = b_rec.begin_function(
        rn,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    let (_, rk) = b_rec.emit_load_param(rrid, 0, int_fact(), sp)?;
    let (_, rn_v) = b_rec.emit_load_param(rrid, 1, int_fact(), sp)?;
    let (_, z0) = b_rec.emit_const(rrid, ConstVal::Int(Int::from(0)), int_fact(), sp)?;
    let (_, is_done) = b_rec.emit_prim(rrid, PrimOp::Le, &[rn_v, z0], bool_fact(), sp)?;
    let (bf, _) = b_rec.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    let (_, f_k) = b_rec.emit_load_param(bf, 0, int_fact(), sp)?;
    let (_, f_n) = b_rec.emit_load_param(bf, 1, int_fact(), sp)?;
    let (_, one) = b_rec.emit_const(bf, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    let (_, f_nm1) = b_rec.emit_prim(bf, PrimOp::Sub, &[f_n, one], int_fact(), sp)?;
    let (_, f_kp1) = b_rec.emit_prim(bf, PrimOp::Add, &[f_k, one], int_fact(), sp)?;
    let (_, rcall) = b_rec.emit_apply(
        bf,
        ApplyTarget::Direct(rfid),
        &[f_kp1, f_nm1],
        &[int_fact()],
        sp,
    )?;
    b_rec.set_region_results(bf, &rcall)?;
    let (bt, _) = b_rec.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    let (_, t_k) = b_rec.emit_load_param(bt, 0, int_fact(), sp)?;
    b_rec.set_region_results(bt, &[t_k])?;
    let (_, gr) = b_rec.emit_gamma(rrid, is_done, &[rk, rn_v], &[bf, bt], &[int_fact()], sp)?;
    b_rec.set_region_results(rrid, &gr)?;

    let ext_n = interner.intern("ext_caller");
    let (_, erid, _) = b_rec.begin_function(
        ext_n,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
        true,
        sp,
    )?;
    let (_, ea) = b_rec.emit_load_param(erid, 0, int_fact(), sp)?;
    let (_, eb) = b_rec.emit_load_param(erid, 1, int_fact(), sp)?;
    let (_, eo) = b_rec.emit_apply(
        erid,
        ApplyTarget::Direct(rfid),
        &[ea, eb],
        &[int_fact()],
        sp,
    )?;
    b_rec.set_region_results(erid, &eo)?;
    let rec_mod = b_rec.finish();

    let out_fn = mix_function(
        &rec_mod,
        rfid,
        &[
            SpecArg::Const(ConstVal::Int(Int::from(3))),
            SpecArg::Dynamic,
        ],
        &BtaSeeds::default(),
        &mut interner,
        MixConfig {
            max_spec_depth: 1,
            max_spec_clones: 1,
            ..MixConfig::default()
        },
        &mut shared_cache,
    )?;
    validate_module(&out_fn.residual.residual_module)?;
    let proj_body = out_fn
        .residual
        .residual_module
        .funcs
        .get(rfid)
        .ok_or("missing rfid")?
        .body;
    assert_eq!(
        out_fn
            .residual
            .residual_module
            .regions
            .get(proj_body)
            .ok_or("missing body")?
            .params
            .len(),
        1,
        "projected target keeps arity N - k"
    );
    Ok(())
}

#[test]
fn memo_cache_insert_never_exceeds_mem_limit_and_preserves_l2_metadata() -> TestRes {
    let interner = Interner::new();
    let limits = StageLimits::default();
    let mk = |n: i64| {
        MixL1Key::compute(
            FuncId(0),
            None,
            None,
            &[SpecArg::Const(ConstVal::Int(Int::from(n)))],
            Digest::ZERO,
            limits,
            &interner,
        )
    };
    let h1 = CanonicalSpecHash(Digest::from_bytes([1u8; 32]));
    let h2 = CanonicalSpecHash(Digest::from_bytes([2u8; 32]));

    // Counterexample 1: M = 256, k1 -> h1 (192B), re-insert (k1 -> h1, 220B).
    let mut c1 = MixResidualCache::new(256);
    let cid1 = c1.insert(CacheInsertRequest {
        key: mk(1),
        canonical_hash: h1,
        specialized_func: FuncId(1),
        surviving_params: vec![0],
        folded_const: None,
        estimated_bytes: 192,
    })?;
    let cid1_again = c1.insert(CacheInsertRequest {
        key: mk(1),
        canonical_hash: h1,
        specialized_func: FuncId(2),
        surviving_params: vec![0],
        folded_const: None,
        estimated_bytes: 220,
    })?;
    assert_eq!(cid1, cid1_again, "canonical_id must be preserved");
    assert!(c1.telemetry().total_bytes <= 256);

    // Counterexample 2: M = 256, k1 -> h1 (64B) + k2 -> h2 (64B), insert k3 -> h1 (128B).
    let mut c2 = MixResidualCache::new(256);
    let _ = c2.insert(CacheInsertRequest {
        key: mk(1),
        canonical_hash: h1,
        specialized_func: FuncId(1),
        surviving_params: vec![],
        folded_const: None,
        estimated_bytes: 64,
    })?;
    let _ = c2.insert(CacheInsertRequest {
        key: mk(2),
        canonical_hash: h2,
        specialized_func: FuncId(2),
        surviving_params: vec![],
        folded_const: None,
        estimated_bytes: 64,
    })?;
    let _ = c2.insert(CacheInsertRequest {
        key: mk(3),
        canonical_hash: h1,
        specialized_func: FuncId(3),
        surviving_params: vec![],
        folded_const: None,
        estimated_bytes: 128,
    })?;
    assert!(
        c2.telemetry().total_bytes <= 256,
        "total_bytes={} must never exceed M=256",
        c2.telemetry().total_bytes
    );

    // Counterexample 3: eviction drops shared h1 and new entry_bytes + 64 > M must return OOM.
    let mut c3 = MixResidualCache::new(180);
    let _ = c3.insert(CacheInsertRequest {
        key: mk(1),
        canonical_hash: h1,
        specialized_func: FuncId(1),
        surviving_params: vec![],
        folded_const: None,
        estimated_bytes: 64,
    })?;
    let oom = c3.insert(CacheInsertRequest {
        key: mk(2),
        canonical_hash: h1,
        specialized_func: FuncId(2),
        surviving_params: vec![],
        folded_const: None,
        estimated_bytes: 128,
    });
    assert!(matches!(
        oom,
        Err(StageError::MemoryLimitExceeded { limit: 180 })
    ));
    assert!(c3.telemetry().total_bytes <= 180);
    Ok(())
}

#[test]
fn equiv_seeds_signatures_else_fwd_and_rewrite_precedence_utf8() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // 1. P0-5A: Dropping `@cryptosafe` fails closed with SignatureMismatch.
    let safe_a = "@cryptosafe f(x: int) -> int = x + 0;\n";
    let safe_b = "f(x: int) -> int = x;\n";
    assert!(matches!(
        verify_source_rewrite_equivalence(
            safe_a,
            safe_b,
            Some("f"),
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::SignatureMismatch { .. })
    ));

    // 2. P0-5B: Unscoped `after`-only function fails closed with MissingFunction { missing_side: "before" }.
    let extra_err = verify_source_rewrite_equivalence(
        "f(x: int) -> int = x;\n",
        "f(x: int) -> int = x;\ng(x: int) -> int = x;\n",
        None,
        &mut interner,
        EquivConfig::default(),
    );
    assert!(matches!(
        extra_err,
        Err(EquivalenceMismatch::MissingFunction {
            missing_side: "before",
            ..
        })
    ));

    // P0-5B: Parameter type change fails closed with SignatureMismatch even with identical arity.
    let ty_err = verify_source_rewrite_equivalence(
        "f(x: int) -> int = 1;\n",
        "f(x: bool) -> int = 1;\n",
        Some("f"),
        &mut interner,
        EquivConfig::default(),
    );
    assert!(matches!(
        ty_err,
        Err(EquivalenceMismatch::SignatureMismatch { .. })
    ));

    // P0-5B: Duplicate function names fail closed instead of silently overwriting.
    let mut b_dup = ModuleBuilder::new();
    let dn = interner.intern("dup");
    let (_, r1, _) = b_dup.begin_function(dn, &[], true, sp)?;
    let (_, c1) = b_dup.emit_const(r1, ConstVal::Int(Int::from(1)), int_fact(), sp)?;
    b_dup.set_region_results(r1, &[c1])?;
    let (_, r2, _) = b_dup.begin_function(dn, &[], true, sp)?;
    let (_, c2) = b_dup.emit_const(r2, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
    b_dup.set_region_results(r2, &[c2])?;
    let dup_mod = b_dup.finish();
    assert!(matches!(
        verify_mix_equivalence(
            &dup_mod,
            &dup_mod,
            None,
            &mut interner,
            EquivConfig::default()
        ),
        Err(EquivalenceMismatch::CompilationFailed { .. })
    ));

    // 3. P0-5C + P1: ElseHandler reads forwarded param[1] & congruence domain `{0, 2, 4}` (3 pts).
    let fail_sym = interner.intern("boom");
    let even_dom = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(0), Int::from(4))),
        congruence: Congruence::new(Int::from(0), Int::from(2)),
        finite_set: None,
        is_bottom: false,
    });
    let build_else_fwd = |alt: bool,
                          interner: &mut Interner|
     -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let fn_n = interner.intern("catch_fwd");
        let (_, rid, _) = b.begin_function(fn_n, &[ParamSpec::new(even_dom.clone())], true, sp)?;
        let (_, px) = b.emit_load_param(rid, 0, even_dom.clone(), sp)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_fact())])?;
        let (_, ea) = b.emit_const(
            eb,
            ConstVal::Atom(fail_sym),
            EdgeFact::typed(ZirType::Atom(Some(fail_sym))),
            sp,
        )?;
        b.set_region_results(eb, &[ea])?;
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(fail_sym)))),
                ParamSpec::new(int_fact()),
            ],
        )?;
        let (_, fwd_p) = b.emit_load_param(eh, 1, int_fact(), sp)?;
        let (_, res) = if alt {
            let (_, c2) = b.emit_const(eh, ConstVal::Int(Int::from(2)), int_fact(), sp)?;
            b.emit_prim(eh, PrimOp::Mul, &[fwd_p, c2], int_fact(), sp)?
        } else {
            b.emit_prim(eh, PrimOp::Add, &[fwd_p, fwd_p], int_fact(), sp)?
        };
        b.set_region_results(eh, &[res])?;
        let (_, eo) = b.emit_else_handle(
            rid,
            eb,
            &[ElseArm {
                atom: fail_sym,
                handler: eh,
            }],
            None,
            &[px],
            &[int_fact()],
            sp,
        )?;
        b.set_region_results(rid, &eo)?;
        Ok(b.finish())
    };
    let ef_a = build_else_fwd(false, &mut interner)?;
    let ef_b = build_else_fwd(true, &mut interner)?;
    let cert = verify_mix_equivalence(
        &ef_a,
        &ef_b,
        Some("catch_fwd"),
        &mut interner,
        EquivConfig::default(),
    )?;
    assert_eq!(
        cert.proofs[0].status,
        EquivStatus::ExhaustiveDomainVerified { points_checked: 3 }
    );

    // 4. P0-5D: Outer splice parenthesization preserves exact operator precedence & UTF-8 strings.
    let src_mul = "f(x: int) -> int = x * 2 * 3;\n";
    let plan_mul =
        apply_structural_rewrite(src_mul, "$A * 2", "$A + $A", Some("f"), &mut interner)?;
    assert!(
        plan_mul.rewritten_source.contains("(x + x) * 3"),
        "expected `(x + x) * 3`, got: {}",
        plan_mul.rewritten_source
    );
    let src_call = "id(v: int) -> int = v;\ng(x: int) -> int = 2 * id(x + 1);\n";
    let plan_call = apply_structural_rewrite(src_call, "id($A)", "$A", Some("g"), &mut interner)?;
    assert!(
        plan_call.rewritten_source.contains("2 * (x + 1)"),
        "expected `2 * (x + 1)`, got: {}",
        plan_call.rewritten_source
    );
    let src_utf8 = "s() -> str = \"café — 日本語 $A\";\nf(x: int) -> int = x + 0;\n";
    let plan_utf8 = apply_structural_rewrite(src_utf8, "$A + 0", "$A", None, &mut interner)?;
    assert!(plan_utf8.rewritten_source.contains("café — 日本語 $A"));
    let src_utf8_tpl = "f() -> str = \"old\";\n";
    let plan_utf8_tpl = apply_structural_rewrite(
        src_utf8_tpl,
        "\"old\"",
        "\"café — 日本語\"",
        None,
        &mut interner,
    )?;
    assert!(plan_utf8_tpl.rewritten_source.contains("café — 日本語"));
    Ok(())
}

#[test]
fn cross_module_shared_cache_l1_folded_const_never_collides() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    let build_mod = |delta: i64, interner: &mut Interner| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let f_name = interner.intern("f");
        let (ffid, frid, _) = b.begin_function(f_name, &[ParamSpec::new(int_fact())], false, sp)?;
        let (_, px) = b.emit_load_param(frid, 0, int_fact(), sp)?;
        let (_, cd) = b.emit_const(frid, ConstVal::Int(Int::from(delta)), int_fact(), sp)?;
        let (_, sum) = b.emit_prim(frid, PrimOp::Add, &[px, cd], int_fact(), sp)?;
        b.set_region_results(frid, &[sum])?;

        let m_name = interner.intern("main");
        let (mfid, mrid, _) = b.begin_function(m_name, &[], true, sp)?;
        let (_, c5) = b.emit_const(mrid, ConstVal::Int(Int::from(5)), int_fact(), sp)?;
        let (_, res) = b.emit_apply(mrid, ApplyTarget::Direct(ffid), &[c5], &[int_fact()], sp)?;
        b.set_region_results(mrid, &res)?;
        b.set_entry(mfid);
        Ok(b.finish())
    };

    let extract_main_const = |m: &ZirModule| -> Option<ConstVal> {
        let entry = m.entry?;
        let reg = m.regions.get(m.funcs.get(entry)?.body)?;
        let rv = *reg.results.first()?;
        let zed_zir::ValueOrigin::NodeOutput { node, .. } = m.values.get(rv)?.origin else {
            return None;
        };
        let NodeKind::Const(cid) = m.nodes.get(node)?.kind else {
            return None;
        };
        m.const_val(cid).cloned()
    };

    let mod_a = build_mod(1, &mut interner)?;
    let mod_b = build_mod(100, &mut interner)?;
    let mut shared_cache = MixResidualCache::default();

    let out_a = mix_module(
        &mod_a,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut shared_cache,
    )?;
    assert_eq!(
        extract_main_const(&out_a.residual.residual_module),
        Some(ConstVal::Int(Int::from(6))),
        "Module A `f(5) = 5 + 1` must fold to 6"
    );

    let out_b = mix_module(
        &mod_b,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut shared_cache,
    )?;
    assert_eq!(
        extract_main_const(&out_b.residual.residual_module),
        Some(ConstVal::Int(Int::from(105))),
        "Module B `f(5) = 5 + 100` sharing cache MUST fold to 105 (never collide with Module A's 6!)"
    );

    let hits_before = shared_cache.telemetry().l1_hits;
    let out_a2 = mix_module(
        &mod_a,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut shared_cache,
    )?;
    assert_eq!(
        extract_main_const(&out_a2.residual.residual_module),
        Some(ConstVal::Int(Int::from(6)))
    );
    assert!(
        shared_cache.telemetry().l1_hits > hits_before,
        "identical PreSpecZir module must still hit L1 cache"
    );
    Ok(())
}
