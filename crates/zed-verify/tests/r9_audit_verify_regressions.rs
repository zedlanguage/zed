//! Adversarial audit regression suite for `crates/zed-verify/src/` (V1–V6).
//!
//! Covers:
//! - V1 (`par_fork_verify/crypto.rs`): `module.cryptosafe_funcs` seeds derived
//!   `@cryptosafe` scope even when caller passes empty `ParForkVerifyPolicy` and
//!   untrusted `ParForkPlan::cryptosafe == false`.
//! - V2 (`par_fork_verify/spec.rs`): cancellable `CancelOnFalse`/`CancelOnTrue`
//!   arms forbid mutating, runtime-effect, and callback-invoking `PrimOp`s
//!   (`WriteHoleSlot`, `BoxAllocZeroed`, `StoreOp`, `Reindex`, etc.).
//! - V3 (`egraph_verify/uf.rs`): upward float-taint propagation through parent
//!   e-classes on `union_checked` blocks forged `Op` + `F64` merge followed
//!   by `AcCanonicalize` without `APPROX_OR_REALS_BIT`.
//! - V4 (`domain_fact.rs`, `fuse_check/purity_cache.rs`, `law_replay/purity_cache.rs`):
//!   `PrimOp::Mod` requires a proved positive (`> 0`) divisor, rejecting negative
//!   divisors (`[-5, -2]` / `Const(-3)`) that always produce `#divByZero`.
//! - V5 (`fptaylor.rs`, `fptaylor/taylor.rs`): exact fixed-point constants must
//!   lie within `fixed_range(f)`; `worst_case_corner` builds sorted corners via
//!   `BTreeMap` in `O(I log I)`.
//! - V6 (`termination_codec.rs`, `termination_zir_bounds.rs`): iterative codec
//!   handles deep `RecursiveWithLoops` nesting without stack overflow; worklist
//!   inductive bound GFP handles multi-member mutual SCCs deterministically.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertNode, CertPat, CertPatNode, CertRewriteSafety, CertRuleGuard,
    CertStep, CertTermId, EGraphCert, EGraphVerifyError, VerifiedCustomRule, VerifyPolicy,
    verify_egraph_cert,
};
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    AlgebraLawId, BuilderKind, Combine, CombinedReplayContext, DomainFactKind, ErrorBudget,
    FarkasCert, FarkasStep, FixedFormat, FpFormat, FpNode, FpOp, FpTaylorDag, FpTaylorError,
    FusionCert, LexLevelSpec, LinearIneq, LinearProblem, LinearTerm, LinearWitness,
    ParForkVerifyError, ParForkVerifyPolicy, RatInterval, RewriteStep, SlotNumericWitness,
    StepJustification, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, VarDomain, VerifyCert,
    decode_termination_cert, encode_termination_cert, proved_positive_int_value, term_cert_digest,
    verify_combined_cert, verify_fptaylor_dag, verify_par_fork_module,
    verify_par_fork_module_with_policy,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ForkMode, IntInterval, JoinMode, ModuleBuilder,
    ParForkEmitSpec, ParamSpec, PrimOp, Purity, RegionKind, ShareRoots, WorkQuantum, ZirError,
    ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn int_f() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

fn bool_f() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Bool,
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

fn closed_int_f(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        ))),
        purity: Purity::Pure,
        ..EdgeFact::default()
    }
}

fn single_var_ineq(var: u32, coeff: i64, bound: Int) -> LinearIneq {
    LinearIneq {
        terms: vec![LinearTerm {
            var,
            coeff: Int::from(coeff),
        }],
        bound,
    }
}

fn nonzero_witness(val: i64) -> LinearWitness {
    let (coeff, p_bound, g_bound) = if val > 0 {
        (-1, Int::from(-val), Int::from(-1))
    } else {
        (1, Int::from(val), Int::from(-1))
    };
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![single_var_ineq(0, coeff, p_bound)],
            goal: Some(single_var_ineq(0, coeff, g_bound)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn build_spec_select_module(mark_module_cryptosafe: bool) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, pvals) = b.begin_function(
        interner.intern("crypto_spec"),
        &[ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let br_params = [ParamSpec::new(int_f())];

    let (cond_br, cp) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let (_, z) = b.emit_const(cond_br, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (_, cond) = b.emit_prim(cond_br, PrimOp::Gt, &[cp[0], z], bool_f(), sp())?;
    b.set_region_results(cond_br, &[cond])?;

    let (arm0, a0p) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let (_, one) = b.emit_const(arm0, ConstVal::Int(Int::one()), int_f(), sp())?;
    let (_, r0) = b.emit_prim(arm0, PrimOp::Add, &[a0p[0], one], int_f(), sp())?;
    b.set_region_results(arm0, &[r0])?;

    let (arm1, a1p) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let (_, two) = b.emit_const(arm1, ConstVal::Int(Int::from(2)), int_f(), sp())?;
    let (_, r1) = b.emit_prim(arm1, PrimOp::Add, &[a1p[0], two], int_f(), sp())?;
    b.set_region_results(arm1, &[r1])?;

    let spec = ParForkEmitSpec {
        join_mode: JoinMode::SpeculativeSelect,
        fork_mode: ForkMode::Always,
        spec_arm_mask: 0b01,
        guard: None,
        forwarded_inputs: &[pvals[0]],
        branches: &[cond_br, arm0, arm1],
        branch_quanta: vec![
            WorkQuantum::constant(40, 60, 0),
            WorkQuantum::constant(40, 60, 0),
            WorkQuantum::constant(10, 15, 0),
        ],
        out_facts: &[int_f()],
        spec_mem_headroom_pct: 25,
        cryptosafe: false,
    };
    let (_, outs) = b.emit_par_fork(body, spec, sp())?;
    b.set_region_results(body, &outs)?;
    let mut m = b.finish();
    if mark_module_cryptosafe {
        m.cryptosafe_funcs.push(fid);
    }
    Ok(m)
}

#[test]
fn v1_par_fork_module_cryptosafe_funcs_enforced_against_forged_plan() -> TestRes {
    let ok_mod = build_spec_select_module(false)?;
    verify_par_fork_module(&ok_mod, &ShareRoots::default())?;

    let bad_mod = build_spec_select_module(true)?;
    let err = verify_par_fork_module_with_policy(
        &bad_mod,
        &ShareRoots::default(),
        &ParForkVerifyPolicy::default(),
    )
    .err()
    .ok_or("expected CryptosafeViolation when module.cryptosafe_funcs marks entry")?;
    assert!(
        matches!(err, ParForkVerifyError::CryptosafeViolation { .. }),
        "unexpected error: {err:?}"
    );
    Ok(())
}

fn build_cancellable_arm_with_prim(bad_op: PrimOp) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, pvals) = b.begin_function(
        interner.intern("cancel_prim"),
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let br_params = [ParamSpec::new(int_f()), ParamSpec::new(int_f())];

    let (arm0, a0p) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let (_, z0) = b.emit_const(arm0, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (_, r0) = b.emit_prim(arm0, PrimOp::Gt, &[a0p[0], z0], bool_f(), sp())?;
    b.set_region_results(arm0, &[r0])?;

    let (arm1, a1p) = b.create_region(RegionKind::ParForkBranch, &br_params)?;
    let _ = b.emit_prim(arm1, bad_op, &[a1p[0], a1p[1]], int_f(), sp())?;
    let (_, z1) = b.emit_const(arm1, ConstVal::Int(Int::zero()), int_f(), sp())?;
    let (_, r1) = b.emit_prim(arm1, PrimOp::Gt, &[a1p[1], z1], bool_f(), sp())?;
    b.set_region_results(arm1, &[r1])?;

    let spec = ParForkEmitSpec {
        join_mode: JoinMode::CancelOnFalse,
        fork_mode: ForkMode::Always,
        spec_arm_mask: 0,
        guard: None,
        forwarded_inputs: &[pvals[0], pvals[1]],
        branches: &[arm0, arm1],
        branch_quanta: vec![
            WorkQuantum::constant(40, 60, 0),
            WorkQuantum::constant(40, 60, 0),
        ],
        out_facts: &[bool_f()],
        spec_mem_headroom_pct: 0,
        cryptosafe: false,
    };
    let (_, outs) = b.emit_par_fork(body, spec, sp())?;
    b.set_region_results(body, &outs)?;
    Ok(b.finish())
}

#[test]
fn v2_par_fork_cancellable_arm_rejects_mutating_and_callback_prims() -> TestRes {
    for bad_op in [
        PrimOp::WriteHoleSlot,
        PrimOp::BoxAllocZeroed,
        PrimOp::StoreOp,
        PrimOp::Reindex,
        PrimOp::ParFold,
        PrimOp::CollPatch,
    ] {
        let m = build_cancellable_arm_with_prim(bad_op)?;
        let err = verify_par_fork_module(&m, &ShareRoots::default())
            .err()
            .ok_or_else(|| format!("expected CancelOnFalse arm with {bad_op:?} to be rejected"))?;
        assert!(
            matches!(err, ParForkVerifyError::SpeculativeArmViolation { .. }),
            "for {bad_op:?}, got unexpected error: {err:?}"
        );
    }
    Ok(())
}

#[test]
fn v3_egraph_uf_upward_float_taint_propagation_blocks_forged_ac() -> TestRes {
    // t0 = Op(tag=1, [])         (Opaque sort -> initially NOT float!)
    // t1 = ConstF64(1.5)         (F64 sort -> float!)
    // t2 = AcMulti(Add, [t0, t0])          (parent of t0 -> initially NOT float!)
    // t3 = AcMulti(Add, [t2, t0])          (parent of t2 -> initially NOT float!)
    // t4 = AcMulti(Add, [t0, t0, t0])
    // Step 1: Verified custom rule merges t0 == t1 -> upward propagation MUST taint t2 & t3!
    // Step 2: AcCanonicalize tries to prove t3 == t4 WITHOUT APPROX_OR_REALS_BIT ->
    //         MUST fail with FloatTaintViolation!
    let terms = vec![
        CertNode::Op {
            tag: 1,
            args: vec![],
        },
        CertNode::ConstF64(CanonF64::new(1.5)),
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(0), CertTermId(0)]),
        CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(2), CertTermId(0)]),
        CertNode::AcMulti(
            CertAcOp::Add,
            vec![CertTermId(0), CertTermId(0), CertTermId(0)],
        ),
    ];
    let custom_rule = VerifiedCustomRule {
        rule_id: 9001,
        lhs: CertPat {
            nodes: vec![CertPatNode::Op {
                tag: 1,
                args: vec![],
            }],
            root: 0,
        },
        rhs: CertPat {
            nodes: vec![CertPatNode::ConstF64(CanonF64::new(1.5))],
            root: 0,
        },
        safety: CertRewriteSafety::SecretSafe,
        guard: CertRuleGuard::Always,
        required_flag_bit: None,
    };
    let cert = EGraphCert::new(
        terms,
        CertTermId(3),
        CertTermId(4),
        vec![
            CertStep {
                lhs: CertTermId(0),
                rhs: CertTermId(1),
                justification: CertJustification::Rule {
                    rule_id: 9001,
                    forward: true,
                    safety: CertRewriteSafety::SecretSafe,
                },
            },
            CertStep {
                lhs: CertTermId(3),
                rhs: CertTermId(4),
                justification: CertJustification::AcCanonicalize { forward: true },
            },
        ],
    );
    let policy = VerifyPolicy::strict_default().with_custom_rules(vec![custom_rule]);
    let err = verify_egraph_cert(&cert, &policy)
        .err()
        .ok_or("expected FloatTaintViolation after upward taint propagation")?;
    assert!(
        matches!(err, EGraphVerifyError::FloatTaintViolation { .. }),
        "unexpected error: {err:?}"
    );
    Ok(())
}

#[test]
fn v4_mod_requires_positive_divisor_across_domain_fact_law_and_fuse_verifiers() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("mod_div_check"),
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(closed_int_f(-5, -2)),
            ParamSpec::new(closed_int_f(1, 5)),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (div_neg, v_div_neg) = b.emit_prim(rid, PrimOp::Div, &[ps[0], ps[1]], int_f(), sp())?;
    let (mod_neg, _v_mod_neg) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], ps[1]], int_f(), sp())?;
    let (mod_pos, v_mod_pos) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], ps[2]], int_f(), sp())?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[v_div_neg, v_mod_pos], int_f(), sp())?;
    b.set_region_results(rid, &[sum])?;
    let m = b.finish();
    let mh = ContentAddress::from(alpha_hash_module(&m, &interner)?);

    assert!(!proved_positive_int_value(&m, ps[1]));
    assert!(proved_positive_int_value(&m, ps[2]));

    // 1. DomainFactKind::DivByZeroCheck: Div(-5..-2) & Mod(1..5) succeed; Mod(-5..-2) fails!
    let ok_cert = VerifyCert {
        initial: mh,
        final_addr: mh,
        steps: vec![
            RewriteStep {
                before: mh,
                after: mh,
                matched: vec![div_neg.0],
                justification: StepJustification::DomainFact {
                    kind: DomainFactKind::DivByZeroCheck,
                    witness: nonzero_witness(-2),
                },
            },
            RewriteStep {
                before: mh,
                after: mh,
                matched: vec![mod_pos.0],
                justification: StepJustification::DomainFact {
                    kind: DomainFactKind::DivByZeroCheck,
                    witness: nonzero_witness(1),
                },
            },
        ],
    };
    verify_combined_cert(
        &m,
        &m,
        &ok_cert,
        &interner,
        &CombinedReplayContext::strict(),
    )?;

    let bad_df_cert = VerifyCert {
        initial: mh,
        final_addr: mh,
        steps: vec![RewriteStep {
            before: mh,
            after: mh,
            matched: vec![mod_neg.0],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::DivByZeroCheck,
                witness: nonzero_witness(-2),
            },
        }],
    };
    assert!(
        verify_combined_cert(
            &m,
            &m,
            &bad_df_cert,
            &interner,
            &CombinedReplayContext::strict()
        )
        .is_err(),
        "DomainFact DivByZeroCheck for negative-divisor Mod must fail"
    );

    // 2. Law replay: DeadPruning of negative-divisor Mod MUST be rejected!
    let mut b_after = ModuleBuilder::new();
    let (fa, ra, pa) = b_after.begin_function(
        interner.intern("mod_div_check"),
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(closed_int_f(-5, -2)),
            ParamSpec::new(closed_int_f(1, 5)),
        ],
        true,
        sp(),
    )?;
    b_after.set_entry(fa);
    let (_, v_dn) = b_after.emit_prim(ra, PrimOp::Div, &[pa[0], pa[1]], int_f(), sp())?;
    let (_, v_mp) = b_after.emit_prim(ra, PrimOp::Mod, &[pa[0], pa[2]], int_f(), sp())?;
    let (_, s_a) = b_after.emit_prim(ra, PrimOp::Add, &[v_dn, v_mp], int_f(), sp())?;
    b_after.set_region_results(ra, &[s_a])?;
    let m_after = b_after.finish();
    let mh_after = ContentAddress::from(alpha_hash_module(&m_after, &interner)?);

    let forged_law_cert = VerifyCert {
        initial: mh,
        final_addr: mh_after,
        steps: vec![RewriteStep {
            before: mh,
            after: mh_after,
            matched: vec![mod_neg.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: Some(nonzero_witness(-2)),
            },
        }],
    };
    assert!(
        verify_combined_cert(
            &m,
            &m_after,
            &forged_law_cert,
            &interner,
            &CombinedReplayContext::strict()
        )
        .is_err(),
        "law_replay must reject DeadPruning of negative-divisor Mod"
    );

    // 3. Fuse check: horizontal fusion of loops containing negative-divisor Mod MUST fail!
    let mut bf = ModuleBuilder::new();
    let (ff, rf, pf) = bf.begin_function(
        interner.intern("fuse_neg_mod"),
        &[ParamSpec::new(int_f())],
        true,
        sp(),
    )?;
    bf.set_entry(ff);
    let make_loop = |builder: &mut ModuleBuilder| -> Result<zed_zir::RegionId, ZirError> {
        let (tb, tp) = builder.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])?;
        let (_, neg3) = builder.emit_const(tb, ConstVal::Int(Int::from(-3)), int_f(), sp())?;
        let (_, r) = builder.emit_prim(tb, PrimOp::Mod, &[tp[0], neg3], int_f(), sp())?;
        let (_, stop) = builder.emit_const(tb, ConstVal::Bool(false), bool_f(), sp())?;
        builder.set_region_results(tb, &[stop, r])?;
        Ok(tb)
    };
    let tb1 = make_loop(&mut bf)?;
    let tb2 = make_loop(&mut bf)?;
    let (th1, o1) = bf.emit_theta(rf, tb1, &[pf[0]], &[int_f()], sp())?;
    let (th2, o2) = bf.emit_theta(rf, tb2, &[pf[0]], &[int_f()], sp())?;
    let (_, sum_f) = bf.emit_prim(rf, PrimOp::Add, &[o1[0], o2[0]], int_f(), sp())?;
    bf.set_region_results(rf, &[sum_f])?;
    let fuse_before = bf.finish();
    let fh = ContentAddress::from(alpha_hash_module(&fuse_before, &interner)?);

    let forged_fuse = VerifyCert {
        initial: fh,
        final_addr: fh,
        steps: vec![RewriteStep {
            before: fh,
            after: fh,
            matched: vec![th1.0, th2.0],
            justification: StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Appender,
                producers: vec![th1.0],
                consumers: vec![th2.0],
                fused: th1.0,
            }),
        }],
    };
    assert!(
        verify_combined_cert(
            &fuse_before,
            &fuse_before,
            &forged_fuse,
            &interner,
            &CombinedReplayContext::strict()
        )
        .is_err(),
        "fuse_check must reject fusing loop with negative-divisor Mod"
    );
    Ok(())
}

#[test]
fn v5_fptaylor_fixed_const_range_and_sorted_worst_case_corner() -> TestRes {
    // Fixed signed(2, 6): range is [-2, 2 - 2^-6].
    // Const(1000) is an integer multiple of 2^-6 yet outside [-2, 127/64] -> FixedOverflow!
    let sfmt = FpFormat::Fixed(FixedFormat::signed(2, 6));
    let mut dag_hi = FpTaylorDag::new();
    let _ = dag_hi.push(FpNode::new(
        FpOp::Const(Rat::from_int(Int::from(1000))),
        sfmt,
    ));
    let err_hi = verify_fptaylor_dag(&dag_hi, &ErrorBudget::Abs(Rat::one()))
        .err()
        .ok_or("out-of-range Fixed Const(1000) must fail")?;
    assert!(
        matches!(err_hi, FpTaylorError::FixedOverflow { .. }),
        "expected FixedOverflow for Fixed Const(1000), got {err_hi:?}"
    );

    // Unsigned(4, 4): range is [0, 16 - 1/16]. Negative Const(-1) -> FixedOverflow!
    let ufmt = FpFormat::Fixed(FixedFormat::unsigned(4, 4));
    let mut dag_neg = FpTaylorDag::new();
    let _ = dag_neg.push(FpNode::new(FpOp::Const(Rat::from_int(Int::from(-1))), ufmt));
    let err_neg = verify_fptaylor_dag(&dag_neg, &ErrorBudget::Abs(Rat::one()))
        .err()
        .ok_or("negative UFixed Const(-1) must fail")?;
    assert!(
        matches!(err_neg, FpTaylorError::FixedOverflow { .. }),
        "expected FixedOverflow for UFixed Const(-1), got {err_neg:?}"
    );

    // In-range binary multiple Const(3/4) in signed(2, 6) has zero roundoff error!
    let tiny_budget = Rat::new(Int::one(), Int::from(1_000_000_000_000i64))?;
    let mut dag_ok = FpTaylorDag::new();
    let _ = dag_ok.push(FpNode::new(
        FpOp::Const(Rat::new(Int::from(3), Int::from(4))?),
        sfmt,
    ));
    let rep = verify_fptaylor_dag(&dag_ok, &ErrorBudget::Abs(tiny_budget.clone()))?;
    assert!(rep.total_abs_error.is_zero());

    // Multi-input budget-exceeded DAG: witness.inputs must be sorted by input index.
    let mut dag_wide = FpTaylorDag::new();
    let dom =
        RatInterval::new(Rat::from_int(Int::from(-1)), Rat::from_int(Int::from(1))).ok_or("dom")?;
    let mut acc = dag_wide.push(FpNode::new(
        FpOp::Input {
            index: 15,
            domain: dom.clone(),
        },
        FpFormat::F32,
    ));
    for idx in (0..15u32).rev() {
        let inp = dag_wide.push(FpNode::new(
            FpOp::Input {
                index: idx,
                domain: dom.clone(),
            },
            FpFormat::F32,
        ));
        acc = dag_wide.push(FpNode::new(FpOp::Add(acc, inp), FpFormat::F32));
    }
    let budget_err = verify_fptaylor_dag(&dag_wide, &ErrorBudget::Abs(tiny_budget))
        .err()
        .ok_or("expected BudgetExceeded")?;
    match budget_err {
        FpTaylorError::BudgetExceeded { witness, .. } => {
            assert_eq!(witness.inputs.len(), 16);
            for (pos, (idx, _)) in witness.inputs.iter().enumerate() {
                assert_eq!(*idx, pos as u32, "witness.inputs must be sorted by index");
            }
        }
        other => return Err(format!("expected BudgetExceeded, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn v6_termination_iterative_codec_and_mutual_scc_inductive_bounds() -> TestRes {
    // 1. Deeply nested RecursiveWithLoops (depth 1_500): encodes & hashes iteratively!
    let mut proof = TerminationProofWitness::Acyclic;
    for _ in 0..1_500 {
        proof = TerminationProofWitness::RecursiveWithLoops {
            recursion: Box::new(proof),
            embedded_loops: vec![],
        };
    }
    let deep_cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "deep".to_owned(),
            param_count: 1,
            own_frame_bytes: 16,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let bytes = encode_termination_cert(&deep_cert);
    assert!(!bytes.is_empty());
    let d1 = term_cert_digest(&deep_cert);
    let d2 = term_cert_digest(&deep_cert);
    assert_eq!(d1, d2);
    assert!(decode_termination_cert(&bytes).is_err());

    // 2. Multi-member mutual SCC with inductive non-negative bounds:
    //    mut_i(n) calls mut_{(i+1) % M}(n - 1) when n > 0!
    //    Verifies deterministic worklist GFP over M = 8 members!
    let m_count = 8usize;
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut fids = Vec::with_capacity(m_count);
    let mut bodies = Vec::with_capacity(m_count);
    let mut params = Vec::with_capacity(m_count);
    let nat = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::at_least(
            Int::zero(),
        ))),
        purity: Purity::Pure,
        ..EdgeFact::default()
    };
    for i in 0..m_count {
        let name = interner.intern(&format!("mut_{i}"));
        let (fid, body, p) =
            b.begin_function(name, &[ParamSpec::new(nat.clone())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        fids.push(fid);
        bodies.push(body);
        params.push(p[0]);
    }
    for i in 0..m_count {
        let body = bodies[i];
        let p0 = params[i];
        let next_fid = fids[(i + 1) % m_count];
        let (_, z) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f(), sp())?;
        let (_, cond) = b.emit_prim(body, PrimOp::Gt, &[p0, z], bool_f(), sp())?;
        let (br_done, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
        let (_, ret0) = b.emit_const(br_done, ConstVal::Int(Int::zero()), int_f(), sp())?;
        b.set_region_results(br_done, &[ret0])?;

        let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f())])?;
        let (_, one) = b.emit_const(br_rec, ConstVal::Int(Int::one()), int_f(), sp())?;
        let (_, dec) = b.emit_prim(br_rec, PrimOp::Sub, &[rp[0], one], int_f(), sp())?;
        let (_, call_out) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(next_fid),
            &[dec],
            &[int_f()],
            sp(),
        )?;
        b.set_region_results(br_rec, &[call_out[0]])?;

        let (_, gout) = b.emit_gamma(body, cond, &[p0], &[br_done, br_rec], &[int_f()], sp())?;
        b.set_region_results(body, &[gout[0]])?;
    }
    let zir = b.finish();

    let members: Vec<TerminationMemberSpec> = (0..m_count)
        .map(|i| TerminationMemberSpec {
            name: format!("mut_{i}"),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        })
        .collect();
    let num_w = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let call_edges: Vec<TermCallEdge> = (0..m_count)
        .map(|i| TermCallEdge {
            caller: i as u32,
            callee: ((i + 1) % m_count) as u32,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: false,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: num_w.clone(),
            }],
        })
        .collect();
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members,
        call_edges,
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(0); m_count],
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let rep = verify_termination_cert_against_zir(&cert, &zir, &interner)?;
    assert_eq!(rep.member_count, m_count);
    Ok(())
}
