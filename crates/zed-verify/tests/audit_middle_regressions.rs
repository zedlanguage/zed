//! Middle-end audit regression tests for `zed-verify`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertAcOp, CertBinOp, CertJustification, CertLawFlags, CertNode, CertRewriteSafety, CertStep,
    CertTermId, EGraphCert, VerifyPolicy, verify_egraph_cert,
};
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    ParForkVerifyError, ParForkVerifyPolicy, SlotNumericWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, verify_par_fork_module, verify_par_fork_module_with_policy,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ForkMode, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec,
    PrimOp, RegionKind, ShareRoots, WorkQuantum, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

/// BUG-09: `egraph_verify::analysis::derive_term_facts` must mark overflowing
/// float arithmetic (`Add`, `Mul`, `Sub`, `Op`) as `may_be_nan_or_inf = true`,
/// so rule 19 (`x - x -> 0.0`) rejects `Inf - Inf -> 0.0` (which is `NaN`).
#[test]
fn bug09_egraph_verify_rejects_overflowing_float_sub_self_to_zero() -> TestRes {
    let approx_flags = CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT);
    let policy = VerifyPolicy {
        permitted_flags: approx_flags,
        ..VerifyPolicy::default()
    };

    // 1. Overflowing F64 sum: `(1e308 + 1e308) - (1e308 + 1e308)` is `Inf - Inf = NaN`, not `0.0`.
    let cert_add = EGraphCert::new(
        vec![
            CertNode::ConstF64(CanonF64::new(1.0e308)),
            CertNode::AcMulti(CertAcOp::Add, vec![CertTermId(0), CertTermId(0)]),
            CertNode::Binary(CertBinOp::Sub, CertTermId(1), CertTermId(1)),
            CertNode::ConstF64(CanonF64::new(0.0)),
        ],
        CertTermId(2),
        CertTermId(3),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(3),
            justification: CertJustification::Rule {
                rule_id: 19,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    )
    .with_active_flags(approx_flags);
    let res_add = verify_egraph_cert(&cert_add, &policy);
    assert!(
        res_add.is_err(),
        "(1e308 + 1e308) - (1e308 + 1e308) -> 0.0 must be rejected (Inf - Inf = NaN), got {res_add:?}"
    );

    // 2. Overflowing F64 product: `(1e308 * 2.0) - (1e308 * 2.0)` is `Inf - Inf = NaN`, not `0.0`.
    let cert_mul = EGraphCert::new(
        vec![
            CertNode::ConstF64(CanonF64::new(1.0e308)),
            CertNode::ConstF64(CanonF64::new(2.0)),
            CertNode::AcMulti(CertAcOp::Mul, vec![CertTermId(0), CertTermId(1)]),
            CertNode::Binary(CertBinOp::Sub, CertTermId(2), CertTermId(2)),
            CertNode::ConstF64(CanonF64::new(0.0)),
        ],
        CertTermId(3),
        CertTermId(4),
        vec![CertStep {
            lhs: CertTermId(3),
            rhs: CertTermId(4),
            justification: CertJustification::Rule {
                rule_id: 19,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    )
    .with_active_flags(approx_flags);
    let res_mul = verify_egraph_cert(&cert_mul, &policy);
    assert!(
        res_mul.is_err(),
        "(1e308 * 2.0) - (1e308 * 2.0) -> 0.0 must be rejected (Inf - Inf = NaN), got {res_mul:?}"
    );
    Ok(())
}

/// BUG-10: `termination_zir_walk` must not certify non-terminating `F64` recursion
/// (where `x > 0` and `x - 1` stalls at `x = 1e20`) as `AlwaysEnds`.
#[test]
fn bug10_termination_zir_rejects_f64_recursive_countdown() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("f64_loop");
    let (fid, body, params) =
        b.begin_function(f_sym, &[ParamSpec::new(f64_f.clone())], true, span)?;
    let x = params[0];
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), span)?;
    let (_, cond) = b.emit_prim(body, PrimOp::Gt, &[x, c0], bool_f, span)?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_done) = b.emit_const(
        br_base,
        ConstVal::F64(CanonF64::new(0.0)),
        f64_f.clone(),
        span,
    )?;
    b.set_region_results(br_base, &[c_done])?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(br_rec, ConstVal::Int(Int::from(1)), int_f, span)?;
    let (_, x_dec) = b.emit_prim(br_rec, PrimOp::Sub, &[x, c1], f64_f.clone(), span)?;
    let (_, rec_outs) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[x_dec],
        std::slice::from_ref(&f64_f),
        span,
    )?;
    b.set_region_results(br_rec, &[rec_outs[0]])?;

    let (_, g_outs) = b.emit_gamma(body, cond, &[], &[br_base, br_rec], &[f64_f], span)?;
    b.set_region_results(body, &[g_outs[0]])?;
    let module = b.finish();

    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 9901,
        members: vec![TerminationMemberSpec {
            name: "f64_loop".to_owned(),
            param_count: 1,
            own_frame_bytes: 64,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: true,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: build_guarded_linear_decrease_witness(
                    &Int::from(0),
                    &Int::from(1),
                    &Int::from(1),
                ),
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::from(0),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });

    let res = verify_termination_cert_against_zir(&cert, &module, &interner);
    assert!(
        res.is_err(),
        "F64 countdown recursion must NOT be certified as terminating via integer linear decrease, got {res:?}"
    );
    Ok(())
}

/// BUG-11a: Parallel `ParFork` with `JoinMode::All` (`ForkMode::Always`) must
/// reject unsynchronized mutating primitives (`WriteHoleSlot`) in branches.
#[test]
fn bug11a_par_fork_join_all_rejects_mutating_write_hole_slot() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("par_all_mutate");
    let (_, body, params) = b.begin_function(
        f_sym,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;

    let (br0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, w0) = b.emit_prim(
        br0,
        PrimOp::WriteHoleSlot,
        &[params[0], params[1], params[1]],
        int_f.clone(),
        span,
    )?;
    b.set_region_results(br0, &[w0])?;

    let (br1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, w1) = b.emit_prim(
        br1,
        PrimOp::WriteHoleSlot,
        &[params[0], params[1], params[1]],
        int_f.clone(),
        span,
    )?;
    b.set_region_results(br1, &[w1])?;

    let (_, pf_outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[br0, br1],
            branch_quanta: vec![WorkQuantum::constant(100, 100, 0); 2],
            out_facts: &[int_f.clone(), int_f],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        span,
    )?;
    b.set_region_results(body, &[pf_outs[0]])?;
    let module = b.finish();

    let res = verify_par_fork_module(&module, &ShareRoots::default());
    assert!(
        matches!(res, Err(ParForkVerifyError::SpeculativeArmViolation { .. })),
        "parallel JoinMode::All with WriteHoleSlot in branches must be rejected, got {res:?}"
    );
    Ok(())
}

/// BUG-11b: `par_fork_verify::crypto` must propagate `#secret` control-dependence
/// from a `Gamma` predicate into branch-body nodes that read outer public values,
/// rejecting `ForkMode::Guarded` `ParFork` inside a `#secret`-controlled branch.
#[test]
fn bug11b_par_fork_crypto_propagates_secret_gamma_control_dependence() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("secret_gamma_guarded_fork");
    let (_, body, params) = b.begin_function(
        f_sym,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        span,
    )?;
    let sec_pred = params[0];
    let pub_x = params[1];

    let (br_true, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g_cond) = b.emit_const(br_true, ConstVal::Bool(true), bool_f, span)?;
    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(pf0, &[pub_x])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(pf1, &[pub_x])?;
    let (_, pf_outs) = b.emit_par_fork(
        br_true,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(g_cond),
            forwarded_inputs: &[],
            branches: &[pf0, pf1],
            branch_quanta: vec![WorkQuantum::constant(100, 100, 0); 2],
            out_facts: &[int_f.clone(), int_f.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        span,
    )?;
    b.set_region_results(br_true, &[pf_outs[0]])?;

    let (br_false, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_false, &[pub_x])?;

    let (_, g_outs) = b.emit_gamma(body, sec_pred, &[], &[br_true, br_false], &[int_f], span)?;
    b.set_region_results(body, &[g_outs[0]])?;
    let module = b.finish();

    let mut policy = ParForkVerifyPolicy::default();
    policy.secret_values.insert(sec_pred);
    let res = verify_par_fork_module_with_policy(&module, &ShareRoots::default(), &policy);
    assert!(
        matches!(res, Err(ParForkVerifyError::CryptosafeViolation { .. })),
        "ForkMode::Guarded ParFork inside #secret-controlled Gamma must be rejected, got {res:?}"
    );
    Ok(())
}
