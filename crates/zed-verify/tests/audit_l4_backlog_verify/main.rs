//! Adversarial regression tests for the L4 follow-up backlog in `zed-verify`:
//! - VB1 (`discharge/rung5.rs`): duplicate one-sided identity `op(0, x) == x && op(0, x) == x`
//!   must not discharge a two-sided `DecisionListClaim::Identity`.
//! - VB2 (`discharge/rung4_5.rs`): `ParkFixpoint`/`HoareLoop` and `Functional` induction
//!   must not retain narrow `IntRange` bounds on the induction variable and vacuously prove
//!   false goals.
//! - VB3 (`termination_zir_ctx.rs`): `verify_cert_for_funcs` must not fall back to `by_name`
//!   when the callee name is overloaded/duplicated in `module.funcs`.
//! - VB4 (`termination_zir_bounds_ext.rs`): `find_uncertified_bound_violations` must flag
//!   exported or entry-point uncertified wrappers that rely on unverified parameter bounds.
//! - VB5 (`contify_scc_check.rs`): `verify_contify_scc_cert` must reject `fused_func`
//!   pointing to an unrelated pre-existing function or SCC members that retain intra-SCC calls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::contify_scc_check::{
    ContifySccCert, ContifySccGroupCert, ContifySccKind, compute_contify_scc_cert_digest,
    verify_contify_scc_cert,
};
use zed_verify::{
    BinOp, BinderDomain, DecisionClause, DecisionListClaim, DecisionListSpec, DischargeConfig,
    DischargeRequest, ExternalCalleeObligation, FarkasCert, FarkasStep, InductionHint, LinearIneq,
    LinearObligationWitness, LinearProblem, NumericEdgeWitness, ObligationBinder, ProofExpr,
    ProofVal, SlotNumericWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel,
    TerminationCert, TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, VarDomain,
    VerifiedCalleeContext, VerifiedCalleeInfo, ZirTerminationContext, discharge_obligation,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn nat_fact() -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::at_least(
            Int::zero(),
        ))),
        ..EdgeFact::default()
    }
}

/// Bug VB1: `rung5` drops operand side in `match_identity_eq`, accepting
/// `op(0, x) == x && op(0, x) == x` (duplicate left identity) for `BinOp::And`.
#[test]
fn rung5_rejects_duplicate_one_sided_identity_conjunction() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let op = interner.intern("op");
    let o1 = interner.intern("o1");

    let call_left = ProofExpr::call(
        op,
        vec![
            ProofExpr::Val(ProofVal::Int(Int::from(0))),
            ProofExpr::Var(x),
        ],
    );
    let left_id = ProofExpr::eq(call_left, ProofExpr::Var(x));
    let dup_conj = ProofExpr::and(left_id.clone(), left_id);

    let mut req = DischargeRequest::soundness(
        "dup_left_id",
        vec![ObligationBinder {
            var: x,
            domain: BinderDomain::Int,
            explicit_bmc_bound: None,
        }],
        dup_conj,
    );
    req.decision_list = Some(DecisionListSpec {
        op,
        clauses: vec![DecisionClause {
            key_rank: 1,
            outcome: o1,
        }],
        claim: DecisionListClaim::Identity { identity_rank: 5 },
    });
    assert!(
        !discharge_obligation(&req, &DischargeConfig::default()).is_proved(),
        "duplicate one-sided identity `op(0, x) == x && op(0, x) == x` must NOT discharge"
    );
}

/// Bug VB2: `rung4_5` retains narrow `IntRange` bounds on induction variables in
/// `build_reach_subgoals` and `build_functional_subgoals`, vacuously proving false goals.
#[test]
fn rung4_5_rejects_vacuous_int_range_induction_in_reach_and_functional() {
    let mut interner = Interner::new();
    let s = interner.intern("s");
    let reach = interner.intern("reach");
    let cfg = DischargeConfig::default();

    // 1. ParkFixpoint: s in [0, 5], init = 10, step = s + 1, false goal `s == 10`
    let mut reach_req = DischargeRequest::soundness(
        "vacuous_reach",
        vec![ObligationBinder {
            var: s,
            domain: BinderDomain::IntRange {
                lo: Int::from(0),
                hi: Int::from(100_000),
            },
            explicit_bmc_bound: None,
        }],
        ProofExpr::binary(
            BinOp::Le,
            ProofExpr::Var(s),
            ProofExpr::Val(ProofVal::Int(Int::from(200_000))),
        ),
    );
    reach_req.premises = vec![ProofExpr::call(reach, vec![ProofExpr::Var(s)])];
    reach_req.induction_hint = Some(InductionHint::ParkFixpoint {
        state_var: s,
        reach,
        bottom: ProofExpr::Val(ProofVal::Int(Int::from(200_000))),
        step_expr: ProofExpr::binary(
            BinOp::Add,
            ProofExpr::Var(s),
            ProofExpr::Val(ProofVal::Int(Int::from(1))),
        ),
    });
    assert!(
        !discharge_obligation(&reach_req, &cfg).is_proved(),
        "ParkFixpoint must not vacuously prove `s == 10` via narrow IntRange [0, 5]"
    );

    // 2. Functional induction: x in [0, 10], base_cond `x <= 0`, rec_arg `x - 20`, false goal `x == 0`
    let x = interner.intern("x");
    let mut func_req = DischargeRequest::soundness(
        "vacuous_functional",
        vec![ObligationBinder {
            var: x,
            domain: BinderDomain::IntRange {
                lo: Int::from(0),
                hi: Int::from(200_000),
            },
            explicit_bmc_bound: None,
        }],
        ProofExpr::eq(
            ProofExpr::Var(x),
            ProofExpr::Val(ProofVal::Int(Int::from(0))),
        ),
    );
    func_req.induction_hint = Some(InductionHint::Functional {
        var: x,
        base_cond: ProofExpr::binary(
            BinOp::Le,
            ProofExpr::Var(x),
            ProofExpr::Val(ProofVal::Int(Int::from(0))),
        ),
        rec_arg: ProofExpr::binary(
            BinOp::Sub,
            ProofExpr::Var(x),
            ProofExpr::Val(ProofVal::Int(Int::from(200_000))),
        ),
    });
    assert!(
        !discharge_obligation(&func_req, &cfg).is_proved(),
        "Functional induction must not vacuously prove `x == 0` via narrow IntRange [0, 10]"
    );
}

/// Bug VB3: `VerifiedCalleeContext::lookup` falls back to `by_name` even when the callee
/// name is overloaded/duplicated in `module.funcs`.
#[test]
fn termination_ctx_rejects_ambiguous_name_fallback_for_overloaded_callee() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let foo = interner.intern("foo");
    let caller_sym = interner.intern("caller");

    let mut b = ModuleBuilder::new();
    let (f0, b0, _) = b.begin_function(foo, &[], false, sp)?;
    let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b.set_region_results(b0, &[c0])?;

    // FuncId(1): UNVERIFIED duplicate "foo"
    let (f1, b1, _) = b.begin_function(foo, &[], false, sp)?;
    let (_, c1) = b.emit_const(b1, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    b.set_region_results(b1, &[c1])?;

    // FuncId(2): "caller" calls FuncId(1) (the unverified overload of "foo")
    let (f2, b2, _) = b.begin_function(caller_sym, &[], true, sp)?;
    let (_, r2) = b.emit_apply(
        b2,
        ApplyTarget::Direct(f1),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(b2, &r2)?;
    let m = b.finish();

    let mut callees = VerifiedCalleeContext::new();
    callees.insert_func(
        f0,
        VerifiedCalleeInfo {
            is_proved_total: true,
            static_bytes: Some(0),
        },
    );
    callees.insert_name(
        "foo",
        VerifiedCalleeInfo {
            is_proved_total: true,
            static_bytes: Some(0),
        },
    );

    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "caller".to_string(),
            param_count: 0,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: vec![ExternalCalleeObligation {
                name: "foo".to_string(),
                is_proved_total: true,
                static_bytes: Some(0),
            }],
        }],
        call_edges: vec![],
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });

    let ctx = ZirTerminationContext::new(&m, &interner)?;
    let known: FastHashSet<FuncId> = [f0, f1, f2].into_iter().collect();
    let res = ctx.verify_cert_for_funcs(&cert, &[f2], &callees, &known);
    assert!(
        res.is_err(),
        "caller of unverified overloaded FuncId(1) must NOT pass via by_name[\"foo\"] fallback"
    );
    Ok(())
}

/// Bug VB4: `find_uncertified_bound_violations` misses exported/entry uncertified wrappers
/// that rely on their own unverified parameter `EdgeFact` bounds.
#[test]
fn termination_bounds_flags_exported_uncertified_wrapper_relying_on_own_param() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let helper_sym = interner.intern("helper");
    let entry_sym = interner.intern("entry_wrap");

    let mut b = ModuleBuilder::new();
    // helper(n: int[0..]) = if n == 0 { 0 } else { helper(n - 1) }
    let (fh, bh, hp) = b.begin_function(helper_sym, &[ParamSpec::new(nat_fact())], false, sp)?;
    let (_, z0) = b.emit_const(bh, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, done) = b.emit_prim(bh, PrimOp::Eq, &[hp[0], z0], bool_f.clone(), sp)?;
    let (br_then, _) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, tz) = b.emit_const(br_then, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(br_then, &[tz])?;
    let (br_else, ep) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, one) = b.emit_const(br_else, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, dec) = b.emit_prim(br_else, PrimOp::Sub, &[ep[0], one], int_f.clone(), sp)?;
    let (_, rec) = b.emit_apply(
        br_else,
        ApplyTarget::Direct(fh),
        &[dec],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_else, &rec)?;
    let (_, go) = b.emit_gamma(
        bh,
        done,
        &[hp[0]],
        &[br_else, br_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(bh, &go)?;

    // Exported uncertified wrapper(x: int[0..]) -> helper(x)
    let (fw, bw, wp) = b.begin_function(entry_sym, &[ParamSpec::new(nat_fact())], true, sp)?;
    let (_, cw) = b.emit_apply(
        bw,
        ApplyTarget::Direct(fh),
        &[wp[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(bw, &cw)?;
    b.set_entry(fw);
    let m = b.finish();

    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "helper".to_string(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: vec![],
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
                witness: NumericEdgeWitness::LinearDecrease {
                    lower_bound: Int::zero(),
                    floor: LinearObligationWitness {
                        problem: LinearProblem {
                            domains: vec![VarDomain::Int],
                            premises: vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
                        },
                        cert: FarkasCert {
                            steps: vec![
                                FarkasStep::Premise(0),
                                FarkasStep::NegatedGoal,
                                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                            ],
                        },
                    },
                    decrease: LinearObligationWitness {
                        problem: LinearProblem {
                            domains: vec![VarDomain::Int, VarDomain::Int],
                            premises: vec![
                                LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                                LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
                            ],
                            goal: Some(LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1)),
                        },
                        cert: FarkasCert {
                            steps: vec![
                                FarkasStep::Premise(0),
                                FarkasStep::NegatedGoal,
                                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                            ],
                        },
                    },
                },
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });

    let ctx = ZirTerminationContext::new(&m, &interner)?;
    let mut callees = VerifiedCalleeContext::new();
    let known: FastHashSet<FuncId> = [fh, fw].into_iter().collect();
    ctx.verify_cert_for_funcs_and_record(&cert, &[fh], &mut callees, &known)?;
    let certified: FastHashSet<FuncId> = [fh].into_iter().collect();
    let violated = ctx.find_uncertified_caller_bound_violations(&certified, &callees);
    assert!(
        violated.contains(&fh),
        "exported/entry uncertified wrapper relying on unverified own param EdgeFact must flag helper"
    );
    Ok(())
}

/// Bug VB5: `verify_contify_scc_cert` accepts `fused_func` pointing to an unrelated
/// pre-existing function outside `member_set` and leaves intra-SCC calls intact in members.
#[test]
fn contify_scc_rejects_unrelated_fused_func_and_uneliminated_member_calls() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let f_sym = interner.intern("f");
    let g_sym = interner.intern("g");
    let unrelated_sym = interner.intern("unrelated_loop");

    let build_mod = || -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (f0, b0, p0) = b.begin_function(f_sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
        let (f1, b1, p1) = b.begin_function(g_sym, &[ParamSpec::new(int_f.clone())], false, sp)?;
        let (_, c0) = b.emit_apply(
            b0,
            ApplyTarget::Direct(f1),
            &[p0[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(b0, &c0)?;
        let (_, c1) = b.emit_apply(
            b1,
            ApplyTarget::Direct(f0),
            &[p1[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(b1, &c1)?;

        // FuncId(2): unrelated pre-existing function that happens to contain a Theta loop
        let (_, b2, p2) =
            b.begin_function(unrelated_sym, &[ParamSpec::new(int_f.clone())], false, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
        let (_, fls) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(tb, &[fls, tp[0]])?;
        let (_, th) = b.emit_theta(b2, tb, &[p2[0]], std::slice::from_ref(&int_f), sp)?;
        b.set_region_results(b2, &th)?;
        Ok(b.finish())
    };

    let before = build_mod()?;
    let after = build_mod()?;
    let bd = alpha_hash_module(&before, &interner)?;
    let ad = alpha_hash_module(&after, &interner)?;
    let groups = vec![ContifySccGroupCert {
        members: vec![FuncId(0), FuncId(1)],
        entry_func: FuncId(0),
        fused_func: FuncId(2), // unrelated pre-existing function!
        kind: ContifySccKind::DeterministicChain,
        shared_slot_count: 1,
        result_count: 1,
    }];
    let cert = ContifySccCert {
        before_digest: bd,
        after_digest: ad,
        cert_digest: compute_contify_scc_cert_digest(bd, ad, &groups),
        groups,
    };
    let res = verify_contify_scc_cert(&before, &after, &cert, &interner);
    assert!(
        res.is_err(),
        "contify-scc verifier must reject unrelated pre-existing fused_func and uneliminated intra-SCC calls"
    );
    Ok(())
}

mod part2;
