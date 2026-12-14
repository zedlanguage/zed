//! Adversarial audit and coverage closure tests for `zed-verify` (Part B):
//! LIVE rich-node `RecFuseModuleHasher` (`Lambda`, `LoadParam`, `Return`,
//! `ParBool`, `ElseHandle`, `PortCall`, `ParFork`), `discharge` tuple-domain
//! edge cases, and `termination_zir_ineq` `Ge` + variable cancellation.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::discharge::{
    BinderDomain, DischargeConfig, DischargeRequest, ObligationBinder, discharge_obligation,
};
use zed_verify::proof_kernel::{BinOp, ProofExpr};
use zed_verify::rec_fuse_check::{RecFuseModuleHasher, compute_module_region_orders};
use zed_verify::termination::{
    build_guarded_linear_decrease_witness, verify_termination_cert_against_zir,
};
use zed_verify::{
    Grade, LoopWitnessKind, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, ForkMode, JoinMode, ModuleBuilder, ParBoolOp,
    ParForkEmitSpec, ParamSpec, PortOp, PrimOp, RegionKind, WorkQuantum, ZirType,
    alpha_hash_module, validate_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

#[test]
fn rec_fuse_module_hasher_covers_all_live_node_kinds() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let err_sym = interner.intern("err");
    let port_sym = interner.intern("io");
    let f_st = EdgeFact::typed(ZirType::State(port_sym));

    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_st.clone())],
        true,
        sp(),
    )?;
    b.set_entry(ef);

    // 1. LoadParam with AliasClass::Region
    let mut reg_fact = f_int();
    reg_fact.alias = AliasClass::Region(er);
    let (_, lp0) = b.emit_load_param(er, 0, reg_fact, sp())?;

    // 2. Lambda (LIVE: returned in region results)
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, lam) = b.emit_lambda(er, lb, 1, 1, &[], EdgeFact::unknown(), sp())?;

    // 3. ElseHandle with arm + default (LIVE: returned in region results)
    let (eh_body, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(eh_body, &[ebp[0]])?;
    let (eh_arm, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(err_sym))),
            ParamSpec::new(f_int()),
        ],
    )?;
    b.set_region_results(eh_arm, &[eap[1]])?;
    let (eh_def, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Unknown),
            ParamSpec::new(f_int()),
        ],
    )?;
    b.set_region_results(eh_def, &[edp[1]])?;
    let (_, eh_o) = b.emit_else_handle(
        er,
        eh_body,
        &[ElseArm {
            atom: err_sym,
            handler: eh_arm,
        }],
        Some(eh_def),
        &[lp0],
        &[f_int()],
        sp(),
    )?;

    // 4. PortCall + Return (LIVE)
    let (_, pc_o) =
        b.emit_port_call(er, port_sym, PortOp::Read, &[ep[1]], &[f_int(), f_st], sp())?;
    let _ = b.emit_return(er, &[lp0, lam, eh_o[0], pc_o[0], pc_o[1]], sp())?;
    b.set_region_results(er, &[lp0, lam, eh_o[0], pc_o[0], pc_o[1]])?;

    let m = b.finish();
    validate_module(&m)?;

    let expected = alpha_hash_module(&m, &interner)?;
    let orders = compute_module_region_orders(&m)?;
    let remap_idx = vec![None; m.nodes.len()];
    let kp_idx = vec![None; m.values.len()];
    let mut hasher =
        RecFuseModuleHasher::new(&m, &orders, &remap_idx, &kp_idx, expected, &interner)?;
    let updated = hasher.update_func(&m, &orders, &remap_idx, &kp_idx, ef, &interner)?;
    assert_eq!(updated, expected);
    Ok(())
}

#[test]
fn rec_fuse_module_hasher_exercises_par_bool_and_par_fork() -> Res {
    let mut interner = Interner::new();
    let main_sym = interner.intern("par_main");
    let mut b = ModuleBuilder::new();
    let (ef, er, _) = b.begin_function(main_sym, &[], true, sp())?;
    b.set_entry(ef);

    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt0) = b.emit_const(pb0, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(pb0, &[bt0])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt1) = b.emit_const(pb1, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(pb1, &[bt1])?;
    let (_, pbool) =
        b.emit_par_bool(er, ParBoolOp::And, false, &[], &[pb0, pb1], f_bool(), sp())?;

    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pfc0) = b.emit_const(pf0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(pf0, &[pfc0])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pfc1) = b.emit_const(pf1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    b.set_region_results(pf1, &[pfc1])?;
    let pf_brs = [pf0, pf1];
    let pf_facts = [f_int(), f_int()];
    let (_, pf_o) = b.emit_par_fork(
        er,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &pf_brs,
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &pf_facts,
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;
    b.set_region_results(er, &[pbool, pf_o[0], pf_o[1]])?;

    let m = b.finish();
    validate_module(&m)?;
    let expected = alpha_hash_module(&m, &interner)?;
    let orders = compute_module_region_orders(&m)?;
    let remap_idx = vec![None; m.nodes.len()];
    let kp_idx = vec![None; m.values.len()];
    let _hasher = RecFuseModuleHasher::new(&m, &orders, &remap_idx, &kp_idx, expected, &interner)?;
    Ok(())
}

#[test]
fn discharge_expr_util_tuple_int_and_empty_range_domains() {
    let mut interner = Interner::new();
    let t_sym = interner.intern("t");
    let cfg = DischargeConfig::default();
    let goal = ProofExpr::Binary {
        op: BinOp::Eq,
        lhs: Box::new(ProofExpr::int_lit(1)),
        rhs: Box::new(ProofExpr::int_lit(1)),
    };
    let req_int = DischargeRequest::soundness(
        "tuple_int",
        vec![ObligationBinder::new(
            t_sym,
            BinderDomain::Tuple(vec![BinderDomain::Int]),
        )],
        goal.clone(),
    );
    let _ = discharge_obligation(&req_int, &cfg);

    let req_empty = DischargeRequest::soundness(
        "tuple_empty",
        vec![ObligationBinder::new(
            t_sym,
            BinderDomain::Tuple(vec![BinderDomain::IntRange {
                lo: Int::from(5),
                hi: Int::from(1),
            }]),
        )],
        goal,
    );
    let _ = discharge_obligation(&req_empty, &cfg);
}

#[test]
fn termination_zir_ineq_ge_and_var_cancellation() -> Res {
    let mut interner = Interner::new();
    let f_sym = interner.intern("dec_ge");
    let mut b = ModuleBuilder::new();
    let (fid, r, p) = b.begin_function(f_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, zero_cancel) = b.emit_prim(tb, PrimOp::Sub, &[tp[0], tp[0]], f_int(), sp())?;
    let (_, next_x) = b.emit_prim(tb, PrimOp::Sub, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Ge, &[next_x, zero_cancel], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, next_x])?;
    let (_, t_out) = b.emit_theta(r, tb, &[p[0]], &[f_int()], sp())?;
    b.set_region_results(r, &t_out)?;
    let m = b.finish();
    validate_module(&m)?;

    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 91,
        members: vec![TerminationMemberSpec {
            name: "dec_ge".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::NumericVariant {
                initialized: true,
                not_shadowed: true,
                floor_bound: Int::from(0),
                witness: Box::new(build_guarded_linear_decrease_witness(
                    &Int::from(0),
                    &Int::from(1),
                    &Int::from(1),
                )),
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let report = verify_termination_cert_against_zir(&cert, &m, &interner)?;
    assert_eq!(report.grade, Grade::Proved);
    Ok(())
}
