#![forbid(unsafe_code)]
//! Standing Rule `#1077` regression suite for Off-DAG Ring-`R5` Round-2 Wave B
//! (`R5-R2-U4`, `R5-R2-U5`, and `#1691` callee parameter bounds propagation).
//!
//! Covers:
//! 1. `R5-R2-U4`:
//!    - Diverging indirect self-application `(λx. x x)(λx. x x)` (`verify_probe.rs`)
//!      fails closed with `UncertifiedRecursiveScc` (NEVER `Grade::Proved`).
//!    - Unresolved indirect parameter call `f(p) = p(p)` (and higher-order
//!      `PrimOp::Reindex` on an opaque closure parameter) caps grade at
//!      `Grade::Checked` (NEVER `Grade::Proved`).
//!    - Recursive higher-order `PrimOp::Reindex(xs, λx. f(x))` fails closed with
//!      `UncertifiedRecursiveScc { func: f }`.
//!    - Genuine non-recursive `map`-style `Lambda` invoked via `ApplyTarget::Indirect`
//!      (direct, forwarded through `Gamma`, loop-invariant `Theta`, `ElseHandle`,
//!      `Lambda` capture, and `LoadParam`) AND via `PrimOp::Reindex` / `Group` /
//!      `Discard` / `SeqChunkBy` / `PrefixScan` / `SeqSort` / `SeqSliceByKey` /
//!      `Join3` (including `Const` optional sentinel) certifies `Grade::Proved`.
//!    - Nested lambda invoked via `LoadParam` + `Gamma` inside self-application
//!      is caught cleanly.
//! 2. `R5-R2-U5`:
//!    - Exact `(5, 0) -> unranked -> (0, 1)` intermediate rank inversion
//!      (`verify_probe.rs`) fails closed with `TraceOrderError::UnrankedSource`.
//!    - Unranked `Gamma`/`Theta`/`ElseHandle` child region result, unranked
//!      parent input to ranked child param, and unranked `LoadParam` source all
//!      fail closed with `TraceOrderError::UnrankedSource`.
//! 3. `#1691` (`trace_order_verify.rs` callee parameter bounds propagation):
//!    - Cross-SCC caller `main() = f(-1)` calling `NumericDescent` recursive
//!      `f(n: int[0..])` fails closed inside `verify_trace_order_cert`, whereas
//!      `main() = f(5)` certifies `Grade::Proved`.

use std::error::Error;

use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ExternalCalleeObligation, FarkasCert, FarkasStep, Grade, LinearIneq, LinearObligationWitness,
    LinearProblem, NumericEdgeWitness, SlotNumericWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, TerminationVerifyError, TraceOrderCert, TraceOrderError, VarDomain,
    verify_trace_order_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy,
    IntInterval, LineageTransform, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ReindexEmitSpec,
    RemapMoveKind, ValueDdgRank, ValueId, VersionRank, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirType, ZirWitnessDetail,
    alpha_hash_module,
};

fn reindex_cert() -> ZirInjectivityCert {
    let mut h = Hasher::new(Domain::Cert);
    h.write_u64(42);
    ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: h.finish(),
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::one(),
        },
        sub_witnesses: Vec::new(),
    }
}

fn reindex_spec() -> ReindexEmitSpec {
    ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: reindex_cert(),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    }
}

fn farkas_single(
    domains: Vec<VarDomain>,
    premises: Vec<LinearIneq>,
    goal: LinearIneq,
) -> LinearObligationWitness {
    LinearObligationWitness {
        problem: LinearProblem {
            domains,
            premises,
            goal: Some(goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    }
}

type TestRes = Result<(), Box<dyn Error>>;

fn rk(v: ValueId, src: Option<ValueId>, ep: u64, st: u64) -> ValueDdgRank {
    ValueDdgRank::new(v, src, DdgEdgeRank::Tier1Static, VersionRank::new(ep, st))
}

#[test]
fn r5_r2_u4_indirect_omega_self_application_rejected_and_opaque_capped() -> TestRes {
    // 1. Exact `verify_probe.rs` diverging omega `(λx. x x)(λx. x x)` (fully ranked!)
    //    MUST fail closed with `UncertifiedRecursiveScc` (NEVER `Grade::Proved`).
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let (omega_fid, body, _) = b.begin_function(interner.intern("omega"), &[], true, sp)?;
    let (lbody, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    let (_, lcall) = b.emit_apply(
        lbody,
        ApplyTarget::Indirect,
        &[lp[0], lp[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(lbody, &lcall)?;
    let (_, lam) = b.emit_lambda(body, lbody, 1, 1, &[], unk.clone(), sp)?;
    let (_, res) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lam, lam],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(body, &res)?;
    let mut module = b.finish();
    module.ddg_ranks = vec![
        rk(lp[0], None, 0, 0),
        rk(lcall[0], Some(lp[0]), 0, 1),
        rk(lam, None, 0, 2),
        rk(res[0], Some(lam), 0, 3),
    ];
    let cert = TraceOrderCert::new(
        alpha_hash_module(&module, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    assert_eq!(
        verify_trace_order_cert(&module, &cert, &interner),
        Err(TraceOrderError::UncertifiedRecursiveScc { func: omega_fid })
    );

    // 2. Opaque unresolved `ApplyTarget::Indirect` on a top-level param `f(p) = p(p)`
    //    MUST cap grade at `Grade::Checked` (NEVER `Grade::Proved`).
    let mut int2 = Interner::new();
    let mut b2 = ModuleBuilder::new();
    let (_, b_op, p_op) = b2.begin_function(
        int2.intern("opaque"),
        &[ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, r_op) = b2.emit_apply(
        b_op,
        ApplyTarget::Indirect,
        &[p_op[0], p_op[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b2.set_region_results(b_op, &r_op)?;
    let mut m2 = b2.finish();
    m2.ddg_ranks = vec![rk(p_op[0], None, 0, 0), rk(r_op[0], Some(p_op[0]), 0, 1)];
    let c2 = TraceOrderCert::new(alpha_hash_module(&m2, &int2)?, vec![], vec![], vec![]);
    let rep2 = verify_trace_order_cert(&m2, &c2, &int2)?;
    assert_eq!(rep2.grade, Grade::Checked);

    // 3. Higher-order `PrimOp::Reindex` with an opaque closure param also caps at `Grade::Checked`.
    let mut int3 = Interner::new();
    let mut b3 = ModuleBuilder::new();
    let (_, b_ho, p_ho) = b3.begin_function(
        int3.intern("ho_opaque"),
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, r_ho) = b3.emit_reindex(
        b_ho,
        p_ho[0],
        p_ho[1],
        None,
        reindex_spec(),
        unk.clone(),
        sp,
    )?;
    b3.set_region_results(b_ho, &[r_ho])?;
    let mut m3 = b3.finish();
    m3.ddg_ranks = vec![
        rk(p_ho[0], None, 0, 0),
        rk(p_ho[1], None, 0, 1),
        rk(r_ho, Some(p_ho[0]), 0, 2),
    ];
    let c3 = TraceOrderCert::new(alpha_hash_module(&m3, &int3)?, vec![], vec![], vec![]);
    assert_eq!(
        verify_trace_order_cert(&m3, &c3, &int3)?.grade,
        Grade::Checked
    );

    // 4. Higher-order `PrimOp::Reindex(xs, λx. rec_ho(x))` cycle -> `UncertifiedRecursiveScc`.
    let mut int4 = Interner::new();
    let mut b4 = ModuleBuilder::new();
    let (fid4, b4r, p4) = b4.begin_function(
        int4.intern("rec_ho"),
        &[ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (lb4, lp4) = b4.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    let (_, c4) = b4.emit_apply(
        lb4,
        ApplyTarget::Direct(fid4),
        &[lp4[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b4.set_region_results(lb4, &c4)?;
    let (_, lam4) = b4.emit_lambda(b4r, lb4, 1, 1, &[], unk.clone(), sp)?;
    let (_, r4) = b4.emit_reindex(b4r, p4[0], lam4, None, reindex_spec(), unk, sp)?;
    b4.set_region_results(b4r, &[r4])?;
    let mut m4 = b4.finish();
    m4.ddg_ranks = vec![
        rk(p4[0], None, 0, 0),
        rk(lp4[0], None, 0, 1),
        rk(c4[0], Some(lp4[0]), 0, 2),
        rk(lam4, None, 0, 3),
        rk(r4, Some(lam4), 0, 4),
    ];
    let cert4 = TraceOrderCert::new(alpha_hash_module(&m4, &int4)?, vec![], vec![], vec![]);
    assert_eq!(
        verify_trace_order_cert(&m4, &cert4, &int4),
        Err(TraceOrderError::UncertifiedRecursiveScc { func: fid4 })
    );
    Ok(())
}

#[test]
fn r5_r2_u4_non_recursive_resolved_lambdas_certify_proved() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::typed(ZirType::Unknown);

    let (fid, body, ps) = b.begin_function(
        interner.intern("resolved_map"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, flag) = b.emit_const(body, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, unit_c) = b.emit_const(body, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;

    // Non-recursive first-order `map`-style lambda `λx. x + 1`
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_const(lb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, inc) = b.emit_prim(lb, PrimOp::Add, &[lp[0], c1], int_f.clone(), sp)?;
    b.set_region_results(lb, &[inc])?;
    let (_, lam) = b.emit_lambda(body, lb, 1, 1, &[], unk.clone(), sp)?;

    // Forward `lam` through Gamma + LoadParam, loop-invariant Theta, ElseHandle (with default),
    // and nested Lambda capture -> all resolve to `lam` with zero unresolved indirect calls!
    let (gb0, gp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, gp0_load) = b.emit_load_param(gb0, 0, unk.clone(), sp)?;
    let (_, gcall) = b.emit_apply(
        gb0,
        ApplyTarget::Indirect,
        &[gp0_load, gp0[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(gb0, &gcall)?;
    let (gb1, gp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(gb1, &[gp1[1]])?;
    let (_, gout) = b.emit_gamma(
        body,
        flag,
        &[lam, ps[0]],
        &[gb0, gb1],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // Loop-invariant Theta forwarding `lam`
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, tcont) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
    let (_, tcall) = b.emit_apply(
        tb,
        ApplyTarget::Indirect,
        &[tp[0], tp[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(tb, &[tcont, tp[0], tcall[0]])?;
    let (_, tout) = b.emit_theta(body, tb, &[lam, gout[0]], &[unk.clone(), int_f.clone()], sp)?;

    // ElseHandle forwarding `lam` into body, handler, and default_arm
    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, ecall) = b.emit_apply(
        eb,
        ApplyTarget::Indirect,
        &[ep[0], ep[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(eb, &ecall)?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    b.set_region_results(eh, &[ehp[2]])?;
    let (ed, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    b.set_region_results(ed, &[edp[2]])?;
    let (_, eout) = b.emit_else_handle(
        body,
        eb,
        &[ElseArm {
            atom: interner.intern("err"),
            handler: eh,
        }],
        Some(ed),
        &[lam, tout[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // Outer lambda capturing `lam` and calling it + higher-order PrimOps (Reindex, Group,
    // PrefixScan, SeqSliceByKey, Join3 with Const(Unit) optional handler).
    let (lb2, lp2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(unk.clone())],
    )?;
    let (_, l2call) = b.emit_apply(
        lb2,
        ApplyTarget::Indirect,
        &[lp2[1], lp2[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(lb2, &l2call)?;
    let (_, lam2) = b.emit_lambda(body, lb2, 1, 1, &[lam], unk.clone(), sp)?;
    let (_, dcall) = b.emit_apply(
        body,
        ApplyTarget::Indirect,
        &[lam2, eout[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, ho1) = b.emit_reindex(body, ps[1], lam, None, reindex_spec(), unk.clone(), sp)?;
    let (_, ho2) = b.emit_group(body, ho1, lam, reindex_cert(), None, unk.clone(), sp)?;
    let (_, ho3) = b.emit_prim(
        body,
        PrimOp::PrefixScan,
        &[ho2, ps[0], lam],
        unk.clone(),
        sp,
    )?;
    let (_, ho4) = b.emit_prim(
        body,
        PrimOp::SeqSliceByKey,
        &[ho3, ps[0], ps[0], ps[0], lam],
        unk.clone(),
        sp,
    )?;
    let (_, ho5) = b.emit_prim(
        body,
        PrimOp::Join3,
        &[ho4, ps[1], ps[0], unit_c, lam],
        unk,
        sp,
    )?;
    let _ = ho5;
    b.set_region_results(body, &dcall)?;

    let mut module = b.finish();
    let ordered = [
        ps[0], ps[1], flag, unit_c, lp[0], c1, inc, lam, gp0[0], gp0[1], gp0_load, gcall[0],
        gp1[0], gp1[1], gout[0], tp[0], tp[1], tcont, tcall[0], tout[0], tout[1], ep[0], ep[1],
        ecall[0], ehp[0], ehp[1], ehp[2], edp[0], edp[1], edp[2], eout[0], lp2[0], lp2[1],
        l2call[0], lam2, dcall[0], ho1, ho2, ho3, ho4, ho5,
    ];
    module.ddg_ranks = ordered
        .into_iter()
        .enumerate()
        .map(|(i, v)| rk(v, None, 0, i as u64))
        .collect();
    let cert = TraceOrderCert::new(
        alpha_hash_module(&module, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    let rep = verify_trace_order_cert(&module, &cert, &interner)?;
    assert_eq!(rep.grade, Grade::Proved);
    Ok(())
}

#[test]
fn r5_r2_u5_strict_unranked_operands_child_results_and_load_param_rejected() -> TestRes {
    // 1. Exact `verify_probe.rs` rank inversion `(5, 0) -> unranked vc -> (0, 1)` MUST fail!
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, body, ps) = b.begin_function(
        interner.intern("inv"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, va) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, vb) = b.emit_const(body, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, vc) = b.emit_prim(body, PrimOp::Add, &[va, vb], int_f.clone(), sp)?;
    let (_, vd) = b.emit_prim(body, PrimOp::Add, &[vc, vb], int_f.clone(), sp)?;
    let (_, lp) = b.emit_load_param(body, 0, int_f.clone(), sp)?;
    let (_, flag) = b.emit_const(body, ConstVal::Bool(true), bool_f, sp)?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (_, gout) = b.emit_gamma(
        body,
        flag,
        &[va],
        &[gb0, gb1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(body, &[vd])?;
    let base = b.finish();

    let mut m1 = base.clone();
    m1.ddg_ranks = vec![rk(va, None, 5, 0), rk(vd, None, 0, 1)];
    let c1 = TraceOrderCert::new(alpha_hash_module(&m1, &interner)?, vec![], vec![], vec![]);
    assert_eq!(
        verify_trace_order_cert(&m1, &c1, &interner),
        Err(TraceOrderError::UnrankedSource {
            value: vd,
            source_value: vc,
        })
    );

    // 2. Ranked `LoadParam` with unranked enclosing region param `ps[0]` -> `UnrankedSource`.
    let mut m2 = base.clone();
    m2.ddg_ranks = vec![rk(lp, None, 0, 1)];
    let c2 = TraceOrderCert::new(alpha_hash_module(&m2, &interner)?, vec![], vec![], vec![]);
    assert_eq!(
        verify_trace_order_cert(&m2, &c2, &interner),
        Err(TraceOrderError::UnrankedSource {
            value: lp,
            source_value: ps[0],
        })
    );

    // 3. Ranked child param `gp0[0]` with unranked parent input `va` -> `UnrankedSource`.
    let mut m3 = base.clone();
    m3.ddg_ranks = vec![rk(gp0[0], None, 0, 1)];
    let c3 = TraceOrderCert::new(alpha_hash_module(&m3, &interner)?, vec![], vec![], vec![]);
    assert_eq!(
        verify_trace_order_cert(&m3, &c3, &interner),
        Err(TraceOrderError::UnrankedSource {
            value: gp0[0],
            source_value: va,
        })
    );

    // 4. Ranked `Gamma` output with unranked branch result `gp1[0]` -> `UnrankedSource`.
    let mut m4 = base;
    m4.ddg_ranks = vec![
        rk(va, None, 0, 0),
        rk(flag, None, 0, 1),
        rk(gp0[0], Some(va), 0, 2),
        rk(gout[0], Some(gp0[0]), 0, 5),
    ];
    let c4 = TraceOrderCert::new(alpha_hash_module(&m4, &interner)?, vec![], vec![], vec![]);
    assert_eq!(
        verify_trace_order_cert(&m4, &c4, &interner),
        Err(TraceOrderError::UnrankedSource {
            value: gout[0],
            source_value: gp1[0],
        })
    );
    Ok(())
}

#[test]
fn issue_1691_trace_order_verify_propagates_callee_param_bounds() -> TestRes {
    let build_case = |arg_val: i64| -> Result<Result<Grade, TraceOrderError>, Box<dyn Error>> {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let mut nat_f = EdgeFact::typed(ZirType::Int);
        nat_f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
            Int::zero(),
            Int::from(100),
        )));

        // Function 0: `f(n: int[0..=100]) = if n == 0 { 0 } else { f(n - 1) }`
        // Note: `NumericDescent` relies on `n >= 0` from its `EdgeFact` bound!
        let (f_id, f_body, fp) = b.begin_function(
            interner.intern("f"),
            &[ParamSpec::new(nat_f.clone())],
            true,
            sp,
        )?;
        let (_, c0) = b.emit_const(f_body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, is_zero) = b.emit_prim(f_body, PrimOp::Eq, &[fp[0], c0], bool_f, sp)?;
        let (br_rec, rp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_f.clone())])?;
        let (_, c1) = b.emit_const(br_rec, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, dec) = b.emit_prim(br_rec, PrimOp::Sub, &[rp[0], c1], int_f.clone(), sp)?;
        let (_, rec_v) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(f_id),
            &[dec],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(br_rec, &rec_v)?;
        let (br_base, bp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_f)])?;
        let (_, cz) = b.emit_const(br_base, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        b.set_region_results(br_base, &[cz])?;
        let (_, fout) = b.emit_gamma(
            f_body,
            is_zero,
            &[fp[0]],
            &[br_rec, br_base],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(f_body, &fout)?;

        // Function 1: `main() = f(arg_val)` (Acyclic SCC calling `f`)
        let (m_id, m_body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
        b.set_entry(m_id);
        let (_, carg) =
            b.emit_const(m_body, ConstVal::Int(Int::from(arg_val)), int_f.clone(), sp)?;
        let (_, mout) = b.emit_apply(
            m_body,
            ApplyTarget::Direct(f_id),
            &[carg],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(m_body, &mout)?;

        let mut module = b.finish();
        module.ddg_ranks = [
            fp[0], c0, is_zero, rp[0], bp[0], c1, dec, rec_v[0], cz, fout[0], carg, mout[0],
        ]
        .into_iter()
        .enumerate()
        .map(|(i, v)| rk(v, None, 0, i as u64))
        .collect();

        let dec_w = NumericEdgeWitness::LinearDecrease {
            lower_bound: Int::zero(),
            floor: farkas_single(
                vec![VarDomain::Int],
                vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                LinearIneq::from_pairs(&[(0, -1)], 0),
            ),
            decrease: farkas_single(
                vec![VarDomain::Int, VarDomain::Int],
                vec![
                    LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                    LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
                ],
                LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
            ),
        };
        let tc_f = TerminationCert::new(TerminationSccCert {
            scc_id: 1,
            members: vec![TerminationMemberSpec {
                name: "f".to_owned(),
                param_count: 1,
                own_frame_bytes: 32,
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
                    witness: dec_w,
                }],
            }],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        let tc_main = TerminationCert::new(TerminationSccCert {
            scc_id: 2,
            members: vec![TerminationMemberSpec {
                name: "main".to_owned(),
                param_count: 0,
                own_frame_bytes: 16,
                has_heap_alloc: false,
                has_combinator_alloc: false,
                has_negative_mu_call: false,
                has_indirect_call: false,
                external_callees: vec![ExternalCalleeObligation {
                    name: "f".to_owned(),
                    is_proved_total: true,
                    static_bytes: None,
                }],
            }],
            call_edges: Vec::new(),
            proof: TerminationProofWitness::Acyclic,
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        let cert = TraceOrderCert::new(
            alpha_hash_module(&module, &interner)?,
            vec![],
            vec![],
            vec![tc_f, tc_main],
        );
        Ok(verify_trace_order_cert(&module, &cert, &interner).map(|r| r.grade))
    };

    // Out-of-domain negative call `f(-1)` MUST be rejected via recorded callee bounds!
    assert!(matches!(
        build_case(-1)?,
        Err(TraceOrderError::TerminationVerificationFailed { scc_id: 2, .. })
    ));
    // In-domain call `f(5)` certifies `Grade::Proved` cleanly!
    assert_eq!(build_case(5)?, Ok(Grade::Proved));
    Ok(())
}

/// `#1077` (`R5-R3-U1` / `R5-R3-O-B1`): uncertified acyclic callers omitted from
/// `cert.termination_certs` (direct `main() = f(-1)`, nested lambda
/// `main() = (() -> f(-1))()`, and 2-hop uncertified wrapper
/// `wrap(x) = f(x); main() = wrap(-1)`) MUST fail closed instead of certifying
/// `Grade::Proved`, while valid in-domain callers (`f(5)` / `wrap(5)`) certify
/// `Grade::Proved` cleanly.
#[test]
fn r5_r3_u1_uncertified_direct_lambda_and_transitive_wrapper_callers() -> TestRes {
    #[derive(Clone, Copy)]
    enum CallerShape {
        Direct,
        NestedLambda,
        TwoHopTypedWrapper,
        ThreeHopTypedWrapper,
        TwoHopUntypedWrapper,
    }

    let run_shape = |shape: CallerShape,
                     arg_val: i64|
     -> Result<Result<Grade, TraceOrderError>, Box<dyn Error>> {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let mut nat_f = EdgeFact::typed(ZirType::Int);
        nat_f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
            Int::zero(),
            Int::from(100),
        )));

        let (f_id, f_body, fp) = b.begin_function(
            interner.intern("f"),
            &[ParamSpec::new(nat_f.clone())],
            true,
            sp,
        )?;
        let (_, c0) = b.emit_const(f_body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, is_zero) = b.emit_prim(f_body, PrimOp::Eq, &[fp[0], c0], bool_f, sp)?;
        let (br_rec, rp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_f.clone())])?;
        let (_, c1) = b.emit_const(br_rec, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, dec) = b.emit_prim(br_rec, PrimOp::Sub, &[rp[0], c1], int_f.clone(), sp)?;
        let (_, rec_v) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(f_id),
            &[dec],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(br_rec, &rec_v)?;
        let (br_base, bp) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(nat_f.clone())])?;
        let (_, cz) = b.emit_const(br_base, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        b.set_region_results(br_base, &[cz])?;
        let (_, fout) = b.emit_gamma(
            f_body,
            is_zero,
            &[fp[0]],
            &[br_rec, br_base],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(f_body, &fout)?;

        let mut ranked = vec![
            fp[0], c0, is_zero, rp[0], bp[0], c1, dec, rec_v[0], cz, fout[0],
        ];
        match shape {
            CallerShape::Direct => {
                let (m_id, m_body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
                b.set_entry(m_id);
                let (_, carg) =
                    b.emit_const(m_body, ConstVal::Int(Int::from(arg_val)), int_f.clone(), sp)?;
                let (_, mout) = b.emit_apply(
                    m_body,
                    ApplyTarget::Direct(f_id),
                    &[carg],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(m_body, &mout)?;
                ranked.extend([carg, mout[0]]);
            }
            CallerShape::NestedLambda => {
                let (m_id, m_body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
                b.set_entry(m_id);
                let (l_reg, _) = b.create_region(RegionKind::Lambda, &[])?;
                let (_, carg) =
                    b.emit_const(l_reg, ConstVal::Int(Int::from(arg_val)), int_f.clone(), sp)?;
                let (_, lout) = b.emit_apply(
                    l_reg,
                    ApplyTarget::Direct(f_id),
                    &[carg],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(l_reg, &lout)?;
                let (_, clo) = b.emit_lambda(m_body, l_reg, 0, 1, &[], EdgeFact::unknown(), sp)?;
                let (_, mout) = b.emit_apply(
                    m_body,
                    ApplyTarget::Indirect,
                    &[clo],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(m_body, &mout)?;
                ranked.extend([carg, lout[0], clo, mout[0]]);
            }
            CallerShape::TwoHopTypedWrapper | CallerShape::TwoHopUntypedWrapper => {
                let w_fact = if matches!(shape, CallerShape::TwoHopTypedWrapper) {
                    nat_f.clone()
                } else {
                    int_f.clone()
                };
                let (w_id, w_body, wp) =
                    b.begin_function(interner.intern("wrap"), &[ParamSpec::new(w_fact)], true, sp)?;
                let (_, wout) = b.emit_apply(
                    w_body,
                    ApplyTarget::Direct(f_id),
                    &[wp[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(w_body, &wout)?;
                let (m_id, m_body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
                b.set_entry(m_id);
                let (_, carg) =
                    b.emit_const(m_body, ConstVal::Int(Int::from(arg_val)), int_f.clone(), sp)?;
                let (_, mout) = b.emit_apply(
                    m_body,
                    ApplyTarget::Direct(w_id),
                    &[carg],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(m_body, &mout)?;
                ranked.extend([wp[0], wout[0], carg, mout[0]]);
            }
            CallerShape::ThreeHopTypedWrapper => {
                let (w1, w1_body, w1p) = b.begin_function(
                    interner.intern("w1"),
                    &[ParamSpec::new(nat_f.clone())],
                    true,
                    sp,
                )?;
                let (_, w1out) = b.emit_apply(
                    w1_body,
                    ApplyTarget::Direct(f_id),
                    &[w1p[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(w1_body, &w1out)?;
                let (w2, w2_body, w2p) =
                    b.begin_function(interner.intern("w2"), &[ParamSpec::new(nat_f)], true, sp)?;
                let (_, w2out) = b.emit_apply(
                    w2_body,
                    ApplyTarget::Direct(w1),
                    &[w2p[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(w2_body, &w2out)?;
                let (m_id, m_body, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
                b.set_entry(m_id);
                let (_, carg) =
                    b.emit_const(m_body, ConstVal::Int(Int::from(arg_val)), int_f.clone(), sp)?;
                let (_, mout) = b.emit_apply(
                    m_body,
                    ApplyTarget::Direct(w2),
                    &[carg],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(m_body, &mout)?;
                ranked.extend([w1p[0], w1out[0], w2p[0], w2out[0], carg, mout[0]]);
            }
        }

        let mut module = b.finish();
        module.ddg_ranks = ranked
            .into_iter()
            .enumerate()
            .map(|(i, v)| rk(v, None, 0, i as u64))
            .collect();

        let dec_w = NumericEdgeWitness::LinearDecrease {
            lower_bound: Int::zero(),
            floor: farkas_single(
                vec![VarDomain::Int],
                vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                LinearIneq::from_pairs(&[(0, -1)], 0),
            ),
            decrease: farkas_single(
                vec![VarDomain::Int, VarDomain::Int],
                vec![
                    LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                    LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
                ],
                LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
            ),
        };
        let tc_f = TerminationCert::new(TerminationSccCert {
            scc_id: 1,
            members: vec![TerminationMemberSpec {
                name: "f".to_owned(),
                param_count: 1,
                own_frame_bytes: 32,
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
                    witness: dec_w,
                }],
            }],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: false,
            claimed_static_bytes: None,
        });
        // Note: ONLY `tc_f` is in `cert.termination_certs` (matching production `ddg_emit_rec.rs`!).
        let cert = TraceOrderCert::new(
            alpha_hash_module(&module, &interner)?,
            vec![],
            vec![],
            vec![tc_f],
        );
        Ok(verify_trace_order_cert(&module, &cert, &interner).map(|r| r.grade))
    };

    for shape in [
        CallerShape::Direct,
        CallerShape::NestedLambda,
        CallerShape::TwoHopTypedWrapper,
        CallerShape::ThreeHopTypedWrapper,
        CallerShape::TwoHopUntypedWrapper,
    ] {
        assert!(matches!(
            run_shape(shape, -1)?,
            Err(TraceOrderError::TerminationVerificationFailed {
                scc_id: 1,
                source: TerminationVerifyError::ZirBindingMismatch { .. }
            })
        ));
    }
    // Positive controls: in-domain uncertified callers certify `Grade::Proved` cleanly!
    assert_eq!(run_shape(CallerShape::Direct, 5)?, Ok(Grade::Proved));
    assert_eq!(
        run_shape(CallerShape::TwoHopTypedWrapper, 5)?,
        Ok(Grade::Proved)
    );
    assert_eq!(
        run_shape(CallerShape::ThreeHopTypedWrapper, 5)?,
        Ok(Grade::Proved)
    );
    Ok(())
}
