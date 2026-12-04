//! Targeted linear-resource soundness regressions for `validate_must_consume`
//! covering `ElseHandle` fault-edge leaks, `Gamma`/`ElseHandle` consumed-vs-returned
//! separation and result-slot agreement, `Theta` loop-carried token invariants,
//! and `Apply` `NodeKind::Return` / truncated-output checks (`R5-01a/port-types`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::validate::{ConsumeViolationKind, MustConsumeSpec, validate_must_consume};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;
type Stubs = (FuncId, FuncId, FuncId);

struct Kit {
    interner: Interner,
    txn_tag: SymId,
    commit_sym: SymId,
    rollback_sym: SymId,
    err_tag: SymId,
}

impl Kit {
    fn new() -> Self {
        let mut interner = Interner::new();
        let txn_tag = interner.intern("StoreTxn");
        let commit_sym = interner.intern("commit");
        let rollback_sym = interner.intern("rollback");
        let err_tag = interner.intern("ioError");
        Self {
            interner,
            txn_tag,
            commit_sym,
            rollback_sym,
            err_tag,
        }
    }

    fn spec(&self) -> MustConsumeSpec {
        MustConsumeSpec {
            resource_tag: self.txn_tag,
            consumers: vec![self.commit_sym, self.rollback_sym],
            else_msg: "call commit(tx) or rollback(tx)".to_owned(),
            on_abort: Some(self.rollback_sym),
        }
    }

    fn txn_fact(&self) -> EdgeFact {
        EdgeFact::typed(ZirType::State(self.txn_tag))
    }

    fn add_stubs(&mut self, b: &mut ModuleBuilder) -> Result<Stubs, Box<dyn Error>> {
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let txn_f = self.txn_fact();
        // Zero-arg producer minting a fresh `StoreTxn` token (models `beginTxn()`).
        let (f_begin, r_begin, _) = b.begin_function(
            self.interner.intern("beginTxn"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (_, fresh) = b.emit_const(r_begin, ConstVal::Int(Int::from(7)), txn_f.clone(), sp)?;
        b.set_region_results(r_begin, &[fresh])?;

        let (f_commit, r_commit, _) =
            b.begin_function(self.commit_sym, &[ParamSpec::new(txn_f.clone())], false, sp)?;
        let (_, c1) = b.emit_const(r_commit, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        b.set_region_results(r_commit, &[c1])?;

        let (f_rollback, r_rb, _) =
            b.begin_function(self.rollback_sym, &[ParamSpec::new(txn_f)], false, sp)?;
        let (_, c0) = b.emit_const(r_rb, ConstVal::Int(Int::from(0)), int_f, sp)?;
        b.set_region_results(r_rb, &[c0])?;
        Ok((f_begin, f_commit, f_rollback))
    }
}

#[test]
fn else_handle_early_error_leak_and_conflation_rejected() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. ElseHandle body consumes outer `tx` while handler ignores `tx` -> BranchConsumptionMismatch.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, bo) = b.emit_apply(
            eb,
            ApplyTarget::Direct(f_commit),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(eb, &[bo[0]])?;
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        let (_, h0) = b.emit_const(eh, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        b.set_region_results(eh, &[h0])?;
        let (_, res) = b.emit_else_handle(
            r_main,
            eb,
            &[ElseArm {
                atom: kit.err_tag,
                handler: eh,
            }],
            None,
            &[],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[res[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("body consume + ignored handler must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
        );
    }

    // 2b. ElseHandle body returns `tx`, handler rolls back `tx` & returns `Int(0)`, outer commits `out0`.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, f_rollback) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        b.set_region_results(eb, &[ps[0]])?;
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        let (_, rb) = b.emit_apply(
            eh,
            ApplyTarget::Direct(f_rollback),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(eh, &[rb[0]])?;
        let (_, out) = b.emit_else_handle(
            r_main,
            eb,
            &[ElseArm {
                atom: kit.err_tag,
                handler: eh,
            }],
            None,
            &[],
            &[EdgeFact::unknown()],
            sp,
        )?;
        let (_, fin) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[out[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[fin[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("body return vs handler consume must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
        );
    }

    // 2c-else. Locally minted `tx0` returned by ElseHandle body while handler returns `Unknown` dummy.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (f_begin, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, tx0) = b.emit_apply(
            eb,
            ApplyTarget::Direct(f_begin),
            &[ps[0]],
            &[kit.txn_fact()],
            sp,
        )?;
        b.set_region_results(eb, &[tx0[0]])?;
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        let (_, dummy) = b.emit_const(eh, ConstVal::Int(Int::from(0)), EdgeFact::unknown(), sp)?;
        b.set_region_results(eh, &[dummy])?;
        let (_, out) = b.emit_else_handle(
            r_main,
            eb,
            &[ElseArm {
                atom: kit.err_tag,
                handler: eh,
            }],
            None,
            &[],
            &[EdgeFact::unknown()],
            sp,
        )?;
        let (_, fin) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[out[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[fin[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("locally minted token in body only must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
        );
    }

    // 2d-else. ElseHandle body returns `Int(0)` while handler returns outer `tx` -> rejected.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, z) = b.emit_const(eb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        b.set_region_results(eb, &[z])?;
        let (eh, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        b.set_region_results(eh, &[ps[0]])?;
        let (_, out) = b.emit_else_handle(
            r_main,
            eb,
            &[ElseArm {
                atom: kit.err_tag,
                handler: eh,
            }],
            None,
            &[],
            &[EdgeFact::unknown()],
            sp,
        )?;
        let (_, fin) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[out[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[fin[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("handler returning outer tx while body ignores it must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
        );
    }
    Ok(())
}

#[test]
fn gamma_conflation_locally_minted_slot_mismatch_and_empty_inputs() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 2a. Gamma branch0 commits `tx` & returns `Int(0)`, branch1 returns `tx`, outer commits `out0`.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(kit.txn_fact()),
            ],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (b0, p0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(kit.txn_fact())])?;
        let (_, c0) = b.emit_apply(
            b0,
            ApplyTarget::Direct(f_commit),
            &[p0[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(b0, &[c0[0]])?;
        let (b1, p1) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(kit.txn_fact())])?;
        b.set_region_results(b1, &[p1[0]])?;
        let (_, gout) = b.emit_gamma(
            r_main,
            ps[0],
            &[ps[1]],
            &[b0, b1],
            &[EdgeFact::unknown()],
            sp,
        )?;
        let (_, fin) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[gout[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[fin[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("gamma consume-vs-return conflation must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
        );
    }

    // 2c-gamma. Branch0 mints `tx0` & returns `[tx0]`, branch1 returns `[Unknown(0)]` -> rejected.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (f_begin, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, tx0) = b.emit_apply(
            b0,
            ApplyTarget::Direct(f_begin),
            &[ps[1]],
            &[kit.txn_fact()],
            sp,
        )?;
        b.set_region_results(b0, &[tx0[0]])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, unk) = b.emit_const(b1, ConstVal::Int(Int::from(0)), EdgeFact::unknown(), sp)?;
        b.set_region_results(b1, &[unk])?;
        let (_, gout) = b.emit_gamma(r_main, ps[0], &[], &[b0, b1], &[EdgeFact::unknown()], sp)?;
        let (_, fin) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[gout[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[fin[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("locally minted token in one gamma branch must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
        );
    }

    // Valid Gamma: BOTH branches locally mint a fresh token and return it, outer commits `gout[0]`.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (f_begin, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(bool_f), ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, t0) = b.emit_apply(
            b0,
            ApplyTarget::Direct(f_begin),
            &[ps[1]],
            &[kit.txn_fact()],
            sp,
        )?;
        b.set_region_results(b0, &[t0[0]])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, t1) = b.emit_apply(
            b1,
            ApplyTarget::Direct(f_begin),
            &[ps[1]],
            &[kit.txn_fact()],
            sp,
        )?;
        b.set_region_results(b1, &[t1[0]])?;
        let (_, gout) = b.emit_gamma(r_main, ps[0], &[], &[b0, b1], &[EdgeFact::unknown()], sp)?;
        let (_, fin) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[gout[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[fin[0]])?;
        assert_eq!(validate_must_consume(&b.finish(), &[kit.spec()]), Ok(()));
    }
    Ok(())
}

#[test]
fn theta_loop_carried_token_invariants_reject_drop_and_accept_fresh_replacement() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 3a. Theta consumes loop-carried `tx` and returns `[cont, Int(0)]` AND `[cont, Unknown(0)]`.
    for dummy_fact in [int_f.clone(), EdgeFact::unknown()] {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(kit.txn_fact())])?;
        let (_, cond) = b.emit_const(tb, ConstVal::Bool(true), bool_f.clone(), sp)?;
        let (_, _) = b.emit_apply(
            tb,
            ApplyTarget::Direct(f_commit),
            &[tp[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, dummy) = b.emit_const(tb, ConstVal::Int(Int::from(0)), dummy_fact, sp)?;
        b.set_region_results(tb, &[cond, dummy])?;
        let (_, th_out) = b.emit_theta(r_main, tb, &[ps[0]], &[EdgeFact::unknown()], sp)?;
        b.set_region_results(r_main, &[th_out[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("theta consume without fresh loop-back token must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::LeakedInLoop)
        );
    }

    // 3b. Valid Theta: consumes `p0`, mints fresh `tx2`, returns `[cont, tx2]`, outer commits `out0`.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (f_begin, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(kit.txn_fact())])?;
        let (_, cond) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
        let (_, _) = b.emit_apply(
            tb,
            ApplyTarget::Direct(f_commit),
            &[tp[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, fresh) = b.emit_apply(
            tb,
            ApplyTarget::Direct(f_begin),
            &[ps[1]],
            &[kit.txn_fact()],
            sp,
        )?;
        b.set_region_results(tb, &[cond, fresh[0]])?;
        let (_, th_out) = b.emit_theta(r_main, tb, &[ps[0]], &[EdgeFact::unknown()], sp)?;
        let (_, fin) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[th_out[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[fin[0]])?;
        assert_eq!(validate_must_consume(&b.finish(), &[kit.spec()]), Ok(()));
    }

    // 3c. Theta mints `tx0` into a non-linear loop-carried slot (`fwd = [Int]`) -> LeakedInLoop.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (f_begin, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (tb, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
        let (_, cond) = b.emit_const(tb, ConstVal::Bool(true), bool_f, sp)?;
        let (_, fresh) = b.emit_apply(
            tb,
            ApplyTarget::Direct(f_begin),
            &[ps[0]],
            &[kit.txn_fact()],
            sp,
        )?;
        b.set_region_results(tb, &[cond, fresh[0]])?;
        let (_, th_out) = b.emit_theta(r_main, tb, &[ps[0]], &[EdgeFact::unknown()], sp)?;
        let (_, fin) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[th_out[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[fin[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("minting linear token into non-linear loop slot must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::LeakedInLoop)
        );
    }
    Ok(())
}

#[test]
fn apply_return_node_and_truncated_outputs_enforced() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 4a-1. Callee returns `p0` via `NodeKind::Return(p0)` while `creg.results = [Int(0)]` -> rejected.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (_, _, _) = kit.add_stubs(&mut b)?;
        let (f_id, r_id, p_id) = b.begin_function(
            kit.interner.intern("bad_id"),
            &[ParamSpec::new(kit.txn_fact())],
            false,
            sp,
        )?;
        b.emit_return(r_id, &[p_id[0]], sp)?;
        let (_, z) = b.emit_const(r_id, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        b.set_region_results(r_id, &[z])?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (_, res) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_id),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[res[0]])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("Return(p0) disagreeing with reg.results=[Int(0)] must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
        );
    }

    // 4a-2. Valid callee returning `p0`, but caller's `Apply` truncates `outs = &[]` -> UnconsumedAtExit.
    {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (_, _, _) = kit.add_stubs(&mut b)?;
        let (f_id, r_id, p_id) = b.begin_function(
            kit.interner.intern("id_tx"),
            &[ParamSpec::new(kit.txn_fact())],
            false,
            sp,
        )?;
        b.set_region_results(r_id, &[p_id[0]])?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (_, _) = b.emit_apply(r_main, ApplyTarget::Direct(f_id), &[ps[0]], &[], sp)?;
        let (_, z) = b.emit_const(r_main, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        b.set_region_results(r_main, &[z])?;
        let errs = validate_must_consume(&b.finish(), &[kit.spec()])
            .expect_err("truncated Apply outputs must not silently drop returned token");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
        );
    }

    // 4b. Valid `NodeKind::Return(p0)` (empty `creg.results`) with matching `Apply` output committed by caller -> Ok(()).
    //     And dropping that same `Apply` output without committing -> Err(UnconsumedAtExit).
    for caller_commits in [true, false] {
        let mut kit = Kit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_stubs(&mut b)?;
        let (f_id, r_id, p_id) = b.begin_function(
            kit.interner.intern("ret_id"),
            &[ParamSpec::new(kit.txn_fact())],
            false,
            sp,
        )?;
        b.emit_return(r_id, &[p_id[0]], sp)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (_, out) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_id),
            &[ps[0]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        if caller_commits {
            let (_, fin) = b.emit_apply(
                r_main,
                ApplyTarget::Direct(f_commit),
                &[out[0]],
                std::slice::from_ref(&int_f),
                sp,
            )?;
            b.set_region_results(r_main, &[fin[0]])?;
            assert_eq!(validate_must_consume(&b.finish(), &[kit.spec()]), Ok(()));
        } else {
            let (_, z) = b.emit_const(r_main, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
            b.set_region_results(r_main, &[z])?;
            let errs = validate_must_consume(&b.finish(), &[kit.spec()])
                .expect_err("dropping Return(p0)-forwarded Apply output must fail");
            assert!(
                errs.iter()
                    .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
            );
        }
    }
    Ok(())
}
