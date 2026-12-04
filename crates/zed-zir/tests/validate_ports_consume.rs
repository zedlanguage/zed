//! Comprehensive `O(V + E)` linear `mustConsume(by:, else:)` and `onAbort`
//! verification tests in `zed-zir` (`R5-01a/port-types`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::validate::{
    ConsumeViolationKind, MustConsumeSpec, validate_module, validate_must_consume,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;
type CoreStubs = (FuncId, FuncId, FuncId);

struct TxnKit {
    interner: Interner,
    txn_tag: SymId,
    commit_sym: SymId,
    rollback_sym: SymId,
    abort_only_sym: SymId,
    wrong_sym: SymId,
    err_tag: SymId,
}

impl TxnKit {
    fn new() -> Self {
        let mut interner = Interner::new();
        let txn_tag = interner.intern("StoreTxn");
        let commit_sym = interner.intern("commit");
        let rollback_sym = interner.intern("rollback");
        let abort_only_sym = interner.intern("abort_only_cleanup");
        let wrong_sym = interner.intern("unrelated_fn");
        let err_tag = interner.intern("ioError");
        Self {
            interner,
            txn_tag,
            commit_sym,
            rollback_sym,
            abort_only_sym,
            wrong_sym,
            err_tag,
        }
    }

    fn spec(&self, on_abort: Option<SymId>) -> MustConsumeSpec {
        MustConsumeSpec {
            resource_tag: self.txn_tag,
            consumers: vec![self.commit_sym, self.rollback_sym],
            else_msg: "call commit(tx) or rollback(tx)".to_owned(),
            on_abort,
        }
    }

    fn txn_fact(&self) -> EdgeFact {
        EdgeFact::typed(ZirType::State(self.txn_tag))
    }

    fn add_core_stubs(&mut self, b: &mut ModuleBuilder) -> Result<CoreStubs, Box<dyn Error>> {
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let txn_f = self.txn_fact();

        // beginTxn() -> State(StoreTxn) (takes dummy txn param to simplify modeling)
        let (f_begin, r_begin, p_begin) = b.begin_function(
            self.interner.intern("beginTxn"),
            &[ParamSpec::new(txn_f.clone())],
            false,
            sp,
        )?;
        b.set_region_results(r_begin, &[p_begin[0]])?;

        let (f_commit, r_commit, _) =
            b.begin_function(self.commit_sym, &[ParamSpec::new(txn_f.clone())], false, sp)?;
        let (_, c0) = b.emit_const(r_commit, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        b.set_region_results(r_commit, &[c0])?;

        let (f_rollback, r_rb, _) =
            b.begin_function(self.rollback_sym, &[ParamSpec::new(txn_f)], false, sp)?;
        let (_, r0) = b.emit_const(r_rb, ConstVal::Int(Int::from(0)), int_f, sp)?;
        b.set_region_results(r_rb, &[r0])?;

        Ok((f_begin, f_commit, f_rollback))
    }

    fn add_stub_fn(
        &self,
        b: &mut ModuleBuilder,
        name: SymId,
        ret: i64,
    ) -> Result<FuncId, Box<dyn Error>> {
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let (fid, rid, _) =
            b.begin_function(name, &[ParamSpec::new(self.txn_fact())], false, sp)?;
        let (_, c) = b.emit_const(rid, ConstVal::Int(Int::from(ret)), int_f, sp)?;
        b.set_region_results(rid, &[c])?;
        Ok(fid)
    }
}

#[test]
fn straight_line_consume_drop_on_abort_boundary_and_unauthorized_consumers() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Valid straight-line commit passes (`with onAbort(rollback)` also allowed alongside valid commit).
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (f_begin, f_commit, _) = kit.add_core_stubs(&mut b)?;
        let _f_abort = kit.add_stub_fn(&mut b, kit.abort_only_sym, -1)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (_, tx) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_begin),
            &[ps[0]],
            &[kit.txn_fact()],
            sp,
        )?;
        let (_, res) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[tx[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[res[0]])?;
        let m = b.finish();
        validate_module(&m)?;
        assert_eq!(validate_must_consume(&m, &[]), Ok(()));
        assert_eq!(
            validate_must_consume(&m, &[kit.spec(Some(kit.abort_only_sym))]),
            Ok(())
        );
    }

    // 2. Normal drop FAILS with `UnconsumedAtExit` EVEN WHEN `on_abort = Some(rollback)`!
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (f_begin, _, _) = kit.add_core_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (_, _leaked_tx) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_begin),
            &[ps[0]],
            &[kit.txn_fact()],
            sp,
        )?;
        let (_, c42) = b.emit_const(r_main, ConstVal::Int(Int::from(42)), int_f.clone(), sp)?;
        b.set_region_results(r_main, &[c42])?;
        let m = b.finish();
        validate_module(&m)?;
        let errs = validate_must_consume(&m, &[kit.spec(Some(kit.rollback_sym))])
            .expect_err("normal drop must fail even with onAbort(rollback)");
        assert!(errs.iter().any(|e| {
            e.kind == ConsumeViolationKind::UnconsumedAtExit
                && e.has_on_abort
                && e.else_msg == "call commit(tx) or rollback(tx)"
                && e.consumers == vec![kit.commit_sym, kit.rollback_sym]
        }));
    }

    // 3. Calling `onAbort`-only handler directly fails with `UnauthorizedConsumer { is_on_abort: true }`.
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let _ = kit.add_core_stubs(&mut b)?;
        let f_abort = kit.add_stub_fn(&mut b, kit.abort_only_sym, -1)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (_, res) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_abort),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[res[0]])?;
        let m = b.finish();
        validate_module(&m)?;
        let errs = validate_must_consume(&m, &[kit.spec(Some(kit.abort_only_sym))])
            .expect_err("calling onAbort-only handler must fail");
        assert!(errs.iter().any(|e| matches!(
            e.kind,
            ConsumeViolationKind::UnauthorizedConsumer { called, is_on_abort: true }
                if called == kit.abort_only_sym
        )));
    }

    // 4. Calling unauthorized function & indirect call fail with `UnauthorizedConsumer { is_on_abort: false }`.
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let _ = kit.add_core_stubs(&mut b)?;
        let f_wrong = kit.add_stub_fn(&mut b, kit.wrong_sym, -2)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::State(kit.txn_tag)],
                    results: vec![ZirType::Int],
                })),
            ],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (_, r1) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_wrong),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, r2) = b.emit_apply(
            r_main,
            ApplyTarget::Indirect,
            &[ps[2], ps[1]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, sum) = b.emit_prim(r_main, PrimOp::Add, &[r1[0], r2[0]], int_f.clone(), sp)?;
        b.set_region_results(r_main, &[sum])?;
        let m = b.finish();
        validate_module(&m)?;
        let errs = validate_must_consume(&m, &[kit.spec(None)])
            .expect_err("unauthorized direct and indirect calls must fail");
        assert!(errs.iter().any(|e| matches!(
            e.kind,
            ConsumeViolationKind::UnauthorizedConsumer { called, is_on_abort: false }
                if called == kit.wrong_sym
        )));
        assert!(errs.iter().any(|e| matches!(
            e.kind,
            ConsumeViolationKind::UnauthorizedConsumer { called, is_on_abort: false }
                if called == SymId(u32::MAX)
        )));
    }

    // 5. Empty consumer set is rejected immediately.
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (f_main, r_main, _) = b.begin_function(kit.interner.intern("main"), &[], true, sp)?;
        b.set_entry(f_main);
        let (_, c0) = b.emit_const(r_main, ConstVal::Int(Int::from(0)), int_f, sp)?;
        b.set_region_results(r_main, &[c0])?;
        let m = b.finish();
        let bad_spec = MustConsumeSpec {
            resource_tag: kit.txn_tag,
            consumers: Vec::new(),
            else_msg: "empty".to_owned(),
            on_abort: None,
        };
        let errs = validate_must_consume(&m, &[bad_spec]).expect_err("empty consumers must fail");
        assert_eq!(errs[0].kind, ConsumeViolationKind::EmptyConsumerSet);
    }
    Ok(())
}

#[test]
fn helper_delegation_double_consume_gamma_and_else_handle_paths() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Callee-after-caller helper delegation (`main` calls `finish_txn` defined AFTER `main`) passes!
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (f_main, r_main, p_main) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (f_helper, r_helper, p_helper) = b.begin_function(
            kit.interner.intern("finish_txn"),
            &[ParamSpec::new(kit.txn_fact())],
            false,
            sp,
        )?;
        let (_, f_commit, _) = kit.add_core_stubs(&mut b)?;
        let (_, h_out) = b.emit_apply(
            r_helper,
            ApplyTarget::Direct(f_commit),
            &[p_helper[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_helper, &[h_out[0]])?;
        let (_, m_out) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_helper),
            &[p_main[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[m_out[0]])?;
        let m = b.finish();
        validate_module(&m)?;
        assert_eq!(validate_must_consume(&m, &[kit.spec(None)]), Ok(()));
    }

    // 2. Gamma: both branches consume cleanly -> Ok; one branch drops -> BranchConsumptionMismatch.
    for both_consume in [true, false] {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, f_rollback) = kit.add_core_stubs(&mut b)?;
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
        let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, o0) = b.emit_apply(
            br0,
            ApplyTarget::Direct(f_commit),
            &[ps[1]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(br0, &[o0[0]])?;
        let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        if both_consume {
            let (_, o1) = b.emit_apply(
                br1,
                ApplyTarget::Direct(f_rollback),
                &[ps[1]],
                std::slice::from_ref(&int_f),
                sp,
            )?;
            b.set_region_results(br1, &[o1[0]])?;
        } else {
            let (_, c0) = b.emit_const(br1, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
            b.set_region_results(br1, &[c0])?;
        }
        let (_, g) = b.emit_gamma(
            r_main,
            ps[0],
            &[],
            &[br0, br1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[g[0]])?;
        let m = b.finish();
        validate_module(&m)?;
        let res = validate_must_consume(&m, &[kit.spec(Some(kit.rollback_sym))]);
        if both_consume {
            assert_eq!(res, Ok(()));
        } else {
            let errs = res.expect_err("partial Gamma consume must fail");
            assert!(
                errs.iter()
                    .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
            );
        }
    }

    // 3. ElseHandle: (a) body returns tx & arm returns tx -> Ok; (b) body consumes & arm also consumes -> DoubleConsumed;
    //    (c) body returns tx & arm drops tx -> BranchConsumptionMismatch; (d) arm consumes without body -> BranchConsumptionMismatch.
    for case in 0..4u8 {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, f_rollback) = kit.add_core_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (ehand, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        match case {
            0 => {
                // Valid: body returns tx, arm returns tx, caller commits result.
                b.set_region_results(ebody, &[ps[0]])?;
                b.set_region_results(ehand, &[ps[0]])?;
                let (_, eh) = b.emit_else_handle(
                    r_main,
                    ebody,
                    &[ElseArm {
                        atom: kit.err_tag,
                        handler: ehand,
                    }],
                    None,
                    &[],
                    &[kit.txn_fact()],
                    sp,
                )?;
                let (_, out) = b.emit_apply(
                    r_main,
                    ApplyTarget::Direct(f_commit),
                    &[eh[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(r_main, &[out[0]])?;
            }
            1 => {
                // Invalid: BOTH body and arm consume ps[0] -> DoubleConsumed.
                let (_, bo) = b.emit_apply(
                    ebody,
                    ApplyTarget::Direct(f_commit),
                    &[ps[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(ebody, &[bo[0]])?;
                let (_, ho) = b.emit_apply(
                    ehand,
                    ApplyTarget::Direct(f_rollback),
                    &[ps[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(ehand, &[ho[0]])?;
                let (_, eh) = b.emit_else_handle(
                    r_main,
                    ebody,
                    &[ElseArm {
                        atom: kit.err_tag,
                        handler: ehand,
                    }],
                    None,
                    &[],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(r_main, &[eh[0]])?;
            }
            2 => {
                // Invalid: body returns ps[0], arm drops it (returns const 0) -> BranchConsumptionMismatch.
                b.set_region_results(ebody, &[ps[0]])?;
                let (_, c0) =
                    b.emit_const(ehand, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
                b.set_region_results(ehand, &[c0])?;
                let (_, eh) = b.emit_else_handle(
                    r_main,
                    ebody,
                    &[ElseArm {
                        atom: kit.err_tag,
                        handler: ehand,
                    }],
                    None,
                    &[],
                    &[EdgeFact::unknown()],
                    sp,
                )?;
                let (_, out) = b.emit_apply(
                    r_main,
                    ApplyTarget::Direct(f_commit),
                    &[eh[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(r_main, &[out[0]])?;
            }
            _ => {
                // Invalid: body does NOT touch ps[0], arm consumes ps[0] -> BranchConsumptionMismatch.
                let (_, c1) =
                    b.emit_const(ebody, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
                b.set_region_results(ebody, &[c1])?;
                let (_, ho) = b.emit_apply(
                    ehand,
                    ApplyTarget::Direct(f_rollback),
                    &[ps[0]],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(ehand, &[ho[0]])?;
                let (_, eh) = b.emit_else_handle(
                    r_main,
                    ebody,
                    &[ElseArm {
                        atom: kit.err_tag,
                        handler: ehand,
                    }],
                    None,
                    &[],
                    std::slice::from_ref(&int_f),
                    sp,
                )?;
                b.set_region_results(r_main, &[eh[0]])?;
            }
        }
        let m = b.finish();
        let res = validate_must_consume(&m, &[kit.spec(Some(kit.rollback_sym))]);
        match case {
            0 => assert_eq!(res, Ok(())),
            1 => assert!(
                res.expect_err("case 1 must fail")
                    .iter()
                    .any(|e| e.kind == ConsumeViolationKind::DoubleConsumed)
            ),
            _ => assert!(
                res.expect_err("cases 2 & 3 must fail")
                    .iter()
                    .any(|e| e.kind == ConsumeViolationKind::BranchConsumptionMismatch)
            ),
        }
    }
    Ok(())
}

#[test]
fn double_consume_theta_lambda_and_prim_pack_rejections() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Double consume in same region & returning already-consumed token & duplicate return.
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, f_rollback) = kit.add_core_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (_, o1) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, o2) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_rollback),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, _) = b.emit_prim(r_main, PrimOp::Add, &[o1[0], o2[0]], int_f.clone(), sp)?;
        let _ = b.emit_return(r_main, &[ps[0], ps[0]], sp)?;
        b.set_region_results(r_main, &[ps[0]])?;
        let m = b.finish();
        let errs =
            validate_must_consume(&m, &[kit.spec(None)]).expect_err("double consume must fail");
        assert!(
            errs.iter()
                .filter(|e| e.kind == ConsumeViolationKind::DoubleConsumed)
                .count()
                >= 2
        );
    }

    // 2. Theta: outer consume -> LeakedInLoop; forwarded unconsumed -> UnconsumedAtExit; threaded -> Ok.
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_core_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(kit.txn_fact()),
            ],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (tbody, tparams) =
            b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(kit.txn_fact())])?;
        let (_, cond) = b.emit_const(tbody, ConstVal::Bool(false), bool_f.clone(), sp)?;
        let (_, _) = b.emit_apply(
            tbody,
            ApplyTarget::Direct(f_commit),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        // Also ignore tparams[0] (unconsumed forwarded param) by returning a dummy int.
        let (_, dummy) = b.emit_const(tbody, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        b.set_region_results(tbody, &[cond, dummy])?;
        let _ = tparams;
        let (_, th_out) = b.emit_theta(r_main, tbody, &[ps[1]], &[EdgeFact::unknown()], sp)?;
        b.set_region_results(r_main, &[th_out[0]])?;
        let m = b.finish();
        let errs =
            validate_must_consume(&m, &[kit.spec(None)]).expect_err("theta violations must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::LeakedInLoop)
        );
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::UnconsumedAtExit)
        );
    }

    // 3. Valid Theta threading linear token cleanly and consuming after loop -> Ok.
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_core_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[ParamSpec::new(kit.txn_fact())],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (tbody, tparams) =
            b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(kit.txn_fact())])?;
        let (_, cond) = b.emit_const(tbody, ConstVal::Bool(false), bool_f.clone(), sp)?;
        let (_, lp) = b.emit_load_param(tbody, 0, EdgeFact::unknown(), sp)?;
        b.set_region_results(tbody, &[cond, lp])?;
        let _ = tparams;
        let (_, th_out) = b.emit_theta(r_main, tbody, &[ps[0]], &[EdgeFact::unknown()], sp)?;
        let (_, out) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[th_out[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_main, &[out[0]])?;
        let m = b.finish();
        validate_module(&m)?;
        assert_eq!(validate_must_consume(&m, &[kit.spec(None)]), Ok(()));
    }

    // 4. Lambda capture & PrimOp pack rejections.
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_core_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(kit.txn_fact()),
            ],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        let (lbody, lparams) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(kit.txn_fact()),
            ],
        )?;
        let (_, lo) = b.emit_apply(
            lbody,
            ApplyTarget::Direct(f_commit),
            &[lparams[1]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(lbody, &[lo[0]])?;
        let (_, _lam) = b.emit_lambda(r_main, lbody, 1, 1, &[ps[0]], EdgeFact::unknown(), sp)?;
        let (_, packed) =
            b.emit_prim(r_main, PrimOp::TupleMake, &[ps[1]], EdgeFact::unknown(), sp)?;
        b.set_region_results(r_main, &[packed])?;
        let m = b.finish();
        let errs = validate_must_consume(&m, &[kit.spec(None)])
            .expect_err("lambda capture and prim pack must fail");
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::CapturedByLambda)
        );
        assert!(
            errs.iter()
                .any(|e| e.kind == ConsumeViolationKind::PackedIntoPrimitive)
        );
    }

    // 5. Double-consumption when an already-consumed token is forwarded into `Gamma`,
    //    `ElseHandle`, `Theta`, or aliased twice in `fwd`, plus Lambda direct-outer capture.
    {
        let mut kit = TxnKit::new();
        let mut b = ModuleBuilder::new();
        let (_, f_commit, _) = kit.add_core_stubs(&mut b)?;
        let (f_main, r_main, ps) = b.begin_function(
            kit.interner.intern("main"),
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(kit.txn_fact()),
            ],
            true,
            sp,
        )?;
        b.set_entry(f_main);
        // Consume `ps[0]` straight-line first, then reuse it in a Gamma with aliased fwd `[ps[0], ps[0]]`.
        let (_, c1) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[ps[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (b0, p0) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(kit.txn_fact()),
            ],
        )?;
        let (_, g0) = b.emit_apply(
            b0,
            ApplyTarget::Direct(f_commit),
            &[p0[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, g0b) = b.emit_apply(
            b0,
            ApplyTarget::Direct(f_commit),
            &[p0[1]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, s0) = b.emit_prim(b0, PrimOp::Add, &[g0[0], g0b[0]], int_f.clone(), sp)?;
        b.set_region_results(b0, &[s0])?;
        let (b1, p1) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(kit.txn_fact()),
            ],
        )?;
        let (_, g1) = b.emit_apply(
            b1,
            ApplyTarget::Direct(f_commit),
            &[p1[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, g1b) = b.emit_apply(
            b1,
            ApplyTarget::Direct(f_commit),
            &[p1[1]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, s1) = b.emit_prim(b1, PrimOp::Add, &[g1[0], g1b[0]], int_f.clone(), sp)?;
        b.set_region_results(b1, &[s1])?;
        let (_, gout) = b.emit_gamma(
            r_main,
            ps[1],
            &[ps[0], ps[0]],
            &[b0, b1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        // Also exercise alias where branch consumes slot 0 and returns slot 1 (`[ps[0], ps[0]]`).
        let (ba, pa) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(kit.txn_fact()),
            ],
        )?;
        let (_, _) = b.emit_apply(
            ba,
            ApplyTarget::Direct(f_commit),
            &[pa[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(ba, &[pa[1]])?;
        let (bb, pb) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(kit.txn_fact()),
                ParamSpec::new(kit.txn_fact()),
            ],
        )?;
        b.set_region_results(bb, &[pb[1]])?;
        let (_, _) = b.emit_gamma(
            r_main,
            ps[1],
            &[ps[0], ps[0]],
            &[ba, bb],
            &[kit.txn_fact()],
            sp,
        )?;
        // Also exercise Lambda with non-resource capture (valid, zero violation on non-resource).
        let (lok, lok_p) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        )?;
        b.set_region_results(lok, &[lok_p[1]])?;
        let (_, _ok_lam) = b.emit_lambda(r_main, lok, 1, 1, &[c1[0]], EdgeFact::unknown(), sp)?;
        // Also reuse `ps[2]` after committing it inside an `ElseHandle` AND `Theta`.
        let (_, _) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_commit),
            &[ps[2]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(kit.txn_fact())])?;
        let (_, eo) = b.emit_apply(
            eb,
            ApplyTarget::Direct(f_commit),
            &[ep[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(eb, &[eo[0]])?;
        let (eh, hp) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::unknown()),
                ParamSpec::new(kit.txn_fact()),
            ],
        )?;
        let (_, ho) = b.emit_const(eh, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let _ = hp;
        b.set_region_results(eh, &[ho])?;
        let (_, _) = b.emit_else_handle(
            r_main,
            eb,
            &[ElseArm {
                atom: kit.err_tag,
                handler: eh,
            }],
            None,
            &[ps[2]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(kit.txn_fact())])?;
        let (_, tc) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
        let (_, _) = b.emit_apply(
            tb,
            ApplyTarget::Direct(f_commit),
            &[tp[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(tb, &[tc, tp[0]])?;
        let (_, _) = b.emit_theta(r_main, tb, &[ps[2]], &[kit.txn_fact()], sp)?;
        let (_, res) = b.emit_prim(r_main, PrimOp::Add, &[c1[0], gout[0]], int_f, sp)?;
        b.set_region_results(r_main, &[res])?;
        let m = b.finish();
        let errs = validate_must_consume(&m, &[kit.spec(None)])
            .expect_err("double-consumed Gamma/Else/Theta must fail");
        assert!(
            errs.iter()
                .filter(|e| e.kind == ConsumeViolationKind::DoubleConsumed)
                .count()
                >= 3
        );
    }
    Ok(())
}
