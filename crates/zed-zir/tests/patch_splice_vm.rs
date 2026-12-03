//! Bit-for-bit lowered-ZIR RVSDG execution parity tests (`eval_lowered_patch_zir`
//! == `eval_patch_plan` / `eval_splice_plan`) across `Map`, `RankArray` (`patch` &
//! atomic-wave `splice`), `Seq` (`patch` & atomic-wave `splice`), and
//! `FunctionOverride`, including sticky failure atoms, distinct
//! `EmitFailureAtom(id)` symbols, static guard elision, and VM error paths.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, FuncId, IdSpan, ModuleBuilder, NodeId, NodeKind,
    ParamSpec, PatchDomainPrune, PatchEditSpec, PatchEvalAtoms, PatchEvalInput, PatchEvalResult,
    PatchEvalVal, PatchKeyPresence, PatchLoweredIr, PatchOpKind, PatchPlan, PatchPlanError,
    PatchTargetKind, PatchUpdateOp, PrimOp, RegionId, RegionKind, SplicePlan, ValueId, ZirModule,
    ZirType, eval_lowered_patch_zir, eval_patch_plan, eval_splice_plan, lower_patch_plan_to_zir,
    lower_splice_plan_to_zir,
};

type TestResult = Result<(), Box<dyn Error>>;

const fn map_all() -> PatchDomainPrune {
    PatchDomainPrune {
        may_emit_exists: true,
        may_emit_missing: true,
        may_emit_oob: false,
    }
}

const fn rank_all() -> PatchDomainPrune {
    PatchDomainPrune {
        may_emit_exists: false,
        may_emit_missing: false,
        may_emit_oob: true,
    }
}

fn count_top_level_gammas(module: &ZirModule, fid: FuncId) -> usize {
    let Some(func) = module.funcs.get(fid) else {
        return 0;
    };
    let Some(body) = module.regions.get(func.body) else {
        return 0;
    };
    body.nodes
        .iter()
        .filter(|&&nid| {
            module
                .nodes
                .get(nid)
                .is_some_and(|n| matches!(n.kind, NodeKind::Gamma { .. }))
        })
        .count()
}

fn check_patch_vm_parity(
    plan: &PatchPlan,
    inputs: &[PatchEvalInput],
    interner: &mut Interner,
) -> TestResult {
    let atoms = PatchEvalAtoms::canonical();
    let mut module = ZirModule::new();
    let lowered = lower_patch_plan_to_zir(&mut module, plan, interner)?;
    assert!(lowered.verify_digest(&module, interner));
    for input in inputs {
        let ref_res = eval_patch_plan(plan, input, atoms)?;
        let vm_res = eval_lowered_patch_zir(&module, &lowered, input, atoms)?;
        assert_eq!(vm_res, ref_res, "ZIR VM diverged from ref evaluator");
    }
    Ok(())
}

fn check_splice_vm_parity(
    plan: &SplicePlan,
    inputs: &[PatchEvalInput],
    interner: &mut Interner,
) -> TestResult {
    let atoms = PatchEvalAtoms::canonical();
    let mut module = ZirModule::new();
    let lowered = lower_splice_plan_to_zir(&mut module, plan, interner)?;
    assert!(lowered.verify_digest(&module, interner));
    for input in inputs {
        let ref_res = eval_splice_plan(plan, input, atoms)?;
        let vm_res = eval_lowered_patch_zir(&module, &lowered, input, atoms)?;
        assert_eq!(vm_res, ref_res, "ZIR VM diverged from ref splice evaluator");
    }
    Ok(())
}

#[test]
fn lowered_zir_map_and_function_sticky_atom_parity() -> TestResult {
    let mut int = Interner::new();
    let atoms = PatchEvalAtoms::canonical();

    // Multi-edit sticky failure atoms:
    // key 1: [#insert(20), #delete] -> on {1->10} keeps #exists (NOT deleted!); on {} deletes 20 -> absent!
    // key 2: [#delete, #insert(20), #update(+5)] -> on {} keeps #missing sticky; on {2->1} becomes 25!
    // key 3: [#delete, #set(77)] -> repairs #missing to 77!
    // key 4: [#update(EmitFailureAtom(900))] -> distinct atom 900!
    // key 5: [#update(EmitFailureAtom(901))] -> distinct atom 901!
    // key 6: [#update(EmitFailureAtom(902)), #set(42)] -> repaired to 42!
    // key 7: [#update(Identity), #update(MulConst(3))] -> normal arithmetic!
    let plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        map_all(),
        vec![
            PatchEditSpec::insert(0, 1, 0, 20, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(1, 1, 1, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(2, 2, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::insert(3, 2, 1, 20, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                4,
                2,
                2,
                PatchUpdateOp::AddConst(5),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::delete(5, 3, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::set(6, 3, 1, 77, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                7,
                4,
                0,
                PatchUpdateOp::EmitFailureAtom(900),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::update(
                8,
                5,
                0,
                PatchUpdateOp::EmitFailureAtom(901),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::update(
                9,
                6,
                0,
                PatchUpdateOp::EmitFailureAtom(902),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::set(10, 6, 1, 42, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::update(
                11,
                7,
                0,
                PatchUpdateOp::Identity,
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::update(
                12,
                7,
                1,
                PatchUpdateOp::MulConst(3),
                PatchKeyPresence::GuaranteedPresent,
            ),
        ],
        None,
        Span::synthetic(),
        &int,
    );

    let in_present = PatchEvalInput::Map(BTreeMap::from([
        (1, PatchEvalVal::Int(10)),
        (2, PatchEvalVal::Int(1)),
        (4, PatchEvalVal::Int(40)),
        (5, PatchEvalVal::Int(50)),
        (6, PatchEvalVal::Int(60)),
        (7, PatchEvalVal::Int(7)),
    ]));
    let in_absent = PatchEvalInput::Map(BTreeMap::from([
        (4, PatchEvalVal::Int(40)),
        (5, PatchEvalVal::Int(50)),
        (6, PatchEvalVal::Int(60)),
        (7, PatchEvalVal::Int(8)),
    ]));
    check_patch_vm_parity(&plan, &[in_present.clone(), in_absent.clone()], &mut int)?;

    // Verify exact expected sticky atoms & distinct custom atom IDs explicitly.
    let mut m = ZirModule::new();
    let lowered = lower_patch_plan_to_zir(&mut m, &plan, &mut int)?;
    assert_eq!(lowered.custom_atoms.len(), 3);
    let PatchEvalResult::Map(out_p) = eval_lowered_patch_zir(&m, &lowered, &in_present, atoms)?
    else {
        return Err("expected Map".into());
    };
    assert_eq!(out_p.get(&1), Some(&PatchEvalVal::Atom(atoms.exists)));
    assert_eq!(out_p.get(&2), Some(&PatchEvalVal::Int(25)));
    assert_eq!(out_p.get(&3), Some(&PatchEvalVal::Int(77)));
    assert_eq!(out_p.get(&4), Some(&PatchEvalVal::Atom(900)));
    assert_eq!(out_p.get(&5), Some(&PatchEvalVal::Atom(901)));
    assert_eq!(out_p.get(&6), Some(&PatchEvalVal::Int(42)));
    assert_eq!(out_p.get(&7), Some(&PatchEvalVal::Int(21)));

    let PatchEvalResult::Map(out_a) = eval_lowered_patch_zir(&m, &lowered, &in_absent, atoms)?
    else {
        return Err("expected Map".into());
    };
    assert_eq!(out_a.get(&1), None);
    assert_eq!(out_a.get(&2), Some(&PatchEvalVal::Atom(atoms.missing)));

    // FunctionOverride lowering + VM execution agrees with EvalFunctionOverlay on non-divergent keys.
    let fn_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::FunctionOverride,
        ZirType::Int,
        ZirType::Int,
        None,
        map_all(),
        vec![
            PatchEditSpec::set(0, 1, 0, 99, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                1,
                2,
                0,
                PatchUpdateOp::AddConst(5),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::delete(2, 3, 0, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut mf = ZirModule::new();
    let lf = lower_patch_plan_to_zir(&mut mf, &fn_plan, &mut int)?;
    let fn_in = PatchEvalInput::FunctionOverride {
        base: BTreeMap::from([(2, PatchEvalVal::Int(20)), (3, PatchEvalVal::Int(30))]),
        divergent_keys: BTreeSet::from([999]),
    };
    let PatchEvalResult::FunctionOverlay(ov) = eval_patch_plan(&fn_plan, &fn_in, atoms)? else {
        return Err("expected FunctionOverlay".into());
    };
    let PatchEvalResult::FunctionOverlay(vm_f) = eval_lowered_patch_zir(&mf, &lf, &fn_in, atoms)?
    else {
        return Err("expected FunctionOverlay from FunctionOverride VM".into());
    };
    assert!(vm_f.is_zir_backed());
    assert_eq!(vm_f, ov);
    for k in [1, 2, 3, 42] {
        assert_eq!(vm_f.eval_at(k)?, ov.eval_at(k)?);
    }
    assert!(vm_f.eval_at(999).is_err());
    Ok(())
}

#[test]
fn lowered_zir_rank_patch_and_atomic_splice_parity() -> TestResult {
    let mut int = Interner::new();
    let atoms = PatchEvalAtoms::canonical();

    // 1. Canonical spec splice: [1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] }) == [1, 7, 5, 3]
    // with static_target_len = Some(3) -> #outOfBounds Gamma MUST be elided!
    let canon_sp = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(3),
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::set(0, 1, 0, 5, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::insert(1, 1, 1, 7, PatchKeyPresence::GuaranteedPresent),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut mc = ZirModule::new();
    let lc = lower_splice_plan_to_zir(&mut mc, &canon_sp, &mut int)?;
    // Static guard elided -> output type is pure Array(Int) (not Union with #outOfBounds).
    let canon_in = PatchEvalInput::RankArray(vec![
        PatchEvalVal::Int(1),
        PatchEvalVal::Int(2),
        PatchEvalVal::Int(3),
    ]);
    let canon_out = eval_lowered_patch_zir(&mc, &lc, &canon_in, atoms)?;
    assert_eq!(
        canon_out,
        PatchEvalResult::RankArray(vec![
            PatchEvalVal::Int(1),
            PatchEvalVal::Int(7),
            PatchEvalVal::Int(5),
            PatchEvalVal::Int(3),
        ])
    );
    assert_eq!(canon_out, eval_splice_plan(&canon_sp, &canon_in, atoms)?);

    // 2. Middle delete preserves suffix: [10, 20, 30, 40].splice({ 1 -> [#delete] }) == [10, 30, 40]
    let mid_del = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        rank_all(),
        vec![PatchEditSpec::delete(
            0,
            1,
            0,
            PatchKeyPresence::GuaranteedPresent,
        )],
        None,
        Span::synthetic(),
        &int,
    );
    check_splice_vm_parity(
        &mid_del,
        &[
            PatchEvalInput::RankArray(vec![
                PatchEvalVal::Int(10),
                PatchEvalVal::Int(20),
                PatchEvalVal::Int(30),
                PatchEvalVal::Int(40),
            ]),
            PatchEvalInput::RankArray(vec![PatchEvalVal::Int(10)]), // OOB!
        ],
        &mut int,
    )?;

    // 3. Multi-wave atomic splice: delete 0, double-insert at 1, update 2, tail-insert at 3!
    let wave_sp = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        rank_all(),
        vec![
            PatchEditSpec::delete(0, 0, 0, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::insert(1, 1, 0, 11, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::insert(2, 1, 1, 12, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::update(
                3,
                2,
                0,
                PatchUpdateOp::AddConst(1),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::insert(4, 3, 0, 99, PatchKeyPresence::GuaranteedPresent),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    check_splice_vm_parity(
        &wave_sp,
        &[
            PatchEvalInput::RankArray(vec![
                PatchEvalVal::Int(10),
                PatchEvalVal::Int(20),
                PatchEvalVal::Int(30),
            ]),
            PatchEvalInput::RankArray(vec![PatchEvalVal::Int(10), PatchEvalVal::Int(20)]), // OOB
        ],
        &mut int,
    )?;

    // 4. Empty rank splice + statically-pruned rank patch (0 top-level Gammas on Set-only!).
    let empty_sp = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(2),
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        Span::synthetic(),
        &int,
    );
    check_splice_vm_parity(
        &empty_sp,
        &[PatchEvalInput::RankArray(vec![
            PatchEvalVal::Int(1),
            PatchEvalVal::Int(2),
        ])],
        &mut int,
    )?;

    let rank_set_static = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(2),
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::set(0, 0, 0, 9, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::update(
                1,
                1,
                0,
                PatchUpdateOp::AddConst(4),
                PatchKeyPresence::GuaranteedPresent,
            ),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut mr = ZirModule::new();
    let lr = lower_patch_plan_to_zir(&mut mr, &rank_set_static, &mut int)?;
    // Only the inner sticky-atom Gamma for Update(1); NO outer OOB Gamma!
    assert_eq!(count_top_level_gammas(&mr, lr.driver_fn), 1);
    let sticky_arr = PatchEvalInput::RankArray(vec![
        PatchEvalVal::Int(1),
        PatchEvalVal::Atom(atoms.missing),
    ]);
    assert_eq!(
        eval_lowered_patch_zir(&mr, &lr, &sticky_arr, atoms)?,
        eval_patch_plan(&rank_set_static, &sticky_arr, atoms)?
    );

    let rank_dyn = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        rank_all(),
        vec![PatchEditSpec::update(
            0,
            1,
            0,
            PatchUpdateOp::MulConst(5),
            PatchKeyPresence::GuaranteedPresent,
        )],
        None,
        Span::synthetic(),
        &int,
    );
    check_patch_vm_parity(
        &rank_dyn,
        &[
            PatchEvalInput::RankArray(vec![PatchEvalVal::Int(2), PatchEvalVal::Int(3)]),
            PatchEvalInput::RankArray(vec![PatchEvalVal::Int(2)]), // OOB
        ],
        &mut int,
    )?;
    Ok(())
}

#[test]
fn lowered_zir_seq_patch_and_splice_parity_and_vm_errors() -> TestResult {
    let mut int = Interner::new();
    let atoms = PatchEvalAtoms::canonical();

    // 1. Seq patch with deletes, order-preserving updates, absent Set, absent Delete (#missing),
    // absent [Set, Delete] (omitted), and distinct EmitFailureAtom(777).
    let seq_p = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![
            PatchEditSpec::update(
                0,
                10,
                0,
                PatchUpdateOp::AddConst(5),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::update(
                1,
                20,
                0,
                PatchUpdateOp::EmitFailureAtom(777),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::delete(2, 30, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::set(3, 40, 0, 400, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(4, 50, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::set(5, 60, 0, 600, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(6, 60, 1, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let seq_base = PatchEvalInput::Seq(vec![
        (30, PatchEvalVal::Int(3)),
        (10, PatchEvalVal::Int(1)),
        (20, PatchEvalVal::Int(2)),
    ]);
    check_patch_vm_parity(&seq_p, std::slice::from_ref(&seq_base), &mut int)?;

    // Non-delete Seq patch + empty Seq patch + patch on empty Seq
    let seq_p_nodel = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::set(0, 10, 0, 99, PatchKeyPresence::Dynamic)],
        None,
        Span::synthetic(),
        &int,
    );
    check_patch_vm_parity(
        &seq_p_nodel,
        &[seq_base.clone(), PatchEvalInput::Seq(vec![])],
        &mut int,
    )?;
    let seq_p_empty = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        Span::synthetic(),
        &int,
    );
    check_patch_vm_parity(&seq_p_empty, std::slice::from_ref(&seq_base), &mut int)?;

    // 2. Seq splice with arbitrary origin order, gap inserts, entry edits, deletes, #end inserts,
    // AND real missing-origin #missing failure!
    let seq_sp = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![
            PatchEditSpec::seq_insert(0, 10, 0, 111, 99, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                1,
                10,
                1,
                PatchUpdateOp::MulConst(10),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::delete(2, 30, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::seq_end_insert(3, 0, 222, 100),
            PatchEditSpec::seq_end_insert(4, 1, 333, 101),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    check_splice_vm_parity(
        &seq_sp,
        &[
            seq_base.clone(),
            PatchEvalInput::Seq(vec![(10, PatchEvalVal::Int(1))]), // missing origin 30 -> #missing!
        ],
        &mut int,
    )?;

    // Statically-pruned Seq splice (may_emit_missing: false) + empty Seq with #end insert + empty splice
    let seq_sp_pruned = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::seq_insert(0, 10, 0, 55, 88, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::seq_end_insert(1, 0, 77, 89),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    check_splice_vm_parity(&seq_sp_pruned, &[seq_base], &mut int)?;

    let seq_sp_end_only = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::seq_end_insert(0, 0, 42, 1)],
        None,
        Span::synthetic(),
        &int,
    );
    check_splice_vm_parity(&seq_sp_end_only, &[PatchEvalInput::Seq(vec![])], &mut int)?;

    let seq_sp_empty = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        Span::synthetic(),
        &int,
    );
    check_splice_vm_parity(&seq_sp_empty, &[PatchEvalInput::Seq(vec![])], &mut int)?;

    // 3. Lowered VM input-kind mismatch & pre-existing custom/standard atom round-trip coverage
    let mut m_err = ZirModule::new();
    let l_err = lower_patch_plan_to_zir(&mut m_err, &seq_p, &mut int)?;
    assert!(matches!(
        eval_lowered_patch_zir(&m_err, &l_err, &PatchEvalInput::Map(BTreeMap::new()), atoms),
        Err(PatchPlanError::Eval { .. })
    ));
    let pre_atom_seq = PatchEvalInput::Seq(vec![
        (10, PatchEvalVal::Atom(atoms.exists)),
        (15, PatchEvalVal::Atom(atoms.missing)),
        (20, PatchEvalVal::Atom(777)),
        (30, PatchEvalVal::Atom(atoms.out_of_bounds)),
        (99, PatchEvalVal::Atom(8888)),
    ]);
    assert_eq!(
        eval_lowered_patch_zir(&m_err, &l_err, &pre_atom_seq, atoms)?,
        eval_patch_plan(&seq_p, &pre_atom_seq, atoms)?
    );
    Ok(())
}

fn build_vm_driver(
    interner: &mut Interner,
    n_params: usize,
    build: impl FnOnce(&mut ModuleBuilder, RegionId, &[ValueId]) -> Result<Vec<ValueId>, Box<dyn Error>>,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let mut mb = ModuleBuilder::new();
    let params = vec![ParamSpec::new(EdgeFact::typed(ZirType::Int)); n_params];
    let name = interner.intern("vm_err_driver");
    let (fid, body, pvals) = mb.begin_function(name, &params, true, Span::synthetic())?;
    let res = build(&mut mb, body, &pvals)?;
    mb.set_region_results(body, &res)?;
    Ok((mb.finish(), fid))
}

fn assert_vm_err(
    module: &ZirModule,
    template: &PatchLoweredIr,
    fid: FuncId,
    input: &PatchEvalInput,
    atoms: PatchEvalAtoms,
) {
    let mut l = template.clone();
    l.driver_fn = fid;
    assert!(matches!(
        eval_lowered_patch_zir(module, &l, input, atoms),
        Err(PatchPlanError::Eval { .. })
    ));
}

fn top_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn c_int(mb: &mut ModuleBuilder, r: RegionId, n: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_const(r, ConstVal::Int(n.into()), top_fact(), Span::synthetic())?
        .1)
}

fn c_bool(mb: &mut ModuleBuilder, r: RegionId, b: bool) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_const(r, ConstVal::Bool(b), top_fact(), Span::synthetic())?
        .1)
}

fn e_prim(
    mb: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    args: &[ValueId],
) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb.emit_prim(r, op, args, top_fact(), Span::synthetic())?.1)
}

#[test]
fn lowered_zir_vm_error_guards_fail_closed() -> TestResult {
    let mut int = Interner::new();
    let atoms = PatchEvalAtoms::canonical();
    let (map_in, seq_in, rank_in) = (
        PatchEvalInput::Map(BTreeMap::new()),
        PatchEvalInput::Seq(vec![]),
        PatchEvalInput::RankArray(vec![]),
    );
    let empty_for = |kind, int: &mut Interner| -> Result<PatchLoweredIr, Box<dyn Error>> {
        let p = PatchPlan::new(
            PatchOpKind::Patch,
            kind,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune::pruned_all(),
            vec![],
            None,
            Span::synthetic(),
            int,
        );
        Ok(lower_patch_plan_to_zir(&mut ZirModule::new(), &p, int)?)
    };
    let (map_l, seq_l, rank_l) = (
        empty_for(PatchTargetKind::Map, &mut int)?,
        empty_for(PatchTargetKind::Seq, &mut int)?,
        empty_for(PatchTargetKind::RankArray, &mut int)?,
    );

    // 1. Invalid FuncId, param arity mismatch, zero results, unassigned ValueId
    assert_vm_err(&ZirModule::new(), &map_l, FuncId(999), &map_in, atoms);
    for (np, res) in [(0, vec![]), (1, vec![]), (1, vec![ValueId(999)])] {
        let (m, f) = build_vm_driver(&mut int, np, |_, _, _| Ok(res))?;
        assert_vm_err(&m, &map_l, f, &map_in, atoms);
    }

    // 2. Unsupported ConstVal & NodeKind
    let (m, f) = build_vm_driver(&mut int, 1, |mb, r, _| {
        Ok(vec![
            mb.emit_const(r, ConstVal::Unit, top_fact(), Span::synthetic())?
                .1,
        ])
    })?;
    assert_vm_err(&m, &map_l, f, &map_in, atoms);
    let (m, f) = build_vm_driver(&mut int, 1, |mb, r, p| {
        Ok(mb
            .emit_apply(
                r,
                ApplyTarget::Direct(FuncId(0)),
                p,
                &[top_fact()],
                Span::synthetic(),
            )?
            .1)
    })?;
    assert_vm_err(&m, &map_l, f, &map_in, atoms);

    // 3. Gamma predicate non-Bool & Gamma branch index OOB
    let (m, f) = build_vm_driver(&mut int, 1, |mb, r, p| {
        let pred = c_int(mb, r, 1)?;
        let (b0, bp0) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(top_fact())])?;
        mb.set_region_results(b0, &bp0)?;
        let (b1, bp1) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(top_fact())])?;
        mb.set_region_results(b1, &bp1)?;
        Ok(mb
            .emit_gamma(r, pred, p, &[b0, b1], &[top_fact()], Span::synthetic())?
            .1)
    })?;
    assert_vm_err(&m, &map_l, f, &map_in, atoms);
    let (m, f) = build_vm_driver(&mut int, 1, |mb, r, p| {
        let pred = c_bool(mb, r, true)?;
        let (b0, bp0) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(top_fact())])?;
        mb.set_region_results(b0, &bp0)?;
        Ok(mb
            .emit_gamma(r, pred, p, &[b0], &[top_fact()], Span::synthetic())?
            .1)
    })?;
    assert_vm_err(&m, &map_l, f, &map_in, atoms);

    // 4. Theta result[0] non-Bool & Theta iteration budget exceeded
    for bad_bool in [false, true] {
        let (m, f) = build_vm_driver(&mut int, 1, |mb, r, p| {
            let (tb, tp) =
                mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(top_fact())])?;
            let cond = if bad_bool {
                c_bool(mb, tb, true)?
            } else {
                c_int(mb, tb, 1)?
            };
            mb.set_region_results(tb, &[cond, tp[0]])?;
            Ok(mb.emit_theta(r, tb, p, &[top_fact()], Span::synthetic())?.1)
        })?;
        assert_vm_err(&m, &map_l, f, &map_in, atoms);
    }

    // 5. Prim type / bounds / unsupported errors
    type PrimCase = fn(&mut ModuleBuilder, RegionId) -> Result<ValueId, Box<dyn Error>>;
    let cases: [PrimCase; 12] = [
        |mb, r| {
            let i = c_int(mb, r, 1)?;
            e_prim(mb, r, PrimOp::Div, &[i, i])
        },
        |mb, r| {
            let i = c_int(mb, r, 1)?;
            e_prim(mb, r, PrimOp::TupleGet(0), &[i])
        },
        |mb, r| {
            let i = c_int(mb, r, 1)?;
            let t = e_prim(mb, r, PrimOp::TupleMake, &[i])?;
            e_prim(mb, r, PrimOp::TupleGet(5), &[t])
        },
        |mb, r| {
            let (a, z) = (e_prim(mb, r, PrimOp::ArrayMake, &[])?, c_int(mb, r, 0)?);
            e_prim(mb, r, PrimOp::ArrayGet, &[a, z])
        },
        |mb, r| {
            let (a, neg) = (e_prim(mb, r, PrimOp::ArrayMake, &[])?, c_int(mb, r, -1)?);
            e_prim(mb, r, PrimOp::ArrayGet, &[a, neg])
        },
        |mb, r| {
            let (a, z) = (e_prim(mb, r, PrimOp::ArrayMake, &[])?, c_int(mb, r, 0)?);
            e_prim(mb, r, PrimOp::ArraySet, &[a, z, z])
        },
        |mb, r| {
            let a = e_prim(mb, r, PrimOp::ArrayMake, &[])?;
            let (z, hi) = (c_int(mb, r, 0)?, c_int(mb, r, 5)?);
            e_prim(mb, r, PrimOp::ArraySlice, &[a, z, hi])
        },
        |mb, r| {
            let (mp, k) = (e_prim(mb, r, PrimOp::MapMake, &[])?, c_int(mb, r, 99)?);
            e_prim(mb, r, PrimOp::MapGet, &[mp, k])
        },
        |mb, r| {
            let (b, i) = (c_bool(mb, r, true)?, c_int(mb, r, 1)?);
            e_prim(mb, r, PrimOp::Add, &[b, i])
        },
        |mb, r| {
            let (i, b) = (c_int(mb, r, 1)?, c_bool(mb, r, true)?);
            e_prim(mb, r, PrimOp::And, &[i, b])
        },
        |mb, r| {
            let i = c_int(mb, r, 1)?;
            e_prim(mb, r, PrimOp::ArrayLen, &[i])
        },
        |mb, r| {
            let i = c_int(mb, r, 1)?;
            e_prim(mb, r, PrimOp::MapContains, &[i, i])
        },
    ];
    for c in cases {
        let (m, f) = build_vm_driver(&mut int, 1, |mb, r, _| Ok(vec![c(mb, r)?]))?;
        assert_vm_err(&m, &map_l, f, &map_in, atoms);
    }

    // 6. Output decode errors (unexpected atom, kind mismatch, non-Int/Atom elem, malformed Seq tuples)
    let ex_sym = map_l.exists_atom;
    let (m, f) = build_vm_driver(&mut int, 1, |mb, r, _| {
        Ok(vec![
            mb.emit_const(r, ConstVal::Atom(ex_sym), top_fact(), Span::synthetic())?
                .1,
        ])
    })?;
    assert_vm_err(&m, &map_l, f, &map_in, atoms);
    let (m, f) = build_vm_driver(&mut int, 1, |mb, r, _| Ok(vec![c_int(mb, r, 7)?]))?;
    assert_vm_err(&m, &map_l, f, &map_in, atoms);
    let (m, f) = build_vm_driver(&mut int, 1, |mb, r, _| {
        let mp = e_prim(mb, r, PrimOp::MapMake, &[])?;
        let (k, b) = (c_int(mb, r, 1)?, c_bool(mb, r, true)?);
        Ok(vec![e_prim(mb, r, PrimOp::MapSet, &[mp, k, b])?])
    })?;
    assert_vm_err(&m, &map_l, f, &map_in, atoms);
    let (m, f) = build_vm_driver(&mut int, 1, |mb, r, _| {
        let b = c_bool(mb, r, true)?;
        Ok(vec![e_prim(mb, r, PrimOp::ArrayMake, &[b])?])
    })?;
    assert_vm_err(&m, &rank_l, f, &rank_in, atoms);
    let seq_bad: [PrimCase; 4] = [
        |mb, r| {
            let i = c_int(mb, r, 1)?;
            e_prim(mb, r, PrimOp::ArrayMake, &[i])
        },
        |mb, r| {
            let i = c_int(mb, r, 1)?;
            let t = e_prim(mb, r, PrimOp::TupleMake, &[i])?;
            e_prim(mb, r, PrimOp::ArrayMake, &[t])
        },
        |mb, r| {
            let (b, i) = (c_bool(mb, r, true)?, c_int(mb, r, 1)?);
            let t = e_prim(mb, r, PrimOp::TupleMake, &[b, i])?;
            e_prim(mb, r, PrimOp::ArrayMake, &[t])
        },
        |mb, r| {
            let (i, b) = (c_int(mb, r, 1)?, c_bool(mb, r, true)?);
            let t = e_prim(mb, r, PrimOp::TupleMake, &[i, b])?;
            e_prim(mb, r, PrimOp::ArrayMake, &[t])
        },
    ];
    for c in seq_bad {
        let (m, f) = build_vm_driver(&mut int, 1, |mb, r, _| Ok(vec![c(mb, r)?]))?;
        assert_vm_err(&m, &seq_l, f, &seq_in, atoms);
    }

    // 7. Corrupt arena guards (region/node/const OOB + node output arity mismatch)
    let (mut m, f) = build_vm_driver(&mut int, 1, |mb, r, _| Ok(vec![c_int(mb, r, 1)?]))?;
    let mut m_reg = m.clone();
    if let Some(fd) = m_reg.funcs.get_mut(f) {
        fd.body = RegionId(999);
    }
    assert_vm_err(&m_reg, &map_l, f, &map_in, atoms);
    let mut m_node = m.clone();
    if let Some(reg) = m_node.regions.get_mut(RegionId(0)) {
        reg.nodes.push(NodeId(999));
    }
    assert_vm_err(&m_node, &map_l, f, &map_in, atoms);
    let mut m_const = m.clone();
    if let Some(nd) = m_const.nodes.get_mut(NodeId(0)) {
        nd.kind = NodeKind::Const(ConstId(999));
    }
    assert_vm_err(&m_const, &map_l, f, &map_in, atoms);
    if let Some(nd) = m.nodes.get_mut(NodeId(0)) {
        nd.outputs = IdSpan::new(0, 0);
    }
    assert_vm_err(&m, &map_l, f, &map_in, atoms);
    Ok(())
}
