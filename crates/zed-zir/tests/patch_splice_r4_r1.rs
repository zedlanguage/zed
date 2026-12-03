//! Ring-R4 Round-1 remediation tests for `zed-zir::patch`:
//! 1. `FunctionOverride` lowers into a lazy RVSDG `Lambda` overlay (`is_zir_backed`)
//!    matching `eval_patch_plan` across untouched, `#set` replaced, tombstoned,
//!    deferred (`#insert`/`#delete`/`#update`), overflow, and divergent base keys.
//! 2. Arbitrary user atom IDs (`0`, `1`, `2`, `exists`, `missing`, `oob`,
//!    `deleted_sentinel`, `u32::MAX`) round-trip losslessly across `Map`,
//!    `RankArray`, `Seq`, and `FunctionOverride` (`Atom(0)` never deleted,
//!    `Atom(1)` never remapped to `4097`).
//! 3. `validate_patch_plan` / `validate_splice_plan` reject `PatchDomainPrune::pruned_all()`
//!    when `#update(EmitFailureAtom)` is unrepaired and reject `RankArray`
//!    `GuaranteedAbsent` / `Dynamic` entry edits without `may_emit_oob`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PatchDomainPrune, PatchEditSpec,
    PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal, PatchKeyPresence,
    PatchLoweredIr, PatchOpKind, PatchPlan, PatchPlanError, PatchTargetKind, PatchUpdateOp, PrimOp,
    RegionKind, SplicePlan, ValueId, ZirModule, ZirType, eval_lowered_patch_zir, eval_patch_plan,
    eval_splice_plan, lower_patch_plan_to_zir, lower_splice_plan_to_zir, validate_patch_plan,
    validate_splice_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

const fn fn_all_prune() -> PatchDomainPrune {
    PatchDomainPrune {
        may_emit_exists: true,
        may_emit_missing: true,
        may_emit_oob: false,
    }
}

#[test]
fn function_override_lazy_zir_lambda_overlay_matches_eval_patch_plan() -> TestResult {
    let mut interner = Interner::new();
    let atoms = PatchEvalAtoms::canonical();
    let sp = Span::synthetic();

    // Cover eager Set, eager [Set, Delete] tombstone on divergent key, eager [Set, Insert] sticky #exists,
    // eager [Set, Update(EmitFailureAtom), Delete/Insert] sticky atom, and 5 deferred groups
    // (exercising multi-level balanced binary deferred-group dispatch, overflow, and sticky atoms).
    let plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::FunctionOverride,
        ZirType::Int,
        ZirType::Int,
        None,
        fn_all_prune(),
        vec![
            // Key 10 (divergent in base!): eager Set(100) + Update(+5) -> 105 (never forces base!)
            PatchEditSpec::set(0, 10, 0, 100, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                1,
                10,
                1,
                PatchUpdateOp::AddConst(5),
                PatchKeyPresence::Dynamic,
            ),
            // Key 20 (divergent in base!): eager Set(200) + Delete -> Tombstone None (never forces base!)
            PatchEditSpec::set(2, 20, 0, 200, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(3, 20, 1, PatchKeyPresence::Dynamic),
            // Key 30 (divergent in base!): eager Set(300) + Delete + Insert(305) + Update(EmitFailureAtom(707))
            PatchEditSpec::set(4, 30, 0, 300, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(5, 30, 1, PatchKeyPresence::Dynamic),
            PatchEditSpec::insert(6, 30, 2, 305, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                7,
                30,
                3,
                PatchUpdateOp::EmitFailureAtom(707),
                PatchKeyPresence::Dynamic,
            ),
            // Key 40: deferred Insert(400) + Delete + Insert(405) -> 405 when absent, sticky #exists when present!
            PatchEditSpec::insert(8, 40, 0, 400, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(9, 40, 1, PatchKeyPresence::Dynamic),
            PatchEditSpec::insert(10, 40, 2, 405, PatchKeyPresence::Dynamic),
            // Key 50: deferred Delete -> None when Int, #missing when absent, sticky when atom
            PatchEditSpec::delete(11, 50, 0, PatchKeyPresence::Dynamic),
            // Key 60: deferred Update(Identity) + Update(MulConst(3)) -> 3*v or overflow Atom(2)
            PatchEditSpec::update(
                12,
                60,
                0,
                PatchUpdateOp::Identity,
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::update(
                13,
                60,
                1,
                PatchUpdateOp::MulConst(3),
                PatchKeyPresence::Dynamic,
            ),
            // Key 70: deferred Update(AddConst(10)) -> v + 10 or overflow Atom(2)
            PatchEditSpec::update(
                14,
                70,
                0,
                PatchUpdateOp::AddConst(10),
                PatchKeyPresence::Dynamic,
            ),
            // Key 80: deferred Update(EmitFailureAtom(909)) -> Atom(909)
            PatchEditSpec::update(
                15,
                80,
                0,
                PatchUpdateOp::EmitFailureAtom(909),
                PatchKeyPresence::GuaranteedPresent,
            ),
        ],
        None,
        sp,
        &interner,
    );

    let mut module = ZirModule::new();
    let lowered = lower_patch_plan_to_zir(&mut module, &plan, &mut interner)?;
    assert!(lowered.verify_digest(&module, &interner));

    let input_a = PatchEvalInput::FunctionOverride {
        base: BTreeMap::from([
            (1, PatchEvalVal::Int(11)),        // untouched Int
            (2, PatchEvalVal::Atom(0)),        // untouched Atom(0)
            (3, PatchEvalVal::Atom(1)),        // untouched Atom(1)
            (50, PatchEvalVal::Int(55)),       // deferred Delete -> None
            (60, PatchEvalVal::Int(7)),        // deferred MulConst(3) -> 21
            (70, PatchEvalVal::Int(i64::MAX)), // deferred AddConst(10) -> overflow Atom(2)
            (80, PatchEvalVal::Int(88)),       // deferred EmitFailureAtom(909)
        ]),
        divergent_keys: BTreeSet::from([10, 20, 30, 900]),
    };
    let input_b = PatchEvalInput::FunctionOverride {
        base: BTreeMap::from([
            (40, PatchEvalVal::Int(44)),   // deferred Insert on present -> #exists
            (50, PatchEvalVal::Atom(777)), // deferred Delete on sticky Atom(777) -> Atom(777)
            (60, PatchEvalVal::Int(i64::MAX)), // deferred MulConst(3) -> overflow Atom(2)
            (70, PatchEvalVal::Atom(0)),   // deferred Update on Atom(0) -> sticky Atom(0)
            (80, PatchEvalVal::Atom(1)),   // deferred Update on Atom(1) -> sticky Atom(1)
        ]),
        divergent_keys: BTreeSet::from([10, 20, 30, 70_000, 80]),
    };

    for inp in [&input_a, &input_b] {
        let PatchEvalResult::FunctionOverlay(ref_ov) = eval_patch_plan(&plan, inp, atoms)? else {
            return Err("expected ref FunctionOverlay".into());
        };
        let PatchEvalResult::FunctionOverlay(vm_ov) =
            eval_lowered_patch_zir(&module, &lowered, inp, atoms)?
        else {
            return Err("expected ZIR VM FunctionOverlay".into());
        };
        assert!(!ref_ov.is_zir_backed());
        assert!(vm_ov.is_zir_backed());
        assert_eq!(vm_ov, ref_ov);

        for key in [1, 2, 3, 9, 10, 20, 30, 40, 50, 60, 70, 80, 900, 70_000] {
            assert_eq!(
                vm_ov.eval_at(key),
                ref_ov.eval_at(key),
                "FunctionOverlay eval_at({key}) mismatch"
            );
        }
    }

    // Eager-only FunctionOverride plan (deferred_groups.is_empty() branch).
    let eager_only = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::FunctionOverride,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::set(0, 5, 0, 500, PatchKeyPresence::Dynamic)],
        None,
        sp,
        &interner,
    );
    let mut m_eag = ZirModule::new();
    let l_eag = lower_patch_plan_to_zir(&mut m_eag, &eager_only, &mut interner)?;
    let PatchEvalResult::FunctionOverlay(eag_vm) =
        eval_lowered_patch_zir(&m_eag, &l_eag, &input_a, atoms)?
    else {
        return Err("expected FunctionOverlay".into());
    };
    assert_eq!(eag_vm.eval_at(5)?, Some(PatchEvalVal::Int(500)));
    assert_eq!(eag_vm.eval_at(1)?, Some(PatchEvalVal::Int(11)));
    assert!(eag_vm.eval_at(900).is_err());

    // Indirect closure call inside ZIR VM + defensive error branches on non-Closure/bad-arity.
    exercise_indirect_closure_vm_branches(&l_eag, &input_a, atoms)?;
    Ok(())
}

fn exercise_indirect_closure_vm_branches(
    template: &PatchLoweredIr,
    fn_in: &PatchEvalInput,
    atoms: PatchEvalAtoms,
) -> TestResult {
    let sp = Span::synthetic();
    let any_f = EdgeFact::typed(ZirType::Int);

    // 1. Driver calling a local ZIR Lambda via Indirect Apply (exercises Closure arm in step_indirect_apply),
    // then returning an Int (exercises non-Closure error in decode_fn_overlay).
    {
        let mut mb = ModuleBuilder::new();
        let mut int = Interner::new();
        let (fid, body, p) = mb.begin_function(
            int.intern("drv"),
            &[ParamSpec::new(any_f.clone())],
            true,
            sp,
        )?;
        let (lb, lp) = mb.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())],
        )?;
        mb.set_region_results(lb, &[lp[0]])?;
        let clo = mb
            .emit_lambda(body, lb, 1, 1, &[p[0]], any_f.clone(), sp)?
            .1;
        let x = mb
            .emit_const(
                body,
                ConstVal::Int(zed_num::Int::from(7)),
                any_f.clone(),
                sp,
            )?
            .1;
        let called = mb
            .emit_apply(
                body,
                ApplyTarget::Indirect,
                &[clo, x],
                std::slice::from_ref(&any_f),
                sp,
            )?
            .1;
        mb.set_region_results(body, &called)?;
        let m = mb.finish();
        let mut l = template.clone();
        l.driver_fn = fid;
        assert!(matches!(
            eval_lowered_patch_zir(&m, &l, fn_in, atoms),
            Err(PatchPlanError::Eval { .. })
        ));
    }

    // 2. Indirect Apply on non-callable Int, missing callee, bad HostBaseFn key, and bad Closure arity fail closed.
    {
        let mut mb = ModuleBuilder::new();
        let mut int = Interner::new();
        let (fid, body, _) = mb.begin_function(
            int.intern("drv_noncall"),
            &[ParamSpec::new(any_f.clone())],
            true,
            sp,
        )?;
        let x = mb
            .emit_const(
                body,
                ConstVal::Int(zed_num::Int::from(1)),
                any_f.clone(),
                sp,
            )?
            .1;
        let out = mb
            .emit_apply(
                body,
                ApplyTarget::Indirect,
                &[x, x],
                std::slice::from_ref(&any_f),
                sp,
            )?
            .1;
        mb.set_region_results(body, &out)?;
        let m = mb.finish();
        let mut l = template.clone();
        l.driver_fn = fid;
        assert!(matches!(
            eval_lowered_patch_zir(&m, &l, fn_in, atoms),
            Err(PatchPlanError::Eval { .. })
        ));
    }
    exercise_more_indirect_and_overlay_errors(template, fn_in, atoms)?;
    Ok(())
}

fn exercise_more_indirect_and_overlay_errors(
    template: &PatchLoweredIr,
    fn_in: &PatchEvalInput,
    atoms: PatchEvalAtoms,
) -> TestResult {
    let sp = Span::synthetic();
    let any_f = EdgeFact::typed(ZirType::Int);

    // Wrong input variant for FunctionOverride fails closed.
    assert!(matches!(
        eval_lowered_patch_zir(
            &ZirModule::new(),
            template,
            &PatchEvalInput::Map(BTreeMap::new()),
            atoms
        ),
        Err(PatchPlanError::Eval { .. })
    ));

    // Indirect Apply with 0 inputs (missing callee), HostBaseFn with Bool arg, and Closure arity mismatch.
    for mode in 0..3 {
        let mut mb = ModuleBuilder::new();
        let mut int = Interner::new();
        let (fid, body, p) = mb.begin_function(
            int.intern("drv_bad_apply"),
            &[ParamSpec::new(any_f.clone())],
            true,
            sp,
        )?;
        let out = match mode {
            0 => {
                mb.emit_apply(
                    body,
                    ApplyTarget::Indirect,
                    &[],
                    std::slice::from_ref(&any_f),
                    sp,
                )?
                .1
            }
            1 => {
                let b = mb
                    .emit_const(body, ConstVal::Bool(true), any_f.clone(), sp)?
                    .1;
                mb.emit_apply(
                    body,
                    ApplyTarget::Indirect,
                    &[p[0], b],
                    std::slice::from_ref(&any_f),
                    sp,
                )?
                .1
            }
            _ => {
                let (lb, lp) =
                    mb.create_region(RegionKind::Lambda, &[ParamSpec::new(any_f.clone())])?;
                mb.set_region_results(lb, &[lp[0]])?;
                let clo = mb.emit_lambda(body, lb, 1, 1, &[], any_f.clone(), sp)?.1;
                let x = mb
                    .emit_const(
                        body,
                        ConstVal::Int(zed_num::Int::from(3)),
                        any_f.clone(),
                        sp,
                    )?
                    .1;
                mb.emit_apply(
                    body,
                    ApplyTarget::Indirect,
                    &[clo, x, x],
                    std::slice::from_ref(&any_f),
                    sp,
                )?
                .1
            }
        };
        mb.set_region_results(body, &out)?;
        let m = mb.finish();
        let mut l = template.clone();
        l.driver_fn = fid;
        assert!(matches!(
            eval_lowered_patch_zir(&m, &l, fn_in, atoms),
            Err(PatchPlanError::Eval { .. })
        ));
    }

    // Malformed Closure captures[1] (non-Map, non-Tuple map val, non-Bool tuple slot) & malformed Closure returns.
    for cap_mode in 0..6 {
        let mut mb = ModuleBuilder::new();
        let mut int = Interner::new();
        let (fid, body, p) = mb.begin_function(
            int.intern("drv_bad_clo"),
            &[ParamSpec::new(any_f.clone())],
            true,
            sp,
        )?;
        let one = mb
            .emit_const(
                body,
                ConstVal::Int(zed_num::Int::from(1)),
                any_f.clone(),
                sp,
            )?
            .1;
        let cap1 = match cap_mode {
            0 => one,
            1 => {
                let m0 = mb
                    .emit_prim(body, PrimOp::MapMake, &[], any_f.clone(), sp)?
                    .1;
                mb.emit_prim(body, PrimOp::MapSet, &[m0, one, one], any_f.clone(), sp)?
                    .1
            }
            2 => {
                let m0 = mb
                    .emit_prim(body, PrimOp::MapMake, &[], any_f.clone(), sp)?
                    .1;
                let bad_t = mb
                    .emit_prim(body, PrimOp::TupleMake, &[one, one], any_f.clone(), sp)?
                    .1;
                mb.emit_prim(body, PrimOp::MapSet, &[m0, one, bad_t], any_f.clone(), sp)?
                    .1
            }
            _ => {
                mb.emit_prim(body, PrimOp::MapMake, &[], any_f.clone(), sp)?
                    .1
            }
        };
        let param_cnt = if cap_mode == 3 { 2 } else { 1 };
        let mut lam_specs = vec![ParamSpec::new(any_f.clone()); (param_cnt as usize) + 2];
        let (lb, lp) = mb.create_region(RegionKind::Lambda, &lam_specs)?;
        lam_specs.clear();
        let lam_res = if cap_mode == 5 {
            mb.emit_prim(lb, PrimOp::TupleMake, &[lp[0], lp[0]], any_f.clone(), sp)?
                .1
        } else {
            lp[0]
        };
        mb.set_region_results(lb, &[lam_res])?;
        let clo = mb
            .emit_lambda(body, lb, param_cnt, 1, &[p[0], cap1], any_f.clone(), sp)?
            .1;
        mb.set_region_results(body, &[clo])?;
        let m = mb.finish();
        let mut l = template.clone();
        l.driver_fn = fid;
        let res = eval_lowered_patch_zir(&m, &l, fn_in, atoms);
        if cap_mode < 3 {
            assert!(matches!(res, Err(PatchPlanError::Eval { .. })));
        } else if let Ok(PatchEvalResult::FunctionOverlay(ov)) = res {
            assert!(matches!(ov.eval_at(1), Err(PatchPlanError::Eval { .. })));
        } else {
            return Err("expected FunctionOverlay for cap_mode >= 3".into());
        }
    }
    exercise_unassigned_operand_errors(template, fn_in, atoms)?;
    Ok(())
}

fn exercise_unassigned_operand_errors(
    template: &PatchLoweredIr,
    fn_in: &PatchEvalInput,
    atoms: PatchEvalAtoms,
) -> TestResult {
    let sp = Span::synthetic();
    let any_f = EdgeFact::typed(ZirType::Int);
    let ghost = ValueId(999);

    for kind_idx in 0..6 {
        let mut mb = ModuleBuilder::new();
        let mut int = Interner::new();
        let (fid, body, p) = mb.begin_function(
            int.intern("drv_ghost"),
            &[ParamSpec::new(any_f.clone())],
            true,
            sp,
        )?;
        let out = match kind_idx {
            0 => {
                mb.emit_prim(body, PrimOp::Not, &[ghost], any_f.clone(), sp)?
                    .1
            }
            1 => {
                let (lb, lp) =
                    mb.create_region(RegionKind::Lambda, &[ParamSpec::new(any_f.clone())])?;
                mb.set_region_results(lb, &[lp[0]])?;
                mb.emit_lambda(body, lb, 1, 1, &[ghost], any_f.clone(), sp)?
                    .1
            }
            2 => {
                let b0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
                let b1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
                mb.set_region_results(b0, &[p[0]])?;
                mb.set_region_results(b1, &[p[0]])?;
                mb.emit_gamma(
                    body,
                    ghost,
                    &[],
                    &[b0, b1],
                    std::slice::from_ref(&any_f),
                    sp,
                )?
                .1[0]
            }
            3 => {
                let tb = mb
                    .create_region(RegionKind::ThetaBody, &[ParamSpec::new(any_f.clone())])?
                    .0;
                mb.set_region_results(tb, &[p[0], p[0]])?;
                mb.emit_theta(body, tb, &[ghost], std::slice::from_ref(&any_f), sp)?
                    .1[0]
            }
            4 => {
                mb.emit_apply(
                    body,
                    ApplyTarget::Indirect,
                    &[ghost, p[0]],
                    std::slice::from_ref(&any_f),
                    sp,
                )?
                .1[0]
            }
            _ => {
                mb.emit_apply(
                    body,
                    ApplyTarget::Indirect,
                    &[p[0], ghost],
                    std::slice::from_ref(&any_f),
                    sp,
                )?
                .1[0]
            }
        };
        mb.set_region_results(body, &[out])?;
        let m = mb.finish();
        let mut l = template.clone();
        l.driver_fn = fid;
        assert!(matches!(
            eval_lowered_patch_zir(&m, &l, fn_in, atoms),
            Err(PatchPlanError::Eval { .. })
        ));
    }
    Ok(())
}

#[test]
fn user_atoms_zero_one_and_reserved_roundtrip_losslessly_across_all_targets() -> TestResult {
    let mut interner = Interner::new();
    // Pre-intern "__zed_patch_deleted" at SymId(0) so SymId(0) directly tests the former sentinel!
    let former_deleted_sym = interner.intern("__zed_patch_deleted");
    assert_eq!(former_deleted_sym.0, 0);
    let atoms = PatchEvalAtoms::canonical();
    let sp = Span::synthetic();

    // Lower a sample plan first to discover exact SymIds of exists_atom, missing_atom, oob_atom.
    let probe_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &interner,
    );
    let probe_low = lower_patch_plan_to_zir(&mut ZirModule::new(), &probe_plan, &mut interner)?;
    let tricky_ids = [
        0u32,
        1,
        2,
        probe_low.exists_atom.0,
        probe_low.missing_atom.0,
        probe_low.oob_atom.0,
        former_deleted_sym.0,
        atoms.exists,
        atoms.missing,
        atoms.out_of_bounds,
        u32::MAX,
    ];

    // 1. Map patch with untouched & sticky user atoms.
    let map_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        fn_all_prune(),
        vec![
            PatchEditSpec::set(0, 100, 0, 42, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(1, 200, 0, PatchKeyPresence::Dynamic),
        ],
        None,
        sp,
        &interner,
    );
    let mut m_mod = ZirModule::new();
    let m_low = lower_patch_plan_to_zir(&mut m_mod, &map_plan, &mut interner)?;
    let mut base_map = BTreeMap::new();
    for (idx, &aid) in tricky_ids.iter().enumerate() {
        base_map.insert(idx as i64, PatchEvalVal::Atom(aid));
    }
    base_map.insert(200, PatchEvalVal::Int(99));
    let m_in = PatchEvalInput::Map(base_map);
    let m_vm = eval_lowered_patch_zir(&m_mod, &m_low, &m_in, atoms)?;
    let m_ref = eval_patch_plan(&map_plan, &m_in, atoms)?;
    assert_eq!(m_vm, m_ref);

    // 2. RankArray patch & splice preserving every tricky atom ID verbatim.
    let rank_items: Vec<PatchEvalVal> =
        tricky_ids.iter().copied().map(PatchEvalVal::Atom).collect();
    let r_len = rank_items.len() as u64;
    let rank_patch = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(r_len),
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::update(
            0,
            0,
            0,
            PatchUpdateOp::AddConst(5),
            PatchKeyPresence::GuaranteedPresent,
        )],
        None,
        sp,
        &interner,
    );
    let mut rp_mod = ZirModule::new();
    let rp_low = lower_patch_plan_to_zir(&mut rp_mod, &rank_patch, &mut interner)?;
    let r_in = PatchEvalInput::RankArray(rank_items);
    assert_eq!(
        eval_lowered_patch_zir(&rp_mod, &rp_low, &r_in, atoms)?,
        eval_patch_plan(&rank_patch, &r_in, atoms)?
    );

    let rank_splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(r_len),
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::insert(
            0,
            1,
            0,
            77,
            PatchKeyPresence::GuaranteedPresent,
        )],
        None,
        sp,
        &interner,
    );
    let mut rs_mod = ZirModule::new();
    let rs_low = lower_splice_plan_to_zir(&mut rs_mod, &rank_splice, &mut interner)?;
    assert_eq!(
        eval_lowered_patch_zir(&rs_mod, &rs_low, &r_in, atoms)?,
        eval_splice_plan(&rank_splice, &r_in, atoms)?
    );

    // 3. Seq patch WITH Delete + Seq splice WITH Delete: Atom(0) MUST NEVER be deleted!
    let mut seq_entries: Vec<(i64, PatchEvalVal)> = tricky_ids
        .iter()
        .enumerate()
        .map(|(i, &aid)| (i as i64 + 1, PatchEvalVal::Atom(aid)))
        .collect();
    seq_entries.push((500, PatchEvalVal::Int(555)));
    let seq_in = PatchEvalInput::Seq(seq_entries);

    let seq_patch = PatchPlan::new(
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
        vec![PatchEditSpec::delete(0, 500, 0, PatchKeyPresence::Dynamic)],
        None,
        sp,
        &interner,
    );
    let mut sp_mod = ZirModule::new();
    let sp_low = lower_patch_plan_to_zir(&mut sp_mod, &seq_patch, &mut interner)?;
    let sp_vm = eval_lowered_patch_zir(&sp_mod, &sp_low, &seq_in, atoms)?;
    let sp_ref = eval_patch_plan(&seq_patch, &seq_in, atoms)?;
    assert_eq!(sp_vm, sp_ref);
    let PatchEvalResult::Seq(ref kept_seq) = sp_vm else {
        return Err("expected Seq".into());
    };
    assert_eq!(kept_seq.len(), tricky_ids.len());
    assert_eq!(kept_seq[0], (1, PatchEvalVal::Atom(0)));
    assert_eq!(kept_seq[1], (2, PatchEvalVal::Atom(1)));

    let seq_splice = SplicePlan::new(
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
            PatchEditSpec::seq_insert(0, 1, 0, 999, 9000, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(1, 500, 0, PatchKeyPresence::Dynamic),
        ],
        None,
        sp,
        &interner,
    );
    let mut ss_mod = ZirModule::new();
    let ss_low = lower_splice_plan_to_zir(&mut ss_mod, &seq_splice, &mut interner)?;
    assert_eq!(
        eval_lowered_patch_zir(&ss_mod, &ss_low, &seq_in, atoms)?,
        eval_splice_plan(&seq_splice, &seq_in, atoms)?
    );
    Ok(())
}

#[test]
fn validator_rejects_unpruned_emit_failure_atom_and_rank_absent_without_oob() -> TestResult {
    let interner = Interner::new();
    let sp = Span::synthetic();

    // 1. Unrepaired EmitFailureAtom under PatchDomainPrune::pruned_all() MUST fail on Patch & Splice.
    for target in [
        PatchTargetKind::Map,
        PatchTargetKind::FunctionOverride,
        PatchTargetKind::RankArray,
        PatchTargetKind::Seq,
    ] {
        let static_len = (target == PatchTargetKind::RankArray).then_some(4);
        let bad_patch = PatchPlan::new(
            PatchOpKind::Patch,
            target,
            ZirType::Int,
            ZirType::Int,
            static_len,
            PatchDomainPrune::pruned_all(),
            vec![PatchEditSpec::update(
                0,
                0,
                0,
                PatchUpdateOp::EmitFailureAtom(77),
                PatchKeyPresence::GuaranteedPresent,
            )],
            None,
            sp,
            &interner,
        );
        assert!(
            matches!(
                validate_patch_plan(&bad_patch),
                Err(PatchPlanError::InvalidDomainPrune { .. })
            ),
            "expected InvalidDomainPrune for {target:?}"
        );
    }

    let bad_splice_fail = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(4),
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::update(
            0,
            0,
            0,
            PatchUpdateOp::EmitFailureAtom(77),
            PatchKeyPresence::GuaranteedPresent,
        )],
        None,
        sp,
        &interner,
    );
    assert!(matches!(
        validate_splice_plan(&bad_splice_fail),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));

    // Repaired [Update(EmitFailureAtom), Set] on Splice succeeds under pruned_all().
    let repaired_splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(4),
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::update(
                0,
                0,
                0,
                PatchUpdateOp::EmitFailureAtom(77),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::set(1, 0, 1, 10, PatchKeyPresence::GuaranteedPresent),
        ],
        None,
        sp,
        &interner,
    );
    assert_eq!(validate_splice_plan(&repaired_splice), Ok(()));

    // 2. RankArray Splice & Patch with GuaranteedAbsent (or Dynamic) entry edit MUST require may_emit_oob.
    for presence in [
        PatchKeyPresence::GuaranteedAbsent,
        PatchKeyPresence::Dynamic,
    ] {
        let bad_rank_sp = SplicePlan::new(
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(4),
            PatchDomainPrune::pruned_all(),
            vec![PatchEditSpec::set(0, 1, 0, 99, presence)],
            None,
            sp,
            &interner,
        );
        assert!(matches!(
            validate_splice_plan(&bad_rank_sp),
            Err(PatchPlanError::InvalidDomainPrune { .. })
        ));

        let ok_rank_sp = SplicePlan::new(
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(4),
            PatchDomainPrune {
                may_emit_exists: false,
                may_emit_missing: false,
                may_emit_oob: true,
            },
            vec![PatchEditSpec::set(0, 1, 0, 99, presence)],
            None,
            sp,
            &interner,
        );
        assert_eq!(validate_splice_plan(&ok_rank_sp), Ok(()));

        let bad_rank_p = PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(4),
            PatchDomainPrune::pruned_all(),
            vec![PatchEditSpec::set(0, 1, 0, 99, presence)],
            None,
            sp,
            &interner,
        );
        assert!(matches!(
            validate_patch_plan(&bad_rank_p),
            Err(PatchPlanError::InvalidDomainPrune { .. })
        ));
    }

    // Pure tail-gap Insert at idx == static_target_len with GuaranteedAbsent is valid without OOB.
    let tail_gap_ins = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(3),
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::insert(
            0,
            3,
            0,
            99,
            PatchKeyPresence::GuaranteedAbsent,
        )],
        None,
        sp,
        &interner,
    );
    assert_eq!(validate_splice_plan(&tail_gap_ins), Ok(()));
    Ok(())
}
