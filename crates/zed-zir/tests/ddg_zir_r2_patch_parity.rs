//! Round-2 dynamic `PatchPlan` / `SplicePlan` RVSDG lowering & bit-exact
//! reference-vs-lowered-ZIR parity suite (`F-15`, `R5-03/ddg-zir-ir`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DynamicDeltaEntry, DynamicPatchSpec, EdgeFact, FuncId, ModuleBuilder, ParamSpec,
    PatchDomainPrune, PatchEditKind, PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal,
    PatchOpKind, PatchPlan, PatchPlanError, PatchTargetKind, PrimOp, SplicePlan, ValueId,
    ZirModule, ZirType, eval_dynamic_patch_plan, eval_lowered_dynamic_patch_zir, eval_patch_plan,
    eval_splice_plan, lower_patch_plan_to_zir, lower_splice_plan_to_zir,
};

type TestResult = Result<(), Box<dyn Error>>;

fn add_update_lambda(
    mb: &mut ModuleBuilder,
    int: &mut Interner,
    name: &str,
    mult: i64,
) -> Result<FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let sym = int.intern(name);
    let (fid, body, p) = mb.begin_function(
        sym,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    let (_, m_v) = mb.emit_const(
        body,
        ConstVal::Int(Int::from(mult)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, prod) = mb.emit_prim(
        body,
        PrimOp::Mul,
        &[p[0], m_v],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sum) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[prod, p[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(body, &[sum])?;
    Ok(fid)
}

#[test]
fn f15_r2_dynamic_map_and_rank_rvdsg_parity() -> TestResult {
    let mut int = Interner::new();
    let sp = Span::synthetic();
    let atoms = PatchEvalAtoms::canonical();

    // 1. Dynamic Map with real update_lambda (old * 10 + payload), sticky atoms, empty delta.
    let mut mb = ModuleBuilder::new();
    let upd_fid = add_update_lambda(&mut mb, &mut int, "mul10_add", 10)?;
    let mut m_spec = DynamicPatchSpec::new(ValueId(0))
        .with_version_edges(ValueId(1), ValueId(2))
        .with_update_lambda(upd_fid);
    m_spec.may_contain_insert = true;
    m_spec.may_contain_delete = true;
    m_spec.max_dynamic_edits = Some(16);
    let map_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(m_spec, &int);
    let mut m_mod = mb.finish();
    let m_low = lower_patch_plan_to_zir(&mut m_mod, &map_plan, &mut int)?;

    let base_map = PatchEvalInput::Map(BTreeMap::from([
        (1, PatchEvalVal::Int(5)),
        (2, PatchEvalVal::Int(20)),
        (3, PatchEvalVal::Atom(atoms.missing)),
    ]));
    assert!(matches!(
        eval_patch_plan(&map_plan, &base_map, atoms),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));

    let map_delta = vec![
        DynamicDeltaEntry {
            key: 1,
            kind: PatchEditKind::Update,
            value: 7,
        },
        DynamicDeltaEntry {
            key: 2,
            kind: PatchEditKind::Insert,
            value: 9,
        },
        DynamicDeltaEntry {
            key: 2,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 3,
            kind: PatchEditKind::Update,
            value: 4,
        },
        DynamicDeltaEntry {
            key: 4,
            kind: PatchEditKind::Insert,
            value: 40,
        },
        DynamicDeltaEntry {
            key: 4,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 5,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 6,
            kind: PatchEditKind::Update,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 3,
            kind: PatchEditKind::Set,
            value: 99,
        },
    ];
    let ref_m = eval_dynamic_patch_plan(
        &map_plan,
        &base_map,
        &map_delta,
        |o, p| PatchEvalVal::Int(o * 10 + p),
        atoms,
    )?;
    let zir_m = eval_lowered_dynamic_patch_zir(&m_mod, &m_low, &base_map, &map_delta, atoms)?;
    assert_eq!(ref_m, zir_m);
    assert_eq!(
        eval_dynamic_patch_plan(
            &map_plan,
            &base_map,
            &[],
            |o, p| PatchEvalVal::Int(o * 10 + p),
            atoms
        )?,
        eval_lowered_dynamic_patch_zir(&m_mod, &m_low, &base_map, &[], atoms)?
    );

    // Also cover Map pruned-all dynamic patch (no insert/delete/update flags) & max_dynamic_edits error.
    let mut pr_map_spec = DynamicPatchSpec::new(ValueId(0));
    pr_map_spec.keys_statically_in_domain = true;
    pr_map_spec.max_dynamic_edits = Some(1);
    let pr_map = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(pr_map_spec, &int);
    assert!(matches!(
        eval_dynamic_patch_plan(
            &pr_map,
            &base_map,
            &map_delta,
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        ),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));
    let mut pr_m_mod = ZirModule::new();
    let pr_m_low = lower_patch_plan_to_zir(&mut pr_m_mod, &pr_map, &mut int)?;
    let one_set = vec![DynamicDeltaEntry {
        key: 1,
        kind: PatchEditKind::Set,
        value: 77,
    }];
    assert_eq!(
        eval_dynamic_patch_plan(
            &pr_map,
            &base_map,
            &one_set,
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        )?,
        eval_lowered_dynamic_patch_zir(&pr_m_mod, &pr_m_low, &base_map, &one_set, atoms)?
    );

    // 2. Dynamic RankArray Splice parity + OOB short-circuit + domain-pruned RankArray Patch.
    let mut r_spec = DynamicPatchSpec::new(ValueId(0));
    r_spec.may_contain_insert = true;
    r_spec.may_contain_delete = true;
    r_spec.may_contain_update = true;
    let rank_splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: false,
            may_emit_oob: true,
        },
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(r_spec, &int);
    let base_rank = PatchEvalInput::RankArray(vec![
        PatchEvalVal::Int(10),
        PatchEvalVal::Atom(atoms.missing),
        PatchEvalVal::Int(30),
    ]);
    assert!(matches!(
        eval_splice_plan(&rank_splice, &base_rank, atoms),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));
    let mut r_mod = ZirModule::new();
    let r_low = lower_splice_plan_to_zir(&mut r_mod, &rank_splice, &mut int)?;
    let rank_delta = vec![
        DynamicDeltaEntry {
            key: 0,
            kind: PatchEditKind::Update,
            value: 5,
        },
        DynamicDeltaEntry {
            key: 1,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 3,
            kind: PatchEditKind::Insert,
            value: 99,
        },
        DynamicDeltaEntry {
            key: 2,
            kind: PatchEditKind::Set,
            value: 42,
        },
        DynamicDeltaEntry {
            key: 3,
            kind: PatchEditKind::Delete,
            value: 0,
        },
    ];
    let ref_r = eval_dynamic_patch_plan(
        &rank_splice.inner,
        &base_rank,
        &rank_delta,
        |o, p| PatchEvalVal::Int(o + p),
        atoms,
    )?;
    let zir_r = eval_lowered_dynamic_patch_zir(&r_mod, &r_low, &base_rank, &rank_delta, atoms)?;
    assert_eq!(ref_r, zir_r);
    let oob_delta = vec![
        DynamicDeltaEntry {
            key: 9,
            kind: PatchEditKind::Set,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 0,
            kind: PatchEditKind::Set,
            value: 2,
        },
    ];
    assert_eq!(
        eval_dynamic_patch_plan(
            &rank_splice.inner,
            &base_rank,
            &oob_delta,
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        )?,
        PatchEvalResult::OutOfBounds(atoms.out_of_bounds)
    );
    assert_eq!(
        eval_lowered_dynamic_patch_zir(&r_mod, &r_low, &base_rank, &oob_delta, atoms)?,
        PatchEvalResult::OutOfBounds(atoms.out_of_bounds)
    );

    let mut p_spec = DynamicPatchSpec::new(ValueId(0));
    p_spec.keys_statically_in_domain = true;
    let pruned_rank = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(p_spec, &int);
    let mut pr_mod = ZirModule::new();
    let pr_low = lower_patch_plan_to_zir(&mut pr_mod, &pruned_rank, &mut int)?;
    let pr_delta = vec![
        DynamicDeltaEntry {
            key: 0,
            kind: PatchEditKind::Set,
            value: 11,
        },
        DynamicDeltaEntry {
            key: 99,
            kind: PatchEditKind::Set,
            value: 22,
        },
    ];
    assert_eq!(
        eval_dynamic_patch_plan(
            &pruned_rank,
            &base_rank,
            &pr_delta,
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        )?,
        eval_lowered_dynamic_patch_zir(&pr_mod, &pr_low, &base_rank, &pr_delta, atoms)?
    );
    Ok(())
}

#[test]
fn f15_r2_dynamic_seq_parity_and_fail_closed_guards() -> TestResult {
    let mut int = Interner::new();
    let sp = Span::synthetic();
    let atoms = PatchEvalAtoms::canonical();

    let mut s_mb = ModuleBuilder::new();
    let s_upd = add_update_lambda(&mut s_mb, &mut int, "seq_upd", 2)?;
    let mut sp_spec = DynamicPatchSpec::new(ValueId(0)).with_update_lambda(s_upd);
    sp_spec.may_contain_delete = true;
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
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(sp_spec, &int);
    let mut s_mod = s_mb.finish();
    let s_low = lower_patch_plan_to_zir(&mut s_mod, &seq_patch, &mut int)?;
    let base_seq = PatchEvalInput::Seq(vec![
        (100, PatchEvalVal::Int(3)),
        (200, PatchEvalVal::Atom(atoms.exists)),
        (300, PatchEvalVal::Int(7)),
    ]);
    let seq_delta = vec![
        DynamicDeltaEntry {
            key: 100,
            kind: PatchEditKind::Update,
            value: 4,
        },
        DynamicDeltaEntry {
            key: 200,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 300,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 400,
            kind: PatchEditKind::Set,
            value: 88,
        },
        DynamicDeltaEntry {
            key: 500,
            kind: PatchEditKind::Update,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 600,
            kind: PatchEditKind::Delete,
            value: 0,
        },
    ];
    assert_eq!(
        eval_dynamic_patch_plan(
            &seq_patch,
            &base_seq,
            &seq_delta,
            |o, p| PatchEvalVal::Int(o * 2 + p),
            atoms
        )?,
        eval_lowered_dynamic_patch_zir(&s_mod, &s_low, &base_seq, &seq_delta, atoms)?
    );
    let empty_seq = PatchEvalInput::Seq(vec![]);
    let emp_delta = vec![DynamicDeltaEntry {
        key: 1,
        kind: PatchEditKind::Set,
        value: 5,
    }];
    assert_eq!(
        eval_dynamic_patch_plan(
            &seq_patch,
            &empty_seq,
            &emp_delta,
            |o, p| PatchEvalVal::Int(o * 2 + p),
            atoms
        )?,
        eval_lowered_dynamic_patch_zir(&s_mod, &s_low, &empty_seq, &emp_delta, atoms)?
    );

    // Dynamic Seq Splice parity (Insert + Set + MissingOrigin + pruned missing).
    let mut ss_spec = DynamicPatchSpec::new(ValueId(0));
    ss_spec.may_contain_insert = true;
    ss_spec.may_contain_delete = true;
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
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(ss_spec, &int);
    let mut ss_mod = ZirModule::new();
    let ss_low = lower_splice_plan_to_zir(&mut ss_mod, &seq_splice, &mut int)?;
    let ss_delta = vec![
        DynamicDeltaEntry {
            key: 100,
            kind: PatchEditKind::Insert,
            value: 77,
        },
        DynamicDeltaEntry {
            key: 300,
            kind: PatchEditKind::Set,
            value: 9,
        },
    ];
    assert_eq!(
        eval_dynamic_patch_plan(
            &seq_splice.inner,
            &base_seq,
            &ss_delta,
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        )?,
        eval_lowered_dynamic_patch_zir(&ss_mod, &ss_low, &base_seq, &ss_delta, atoms)?
    );
    let ss_miss = vec![
        DynamicDeltaEntry {
            key: 999,
            kind: PatchEditKind::Insert,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 100,
            kind: PatchEditKind::Set,
            value: 2,
        },
    ];
    assert_eq!(
        eval_dynamic_patch_plan(
            &seq_splice.inner,
            &base_seq,
            &ss_miss,
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        )?,
        PatchEvalResult::MissingOrigin(atoms.missing)
    );
    assert_eq!(
        eval_lowered_dynamic_patch_zir(&ss_mod, &ss_low, &base_seq, &ss_miss, atoms)?,
        PatchEvalResult::MissingOrigin(atoms.missing)
    );

    // Fail-closed guards: FunctionOverride dynamic lowering, missing/bad-arity update_lambda, static plan in dyn eval.
    let fn_dyn = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::FunctionOverride,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(DynamicPatchSpec::new(ValueId(0)), &int);
    let mut fn_mod = ZirModule::new();
    assert!(matches!(
        lower_patch_plan_to_zir(&mut fn_mod, &fn_dyn, &mut int),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));
    let mut oob_lam_mod = ZirModule::new();
    assert!(matches!(
        lower_patch_plan_to_zir(&mut oob_lam_mod, &seq_patch, &mut int),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));
    let mut bad_arity_mb = ModuleBuilder::new();
    let ba_sym = int.intern("bad_arity");
    let (_, ba_body, ba_p) = bad_arity_mb.begin_function(
        ba_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        sp,
    )?;
    bad_arity_mb.set_region_results(ba_body, &[ba_p[0]])?;
    let mut bad_arity_mod = bad_arity_mb.finish();
    assert!(matches!(
        lower_patch_plan_to_zir(&mut bad_arity_mod, &seq_patch, &mut int),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));

    let static_p = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    );
    let mut st_mod = ZirModule::new();
    let st_low = lower_patch_plan_to_zir(&mut st_mod, &static_p, &mut int)?;
    assert!(matches!(
        eval_dynamic_patch_plan(
            &static_p,
            &empty_seq,
            &[],
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        ),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));
    assert!(matches!(
        eval_lowered_dynamic_patch_zir(&st_mod, &st_low, &empty_seq, &[], atoms),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));
    assert!(matches!(
        eval_dynamic_patch_plan(
            &seq_patch,
            &PatchEvalInput::Map(BTreeMap::new()),
            &[],
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        ),
        Err(PatchPlanError::Eval { .. })
    ));

    // Cover eval_lowered_dynamic_patch_zir error paths (mismatched input + OOB driver FuncId).
    assert!(matches!(
        eval_lowered_dynamic_patch_zir(
            &s_mod,
            &s_low,
            &PatchEvalInput::Map(BTreeMap::new()),
            &[],
            atoms
        ),
        Err(PatchPlanError::Eval { .. })
    ));
    let mut bad_low = s_low.clone();
    bad_low.driver_fn = FuncId(999);
    assert!(matches!(
        eval_lowered_dynamic_patch_zir(&s_mod, &bad_low, &base_seq, &[], atoms),
        Err(PatchPlanError::Eval { .. })
    ));

    // Cover all domain-pruned & sticky/overflow branches in `eval_dynamic_patch_plan` vs ZIR!
    let mut pr_all_spec = DynamicPatchSpec::new(ValueId(0));
    pr_all_spec.may_contain_insert = true;
    pr_all_spec.may_contain_delete = true;
    pr_all_spec.may_contain_update = true;
    pr_all_spec.keys_statically_in_domain = true;
    let pr_map_full = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            ..PatchDomainPrune::pruned_all()
        },
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(pr_all_spec, &int);
    let sticky_map = PatchEvalInput::Map(BTreeMap::from([
        (1, PatchEvalVal::Int(i64::MAX)),
        (2, PatchEvalVal::Atom(atoms.missing)),
    ]));
    let sticky_map_delta = vec![
        DynamicDeltaEntry {
            key: 1,
            kind: PatchEditKind::Insert,
            value: 9,
        },
        DynamicDeltaEntry {
            key: 2,
            kind: PatchEditKind::Insert,
            value: 9,
        },
        DynamicDeltaEntry {
            key: 9,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 9,
            kind: PatchEditKind::Update,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 1,
            kind: PatchEditKind::Update,
            value: 1,
        },
    ];
    let mut pmf_mod = ZirModule::new();
    let pmf_low = lower_patch_plan_to_zir(&mut pmf_mod, &pr_map_full, &mut int)?;
    assert_eq!(
        eval_dynamic_patch_plan(
            &pr_map_full,
            &sticky_map,
            &sticky_map_delta,
            |o, p| PatchEvalVal::Int(o + p),
            atoms
        )?,
        eval_lowered_dynamic_patch_zir(&pmf_mod, &pmf_low, &sticky_map, &sticky_map_delta, atoms)?
    );

    // Disabled ops on Map, sticky Update on RankArray & Seq, and pruned-missing Seq Patch & Splice.
    let dis_map_spec = DynamicPatchSpec::new(ValueId(0));
    let dis_map = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(dis_map_spec, &int);
    let dis_delta = vec![
        DynamicDeltaEntry {
            key: 1,
            kind: PatchEditKind::Insert,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 1,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 1,
            kind: PatchEditKind::Update,
            value: 1,
        },
    ];
    let _ = eval_dynamic_patch_plan(
        &dis_map,
        &sticky_map,
        &dis_delta,
        |o, p| PatchEvalVal::Int(o + p),
        atoms,
    )?;

    let mut pr_rank_spec = DynamicPatchSpec::new(ValueId(0));
    pr_rank_spec.may_contain_update = true;
    pr_rank_spec.keys_statically_in_domain = true;
    let pr_rank = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(pr_rank_spec, &int);
    let rk_in = PatchEvalInput::RankArray(vec![
        PatchEvalVal::Atom(atoms.missing),
        PatchEvalVal::Int(5),
    ]);
    let rk_delta = vec![
        DynamicDeltaEntry {
            key: 0,
            kind: PatchEditKind::Update,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 0,
            kind: PatchEditKind::Insert,
            value: 1,
        },
    ];
    let _ = eval_dynamic_patch_plan(
        &pr_rank,
        &rk_in,
        &rk_delta,
        |o, p| PatchEvalVal::Int(o + p),
        atoms,
    )?;

    let mut pr_seq_spec = DynamicPatchSpec::new(ValueId(0));
    pr_seq_spec.may_contain_delete = true;
    pr_seq_spec.may_contain_update = true;
    pr_seq_spec.keys_statically_in_domain = true;
    let pr_seq_patch = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(pr_seq_spec, &int);
    let pr_seq_delta = vec![
        DynamicDeltaEntry {
            key: 100,
            kind: PatchEditKind::Set,
            value: 44,
        },
        DynamicDeltaEntry {
            key: 200,
            kind: PatchEditKind::Update,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 100,
            kind: PatchEditKind::Insert,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 999,
            kind: PatchEditKind::Delete,
            value: 0,
        },
        DynamicDeltaEntry {
            key: 999,
            kind: PatchEditKind::Update,
            value: 1,
        },
        DynamicDeltaEntry {
            key: 999,
            kind: PatchEditKind::Insert,
            value: 1,
        },
    ];
    let _ = eval_dynamic_patch_plan(
        &pr_seq_patch,
        &base_seq,
        &pr_seq_delta,
        |o, p| PatchEvalVal::Int(o + p),
        atoms,
    )?;

    let mut pr_ss_spec = DynamicPatchSpec::new(ValueId(0));
    pr_ss_spec.may_contain_insert = true;
    pr_ss_spec.keys_statically_in_domain = true;
    let pr_seq_splice = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(pr_ss_spec, &int);
    let _ = eval_dynamic_patch_plan(
        &pr_seq_splice.inner,
        &base_seq,
        &[DynamicDeltaEntry {
            key: 999,
            kind: PatchEditKind::Insert,
            value: 1,
        }],
        |o, p| PatchEvalVal::Int(o + p),
        atoms,
    )?;
    Ok(())
}

fn typed_insert_plan(int: &Interner, exists: bool) -> PatchPlan {
    let mut spec = DynamicPatchSpec::new(ValueId(0));
    spec.keys_statically_in_domain = true;
    spec.may_contain_insert = true;
    spec.max_dynamic_edits = Some(1);
    PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: exists,
            may_emit_missing: false,
            may_emit_oob: false,
        },
        vec![],
        None,
        Span::synthetic(),
        int,
    )
    .with_dynamic_delta(spec, int)
}

#[test]
fn typed_insert_still_requires_collision_handling() -> TestResult {
    let int = Interner::new();
    let entry = DynamicDeltaEntry {
        key: 1,
        kind: PatchEditKind::Insert,
        value: 9,
    };
    let base = PatchEvalInput::Map(BTreeMap::from([(1, PatchEvalVal::Int(3))]));
    let atoms = PatchEvalAtoms::canonical();
    for exists in [true, false] {
        let res = eval_dynamic_patch_plan(
            &typed_insert_plan(&int, exists),
            &base,
            &[entry],
            |_, p| PatchEvalVal::Int(p),
            atoms,
        );
        if exists {
            assert_eq!(
                res?,
                PatchEvalResult::Map(BTreeMap::from([(1, PatchEvalVal::Atom(atoms.exists))]))
            );
        } else {
            assert!(matches!(
                res,
                Err(PatchPlanError::InvalidDomainPrune { .. })
            ));
        }
    }
    Ok(())
}

#[test]
fn lowered_patch_respects_edit_budget() -> TestResult {
    let mut int = Interner::new();
    let mut module = ZirModule::new();
    let plan = typed_insert_plan(&int, true);
    let low = lower_patch_plan_to_zir(&mut module, &plan, &mut int)?;
    let entry = DynamicDeltaEntry {
        key: 1,
        kind: PatchEditKind::Insert,
        value: 9,
    };
    let base = PatchEvalInput::Map(BTreeMap::new());
    let atoms = PatchEvalAtoms::canonical();
    let delta = [entry, entry];
    for n in 0..=2 {
        let expected = eval_dynamic_patch_plan(
            &plan,
            &base,
            &delta[..n],
            |_, p| PatchEvalVal::Int(p),
            atoms,
        );
        assert_eq!(
            eval_lowered_dynamic_patch_zir(&module, &low, &base, &delta[..n], atoms),
            expected
        );
    }
    // Relax the evaluator's metadata copy to exercise the guard in the emitted driver.
    let mut unchecked = low;
    unchecked
        .plan
        .dynamic_delta
        .as_mut()
        .ok_or("missing spec")?
        .max_dynamic_edits = None;
    assert!(eval_lowered_dynamic_patch_zir(&module, &unchecked, &base, &delta, atoms).is_err());
    Ok(())
}

#[test]
fn patch_vm_rejects_wide_constants() -> TestResult {
    let mut int = Interner::new();
    let mut module = ZirModule::new();
    let low = lower_patch_plan_to_zir(&mut module, &typed_insert_plan(&int, true), &mut int)?;
    for (_, val) in module.consts.iter_enumerated_mut() {
        if matches!(val, ConstVal::Int(_)) {
            *val = ConstVal::Int(Int::from(u64::MAX));
        }
    }
    assert!(matches!(
        eval_lowered_dynamic_patch_zir(
            &module,
            &low,
            &PatchEvalInput::Map(BTreeMap::new()),
            &[],
            PatchEvalAtoms::canonical()
        ),
        Err(PatchPlanError::Eval { .. })
    ));
    Ok(())
}
