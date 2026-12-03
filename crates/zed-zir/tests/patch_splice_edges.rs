//! Extended codec fuzzing, lowering branch coverage, and parity evaluation
//! edge tests for `zed-zir::patch` (`R4-01b/patch-splice`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    PatchDomainPrune, PatchEditKind, PatchEditSpec, PatchEvalAtoms, PatchEvalInput,
    PatchEvalResult, PatchEvalVal, PatchKeyPresence, PatchOpKind, PatchPlan, PatchPlanError,
    PatchTargetKind, PatchUpdateOp, SplicePlan, ZirModule, ZirType, decode_patch_plan,
    decode_splice_plan, encode_patch_plan, encode_splice_plan, eval_patch_plan, eval_splice_plan,
    lower_patch_plan_to_zir, lower_splice_plan_to_zir, validate_patch_plan, validate_splice_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn codec_exhaustive_truncation_and_tag_negative_controls() -> TestResult {
    let int = Interner::new();
    // Build a plan exercising static_target_len = Some(10) and ALL 4 PatchUpdateOp variants
    let plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(10),
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: false,
            may_emit_oob: true,
        },
        vec![
            PatchEditSpec::set(0, 0, 0, 5, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::update(
                1,
                1,
                0,
                PatchUpdateOp::Identity,
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::update(
                2,
                2,
                0,
                PatchUpdateOp::AddConst(3),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::update(
                3,
                3,
                0,
                PatchUpdateOp::MulConst(4),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::update(
                4,
                4,
                0,
                PatchUpdateOp::EmitFailureAtom(777),
                PatchKeyPresence::GuaranteedPresent,
            ),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let bytes = encode_patch_plan(&plan, &int);
    let mut dec_int = Interner::new();
    let round = decode_patch_plan(&bytes, &mut dec_int)?;
    assert_eq!(round.digest, plan.digest);
    assert_eq!(round.static_target_len, Some(10));

    // Every strict prefix truncation MUST fail cleanly without panicking!
    for cut in 0..bytes.len() {
        assert!(
            decode_patch_plan(&bytes[..cut], &mut dec_int).is_err(),
            "prefix cut={cut} unexpectedly succeeded"
        );
    }

    // Corrupt static_target_len option tag (byte index 10: magic 4 + ver 2 + op 1 + target 1 + key_ty 1 + val_ty 1)
    let mut bad_opt = bytes.clone();
    bad_opt[10] = 7;
    assert!(matches!(
        decode_patch_plan(&bad_opt, &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));

    // Corrupt edit[1]'s kind tag, update_op option tag, update_op variant tag, and presence tag
    // Header size with static_target_len=Some(10): 4+2+1+1+1+1+(1+8)+3+4 = 26 bytes
    // Edit 0 (Set): 4+8+1+8+1+(1+8)+1+1+1 = 34 bytes -> Edit 1 starts at 60!
    // Inside Edit 1 (Update(Identity)):
    //   +0..4 slot, +4..12 key, +12 is_seq_end, +13..21 rank, +21 kind, +22 value(0),
    //   +23 update_op_opt(1), +24 update_op_tag(1), +25 insert_origin_opt(0), +26 presence(1)
    for (offset, bad_val) in [(60 + 21, 99), (60 + 23, 9), (60 + 24, 99), (60 + 26, 99)] {
        let mut mutated = bytes.clone();
        mutated[offset] = bad_val;
        assert!(
            matches!(
                decode_patch_plan(&mutated, &mut dec_int),
                Err(PatchPlanError::Codec { .. })
            ),
            "expected Codec error at offset {offset}"
        );
    }

    // decode_splice_plan rejects a valid Patch payload
    assert_eq!(
        decode_splice_plan(&bytes, &mut dec_int),
        Err(PatchPlanError::ExpectedSpliceOp)
    );
    // Valid splice roundtrip with static_target_len
    let sp = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(4),
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::insert(0, 0, 0, 99, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::delete(1, 1, 0, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::update(
                2,
                2,
                0,
                PatchUpdateOp::Identity,
                PatchKeyPresence::GuaranteedPresent,
            ),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let sp_bytes = encode_splice_plan(&sp, &int);
    assert_eq!(
        decode_splice_plan(&sp_bytes, &mut dec_int)?
            .as_patch_plan()
            .digest,
        sp.as_patch_plan().digest
    );
    Ok(())
}

#[test]
fn lowering_and_eval_cover_all_rank_seq_and_overflow_branches() -> TestResult {
    let atoms = PatchEvalAtoms::canonical();
    let mut int = Interner::new();

    // 1. RankArray Splice lowering with ALL 4 kinds (Insert, Set, Update(Identity), Delete)
    let sp_all = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: false,
            may_emit_oob: true,
        },
        vec![
            PatchEditSpec::insert(0, 0, 0, 100, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::set(1, 0, 1, 10, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::update(
                2,
                1,
                0,
                PatchUpdateOp::Identity,
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::delete(3, 2, 0, PatchKeyPresence::GuaranteedPresent),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut m1 = ZirModule::new();
    let l1 = lower_splice_plan_to_zir(&mut m1, &sp_all, &mut int)?;
    assert!(l1.verify_digest(&m1, &int));
    assert_eq!(
        eval_splice_plan(
            &sp_all,
            &PatchEvalInput::RankArray(vec![
                PatchEvalVal::Int(1),
                PatchEvalVal::Int(2),
                PatchEvalVal::Int(3),
            ]),
            atoms,
        )?,
        PatchEvalResult::RankArray(vec![
            PatchEvalVal::Int(100),
            PatchEvalVal::Int(10),
            PatchEvalVal::Int(2),
        ])
    );
    // Runtime OOB on eval_rank_splice (entry edit at index 2 when len == 2)
    assert_eq!(
        eval_splice_plan(
            &sp_all,
            &PatchEvalInput::RankArray(vec![PatchEvalVal::Int(1), PatchEvalVal::Int(2)]),
            atoms,
        )?,
        PatchEvalResult::OutOfBounds(atoms.out_of_bounds)
    );

    // 2. Seq Patch lowering with Set + Update(Identity) + Delete
    let sq_p = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::set(0, 1, 0, 11, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::update(
                1,
                2,
                0,
                PatchUpdateOp::Identity,
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::delete(2, 3, 0, PatchKeyPresence::GuaranteedPresent),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut m2 = ZirModule::new();
    let l2 = lower_patch_plan_to_zir(&mut m2, &sq_p, &mut int)?;
    assert!(l2.verify_digest(&m2, &int));

    // 3. Seq Splice lowering with may_emit_missing == false (pruned!)
    let sq_s = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::set(0, 10, 0, 99, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::seq_insert(1, 10, 1, 5, 50, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::seq_end_insert(2, 0, 6, 51),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut m3 = ZirModule::new();
    let l3 = lower_splice_plan_to_zir(&mut m3, &sq_s, &mut int)?;
    assert!(l3.verify_digest(&m3, &int));

    // 4. Eval edge cases: existing Atom sticky failure, Map delete removing key,
    // AddConst/MulConst overflow, Seq duplicate input origin & insert origin collision,
    // Deferred FunctionOverride hitting divergent key
    let map_edge = PatchPlan::new(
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
        vec![
            PatchEditSpec::delete(0, 1, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::insert(1, 2, 0, 22, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                2,
                3,
                0,
                PatchUpdateOp::AddConst(1),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::update(
                3,
                4,
                0,
                PatchUpdateOp::MulConst(2),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::update(4, 5, 0, PatchUpdateOp::Identity, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let base_m = BTreeMap::from([
        (1, PatchEvalVal::Int(10)),       // deleted -> removed
        (3, PatchEvalVal::Int(i64::MAX)), // AddConst(1) -> overflow Atom(2)
        (4, PatchEvalVal::Int(i64::MAX)), // MulConst(2) -> overflow Atom(2)
        (5, PatchEvalVal::Atom(777)),     // sticky Atom(777)
    ]);
    let res_m = eval_patch_plan(&map_edge, &PatchEvalInput::Map(base_m), atoms)?;
    assert_eq!(
        res_m,
        PatchEvalResult::Map(BTreeMap::from([
            (2, PatchEvalVal::Int(22)),
            (3, PatchEvalVal::Atom(2)),
            (4, PatchEvalVal::Atom(2)),
            (5, PatchEvalVal::Atom(777)),
        ]))
    );

    // Duplicate origin key in input Seq -> Eval error
    assert!(matches!(
        eval_patch_plan(
            &sq_p,
            &PatchEvalInput::Seq(vec![(1, PatchEvalVal::Int(1)), (1, PatchEvalVal::Int(2))]),
            atoms,
        ),
        Err(PatchPlanError::Eval { .. })
    ));
    // Seq splice insert colliding with kept origin key 50
    assert!(matches!(
        eval_splice_plan(
            &sq_s,
            &PatchEvalInput::Seq(vec![(10, PatchEvalVal::Int(1)), (50, PatchEvalVal::Int(2)),]),
            atoms,
        ),
        Err(PatchPlanError::Eval { .. })
    ));
    // Seq splice insert colliding with earlier kept origin key 50
    assert!(matches!(
        eval_splice_plan(
            &sq_s,
            &PatchEvalInput::Seq(vec![(50, PatchEvalVal::Int(2)), (10, PatchEvalVal::Int(1)),]),
            atoms,
        ),
        Err(PatchPlanError::Eval { .. })
    ));

    // Deferred FunctionOverride forced on divergent key -> Eval error
    let fn_div = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::FunctionOverride,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![PatchEditSpec::update(
            0,
            999,
            0,
            PatchUpdateOp::AddConst(1),
            PatchKeyPresence::Dynamic,
        )],
        None,
        Span::synthetic(),
        &int,
    );
    let PatchEvalResult::FunctionOverlay(ov) = eval_patch_plan(
        &fn_div,
        &PatchEvalInput::FunctionOverride {
            base: BTreeMap::new(),
            divergent_keys: BTreeSet::from([999]),
        },
        atoms,
    )?
    else {
        return Err("expected FunctionOverlay".into());
    };
    assert!(matches!(ov.eval_at(999), Err(PatchPlanError::Eval { .. })));

    // Validator soundness negative controls (Round 2 fixes 3a, 3b, 3c):
    // (3a) Non-zero key on #end must be rejected with SeqEndNonZeroKey
    let mut bad_end_key = PatchEditSpec::seq_end_insert(0, 0, 10, 100);
    bad_end_key.key = 1;
    let p_3a = PatchPlan::new(
        PatchOpKind::Splice,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![bad_end_key],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_patch_plan(&p_3a),
        Err(PatchPlanError::SeqEndNonZeroKey { slot: 0, key: 1 })
    );

    // (3b) Contradictory PatchKeyPresence within the same key group (Patch & Splice)
    let p_3b = PatchPlan::new(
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
        vec![
            PatchEditSpec::set(0, 5, 0, 10, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::set(1, 5, 1, 20, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_patch_plan(&p_3b),
        Err(PatchPlanError::InconsistentKeyPresence {
            slot: 1,
            expected: PatchKeyPresence::GuaranteedPresent,
            got: PatchKeyPresence::Dynamic,
        })
    );
    let s_3b = SplicePlan::new(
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
            PatchEditSpec::set(0, 10, 0, 1, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::delete(1, 10, 1, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_splice_plan(&s_3b),
        Err(PatchPlanError::InconsistentKeyPresence {
            slot: 1,
            expected: PatchKeyPresence::GuaranteedPresent,
            got: PatchKeyPresence::Dynamic,
        })
    );

    // (3c) Update(EmitFailureAtom(_)) enters sticky GuaranteedFailed state:
    // subsequent Delete / Insert / Update without intervening Set MUST fail validation!
    let p_3c_del_ins = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::update(
                0,
                1,
                0,
                PatchUpdateOp::EmitFailureAtom(99),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::delete(1, 1, 1, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::insert(2, 1, 2, 10, PatchKeyPresence::GuaranteedPresent),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_patch_plan(&p_3c_del_ins),
        Err(PatchPlanError::StaticallyAlwaysFailingEdit {
            slot: 1,
            kind: PatchEditKind::Delete,
        })
    );
    let p_3c_ins = PatchPlan::new(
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
        vec![
            PatchEditSpec::update(
                0,
                1,
                0,
                PatchUpdateOp::EmitFailureAtom(99),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::insert(1, 1, 1, 10, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_patch_plan(&p_3c_ins),
        Err(PatchPlanError::StaticallyAlwaysFailingEdit {
            slot: 1,
            kind: PatchEditKind::Insert,
        })
    );
    let p_3c_upd = PatchPlan::new(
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
        vec![
            PatchEditSpec::insert(0, 1, 0, 5, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                1,
                1,
                1,
                PatchUpdateOp::EmitFailureAtom(99),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::update(
                2,
                1,
                2,
                PatchUpdateOp::AddConst(1),
                PatchKeyPresence::Dynamic,
            ),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_patch_plan(&p_3c_upd),
        Err(PatchPlanError::StaticallyAlwaysFailingEdit {
            slot: 2,
            kind: PatchEditKind::Update,
        })
    );
    let s_3c_del = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(3),
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::update(
                0,
                0,
                0,
                PatchUpdateOp::EmitFailureAtom(99),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::delete(1, 0, 1, PatchKeyPresence::GuaranteedPresent),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_splice_plan(&s_3c_del),
        Err(PatchPlanError::StaticallyAlwaysFailingEdit {
            slot: 1,
            kind: PatchEditKind::Delete,
        })
    );
    // Repairing GuaranteedFailed via Set restores GuaranteedPresent!
    let p_3c_repair = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::update(
                0,
                1,
                0,
                PatchUpdateOp::EmitFailureAtom(99),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::set(1, 1, 1, 42, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::delete(2, 1, 2, PatchKeyPresence::GuaranteedPresent),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(validate_patch_plan(&p_3c_repair), Ok(()));
    Ok(())
}
