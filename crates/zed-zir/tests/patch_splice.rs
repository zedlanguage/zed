//! Exhaustive validation, α-invariant BLAKE3 hashing, anti-OOM binary codec,
//! RVSDG lowering (`validate_module` + `verify_rc_balance`), and deterministic
//! parity evaluation tests for `zed-zir::patch` (`R4-01b/patch-splice`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    EvalFunctionSlot, PATCH_CODEC_MAGIC, PATCH_EVAL_ATOM_EXISTS, PATCH_EVAL_ATOM_MISSING,
    PATCH_EVAL_ATOM_OOB, PatchDomainPrune, PatchEditKind, PatchEditSpec, PatchEvalAtoms,
    PatchEvalInput, PatchEvalResult, PatchEvalVal, PatchKeyPresence, PatchOpKind, PatchPlan,
    PatchPlanError, PatchTargetKind, PatchUpdateOp, SplicePlan, ZirModule, ZirType,
    compute_patch_plan_digest, compute_splice_plan_digest, decode_patch_plan, decode_splice_plan,
    encode_patch_plan, encode_splice_plan, eval_patch_plan, eval_splice_plan,
    lower_patch_plan_to_zir, lower_splice_plan_to_zir, validate_patch_plan, validate_splice_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

fn map_plan_sample(interner: &mut Interner) -> PatchPlan {
    let mut e0 = PatchEditSpec::insert(0, 1, 0, 10, PatchKeyPresence::Dynamic);
    e0.debug_name = Some(interner.intern("ins_1"));
    let e1 = PatchEditSpec::set(1, 2, 0, 20, PatchKeyPresence::Dynamic);
    let e2 = PatchEditSpec::delete(2, 3, 0, PatchKeyPresence::Dynamic);
    let e3 = PatchEditSpec::update(
        3,
        4,
        0,
        PatchUpdateOp::AddConst(5),
        PatchKeyPresence::GuaranteedPresent,
    );
    let e4 = PatchEditSpec::insert(4, 5, 0, 99, PatchKeyPresence::Dynamic);
    let e5 = PatchEditSpec::set(5, 5, 1, 50, PatchKeyPresence::Dynamic); // repairs #exists!
    let e6 = PatchEditSpec::update(
        6,
        6,
        0,
        PatchUpdateOp::EmitFailureAtom(900),
        PatchKeyPresence::GuaranteedPresent,
    );
    PatchPlan::new(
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
        vec![e0, e1, e2, e3, e4, e5, e6],
        Some(interner.intern("map_patch_sample")),
        Span::new(FileId(1), BytePos(10), BytePos(40)),
        interner,
    )
}

#[test]
fn validator_positive_and_exhaustive_negative_controls() -> TestResult {
    let mut int = Interner::new();
    let ok_map = map_plan_sample(&mut int);
    assert_eq!(validate_patch_plan(&ok_map), Ok(()));
    assert_eq!(ok_map.edit_count(), 7);
    assert!(ok_map.domain_prune.has_any_failure_atom());
    assert!(!PatchDomainPrune::pruned_all().has_any_failure_atom());

    // 1. Splice on Map / FunctionOverride rejected
    let bad_target = PatchPlan::new(
        PatchOpKind::Splice,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_patch_plan(&bad_target),
        Err(PatchPlanError::SpliceUnsupportedTarget {
            target: PatchTargetKind::Map
        })
    );
    // SplicePlan wrapping PatchOpKind::Patch rejected
    assert_eq!(
        validate_splice_plan(&SplicePlan {
            inner: ok_map.clone()
        }),
        Err(PatchPlanError::ExpectedSpliceOp)
    );

    // 2. Invalid edit slot & unsorted/duplicate edits
    let mut bad_slot = ok_map.clone();
    bad_slot.edits[0].slot = 9;
    assert_eq!(
        validate_patch_plan(&bad_slot),
        Err(PatchPlanError::InvalidEditSlot {
            expected: 0,
            got: 9
        })
    );
    let unsorted = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![
            PatchEditSpec::set(0, 5, 0, 1, PatchKeyPresence::Dynamic),
            PatchEditSpec::set(1, 5, 0, 2, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_patch_plan(&unsorted),
        Err(PatchPlanError::UnsortedOrDuplicateEdit { slot: 1 })
    );

    // 3. Rank-level #insert / #delete under Patch rejected
    for kind in [PatchEditKind::Insert, PatchEditKind::Delete] {
        let edit = match kind {
            PatchEditKind::Insert => PatchEditSpec::insert(0, 0, 0, 1, PatchKeyPresence::Dynamic),
            _ => PatchEditSpec::delete(0, 0, 0, PatchKeyPresence::GuaranteedPresent),
        };
        let p = PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(4),
            PatchDomainPrune::pruned_all(),
            vec![edit],
            None,
            Span::synthetic(),
            &int,
        );
        assert_eq!(
            validate_patch_plan(&p),
            Err(PatchPlanError::RankLevelInsertDelete { slot: 0 })
        );
    }

    // 4. Seq Patch #insert rejected
    let seq_ins = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![PatchEditSpec::insert(
            0,
            1,
            0,
            10,
            PatchKeyPresence::GuaranteedAbsent,
        )],
        None,
        Span::synthetic(),
        &int,
    );
    assert_eq!(
        validate_patch_plan(&seq_ins),
        Err(PatchPlanError::SeqPatchInsertRejected { slot: 0 })
    );

    // 5. #end outside Seq splice & #end non-insert & missing/unexpected/duplicate insert_origin_key
    let mut end_map = PatchEditSpec::set(0, 0, 0, 1, PatchKeyPresence::Dynamic);
    end_map.is_seq_end = true;
    assert_eq!(
        validate_patch_plan(&PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune::pruned_all(),
            vec![end_map],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::SeqEndOutsideSeqSplice { slot: 0 })
    );
    let mut end_del = PatchEditSpec::delete(0, 0, 0, PatchKeyPresence::GuaranteedPresent);
    end_del.is_seq_end = true;
    assert_eq!(
        validate_splice_plan(&SplicePlan::new(
            PatchTargetKind::Seq,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune::pruned_all(),
            vec![end_del],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::SeqEndEntryEdit { slot: 0 })
    );
    assert_eq!(
        validate_splice_plan(&SplicePlan::new(
            PatchTargetKind::Seq,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune::pruned_all(),
            vec![PatchEditSpec::insert(
                0,
                1,
                0,
                10,
                PatchKeyPresence::GuaranteedPresent,
            )],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::MissingInsertOriginKey { slot: 0 })
    );
    assert_eq!(
        validate_splice_plan(&SplicePlan::new(
            PatchTargetKind::Seq,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune::pruned_all(),
            vec![
                PatchEditSpec::seq_end_insert(0, 0, 1, 77),
                PatchEditSpec::seq_end_insert(1, 1, 2, 77),
            ],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::DuplicateInsertOriginKey {
            slot: 1,
            origin_key: 77
        })
    );
    let mut unexp_orig = PatchEditSpec::set(0, 1, 0, 2, PatchKeyPresence::Dynamic);
    unexp_orig.insert_origin_key = Some(5);
    assert_eq!(
        validate_patch_plan(&PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune::pruned_all(),
            vec![unexp_orig],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::UnexpectedInsertOriginKey { slot: 0 })
    );

    // 6. Malformed payload & static OOB on RankArray
    let mut bad_pay = PatchEditSpec::delete(0, 1, 0, PatchKeyPresence::GuaranteedPresent);
    bad_pay.value = Some(9);
    assert_eq!(
        validate_patch_plan(&PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune::pruned_all(),
            vec![bad_pay],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::MalformedEditPayload {
            slot: 0,
            kind: PatchEditKind::Delete
        })
    );
    assert_eq!(
        validate_patch_plan(&PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(3),
            PatchDomainPrune::pruned_all(),
            vec![PatchEditSpec::set(
                0,
                3,
                0,
                9,
                PatchKeyPresence::GuaranteedPresent
            )],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::StaticOutOfBounds {
            slot: 0,
            key: 3,
            len: Some(3)
        })
    );
    assert_eq!(
        validate_splice_plan(&SplicePlan::new(
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(3),
            PatchDomainPrune::pruned_all(),
            vec![PatchEditSpec::insert(
                0,
                -1,
                0,
                9,
                PatchKeyPresence::GuaranteedPresent
            )],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::StaticOutOfBounds {
            slot: 0,
            key: -1,
            len: Some(3)
        })
    );

    // 7. Statically always-failing edits (insert on GuaranteedPresent, delete/update on GuaranteedAbsent,
    // double delete, double insert on Dynamic, Seq splice on GuaranteedAbsent)
    let always_fail_cases: Vec<Vec<PatchEditSpec>> = vec![
        vec![PatchEditSpec::insert(
            0,
            1,
            0,
            1,
            PatchKeyPresence::GuaranteedPresent,
        )],
        vec![PatchEditSpec::delete(
            0,
            1,
            0,
            PatchKeyPresence::GuaranteedAbsent,
        )],
        vec![PatchEditSpec::update(
            0,
            1,
            0,
            PatchUpdateOp::Identity,
            PatchKeyPresence::GuaranteedAbsent,
        )],
        vec![
            PatchEditSpec::delete(0, 1, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(1, 1, 1, PatchKeyPresence::Dynamic),
        ],
        vec![
            PatchEditSpec::insert(0, 1, 0, 1, PatchKeyPresence::Dynamic),
            PatchEditSpec::insert(1, 1, 1, 2, PatchKeyPresence::Dynamic),
        ],
    ];
    for edits in always_fail_cases {
        let p = PatchPlan::new(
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
            edits,
            None,
            Span::synthetic(),
            &int,
        );
        assert!(matches!(
            validate_patch_plan(&p),
            Err(PatchPlanError::StaticallyAlwaysFailingEdit { .. })
        ));
    }
    // Splice always-failing: Seq on GuaranteedAbsent, and double delete/update after delete
    assert!(matches!(
        validate_splice_plan(&SplicePlan::new(
            PatchTargetKind::Seq,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune {
                may_emit_exists: false,
                may_emit_missing: true,
                may_emit_oob: false,
            },
            vec![PatchEditSpec::delete(
                0,
                1,
                0,
                PatchKeyPresence::GuaranteedAbsent
            )],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::StaticallyAlwaysFailingEdit { .. })
    ));
    assert!(matches!(
        validate_splice_plan(&SplicePlan::new(
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(3),
            PatchDomainPrune::pruned_all(),
            vec![
                PatchEditSpec::delete(0, 1, 0, PatchKeyPresence::GuaranteedPresent),
                PatchEditSpec::update(
                    1,
                    1,
                    1,
                    PatchUpdateOp::AddConst(1),
                    PatchKeyPresence::GuaranteedPresent
                ),
            ],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::StaticallyAlwaysFailingEdit { .. })
    ));

    // 8. Domain-pruning violations
    let mut bad_dp1 = ok_map.clone();
    bad_dp1.domain_prune.may_emit_oob = true;
    assert!(matches!(
        validate_patch_plan(&bad_dp1),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));
    let mut bad_dp2 = ok_map.clone();
    bad_dp2.domain_prune.may_emit_exists = false;
    assert!(matches!(
        validate_patch_plan(&bad_dp2),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));
    let mut bad_dp3 = ok_map.clone();
    bad_dp3.domain_prune.may_emit_missing = false;
    assert!(matches!(
        validate_patch_plan(&bad_dp3),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));
    assert!(matches!(
        validate_splice_plan(&SplicePlan::new(
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(3),
            PatchDomainPrune {
                may_emit_exists: true,
                may_emit_missing: false,
                may_emit_oob: false,
            },
            vec![],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));
    assert!(matches!(
        validate_splice_plan(&SplicePlan::new(
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune::pruned_all(),
            vec![PatchEditSpec::set(0, 0, 0, 1, PatchKeyPresence::Dynamic)],
            None,
            Span::synthetic(),
            &int,
        )),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));
    Ok(())
}

#[test]
fn alpha_invariant_hashing_and_anti_oom_codec_roundtrip() -> TestResult {
    let mut int_a = Interner::new();
    let mut int_b = Interner::new();
    // Shift SymId numbers in int_b before constructing identical semantic plan
    let _ = int_b.intern("noise_sym_0");
    let _ = int_b.intern("noise_sym_1");
    let _ = int_b.intern("noise_sym_2");

    let tag_a = int_a.intern("ok");
    let tag_b = int_b.intern("ok");
    assert_ne!(tag_a, tag_b);

    let mut e_a = PatchEditSpec::update(
        0,
        10,
        0,
        PatchUpdateOp::MulConst(3),
        PatchKeyPresence::GuaranteedPresent,
    );
    e_a.debug_name = Some(int_a.intern("alpha_name"));
    let mut e_b = PatchEditSpec::update(
        0,
        10,
        0,
        PatchUpdateOp::MulConst(3),
        PatchKeyPresence::GuaranteedPresent,
    );
    e_b.debug_name = Some(int_b.intern("renamed_beta"));

    let plan_a = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(tag_a))]),
        None,
        PatchDomainPrune::pruned_all(),
        vec![e_a],
        Some(int_a.intern("plan_a")),
        Span::new(FileId(1), BytePos(1), BytePos(9)),
        &int_a,
    );
    let plan_b = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(tag_b))]),
        None,
        PatchDomainPrune::pruned_all(),
        vec![e_b],
        Some(int_b.intern("completely_different")),
        Span::new(FileId(99), BytePos(500), BytePos(900)),
        &int_b,
    );
    assert_eq!(plan_a.digest, plan_b.digest);
    assert!(plan_a.verify_digest(&int_a));
    assert_eq!(compute_patch_plan_digest(&plan_a, &int_a), plan_b.digest);

    // Binary codec round-trip into a fresh Interner
    let full = map_plan_sample(&mut int_a);
    let bytes = encode_patch_plan(&full, &int_a);
    assert_eq!(&bytes[..4], &PATCH_CODEC_MAGIC);
    let mut dec_int = Interner::new();
    let decoded = decode_patch_plan(&bytes, &mut dec_int)?;
    assert_eq!(decoded.digest, full.digest);
    assert_eq!(decoded.edits.len(), full.edits.len());

    // SplicePlan round-trip
    let sp = SplicePlan::new(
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
            PatchEditSpec::seq_insert(0, 10, 0, 77, 900, PatchKeyPresence::Dynamic),
            PatchEditSpec::seq_end_insert(1, 0, 88, 901),
        ],
        None,
        Span::synthetic(),
        &int_a,
    );
    assert_eq!(
        compute_splice_plan_digest(&sp, &int_a),
        sp.compute_digest(&int_a)
    );
    assert!(sp.verify_digest(&int_a));
    let sp_bytes = encode_splice_plan(&sp, &int_a);
    let sp_dec = decode_splice_plan(&sp_bytes, &mut dec_int)?;
    assert_eq!(sp_dec.as_patch_plan().digest, sp.as_patch_plan().digest);

    // Malformed & anti-OOM negative controls
    assert!(matches!(
        decode_patch_plan(b"XXXX", &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));
    let mut bad_ver = bytes.clone();
    bad_ver[4] = 99;
    assert!(matches!(
        decode_patch_plan(&bad_ver, &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));
    let mut bad_op = bytes.clone();
    bad_op[6] = 99;
    assert!(matches!(
        decode_patch_plan(&bad_op, &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));
    let mut bad_target = bytes.clone();
    bad_target[7] = 99;
    assert!(matches!(
        decode_patch_plan(&bad_target, &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(matches!(
        decode_patch_plan(&trailing, &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));
    let mut flipped_digest = bytes.clone();
    let last_idx = flipped_digest.len() - 1;
    flipped_digest[last_idx] ^= 0xff;
    assert_eq!(
        decode_patch_plan(&flipped_digest, &mut dec_int),
        Err(PatchPlanError::DigestMismatch)
    );
    // Anti-OOM forged count: 16-byte header claiming u32::MAX edits fails immediately!
    let mut oom_bomb = Vec::new();
    oom_bomb.extend_from_slice(&PATCH_CODEC_MAGIC);
    oom_bomb.extend_from_slice(&1u16.to_le_bytes());
    oom_bomb.extend_from_slice(&[1, 1, 3, 3, 0, 0, 0, 0]);
    oom_bomb.extend_from_slice(&u32::MAX.to_le_bytes());
    assert!(matches!(
        decode_patch_plan(&oom_bomb, &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));
    Ok(())
}

#[test]
fn rvsdg_lowering_rc_verification_and_parity_evaluation() -> TestResult {
    let atoms = PatchEvalAtoms::default();
    assert_eq!(atoms.exists, PATCH_EVAL_ATOM_EXISTS);
    assert_eq!(atoms.missing, PATCH_EVAL_ATOM_MISSING);
    assert_eq!(atoms.out_of_bounds, PATCH_EVAL_ATOM_OOB);

    let mut int = Interner::new();

    // 1. Map Patch lowering + parity eval
    let map_plan = map_plan_sample(&mut int);
    let mut m_mod = ZirModule::new();
    let m_low = lower_patch_plan_to_zir(&mut m_mod, &map_plan, &mut int)?;
    assert!(m_low.verify_digest(&m_mod, &int));

    let base_map = BTreeMap::from([
        (1, PatchEvalVal::Int(100)),
        (4, PatchEvalVal::Int(40)),
        (5, PatchEvalVal::Int(55)),
        (6, PatchEvalVal::Int(60)),
    ]);
    let m_res = eval_patch_plan(&map_plan, &PatchEvalInput::Map(base_map), atoms)?;
    let expected_map = BTreeMap::from([
        (1, PatchEvalVal::Atom(atoms.exists)),
        (2, PatchEvalVal::Int(20)),
        (3, PatchEvalVal::Atom(atoms.missing)),
        (4, PatchEvalVal::Int(45)),
        (5, PatchEvalVal::Int(50)), // repaired!
        (6, PatchEvalVal::Atom(900)),
    ]);
    assert_eq!(m_res, PatchEvalResult::Map(expected_map));

    // Digest mismatch rejected by lowering
    let mut bad_dig = map_plan.clone();
    bad_dig.edits[0].value = Some(999);
    assert_eq!(
        lower_patch_plan_to_zir(&mut ZirModule::new(), &bad_dig, &mut int),
        Err(PatchPlanError::DigestMismatch)
    );

    // 2. Canonical RankArray Splice: [1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] }) == [1, 7, 5, 3]
    let canon_splice = SplicePlan::new(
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
    let mut sp_mod = ZirModule::new();
    let sp_low = lower_splice_plan_to_zir(&mut sp_mod, &canon_splice, &mut int)?;
    assert!(sp_low.verify_digest(&sp_mod, &int));
    let sp_res = eval_splice_plan(
        &canon_splice,
        &PatchEvalInput::RankArray(vec![
            PatchEvalVal::Int(1),
            PatchEvalVal::Int(2),
            PatchEvalVal::Int(3),
        ]),
        atoms,
    )?;
    assert_eq!(
        sp_res,
        PatchEvalResult::RankArray(vec![
            PatchEvalVal::Int(1),
            PatchEvalVal::Int(7),
            PatchEvalVal::Int(5),
            PatchEvalVal::Int(3),
        ])
    );

    // RankArray Patch lowering + eval (in-bounds & runtime OOB)
    let rp = PatchPlan::new(
        PatchOpKind::Patch,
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
            PatchEditSpec::set(0, 0, 0, 99, PatchKeyPresence::GuaranteedPresent),
            PatchEditSpec::update(
                1,
                1,
                0,
                PatchUpdateOp::MulConst(4),
                PatchKeyPresence::GuaranteedPresent,
            ),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut rp_mod = ZirModule::new();
    let rp_low = lower_patch_plan_to_zir(&mut rp_mod, &rp, &mut int)?;
    assert!(rp_low.verify_digest(&rp_mod, &int));
    assert_eq!(
        eval_patch_plan(
            &rp,
            &PatchEvalInput::RankArray(vec![PatchEvalVal::Int(1), PatchEvalVal::Int(5)]),
            atoms,
        )?,
        PatchEvalResult::RankArray(vec![PatchEvalVal::Int(99), PatchEvalVal::Int(20)])
    );
    assert_eq!(
        eval_patch_plan(
            &rp,
            &PatchEvalInput::RankArray(vec![PatchEvalVal::Int(1)]),
            atoms,
        )?,
        PatchEvalResult::OutOfBounds(atoms.out_of_bounds)
    );

    // 3. Seq Patch & Seq Splice lowering + parity eval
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
        vec![
            PatchEditSpec::update(
                0,
                10,
                0,
                PatchUpdateOp::AddConst(1),
                PatchKeyPresence::GuaranteedPresent,
            ),
            PatchEditSpec::delete(1, 20, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(2, 99, 0, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut sqp_mod = ZirModule::new();
    let sqp_low = lower_patch_plan_to_zir(&mut sqp_mod, &seq_patch, &mut int)?;
    assert!(sqp_low.verify_digest(&sqp_mod, &int));
    assert_eq!(
        eval_patch_plan(
            &seq_patch,
            &PatchEvalInput::Seq(vec![
                (20, PatchEvalVal::Int(200)),
                (10, PatchEvalVal::Int(100)),
            ]),
            atoms,
        )?,
        PatchEvalResult::Seq(vec![
            (10, PatchEvalVal::Int(101)),
            (99, PatchEvalVal::Atom(atoms.missing)),
        ])
    );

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
            PatchEditSpec::update(
                0,
                10,
                0,
                PatchUpdateOp::AddConst(5),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::seq_insert(1, 10, 1, 77, 500, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(2, 20, 0, PatchKeyPresence::Dynamic),
            PatchEditSpec::seq_end_insert(3, 0, 88, 501),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut sqs_mod = ZirModule::new();
    let sqs_low = lower_splice_plan_to_zir(&mut sqs_mod, &seq_splice, &mut int)?;
    assert!(sqs_low.verify_digest(&sqs_mod, &int));
    assert_eq!(
        eval_splice_plan(
            &seq_splice,
            &PatchEvalInput::Seq(vec![
                (20, PatchEvalVal::Int(200)),
                (10, PatchEvalVal::Int(100)),
            ]),
            atoms,
        )?,
        PatchEvalResult::Seq(vec![
            (500, PatchEvalVal::Int(77)),
            (10, PatchEvalVal::Int(105)),
            (501, PatchEvalVal::Int(88)),
        ])
    );
    assert_eq!(
        eval_splice_plan(
            &seq_splice,
            &PatchEvalInput::Seq(vec![(10, PatchEvalVal::Int(100))]),
            atoms,
        )?,
        PatchEvalResult::MissingOrigin(atoms.missing)
    );

    // 4. FunctionOverride lazy evaluation (divergent key 999 never forced when #set-overwritten)
    let fn_plan = PatchPlan::new(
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
        vec![
            PatchEditSpec::update(
                0,
                2,
                0,
                PatchUpdateOp::AddConst(7),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::set(1, 3, 0, 1, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(2, 3, 1, PatchKeyPresence::Dynamic),
            PatchEditSpec::set(3, 999, 0, 42, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        &int,
    );
    let mut fn_mod = ZirModule::new();
    let fn_low = lower_patch_plan_to_zir(&mut fn_mod, &fn_plan, &mut int)?;
    assert!(fn_low.verify_digest(&fn_mod, &int));
    let fn_res = eval_patch_plan(
        &fn_plan,
        &PatchEvalInput::FunctionOverride {
            base: BTreeMap::from([(2, PatchEvalVal::Int(20)), (5, PatchEvalVal::Int(50))]),
            divergent_keys: BTreeSet::from([999, 1000]),
        },
        atoms,
    )?;
    let PatchEvalResult::FunctionOverlay(ov) = fn_res else {
        return Err("expected FunctionOverlay".into());
    };
    assert!(matches!(
        ov.overrides.get(&999),
        Some(EvalFunctionSlot::Value(_))
    ));
    assert!(matches!(
        ov.overrides.get(&3),
        Some(EvalFunctionSlot::Tombstone)
    ));
    assert!(matches!(
        ov.overrides.get(&2),
        Some(EvalFunctionSlot::Deferred(_))
    ));
    assert_eq!(ov.eval_at(999)?, Some(PatchEvalVal::Int(42)));
    assert_eq!(ov.eval_at(3)?, None);
    assert_eq!(ov.eval_at(2)?, Some(PatchEvalVal::Int(27)));
    assert_eq!(ov.eval_at(5)?, Some(PatchEvalVal::Int(50)));
    assert!(matches!(ov.eval_at(1000), Err(PatchPlanError::Eval { .. })));

    // Mismatched input kind error
    assert!(matches!(
        eval_patch_plan(&fn_plan, &PatchEvalInput::RankArray(vec![]), atoms),
        Err(PatchPlanError::Eval { .. })
    ));
    Ok(())
}
