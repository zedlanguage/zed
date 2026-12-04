//! Comprehensive positive, fail-closed negative, scoped cycle (`Δ(C) > 0`),
//! cyclic α-hash, and full 17-variant binary codec tests for `F-16`
//! (`StreamPlan` cyclic feedback, `EnterScope`/`LeaveScope`, join scope alignment).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_zir::{
    CodecError, FusedChainStep, FusedTerminalFold, KeyExtractorOp, OrderTag, STREAM_CODEC_MAGIC,
    StreamEffect, StreamFoldOp, StreamInjectivityWitness, StreamIrError, StreamMapOp, StreamPlan,
    StreamPredOp, StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirProofGrade, compute_stage_alpha_digests, compute_stream_plan_digest,
    decode_stream_plan, encode_stream_plan, remap_stage_inputs, stage_inputs, validate_stream_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

fn mk(id: u32, scope: u16, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

#[test]
fn f16_valid_cyclic_delay_and_nested_fix_plans() -> TestResult {
    // 1. Top-level DBSP cyclic feedback through Delay(depth = 1).
    let delay_cycle = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            mk(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(2),
                    depth: 1,
                },
            ),
            mk(
                2,
                0,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(0),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    validate_stream_plan(&delay_cycle)?;
    let d1 = compute_stage_alpha_digests(&delay_cycle);
    assert_eq!(d1.len(), 3);
    assert_ne!(d1[1], Digest::ZERO);

    // 2. Nested incremental fix: EnterScope(0->1) -> NestedFixFeedback(step_inc=1) -> LeaveScope(1->0).
    let nested_fix = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
            mk(
                2,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(3),
                    step_inc: 1,
                },
            ),
            mk(
                3,
                1,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(1),
                    right: StreamStageId(2),
                    one_sided_left_ephemeral: false,
                },
            ),
            mk(
                4,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(3),
                },
            ),
        ],
        outputs: vec![StreamStageId(4)],
    };
    validate_stream_plan(&nested_fix)?;

    // 3. Doubly-nested feedback: outer Delay at scope 0 + inner NestedFixFeedback at scope 1.
    let outer_and_inner = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            mk(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(6),
                    depth: 1,
                },
            ),
            mk(
                2,
                0,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(0),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
            mk(
                3,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(2),
                    inner_scope: 1,
                },
            ),
            mk(
                4,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(5),
                    step_inc: 1,
                },
            ),
            mk(
                5,
                1,
                StreamStageKind::StreamSemijoin {
                    left: StreamStageId(3),
                    right: StreamStageId(4),
                    one_sided_left_ephemeral: false,
                },
            ),
            mk(
                6,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(5),
                },
            ),
        ],
        outputs: vec![StreamStageId(6)],
    };
    validate_stream_plan(&outer_and_inner)?;

    // Codec round-trip of cyclic nested plan.
    let bytes = encode_stream_plan(&outer_and_inner);
    let dec = decode_stream_plan(&bytes)?;
    assert_eq!(dec, outer_and_inner);
    assert_eq!(
        compute_stream_plan_digest(&dec),
        compute_stream_plan_digest(&outer_and_inner)
    );

    // stage_inputs & remap_stage_inputs cover EnterScope, LeaveScope, NestedFixFeedback.
    let mut es = StreamStageKind::EnterScope {
        input: StreamStageId(1),
        inner_scope: 7,
    };
    assert_eq!(stage_inputs(&es), [Some(StreamStageId(1)), None]);
    remap_stage_inputs(&mut es, &[StreamStageId(0), StreamStageId(4)]);
    assert_eq!(stage_inputs(&es), [Some(StreamStageId(4)), None]);

    let mut ls = StreamStageKind::LeaveScope {
        input: StreamStageId(1),
    };
    remap_stage_inputs(&mut ls, &[StreamStageId(0), StreamStageId(3)]);
    assert_eq!(stage_inputs(&ls), [Some(StreamStageId(3)), None]);

    let mut nf = StreamStageKind::NestedFixFeedback {
        input: StreamStageId(1),
        step_inc: 2,
    };
    remap_stage_inputs(&mut nf, &[StreamStageId(0), StreamStageId(2)]);
    assert_eq!(stage_inputs(&nf), [Some(StreamStageId(2)), None]);
    Ok(())
}

#[test]
fn f16_fail_closed_zero_delay_cycles_and_scope_violations() -> TestResult {
    // 1. Adversarial cross-scope cycle with inner-only NestedFixFeedback erased by LeaveScope:
    //    s1(scope 1, NestedFixFeedback <- s3) -> s2(scope 0, LeaveScope <- s1) -> s3(scope 1, EnterScope <- s2)
    //    Every local rule passes, zero-delay subgraph is acyclic, YET Δ(C) == 0 at outermost scope 0!
    let erased_inner_cycle = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(3),
                    step_inc: 1,
                },
            ),
            mk(
                2,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(1),
                },
            ),
            mk(
                3,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(2),
                    inner_scope: 1,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    assert!(matches!(
        validate_stream_plan(&erased_inner_cycle),
        Err(StreamIrError::ZeroDelayCycle { .. })
    ));

    // 2. Non-delay back-edge rejected immediately.
    let bad_back = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::Identity,
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                1,
                0,
                StreamStageKind::Where {
                    input: StreamStageId(0),
                    pred: StreamPredOp::AlwaysTrue,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert!(matches!(
        validate_stream_plan(&bad_back),
        Err(StreamIrError::InvalidStageInput { stage: 0, input: 1 })
    ));

    // 3. Delay(depth = 0) and NestedFixFeedback(step_inc = 0) rejected.
    let zero_delay_back = StreamPlan {
        stages: vec![mk(
            0,
            0,
            StreamStageKind::Delay {
                input: StreamStageId(0),
                depth: 0,
            },
        )],
        outputs: vec![StreamStageId(0)],
    };
    assert!(matches!(
        validate_stream_plan(&zero_delay_back),
        Err(StreamIrError::InvalidStageInput { stage: 0, input: 0 })
    ));

    let zero_fix = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
            mk(
                2,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(1),
                    step_inc: 0,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    assert!(matches!(
        validate_stream_plan(&zero_fix),
        Err(StreamIrError::InvalidStageConfig { stage: 2, .. })
    ));

    // 4. NestedFixFeedback at root scope 0 rejected.
    let root_fix = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                0,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(0),
                    step_inc: 1,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert!(matches!(
        validate_stream_plan(&root_fix),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    // 5. EnterScope wrong depth & LeaveScope underflow at scope 0 rejected.
    let bad_enter = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                2,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert!(matches!(
        validate_stream_plan(&bad_enter),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    let bad_leave = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(0),
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert!(matches!(
        validate_stream_plan(&bad_leave),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    // 6. Cross-scope StreamJoin & StreamSemijoin rejected.
    for is_semi in [false, true] {
        let join_kind = if is_semi {
            StreamStageKind::StreamSemijoin {
                left: StreamStageId(0),
                right: StreamStageId(1),
                one_sided_left_ephemeral: false,
            }
        } else {
            StreamStageKind::StreamJoin {
                left: StreamStageId(0),
                right: StreamStageId(1),
                one_sided_left_ephemeral: false,
            }
        };
        let bad_join = StreamPlan {
            stages: vec![
                mk(
                    0,
                    0,
                    StreamStageKind::Source {
                        source_id: 1,
                        initially_distinct: false,
                    },
                ),
                mk(
                    1,
                    1,
                    StreamStageKind::EnterScope {
                        input: StreamStageId(0),
                        inner_scope: 1,
                    },
                ),
                mk(2, 0, join_kind),
            ],
            outputs: vec![StreamStageId(2)],
        };
        assert!(matches!(
            validate_stream_plan(&bad_join),
            Err(StreamIrError::InvalidStageConfig { stage: 2, .. })
        ));
    }
    Ok(())
}

#[test]
fn f16_stream_ir_codec_exhaustive_17_variants_and_negatives() -> TestResult {
    // Build a valid StreamPlan covering EVERY StreamStageKind, OrderTag, StreamEffect,
    // StreamMapOp, StreamPredOp, KeyExtractorOp, StreamFoldOp, ZirEdgeInvertibility, and ZirProofGrade.
    let wit = |inv, grade| StreamInjectivityWitness {
        catalog_entry: ZirCatalogEntry::StrictMonotone,
        invertibility: inv,
        grade,
        requires_collision_atom: false,
        cert_digest: Digest::from_bytes([7u8; 32]),
    };
    let mut stages: Vec<StreamStage> = Vec::new();
    let mut push = |scope: u16, order: OrderTag, effect: StreamEffect, kind: StreamStageKind| {
        let id = StreamStageId(stages.len() as u32);
        stages.push(StreamStage {
            id,
            region_id: 0,
            scope: WaveScopeDepth(scope),
            order,
            effect,
            kind,
        });
        id
    };

    let s0 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::Source {
            source_id: 1,
            initially_distinct: true,
        },
    );
    let _s1 = push(
        0,
        OrderTag::Wave,
        StreamEffect::MayFailPure { failure_tag: 9 },
        StreamStageKind::Map {
            input: s0,
            op: StreamMapOp::AddConst(1),
            invertibility: ZirEdgeInvertibility::Bijective,
            witness: Some(wit(ZirEdgeInvertibility::Bijective, ZirProofGrade::Axiom)),
        },
    );
    let _s2 = push(
        0,
        OrderTag::Arrival,
        StreamEffect::Pure,
        StreamStageKind::Map {
            input: s0,
            op: StreamMapOp::MulConst(2),
            invertibility: ZirEdgeInvertibility::Injective,
            witness: Some(wit(
                ZirEdgeInvertibility::Injective,
                ZirProofGrade::CheckedExhaustive,
            )),
        },
    );
    let _s3 = push(
        0,
        OrderTag::CustomComparator(42),
        StreamEffect::Pure,
        StreamStageKind::Map {
            input: s0,
            op: StreamMapOp::CheckedDivConst(3),
            invertibility: ZirEdgeInvertibility::FinitelyInvertible,
            witness: Some(wit(
                ZirEdgeInvertibility::FinitelyInvertible,
                ZirProofGrade::Proved,
            )),
        },
    );
    let _s4 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::Map {
            input: s0,
            op: StreamMapOp::KeyAffine {
                slope: 2,
                offset: 1,
            },
            invertibility: ZirEdgeInvertibility::Backlinked,
            witness: Some(wit(
                ZirEdgeInvertibility::Backlinked,
                ZirProofGrade::Bounded,
            )),
        },
    );
    let _s5 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::Map {
            input: s0,
            op: StreamMapOp::KeyMod { modulus: 5 },
            invertibility: ZirEdgeInvertibility::Backlinked,
            witness: Some(wit(
                ZirEdgeInvertibility::Backlinked,
                ZirProofGrade::Obligated,
            )),
        },
    );
    let _s6 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::Map {
            input: s0,
            op: StreamMapOp::TagValue(3),
            invertibility: ZirEdgeInvertibility::Bijective,
            witness: Some(wit(ZirEdgeInvertibility::Bijective, ZirProofGrade::Assumed)),
        },
    );
    let _s7 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Impure { port_id: 4 },
        StreamStageKind::Map {
            input: s0,
            op: StreamMapOp::ExternalPort { port_id: 4 },
            invertibility: ZirEdgeInvertibility::Backlinked,
            witness: Some(wit(
                ZirEdgeInvertibility::Backlinked,
                ZirProofGrade::Unknown,
            )),
        },
    );
    for pred in [
        StreamPredOp::AlwaysTrue,
        StreamPredOp::ValueGt(1),
        StreamPredOp::ValueLt(10),
        StreamPredOp::ValueModEq { modulus: 3, rem: 1 },
        StreamPredOp::KeyGe(0),
        StreamPredOp::KeyLt(99),
    ] {
        let _ = push(
            0,
            OrderTag::Lex,
            StreamEffect::Pure,
            StreamStageKind::Where { input: s0, pred },
        );
    }
    let _fm0 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::FlatMap {
            input: s0,
            fanout_bound: None,
            op: StreamMapOp::Identity,
        },
    );
    let _fm1 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::FlatMap {
            input: s0,
            fanout_bound: Some(4),
            op: StreamMapOp::AddConst(2),
        },
    );
    let _dist = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::Distinct { input: s0 },
    );
    let _del = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::Delay {
            input: s0,
            depth: 2,
        },
    );
    let _int = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::Integrate { input: s0 },
    );
    let _dif = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::Differentiate { input: s0 },
    );
    let mut last_arr = s0;
    for ke in [
        KeyExtractorOp::IdentityKey,
        KeyExtractorOp::AffineKey {
            slope: 3,
            offset: 1,
        },
        KeyExtractorOp::ModBucket { modulus: 7 },
        KeyExtractorOp::ValueAsKey,
        KeyExtractorOp::CustomKey {
            op_hash: Digest::from_bytes([9u8; 32]),
        },
    ] {
        last_arr = push(
            0,
            OrderTag::Lex,
            StreamEffect::Pure,
            StreamStageKind::Arrangement {
                input: s0,
                key_extractor: ke,
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
        );
    }
    let _j = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::StreamJoin {
            left: s0,
            right: last_arr,
            one_sided_left_ephemeral: true,
        },
    );
    let _sj = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::StreamSemijoin {
            left: s0,
            right: last_arr,
            one_sided_left_ephemeral: true,
        },
    );
    let _tw = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::TumblingWindow {
            input: s0,
            width: 10,
            allowed_lateness: 2,
        },
    );
    for fop in [
        StreamFoldOp::SumWeighted,
        StreamFoldOp::CountWeighted,
        StreamFoldOp::MinValue,
        StreamFoldOp::MaxValue,
    ] {
        let _ = push(
            0,
            OrderTag::Lex,
            StreamEffect::Pure,
            StreamStageKind::Fold { input: s0, op: fop },
        );
    }
    let _fpp0 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::FusedPushPull {
            input: s0,
            steps: vec![
                FusedChainStep::Map {
                    op: StreamMapOp::Identity,
                    effect: StreamEffect::Pure,
                },
                FusedChainStep::Where {
                    pred: StreamPredOp::AlwaysTrue,
                    effect: StreamEffect::Pure,
                },
            ],
            terminal_fold: None,
        },
    );
    let _fpp1 = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::FusedPushPull {
            input: s0,
            steps: vec![FusedChainStep::Map {
                op: StreamMapOp::AddConst(1),
                effect: StreamEffect::Pure,
            }],
            terminal_fold: Some(FusedTerminalFold {
                op: StreamFoldOp::SumWeighted,
                effect: StreamEffect::Pure,
            }),
        },
    );
    let es = push(
        1,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::EnterScope {
            input: s0,
            inner_scope: 1,
        },
    );
    let nf = push(
        1,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::NestedFixFeedback {
            input: es,
            step_inc: 1,
        },
    );
    let ls = push(
        0,
        OrderTag::Lex,
        StreamEffect::Pure,
        StreamStageKind::LeaveScope { input: nf },
    );

    let full = StreamPlan {
        stages,
        outputs: vec![ls],
    };
    validate_stream_plan(&full)?;
    let enc = encode_stream_plan(&full);
    assert_eq!(&enc[..4], &STREAM_CODEC_MAGIC);
    let dec = decode_stream_plan(&enc)?;
    assert_eq!(dec, full);

    // Exhaustive byte-by-byte truncation sweep covering every decode `?` path.
    for cut in 0..enc.len() {
        assert!(decode_stream_plan(&enc[..cut]).is_err());
    }

    // Negative controls on stream_ir_codec: bad magic, bad version, trailing bytes, unknown tags.
    assert!(matches!(
        decode_stream_plan(b"XXXX"),
        Err(CodecError::InvalidMagic)
    ));
    let mut bad_ver = enc.clone();
    bad_ver[4] = 99;
    assert!(matches!(
        decode_stream_plan(&bad_ver),
        Err(CodecError::UnsupportedVersion { version: 99 })
    ));
    let mut trailing = enc.clone();
    trailing.push(0);
    assert!(matches!(
        decode_stream_plan(&trailing),
        Err(CodecError::TrailingBytes { remaining: 1 })
    ));

    // Minimal 1-stage buffer for targeted tag corruption across order, effect, stage_kind.
    let tiny = StreamPlan {
        stages: vec![mk(
            0,
            0,
            StreamStageKind::Source {
                source_id: 1,
                initially_distinct: false,
            },
        )],
        outputs: vec![StreamStageId(0)],
    };
    let tb = encode_stream_plan(&tiny);
    // Header(6) + stage_count(4) + id(4) + region(4) + scope(2) = offset 20 (order), 21 (effect), 22 (kind).
    for (off, expected_what) in [
        (20usize, "stream_order"),
        (21, "stream_effect"),
        (22, "stream_stage_kind"),
    ] {
        let mut b = tb.clone();
        b[off] = 99;
        assert!(matches!(
            decode_stream_plan(&b),
            Err(CodecError::UnknownTag { what, .. }) if what == expected_what
        ));
    }

    // Also test unknown tag inside FusedPushPull step & fold, Map op/inv/witness/grade, Pred, KeyExtractor, Fold.
    let mk_single_after_src = |kind: StreamStageKind| {
        let p = StreamPlan {
            stages: vec![
                mk(
                    0,
                    0,
                    StreamStageKind::Source {
                        source_id: 1,
                        initially_distinct: false,
                    },
                ),
                mk(1, 0, kind),
            ],
            outputs: vec![StreamStageId(1)],
        };
        encode_stream_plan(&p)
    };
    // Stage 0 takes 4+4+2+1+1+1+4+1 = 18 bytes after offset 10 -> stage 1 starts at 28; kind payload starts at 28+13 = 41 (+4 for input = 45).
    let mut b_map = mk_single_after_src(StreamStageKind::Map {
        input: StreamStageId(0),
        op: StreamMapOp::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        witness: Some(wit(ZirEdgeInvertibility::Bijective, ZirProofGrade::Proved)),
    });
    for off in [45usize, 46, 47, 48, 49, 50] {
        let mut c = b_map.clone();
        c[off] = 99;
        assert!(matches!(
            decode_stream_plan(&c),
            Err(CodecError::UnknownTag { .. })
        ));
    }
    b_map[47] = 0; // force witness = None -> trailing bytes
    assert!(decode_stream_plan(&b_map).is_err());

    let mut b_pred = mk_single_after_src(StreamStageKind::Where {
        input: StreamStageId(0),
        pred: StreamPredOp::AlwaysTrue,
    });
    b_pred[45] = 99;
    assert!(matches!(
        decode_stream_plan(&b_pred),
        Err(CodecError::UnknownTag {
            what: "stream_pred_op",
            ..
        })
    ));

    let mut b_arr = mk_single_after_src(StreamStageKind::Arrangement {
        input: StreamStageId(0),
        key_extractor: KeyExtractorOp::IdentityKey,
        order: OrderTag::Lex,
        scope: WaveScopeDepth(0),
    });
    b_arr[45] = 99;
    assert!(matches!(
        decode_stream_plan(&b_arr),
        Err(CodecError::UnknownTag {
            what: "stream_key_extractor",
            ..
        })
    ));

    let mut b_fold = mk_single_after_src(StreamStageKind::Fold {
        input: StreamStageId(0),
        op: StreamFoldOp::SumWeighted,
    });
    b_fold[45] = 99;
    assert!(matches!(
        decode_stream_plan(&b_fold),
        Err(CodecError::UnknownTag {
            what: "stream_fold_op",
            ..
        })
    ));

    let b_fpp = mk_single_after_src(StreamStageKind::FusedPushPull {
        input: StreamStageId(0),
        steps: vec![FusedChainStep::Map {
            op: StreamMapOp::Identity,
            effect: StreamEffect::Pure,
        }],
        terminal_fold: None,
    });
    // offset 45..49 is step count (1), offset 49 is step tag (0), offset 52 is opt_fused_fold tag (0).
    let mut b_fpp_step = b_fpp.clone();
    b_fpp_step[49] = 99;
    assert!(matches!(
        decode_stream_plan(&b_fpp_step),
        Err(CodecError::UnknownTag {
            what: "fused_chain_step",
            ..
        })
    ));
    let mut b_fpp_fold = b_fpp;
    b_fpp_fold[52] = 99;
    assert!(matches!(
        decode_stream_plan(&b_fpp_fold),
        Err(CodecError::UnknownTag {
            what: "opt_fused_fold",
            ..
        })
    ));

    // Invalid StreamPlan (bad output id) encoded raw and rejected on decode.
    let mut bad_out = encode_stream_plan(&tiny);
    let len = bad_out.len();
    bad_out[len - 4] = 99;
    assert!(matches!(
        decode_stream_plan(&bad_out),
        Err(CodecError::Validation(_))
    ));
    Ok(())
}
