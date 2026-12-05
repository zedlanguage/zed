//! End-to-end tests for `zed-opt::stream_fuse` (`R5-02a/stream-fuse`):
//! - `O(V + E)` shared indexed `Arrangement` CSE (with `OrderTag`/`WaveScopeDepth`/region barriers),
//! - one-sided unindexed `StreamJoin` / `StreamSemijoin` lowering,
//! - remap-conservation static `distinct` elision (consuming real `ZirInjectivityCert`),
//! - hybrid push-pull `map -> where -> fold` fusion with strict `Impure` and dual-`MayFailPure`
//!   first-failure-atom preservation plus `Min`/`Max` Z-set cancellation guards,
//! - bit-exact multi-wave before-vs-after parity AND cross-verification against real `zed-rt`
//!   `ZBatch` / `ZArrangement` / `DbspDistinctPipeline` / `TumblingWindow`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Domain, Hasher};
use zed_num::Int;
use zed_opt::{
    RegionArrangementIndex, StreamEvalOutcome, StreamFuseConfig, StreamPlanExecutor, StreamRow,
    StreamValue, optimize_stream_plan, verify_stream_fuse_parity,
};
use zed_rt::{DbspDistinctPipeline, LatePolicy, TumblingWindow, ZArrangement, ZBatch, ZEntry};
use zed_verify::{
    Grade, decode_stream_fuse_cert, encode_stream_fuse_cert, verify_stream_fuse_cert,
};
use zed_zir::{
    ArrangementKey, KeyExtractorOp, OrderTag, StreamEffect, StreamFoldOp, StreamInjectivityWitness,
    StreamMapOp, StreamPlan, StreamPredOp, StreamStage, StreamStageId, StreamStageKind,
    WaveScopeDepth, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirWitnessDetail,
};

fn st(id: u32, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

fn affine_injectivity_witness(label: &str) -> StreamInjectivityWitness {
    let cert = ZirInjectivityCert {
        catalog_version: 2,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Injective,
        requires_collision_atom: false,
        digest: Hasher::hash_str(Domain::Cert, label),
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::from(3),
        },
        sub_witnesses: Vec::new(),
    };
    StreamInjectivityWitness::from_remap_cert(&cert)
}

fn wave_map(entries: &[(u32, Vec<StreamRow>)]) -> BTreeMap<u32, Vec<StreamRow>> {
    entries.iter().cloned().collect()
}

fn to_rt_batch(rows: &[StreamRow]) -> Result<ZBatch<i64, i64>, zed_rt::ZSetError> {
    ZBatch::from_unsorted(rows.iter().map(|r| ZEntry::new(r.key, r.val, r.weight)))
}

#[test]
fn arrangement_cse_shares_alpha_equivalent_and_refuses_mismatched_order_scope_region() {
    // RegionArrangementIndex direct accessor & collision-safety test.
    let mut idx = RegionArrangementIndex::default();
    assert!(idx.is_empty());
    let k0 = ArrangementKey(Hasher::hash_str(Domain::Zir, "arr-k0"));
    let mk_arr = |id: u32, scope: u16, eff: StreamEffect| StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect: eff,
        kind: StreamStageKind::Arrangement {
            input: StreamStageId(0),
            key_extractor: KeyExtractorOp::IdentityKey,
            order: OrderTag::Lex,
            scope: WaveScopeDepth(scope),
        },
    };
    assert_eq!(
        idx.lookup_or_insert(
            k0,
            &mk_arr(1, 0, StreamEffect::Pure),
            KeyExtractorOp::IdentityKey,
        ),
        None
    );
    assert_eq!(idx.len(), 1);
    assert_eq!(
        idx.lookup_or_insert(
            k0,
            &mk_arr(2, 0, StreamEffect::Pure),
            KeyExtractorOp::IdentityKey,
        ),
        Some(StreamStageId(1))
    );
    // Mismatched metadata under same digest key must NEVER alias!
    assert_eq!(
        idx.lookup_or_insert(
            k0,
            &mk_arr(3, 1, StreamEffect::Pure),
            KeyExtractorOp::IdentityKey,
        ),
        None
    );
    assert_eq!(
        idx.lookup_or_insert(
            k0,
            &mk_arr(4, 0, StreamEffect::MayFailPure { failure_tag: 10 }),
            KeyExtractorOp::IdentityKey,
        ),
        None
    );

    // Plan with 4 α-equivalent arrangements (2 direct on stage 1, 2 on α-equivalent stage 4)
    // PLUS 3 incompatible arrangements (different OrderTag, different WaveScopeDepth, different region).
    let mut wave_arr = st(
        7,
        StreamStageKind::Arrangement {
            input: StreamStageId(1),
            key_extractor: KeyExtractorOp::AffineKey {
                slope: 1,
                offset: 0,
            },
            order: OrderTag::Wave,
            scope: WaveScopeDepth(0),
        },
    );
    wave_arr.order = OrderTag::Wave;

    let mut enter_scope = st(
        8,
        StreamStageKind::EnterScope {
            input: StreamStageId(1),
            inner_scope: 1,
        },
    );
    enter_scope.scope = WaveScopeDepth(1);

    let mut scope_arr = st(
        9,
        StreamStageKind::Arrangement {
            input: StreamStageId(8),
            key_extractor: KeyExtractorOp::AffineKey {
                slope: 1,
                offset: 0,
            },
            order: OrderTag::Lex,
            scope: WaveScopeDepth(1),
        },
    );
    scope_arr.scope = WaveScopeDepth(1);

    let mut reg_arr = st(
        10,
        StreamStageKind::Arrangement {
            input: StreamStageId(1),
            key_extractor: KeyExtractorOp::AffineKey {
                slope: 1,
                offset: 0,
            },
            order: OrderTag::Lex,
            scope: WaveScopeDepth(0),
        },
    );
    reg_arr.region_id = 1;

    let plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(5),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                2,
                StreamStageKind::Arrangement {
                    input: StreamStageId(1),
                    key_extractor: KeyExtractorOp::AffineKey {
                        slope: 1,
                        offset: 0,
                    },
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                3,
                StreamStageKind::Arrangement {
                    input: StreamStageId(1),
                    key_extractor: KeyExtractorOp::AffineKey {
                        slope: 1,
                        offset: 0,
                    },
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                4,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                5,
                StreamStageKind::Map {
                    input: StreamStageId(4),
                    op: StreamMapOp::AddConst(5),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                6,
                StreamStageKind::Arrangement {
                    input: StreamStageId(5),
                    key_extractor: KeyExtractorOp::AffineKey {
                        slope: 1,
                        offset: 0,
                    },
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            wave_arr,
            enter_scope,
            scope_arr,
            reg_arr,
        ],
        outputs: vec![
            StreamStageId(2),
            StreamStageId(3),
            StreamStageId(6),
            StreamStageId(7),
            StreamStageId(9),
            StreamStageId(10),
        ],
    };

    let res = optimize_stream_plan(&plan, &StreamFuseConfig::default()).expect("CSE optimize");
    assert_eq!(res.stats.arrangements_shared, 2); // stages 3 and 6 share canonical stage 2!
    // Incompatible Wave, Scope(1), and Region(1) arrangements MUST stay distinct!
    assert_eq!(res.optimized.outputs[0], res.optimized.outputs[1]);
    assert_eq!(res.optimized.outputs[0], res.optimized.outputs[2]);
    assert_ne!(res.optimized.outputs[0], res.optimized.outputs[3]);
    assert_ne!(res.optimized.outputs[0], res.optimized.outputs[4]);
    assert_ne!(res.optimized.outputs[0], res.optimized.outputs[5]);

    let encoded = encode_stream_fuse_cert(&res.cert);
    let decoded = decode_stream_fuse_cert(&encoded).expect("cert round-trip");
    let audit = verify_stream_fuse_cert(&plan, &res.optimized, &decoded).expect("verify");
    assert_eq!(audit.grade, Grade::Proved);
    assert_eq!(audit.arrangements_shared, 2);

    let waves = vec![
        wave_map(&[(0, vec![StreamRow::new(1, 10, 1), StreamRow::new(2, 20, 1)])]),
        wave_map(&[(0, vec![StreamRow::new(1, 10, -1), StreamRow::new(3, 30, 2)])]),
    ];
    let parity = verify_stream_fuse_parity(&plan, &res.optimized, &waves).expect("parity");
    assert_eq!(parity.waves_verified, 2);
    assert!(parity.after_stats.arrangements_built < parity.before_stats.arrangements_built);
}

#[test]
fn one_sided_joins_distinct_elision_and_push_pull_fuse_with_rt_dbsp_cross_parity() {
    let wit = affine_injectivity_witness("key-affine-2x-plus-3");
    // Plan combining ALL 4 phases + stateful DBSP verification:
    // - Shared right arrangement on Source 0 (`1` & `2` deduplicated)
    // - Ephemeral Source 1 -> redundant IdentityKey Arrangement `4` -> StreamJoin `5` (lowered one-sided!)
    // - Direct ephemeral Source 2 -> StreamSemijoin `7` (lowered one-sided!)
    // - Map(KeyAffine{2,3}, wit) -> Where(ValueGt(5)) -> Distinct `10` (ELIDED!) -> Map(AddConst(10)) -> Fold(SumWeighted) (FUSED!)
    // - Negative Distinct check: non-injective KeyMod -> Distinct `14` (MUST NOT be elided!)
    let plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                2,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                3,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            st(
                4,
                StreamStageKind::Arrangement {
                    input: StreamStageId(3),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                5,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(4),
                    right: StreamStageId(2),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                6,
                StreamStageKind::Source {
                    source_id: 2,
                    initially_distinct: true,
                },
            ),
            st(
                7,
                StreamStageKind::StreamSemijoin {
                    left: StreamStageId(6),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
            // Distinct right after StreamSemijoin MUST stay (multi-wave distinctness is not preserved across semijoin).
            st(
                8,
                StreamStageKind::Distinct {
                    input: StreamStageId(7),
                },
            ),
            st(
                9,
                StreamStageKind::Map {
                    input: StreamStageId(8),
                    op: StreamMapOp::KeyAffine {
                        slope: 2,
                        offset: 3,
                    },
                    invertibility: ZirEdgeInvertibility::Injective,
                    witness: Some(wit),
                },
            ),
            st(
                10,
                StreamStageKind::Where {
                    input: StreamStageId(9),
                    pred: StreamPredOp::ValueGt(5),
                },
            ),
            st(
                11,
                StreamStageKind::Distinct {
                    input: StreamStageId(10),
                },
            ),
            st(
                12,
                StreamStageKind::Map {
                    input: StreamStageId(11),
                    op: StreamMapOp::AddConst(10),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                13,
                StreamStageKind::Fold {
                    input: StreamStageId(12),
                    op: StreamFoldOp::SumWeighted,
                },
            ),
            // Non-injective KeyMod -> Distinct MUST be preserved!
            st(
                14,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::KeyMod { modulus: 2 },
                    invertibility: ZirEdgeInvertibility::FinitelyInvertible,
                    witness: Some(wit),
                },
            ),
            st(
                15,
                StreamStageKind::Distinct {
                    input: StreamStageId(14),
                },
            ),
            // Unverified Map (witness: None) -> Distinct MUST be preserved!
            st(
                16,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::KeyAffine {
                        slope: 3,
                        offset: 0,
                    },
                    invertibility: ZirEdgeInvertibility::Injective,
                    witness: None,
                },
            ),
            st(
                17,
                StreamStageKind::Distinct {
                    input: StreamStageId(16),
                },
            ),
        ],
        outputs: vec![
            StreamStageId(5),
            StreamStageId(13),
            StreamStageId(15),
            StreamStageId(17),
        ],
    };

    let res = optimize_stream_plan(&plan, &StreamFuseConfig::all()).expect("4-phase optimize");
    assert_eq!(res.stats.arrangements_shared, 1);
    assert_eq!(res.stats.one_sided_joins_lowered, 2);
    assert_eq!(res.stats.distincts_elided, 1); // ONLY stage 11 elided; 8, 15 & 17 kept!
    assert_eq!(res.stats.chains_fused, 1); // [Map(9), Where(10), Map(12), Fold(13)] fused into 1!

    let decoded = decode_stream_fuse_cert(&encode_stream_fuse_cert(&res.cert)).expect("decode");
    let audit = verify_stream_fuse_cert(&plan, &res.optimized, &decoded).expect("verify");
    assert_eq!(audit.grade, Grade::Proved);

    // Multi-wave parity including signed retractions!
    let waves = vec![
        wave_map(&[
            (
                0,
                vec![StreamRow::new(1, 100, 1), StreamRow::new(3, 200, 1)],
            ),
            (1, vec![StreamRow::new(1, 5, 1), StreamRow::new(2, 9, 1)]),
            (2, vec![StreamRow::new(1, 7, 1), StreamRow::new(3, 3, 1)]),
        ]),
        wave_map(&[
            (
                0,
                vec![StreamRow::new(1, 100, 1), StreamRow::new(3, 200, 1)],
            ),
            (1, vec![StreamRow::new(1, 5, -1), StreamRow::new(3, 4, 1)]),
            (2, vec![StreamRow::new(1, 7, -1), StreamRow::new(3, 12, 1)]),
        ]),
    ];
    let parity = verify_stream_fuse_parity(&plan, &res.optimized, &waves).expect("parity");
    assert_eq!(parity.waves_verified, 2);
    assert_eq!(parity.after_stats.zero_alloc_fused_folds, 2);
    assert!(parity.after_stats.distinct_ops_executed < parity.before_stats.distinct_ops_executed);
    assert!(parity.after_stats.arrangements_built < parity.before_stats.arrangements_built);
    assert!(
        parity.after_stats.intermediate_batches_allocated
            < parity.before_stats.intermediate_batches_allocated
    );

    // Cross-verify distinct and arrangement results against real `zed-rt` DBSP primitives!
    let mut rt_pipe = DbspDistinctPipeline::<i64, i64>::new();
    let mut rt_arr = ZArrangement::<i64, i64>::new();
    let mut rt_win = TumblingWindow::<i64, i64>::new(10, 0, LatePolicy::Drop).expect("win");
    let w0_s0 = &waves[0][&0];
    rt_arr
        .integrate(&to_rt_batch(w0_s0).expect("rt batch"))
        .expect("rt integrate");
    let d0 = rt_pipe
        .step_delta(
            &to_rt_batch(&[StreamRow::new(1, 100, 1), StreamRow::new(3 % 2, 200, 1)])
                .expect("rt batch"),
        )
        .expect("rt distinct");
    let rt_rows: Vec<StreamRow> = d0
        .entries()
        .iter()
        .map(|e| StreamRow::new(e.key, e.val, e.weight))
        .collect();
    let mut single_exec = StreamPlanExecutor::new(res.optimized.clone()).expect("exec");
    let out0 = single_exec.step_wave(&waves[0]).expect("step 0");
    assert_eq!(
        out0[2],
        StreamEvalOutcome::Value(StreamValue::Batch(rt_rows))
    );
    assert_eq!(rt_arr.weight_of(&1, &100), 1);

    // Cross-verify TumblingWindow stage in StreamPlanExecutor against real zed-rt TumblingWindow!
    let win_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::TumblingWindow {
                    input: StreamStageId(0),
                    width: 10,
                    allowed_lateness: 0,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    let mut win_exec = StreamPlanExecutor::new(win_plan).expect("win exec");
    let win_wave0 = vec![StreamRow::new(2, 10, 1), StreamRow::new(7, 20, 1)];
    let win_wave1 = vec![StreamRow::new(12, 30, 1)];
    for r in &win_wave0 {
        let _ = rt_win.push(r.key, r.key, r.val, r.weight).expect("rt push");
    }
    let e0 = win_exec
        .step_wave(&wave_map(&[(0, win_wave0)]))
        .expect("w0");
    assert_eq!(e0[0], StreamEvalOutcome::Value(StreamValue::Batch(vec![])));
    let rt_closed = rt_win.push(12, 12, 30, 1).expect("rt push 12").closed;
    let rt_closed_rows: Vec<StreamRow> = rt_closed[0]
        .entries
        .entries()
        .iter()
        .map(|e| StreamRow::new(e.key, e.val, e.weight))
        .collect();
    let e1 = win_exec
        .step_wave(&wave_map(&[(0, win_wave1)]))
        .expect("w1");
    assert_eq!(
        e1[0],
        StreamEvalOutcome::Value(StreamValue::Batch(rt_closed_rows))
    );
}

#[test]
fn push_pull_fusion_respects_impure_barriers_dual_may_fail_and_minmax_cancellation() {
    // 1. Multi-element dual-MayFailPure counterexample:
    //    Input batch = [(k=1, v=10, w=1), (k=2, v=i64::MAX, w=1)].
    //    Stage 1: Map(AddConst(1), MayFailPure(101)) -> succeeds on e0 (11), FAILS on e1 (MAX+1 -> 101)!
    //    Stage 2: Where(ValueModEq { modulus: 0, rem: 0 }, MayFailPure(202)) -> FAILS on e0 (-> 202)!
    //    Unfused emits FailureAtom(101). Fusing Stage 1 + Stage 2 would emit FailureAtom(202) (UNSOUND!).
    let dual_fail_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            StreamStage {
                id: StreamStageId(1),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::MayFailPure { failure_tag: 101 },
                kind: StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            },
            StreamStage {
                id: StreamStageId(2),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::MayFailPure { failure_tag: 202 },
                kind: StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::ValueModEq { modulus: 0, rem: 0 },
                },
            },
        ],
        outputs: vec![StreamStageId(2)],
    };
    let res_dual = optimize_stream_plan(&dual_fail_plan, &StreamFuseConfig::all()).expect("opt");
    assert_eq!(res_dual.stats.chains_fused, 0); // MUST NOT fuse two MayFailPure stages!
    let dual_waves = vec![wave_map(&[(
        0,
        vec![StreamRow::new(1, 10, 1), StreamRow::new(2, i64::MAX, 1)],
    )])];
    let dual_parity = verify_stream_fuse_parity(&dual_fail_plan, &res_dual.optimized, &dual_waves)
        .expect("exact first failure atom preserved");
    assert_eq!(
        dual_parity.final_outputs[0],
        StreamEvalOutcome::FailureAtom(101)
    );

    // 2. Impure port barrier: Map(Pure) -> Map(Impure(port=9)) -> Map(Pure) -> Fold(Pure)
    //    MUST NOT cross Impure; ONLY post-port suffix [Map(3), Fold(4)] fuses!
    let impure_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            StreamStage {
                id: StreamStageId(2),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Impure { port_id: 9 },
                kind: StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::ExternalPort { port_id: 9 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            },
            st(
                3,
                StreamStageKind::Map {
                    input: StreamStageId(2),
                    op: StreamMapOp::MulConst(3),
                    invertibility: ZirEdgeInvertibility::Injective,
                    witness: None,
                },
            ),
            st(
                4,
                StreamStageKind::Fold {
                    input: StreamStageId(3),
                    op: StreamFoldOp::MaxValue,
                },
            ),
        ],
        outputs: vec![StreamStageId(4)],
    };
    let res_imp = optimize_stream_plan(&impure_plan, &StreamFuseConfig::all()).expect("imp opt");
    assert_eq!(res_imp.stats.chains_fused, 1);
    let imp_waves = vec![wave_map(&[(
        0,
        vec![StreamRow::new(1, 4, 1), StreamRow::new(2, 7, 1)],
    )])];
    let imp_par = verify_stream_fuse_parity(&impure_plan, &res_imp.optimized, &imp_waves)
        .expect("impure parity");
    assert_eq!(
        imp_par.final_outputs[0],
        StreamEvalOutcome::Value(StreamValue::Scalar(54))
    );

    // 3. MinValue/MaxValue Z-set cancellation guard:
    //    Input [(k=1, v=2, w=+1), (k=1, v=3, w=-1)] through CheckedDivConst(2) -> both map to (k=1, v=1)
    //    and CANCEL to empty batch, so MinValue MUST be 0 (not 1)!
    let cancel_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::CheckedDivConst(2),
                    invertibility: ZirEdgeInvertibility::FinitelyInvertible,
                    witness: None,
                },
            ),
            st(
                2,
                StreamStageKind::Fold {
                    input: StreamStageId(1),
                    op: StreamFoldOp::MinValue,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    let res_cancel = optimize_stream_plan(&cancel_plan, &StreamFuseConfig::all()).expect("cancel");
    assert_eq!(res_cancel.stats.chains_fused, 0); // MUST refuse non-pair-injective MinValue fold!
    let cancel_waves = vec![wave_map(&[(
        0,
        vec![StreamRow::new(1, 2, 1), StreamRow::new(1, 3, -1)],
    )])];
    let cancel_par =
        verify_stream_fuse_parity(&cancel_plan, &res_cancel.optimized, &cancel_waves).expect("par");
    assert_eq!(
        cancel_par.final_outputs[0],
        StreamEvalOutcome::Value(StreamValue::Scalar(0))
    );

    // 4. Non-fold FusedPushPull (Map -> Where -> Map with terminal_fold: None) + MayFailPure single step!
    let non_fold_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::TagValue(3),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            StreamStage {
                id: StreamStageId(2),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::MayFailPure { failure_tag: 55 },
                kind: StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::ValueModEq { modulus: 2, rem: 0 },
                },
            },
            st(
                3,
                StreamStageKind::Map {
                    input: StreamStageId(2),
                    op: StreamMapOp::Identity,
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
        ],
        outputs: vec![StreamStageId(3)],
    };
    let res_nf = optimize_stream_plan(&non_fold_plan, &StreamFuseConfig::all()).expect("nf");
    assert_eq!(res_nf.stats.chains_fused, 1);
    let nf_waves = vec![wave_map(&[(
        0,
        vec![StreamRow::new(1, 5, 1), StreamRow::new(2, 6, 1)],
    )])];
    let _ =
        verify_stream_fuse_parity(&non_fold_plan, &res_nf.optimized, &nf_waves).expect("nf par");

    // Disabled config returns unmodified plan with empty cert; invalid plan errors cleanly.
    let disabled = StreamFuseConfig {
        enable_arrangement_cse: false,
        enable_one_sided_join: false,
        enable_distinct_elision: false,
        enable_push_pull_fuse: false,
        self_verify_cert: false,
    };
    let noop = optimize_stream_plan(&non_fold_plan, &disabled).expect("disabled cfg");
    assert_eq!(noop.optimized, non_fold_plan);
    assert!(noop.cert.steps.is_empty());
    assert_eq!(noop.stats.stages_eliminated, 0);

    let invalid_plan = StreamPlan {
        stages: vec![],
        outputs: vec![StreamStageId(0)],
    };
    assert!(matches!(
        optimize_stream_plan(&invalid_plan, &StreamFuseConfig::all()),
        Err(zed_opt::StreamFuseError::InvalidPlan(_))
    ));
}
