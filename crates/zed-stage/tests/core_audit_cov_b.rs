//! Wave 2 coverage closure tests for `zed-stage`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_stage::bta::{BtaConfig, BtaSeeds, StageLevel, ValueBta, analyze_bta};
use zed_stage::dag::{CompileDag, CompileNodeId, EdgeKind, NodeStatus};
use zed_stage::interleave::{
    CanonicalNodeKey, DagSettleHooks, DynamicDemandReq, InterleaveOutcome, NoopSettleHooks,
    ReadyConeItem,
};
use zed_stage::memo::{CacheInsertRequest, MixL1Key, MixResidualCache};
use zed_stage::mix::MixStats;
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivityProfile, ReactivityProfileKind,
};
use zed_stage::rt_compile::{
    CachedProjection, EvictionPolicy, RtCompileCache, RtCompileKey, estimate_residual_bytes,
};
use zed_stage::{CanonicalSpecHash, ResidualZir, StageLimits, build_residual_zir};
use zed_zir::{FuncId, ModuleBuilder, NodeId, ValueId};

fn dummy_residual() -> ResidualZir {
    let interner = Interner::new();
    let mb = ModuleBuilder::new();
    let module = mb.finish();
    build_residual_zir(&module, &Default::default(), &interner).expect("ok")
}

#[test]
fn interleave_demand_req_and_noop_hooks() {
    let d1 = DynamicDemandReq::demand(CompileNodeId(3));
    assert!(!d1.promote_target_to_pe);
    assert_eq!(d1.edge_kind, EdgeKind::DynamicDemand);

    let d2 = DynamicDemandReq::demand_pe(CompileNodeId(5));
    assert!(d2.promote_target_to_pe);
    assert_eq!(d2.edge_kind, EdgeKind::PeOutcome);

    let dag = CompileDag::new();
    let mut hooks = NoopSettleHooks;
    let item = ReadyConeItem {
        key: CanonicalNodeKey {
            unit_id: 0,
            def_id: 0,
            node_id: CompileNodeId(0),
        },
        rank: 0,
        is_pe: false,
    };
    hooks.on_node_settled(&dag, item, &NodeStatus::FinalDynamic);
    assert!(!hooks.solve_iterable_scc(&dag, &[CompileNodeId(0)], &[]));

    let _ = InterleaveOutcome::SettledDynamic;
    let _ = InterleaveOutcome::Residualized;
    let _ = InterleaveOutcome::PromoteToPe;
    let _ = InterleaveOutcome::Poisoned;
}

#[test]
fn reactive_model_strata_profiles_and_actions() {
    let strata = [
        ChangeStratum::Static,
        ChangeStratum::InitOnce,
        ChangeStratum::LoopInvariant(1),
        ChangeStratum::WaveReactive(2),
        ChangeStratum::HotTransient,
    ];
    for (i, &s) in strata.iter().enumerate() {
        assert!(!s.label().is_empty());
        assert_eq!(s.join(ChangeStratum::Static), s);
        assert_eq!(ChangeStratum::Static.join(s), s);
        assert_eq!(s.is_hot_path(2), i >= 3);
    }

    assert_eq!(ReactivityProfileKind::Tiny.as_str(), "tiny");
    assert_eq!(ReactivityProfileKind::Balanced.as_str(), "balanced");
    assert_eq!(ReactivityProfileKind::Throughput.as_str(), "throughput");
    assert_eq!(ReactivityProfileKind::Playground.as_str(), "playground");

    let p_tiny = ReactivityProfile::tiny();
    let p_bal = ReactivityProfile::balanced();
    let p_thr = ReactivityProfile::throughput();
    let p_pg = ReactivityProfile::playground();
    assert!(p_tiny.with_reactive_enabled(true).reactive_enabled);
    let p_custom = p_bal.with_budgets(1024, 2048, 4096, 8192);
    assert!(p_custom.memo_budget_bytes > 0);
    assert_eq!(p_thr.kind, ReactivityProfileKind::Throughput);
    assert_eq!(p_pg.kind, ReactivityProfileKind::Playground);
    assert_eq!(
        ReactivityProfile::default().kind,
        ReactivityProfileKind::Balanced
    );
    assert!(ChangeStratum::Static < ChangeStratum::InitOnce);
    assert!(ChangeStratum::LoopInvariant(1) < ChangeStratum::WaveReactive(1));
    assert!(ChangeStratum::WaveReactive(1) < ChangeStratum::HotTransient);

    let actions = [
        ReactiveAction::FoldStatic,
        ReactiveAction::EmitStaticLut {
            entries: 4,
            table_bytes: 32,
        },
        ReactiveAction::HoistInitOnce,
        ReactiveAction::HoistLoopInvariant {
            target_depth: 1,
            lazy_guarded: false,
        },
        ReactiveAction::MemoCheckpoint {
            entry_bytes: 64,
            density_score: 100,
            max_entries: 8,
        },
        ReactiveAction::InlineRecompute,
    ];
    for a in actions {
        assert!(!a.label().is_empty());
    }
}

#[test]
fn rt_compile_cache_fifo_lru_and_bounds() {
    assert!(RtCompileCache::new(0, 1024, EvictionPolicy::Fifo).is_err());
    assert!(RtCompileCache::new(4, 0, EvictionPolicy::Lru).is_err());

    let res = dummy_residual();
    let est = estimate_residual_bytes(&res);
    assert!(est > 0);

    for policy in [EvictionPolicy::Fifo, EvictionPolicy::Lru] {
        let mut cache = RtCompileCache::new(2, est * 3, policy).expect("ok");
        assert_eq!(cache.policy(), policy);
        assert!(cache.is_empty());
        assert_eq!(cache.len(), 0);
        cache.record_miss();

        let make_entry = |b: u8, bytes: usize| CachedProjection {
            key: RtCompileKey(Digest::from_bytes([b; 32])),
            residual: res.clone(),
            pre_spec_hash: Digest::from_bytes([b; 32]),
            residual_hash: Digest::from_bytes([b; 32]),
            target_func: Some(FuncId(0)),
            surviving_params: vec![0],
            stats: MixStats::default(),
            equiv_cert: None,
            estimated_bytes: bytes,
            hit_count: 0,
        };

        let k1 = RtCompileKey(Digest::from_bytes([1u8; 32]));
        assert_eq!(k1.as_digest(), Digest::from_bytes([1u8; 32]));
        assert_eq!(k1.as_bytes(), &[1u8; 32]);

        assert!(cache.insert(make_entry(1, est)));
        assert!(cache.insert(make_entry(2, est)));
        assert!(cache.lookup(&k1).is_some());
        assert!(cache.touch_and_get(&k1).is_some());
        assert!(!cache.ordered_keys().is_empty());
        let _ = cache.state_digest();

        assert!(cache.insert(make_entry(3, est)));
        assert!(!cache.drain_evicted().is_empty());
        assert!(!cache.insert(make_entry(4, est * 10)));
        assert!(cache.stats().oversized_skips >= 1);
    }
}

#[test]
fn bta_lattice_and_summary_queries() {
    let s0 = ValueBta::at_stage(StageLevel::COMPILE_TIME);
    assert_eq!(ValueBta::default(), ValueBta::STATIC);
    assert_eq!(StageLevel::default(), StageLevel::COMPILE_TIME);
    let s1 = ValueBta::at_stage(StageLevel::RUNTIME);
    assert!(s0.is_static_at(StageLevel::COMPILE_TIME));
    assert!(!s1.is_static_at(StageLevel::COMPILE_TIME));
    assert!(s1.is_static_at(StageLevel::RUNTIME));
    assert_eq!(s0.join(s1).stage, StageLevel::RUNTIME);

    let untrusted = ValueBta {
        is_untrusted: true,
        ..ValueBta::STATIC
    }
    .normalized();
    assert!(!untrusted.is_static_at(StageLevel::RUNTIME));
    let secret = ValueBta {
        is_secret: true,
        ..ValueBta::STATIC
    }
    .normalized();
    assert!(!secret.is_static_at(StageLevel::RUNTIME));
    let dyn0 = ValueBta {
        bt: zed_stage::BindingTime::Dynamic,
        ..ValueBta::STATIC
    }
    .normalized();
    assert_eq!(dyn0.stage, StageLevel::RUNTIME);

    let interner = Interner::new();
    let mb = ModuleBuilder::new();
    let module = mb.finish();
    let summary = analyze_bta(
        &module,
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )
    .expect("ok");
    let _ = summary.digest();
    assert!(summary.value_bta(ValueId(999)).is_none());
    assert!(summary.node_bta(NodeId(999)).is_none());
    assert!(summary.func_summary(FuncId(999)).is_none());
    assert!(!summary.is_static(ValueId(999)));
    assert!(!summary.is_static_at(ValueId(999), StageLevel::COMPILE_TIME));
    assert!(summary.trick_for_consumer(NodeId(999)).is_none());
    assert!(!summary.has_shape_triggers(DefId(999)));
}

#[test]
fn memo_cache_queries_and_clear() {
    let interner = Interner::new();
    let mut cache = MixResidualCache::with_limits(StageLimits::default());
    assert!(cache.mem_limit_bytes() > 0);
    assert!(cache.is_empty());
    assert_eq!(cache.len_l1(), 0);
    assert_eq!(cache.len_l2(), 0);
    let _ = cache.telemetry();
    let _ = cache.state_digest();

    let key = MixL1Key::compute(
        FuncId(0),
        None,
        None,
        &[],
        Digest::from_bytes([7u8; 32]),
        StageLimits::default(),
        &interner,
    );
    let _ = key.digest();
    assert!(cache.peek_l1(&key).is_none());
    assert!(cache.lookup_l1(&key).is_none());
    assert!(cache.lookup_l2(CanonicalSpecHash(Digest::ZERO)).is_none());

    let req = CacheInsertRequest {
        key,
        canonical_hash: CanonicalSpecHash(Digest::from_bytes([9u8; 32])),
        specialized_func: FuncId(0),
        surviving_params: vec![0],
        folded_const: None,
        estimated_bytes: 128,
    };
    let _ = cache.insert(req);
    cache.clear();
    assert!(cache.is_empty());
}
