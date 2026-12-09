//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`), specialization deduplication, dead-branch fact
//! exclusion, quiescent dirty-node fact-wave propagation, `DirtyConeEngine`
//! early-cutoff reuse, and multi-core `&&&`/`|||` temporal cancellation with
//! specialized pure calls inside `&&&`/`|||` (`R6-00b/fact-wave-verify`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::time::{Duration, Instant};

use zed_check::effects::{ExternalEffects, FactSummary};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeGraph,
    MAX_STANDALONE_AOT_BYTES, NodeMode, OracleConfig, compile_source, verify_differential,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_opt::vectorize::{SimdElemKind, SimdTargetSpec, plan_module_loop_vectorization};
use zed_resolve::DefId;
use zed_rt::{FactAddr, FactDomain, FactHasher, OwnedWord, RtContext, RtHeap};
use zed_span::{FileId, Span};
use zed_stage::bta::{BtaConfig, BtaSeeds, analyze_bta};
use zed_stage::fact_wave::{
    EarlyCutoffOutcome, FactGuardPred, FactKind, FactWaveCache, FactWaveError, FactWaveGuard,
    FactWaveInput, GuardArmSpec, SpecFactSeed, extract_staged_fact_wave_input, hash_settled_facts,
    run_fact_waves, verify_staged_fact_waves,
};
use zed_stage::{
    CanonicalSpecHash, CanonicalSpecId, SpecKey, StageError, StageLimits, compile_unit_interleaved,
};
use zed_zir::VersionRank;

type TestRes = Result<(), Box<dyn Error>>;

fn digest_u64(tag: u64) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_u64(tag);
    h.finish()
}

fn fact_addr_u64(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(tag);
    h.finish()
}

fn make_facts(
    effects: ExternalEffects,
    taints: &[SymId],
    grants: &[SymId],
    facets: &[SymId],
) -> FactSummary {
    let mut t = taints.to_vec();
    t.sort_unstable();
    t.dedup();
    let mut g = grants.to_vec();
    g.sort_unstable();
    g.dedup();
    let mut f = facets.to_vec();
    f.sort_unstable();
    f.dedup();
    FactSummary {
        effects,
        reads_order_dependent_external: false,
        writes_non_keypath_external: false,
        taints: t,
        capability_grants: g,
        facets: f,
    }
}

fn make_seed(
    id: CanonicalSpecId,
    hash_tag: u64,
    local_facts: FactSummary,
    has_pe_barrier: bool,
) -> SpecFactSeed {
    let source_def = match id {
        CanonicalSpecId::Base(d) => d,
        CanonicalSpecId::Shared(s) => DefId(s + 100),
    };
    SpecFactSeed {
        id,
        source_def,
        canonical_hash: CanonicalSpecHash(digest_u64(hash_tag)),
        local_fact_digest: digest_u64(hash_tag ^ 0xA5A5),
        local_facts,
        merged_keys: vec![SpecKey {
            def: source_def,
            args_hash: digest_u64(hash_tag ^ 0x5A5A),
        }],
        is_cryptosafe: false,
        clears_taints: false,
        has_pe_barrier,
        span: Span::synthetic(),
    }
}

#[test]
fn r6_spec_dedup_and_fact_wave_verify_4way_parity() -> TestRes {
    let src = r#"
scale(mode: int, x: int) -> int =
    if mode > 0 { x * 3 + 1 } else { x - 10 };

main() -> int = scale(1, 10) + scale(2, 20) + scale(-1, 5);
"#;
    let compiled = zed_driver::compile_source("scale.zed", src, Default::default())?;
    let staged = compiled.staged;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );
    assert!(
        staged.spec_dedup.duplicates_eliminated >= 1,
        "expected mode=1 and mode=2 to merge onto one shared CanonicalSpecId"
    );
    let wave = staged
        .staging
        .facts
        .as_ref()
        .ok_or("missing production facts")?;
    assert_eq!(staged.staging.fact_waves_run, wave.waves_run);
    assert!(staged.staging.mix_specializations > 0);
    assert!(wave.barrier_quiescence_verified);
    assert!(!wave.zero_overhead_fast_path);
    assert!(wave.pe_barriers_drained >= 1);
    assert!(wave.iterable_sccs_solved >= 1);
    assert!(wave.waves_run >= 1);
    for entry in &wave.settled {
        assert!(entry.effects.is_pure());
        assert_eq!(wave.effects_of(entry.id), ExternalEffects::PURE);
        assert!(wave.facts_of(entry.id).is_some());
    }

    let rep = verify_differential("r6_spec_facts_dedup", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, "int:87");
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    Ok(())
}

#[test]
fn r6_dead_branch_exclusion_and_cryptosafe_4way_parity() -> TestRes {
    let src = r#"
dispatch(debug: bool, x: int) -> int =
    if debug { x * 99 + 7 } else { x + 4 };

@cryptosafe
cs_pick(flag: bool, a: int, b: int) -> int =
    if flag { a + 1 } else { b + 2 };

main() -> (int, int, int) = (
    dispatch(false, 10),
    cs_pick(true, 5, 8),
    cs_pick(false, 5, 8),
);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );
    let wave = verify_staged_fact_waves(&staged, &interner, StageLimits::default())?;
    assert!(wave.barrier_quiescence_verified);
    assert!(
        wave.pruned_edges_severed >= 1,
        "expected dead debug=true branch to be recorded as pruned"
    );

    let rep = verify_differential("r6_spec_facts_dead_branch", src, &OracleConfig::default())?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, "tuple:(int:14,int:6,int:10)");
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    Ok(())
}

#[test]
fn r6_quiescent_fact_wave_sccs_guards_sanitizers_and_order_invariance() -> TestRes {
    let mut interner = Interner::new();
    let untrusted = interner.intern("untrusted");
    let net_grant = interner.intern("netCap");
    let ordered = interner.intern("ordered");
    let _kinds = [
        FactKind::Effects,
        FactKind::TaintSummary,
        FactKind::CapabilitySummary,
        FactKind::FacetSummary,
    ];

    let s_pure = CanonicalSpecId::Shared(0);
    let s_write = CanonicalSpecId::Shared(1);
    let s_scc_a = CanonicalSpecId::Shared(2);
    let s_scc_b = CanonicalSpecId::Shared(3);
    let s_san = CanonicalSpecId::Shared(4);
    let s_guard = CanonicalSpecId::Shared(5);
    let s_crypto = CanonicalSpecId::Shared(6);

    let seed_pure = make_seed(s_pure, 1, FactSummary::empty(), true);
    let seed_write = make_seed(
        s_write,
        2,
        make_facts(
            ExternalEffects::WRITES,
            &[untrusted],
            &[net_grant],
            &[ordered],
        ),
        true,
    );
    let seed_scc_a = make_seed(
        s_scc_a,
        3,
        make_facts(ExternalEffects::READS, &[untrusted], &[], &[]),
        true,
    );
    let seed_scc_b = make_seed(
        s_scc_b,
        4,
        make_facts(ExternalEffects::PURE, &[], &[net_grant], &[ordered]),
        true,
    );
    let mut seed_san = make_seed(s_san, 5, FactSummary::empty(), true);
    seed_san.clears_taints = true;
    let seed_guard = make_seed(s_guard, 6, FactSummary::empty(), true);
    let mut seed_crypto = make_seed(s_crypto, 7, FactSummary::empty(), true);
    seed_crypto.is_cryptosafe = true;

    let guard_prunes_write = FactWaveGuard {
        id: 1,
        owner: s_guard,
        subject: s_pure,
        predicate: FactGuardPred::IsPure,
        then_arm: GuardArmSpec {
            local_facts: make_facts(ExternalEffects::PURE, &[], &[], &[ordered]),
            callees: vec![s_pure],
        },
        else_arm: GuardArmSpec {
            local_facts: make_facts(ExternalEffects::WRITES, &[untrusted], &[net_grant], &[]),
            callees: vec![s_write],
        },
        span: Span::synthetic(),
    };
    let guard_crypto = FactWaveGuard {
        id: 2,
        owner: s_crypto,
        subject: s_write,
        predicate: FactGuardPred::WritesExternal,
        then_arm: GuardArmSpec {
            local_facts: FactSummary::empty(),
            callees: vec![s_pure],
        },
        else_arm: GuardArmSpec {
            local_facts: make_facts(ExternalEffects::READS, &[], &[], &[]),
            callees: vec![s_write],
        },
        span: Span::synthetic(),
    };

    let input_fwd = FactWaveInput {
        seeds: vec![
            seed_pure.clone(),
            seed_write.clone(),
            seed_scc_a.clone(),
            seed_scc_b.clone(),
            seed_san.clone(),
            seed_guard.clone(),
            seed_crypto.clone(),
        ],
        live_edges: vec![
            (s_scc_a, s_scc_b),
            (s_scc_b, s_scc_a),
            (s_san, s_scc_a),
            (s_san, s_scc_b),
            (s_scc_b, s_san),
        ],
        upstream_pruned_edges: 2,
        guards: vec![guard_prunes_write.clone(), guard_crypto.clone()],
    };
    let rep_fwd = run_fact_waves(&input_fwd, &interner, StageLimits::default())?;
    assert!(rep_fwd.barrier_quiescence_verified);
    assert_eq!(rep_fwd.waves_run, 2);
    assert!(rep_fwd.pruned_edges_severed >= 3);

    // Non-cryptosafe guard pruned `else_arm` (`s_write`), so `s_guard` stays pure & untainted!
    let gf = rep_fwd.facts_of(s_guard).ok_or("missing s_guard")?;
    assert!(gf.effects.is_pure());
    assert!(!gf.has_taint(untrusted));
    assert!(gf.has_facet(ordered));
    // `@cryptosafe` guard preserves BOTH arms conservatively!
    assert!(rep_fwd.effects_of(s_crypto).writes_external);
    assert!(rep_fwd.effects_of(s_crypto).reads_external);
    // Cyclic SCC with sanitizer clears taints on `s_san` while preserving `readsExternal`/grants!
    let san_f = rep_fwd.facts_of(s_san).ok_or("missing s_san")?;
    assert!(san_f.effects.reads_external);
    assert!(!san_f.has_taint(untrusted));
    assert!(san_f.has_capability_grant(net_grant));
    assert!(san_f.has_facet(ordered));

    // Reversed input order must yield bit-identical `wave_digest` (thread-count invariance)!
    let mut input_rev = input_fwd;
    input_rev.seeds.reverse();
    input_rev.live_edges.reverse();
    input_rev.guards.reverse();
    let rep_rev = run_fact_waves(&input_rev, &interner, StageLimits::default())?;
    assert_eq!(rep_fwd.wave_digest, rep_rev.wave_digest);
    assert_eq!(rep_fwd.settled, rep_rev.settled);

    // Exercise all remaining FactGuardPred variants cleanly.
    let wf = rep_fwd.facts_of(s_write).ok_or("missing s_write")?;
    assert!(FactGuardPred::WritesExternal.matches(wf));
    assert!(!FactGuardPred::ReadsExternal.matches(wf));
    assert!(FactGuardPred::HasTaint(untrusted).matches(wf));
    assert!(FactGuardPred::HasCapabilityGrant(net_grant).matches(wf));
    assert!(FactGuardPred::HasFacet(ordered).matches(wf));
    Ok(())
}

#[test]
fn r6_fact_wave_paradox_cycle_refusal_budgets_and_all_dynamic_fast_path() -> TestRes {
    let interner = Interner::new();
    let a = CanonicalSpecId::Base(DefId(1));
    let b = CanonicalSpecId::Base(DefId(2));
    let c = CanonicalSpecId::Base(DefId(3));

    // 1. Empty & all-dynamic zero-overhead fast path (`waves_run == 0`, `zero_overhead_fast_path`).
    let empty_rep = run_fact_waves(&FactWaveInput::default(), &interner, StageLimits::default())?;
    assert!(empty_rep.zero_overhead_fast_path);
    assert_eq!(empty_rep.waves_run, 0);

    let dyn_input = FactWaveInput {
        seeds: vec![
            make_seed(a, 10, FactSummary::empty(), false),
            make_seed(
                b,
                11,
                make_facts(ExternalEffects::READS, &[], &[], &[]),
                false,
            ),
        ],
        live_edges: Vec::new(),
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let dyn_rep = run_fact_waves(&dyn_input, &interner, StageLimits::default())?;
    assert!(dyn_rep.zero_overhead_fast_path);
    assert_eq!(dyn_rep.waves_run, 0);
    assert_eq!(dyn_rep.pe_barriers_drained, 0);
    assert!(dyn_rep.effects_of(b).reads_external);

    // 2. Direct self-referential fact guard paradox (`a` branches on `a::writesExternal`).
    let self_paradox = FactWaveInput {
        seeds: vec![make_seed(a, 20, FactSummary::empty(), true)],
        live_edges: Vec::new(),
        upstream_pruned_edges: 0,
        guards: vec![FactWaveGuard {
            id: 9,
            owner: a,
            subject: a,
            predicate: FactGuardPred::WritesExternal,
            then_arm: GuardArmSpec::default(),
            else_arm: GuardArmSpec {
                local_facts: make_facts(ExternalEffects::WRITES, &[], &[], &[]),
                callees: Vec::new(),
            },
            span: Span::synthetic(),
        }],
    };
    let err_self = run_fact_waves(&self_paradox, &interner, StageLimits::default());
    assert!(matches!(
        err_self,
        Err(FactWaveError::SelfReferentialFactGuard { guard_id: 9, ref witness })
            if witness.cycle_nodes.len() >= 2
    ));

    // 3. Indirect 3-node paradox (`c -> b -> a`, while `a` has a `Once` guard on `c::writesExternal`).
    let indirect_paradox = FactWaveInput {
        seeds: vec![
            make_seed(a, 30, FactSummary::empty(), true),
            make_seed(b, 31, FactSummary::empty(), true),
            make_seed(c, 32, FactSummary::empty(), true),
        ],
        live_edges: vec![(c, b), (b, a)],
        upstream_pruned_edges: 0,
        guards: vec![FactWaveGuard {
            id: 10,
            owner: a,
            subject: c,
            predicate: FactGuardPred::WritesExternal,
            then_arm: GuardArmSpec::default(),
            else_arm: GuardArmSpec {
                local_facts: make_facts(ExternalEffects::WRITES, &[], &[], &[]),
                callees: Vec::new(),
            },
            span: Span::synthetic(),
        }],
    };
    let err_ind = run_fact_waves(&indirect_paradox, &interner, StageLimits::default());
    assert!(matches!(
        err_ind,
        Err(FactWaveError::SelfReferentialFactGuard { guard_id: 10, .. })
    ));

    // 4. Duplicate seed, unknown edge/guard target, and StageLimits(W, M) refusal.
    let dup = FactWaveInput {
        seeds: vec![
            make_seed(a, 1, FactSummary::empty(), true),
            make_seed(a, 2, FactSummary::empty(), true),
        ],
        ..FactWaveInput::default()
    };
    assert!(matches!(
        run_fact_waves(&dup, &interner, StageLimits::default()),
        Err(FactWaveError::DuplicateSeed { id }) if id == a
    ));
    let unk = FactWaveInput {
        seeds: vec![make_seed(a, 1, FactSummary::empty(), true)],
        live_edges: vec![(a, b)],
        ..FactWaveInput::default()
    };
    assert!(matches!(
        run_fact_waves(&unk, &interner, StageLimits::default()),
        Err(FactWaveError::UnknownSpec { id }) if id == b
    ));
    let tight_w = StageLimits {
        work_limit: 1,
        ..StageLimits::default()
    };
    assert!(matches!(
        run_fact_waves(&indirect_paradox, &interner, tight_w),
        Err(FactWaveError::Stage(StageError::WorkLimitExceeded {
            limit: 1
        }))
    ));
    let tight_m = StageLimits {
        mem_limit_bytes: 8,
        ..StageLimits::default()
    };
    assert!(matches!(
        run_fact_waves(&indirect_paradox, &interner, tight_m),
        Err(FactWaveError::Stage(StageError::MemoryLimitExceeded {
            limit: 8
        }))
    ));
    Ok(())
}

#[test]
fn r6_fact_wave_cache_early_cutoff_and_dirty_cone_engine_integration() -> TestRes {
    let mut interner = Interner::new();
    let taint = interner.intern("userInput");
    let leaf = CanonicalSpecId::Shared(0);
    let mid = CanonicalSpecId::Shared(1);
    let top = CanonicalSpecId::Shared(2);
    let other = CanonicalSpecId::Shared(3);

    let s_leaf = make_seed(
        leaf,
        100,
        make_facts(ExternalEffects::READS, &[], &[], &[]),
        true,
    );
    let mut s_mid = make_seed(mid, 101, FactSummary::empty(), true);
    s_mid.clears_taints = true;
    let s_top = make_seed(top, 102, FactSummary::empty(), true);
    let s_other = make_seed(other, 103, FactSummary::empty(), true);
    let input = FactWaveInput {
        seeds: vec![s_leaf.clone(), s_mid.clone(), s_top, s_other],
        live_edges: vec![(mid, leaf), (top, mid)],
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let report = run_fact_waves(&input, &interner, StageLimits::default())?;
    let mut cache = FactWaveCache::from_wave(&input, &report);
    assert_eq!(cache.len(), 4);
    assert!(!cache.is_empty());

    // 1. O(1) early cutoff on unchanged seed and Level-1 SpecKey.
    assert!(matches!(
        cache.check_early_cutoff(leaf, s_leaf.canonical_hash, s_leaf.local_fact_digest),
        EarlyCutoffOutcome::ReuseUnchanged(d) if d == cache.settled_digest(leaf).unwrap_or(Digest::ZERO)
    ));
    assert!(matches!(
        cache.check_key_early_cutoff(
            s_leaf.merged_keys[0],
            s_leaf.canonical_hash,
            s_leaf.local_fact_digest,
        ),
        EarlyCutoffOutcome::ReuseUnchanged(_)
    ));
    assert_eq!(
        cache.check_early_cutoff(
            leaf,
            CanonicalSpecHash(digest_u64(999)),
            s_leaf.local_fact_digest
        ),
        EarlyCutoffOutcome::DirtyRecompute
    );
    let inc_noop = cache.apply_incremental_wave(
        std::slice::from_ref(&s_leaf),
        None,
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(inc_noop.seed_early_cutoffs, 1);
    assert_eq!(inc_noop.dirty_cone_recomputed, 0);

    // 2. Adapton/BSalaC intermediate caller early cutoff: adding taint to `leaf` is
    //    sanitized by `mid`, so `mid`'s settled digest stays identical and `top` is NOT recomputed!
    let mut edited_leaf = s_leaf;
    edited_leaf.canonical_hash = CanonicalSpecHash(digest_u64(1001));
    edited_leaf.local_fact_digest = digest_u64(1002);
    edited_leaf.local_facts = make_facts(ExternalEffects::READS, &[taint], &[], &[]);
    let inc_cut =
        cache.apply_incremental_wave(&[edited_leaf], None, &interner, StageLimits::default())?;
    assert_eq!(inc_cut.changed_settled, vec![leaf]);
    assert_eq!(inc_cut.caller_early_cutoffs, 1);
    assert_eq!(inc_cut.dirty_cone_recomputed, 2);
    assert!(
        cache
            .settled_facts(leaf)
            .is_some_and(|f| f.has_taint(taint))
    );
    assert!(
        cache
            .settled_facts(mid)
            .is_some_and(|f| !f.has_taint(taint))
    );

    // 3. Export acyclic condensed topology directly into `DirtyConeEngine` with 0 leaks!
    let topo = cache.export_dirty_cone_topology();
    assert_eq!(topo.nodes.len(), 4);
    assert_eq!(topo.edges.len(), 2);
    let mut specs = Vec::with_capacity(topo.nodes.len());
    for n in &topo.nodes {
        specs.push(ConeNodeSpec {
            id: ConeNodeId(n.scc_id),
            fact_addr: fact_addr_u64(u64::from(n.scc_id) + 1),
            rank: VersionRank::new(0, u64::from(n.rank)),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
    }
    let edges: Vec<ConeEdgeSpec> = topo
        .edges
        .iter()
        .map(|e| ConeEdgeSpec {
            src: ConeNodeId(e.src),
            dst: ConeNodeId(e.dst),
        })
        .collect();
    let graph = DirtyConeGraph::new(specs, edges)?;
    let mut engine = DirtyConeEngine::new(graph);
    let mut heap = RtHeap::new();
    let leaf_scc = topo
        .nodes
        .iter()
        .find(|n| n.members.contains(&leaf))
        .ok_or("missing leaf scc")?
        .scc_id;
    let other_scc = topo
        .nodes
        .iter()
        .find(|n| n.members.contains(&other))
        .ok_or("missing other scc")?
        .scc_id;
    let w1 = engine.commit_wave(
        &mut heap,
        1,
        vec![
            (ConeNodeId(leaf_scc), OwnedWord::int(1)),
            (ConeNodeId(other_scc), OwnedWord::int(2)),
        ],
        |_id, inputs, _h| {
            let sum: i64 = inputs.iter().filter_map(OwnedWord::as_int).sum();
            Ok(OwnedWord::int(sum))
        },
    )?;
    assert_eq!(w1.evaluated_nodes.len(), 2);
    let w2 = engine.commit_wave(
        &mut heap,
        2,
        vec![(ConeNodeId(leaf_scc), OwnedWord::int(1))],
        |_id, _inputs, _h| Ok(OwnedWord::int(999)),
    )?;
    assert_eq!(w2.cutoff_nodes, vec![ConeNodeId(leaf_scc)]);
    assert!(w2.evaluated_nodes.is_empty());
    assert_eq!(heap.live_objects(), 0);
    let _ = hash_settled_facts(
        leaf,
        CanonicalSpecHash(digest_u64(1)),
        &FactSummary::empty(),
        false,
        false,
        &interner,
    );
    Ok(())
}

#[test]
fn r6_par_bool_with_specialized_pure_calls_4way_parity_and_temporal_cancel() -> TestRes {
    // 1. Specialized pure calls inside `&&&` and `|||` + SpecDedup + fact-wave + BTA + vectorize + 4-way parity!
    let par_spec_src = r#"
pred(mode: int, x: int) -> bool =
    if mode > 0 { x * 2 > 10 } else { x < 0 };

check_both(x: int) -> bool = pred(1, x) &&& pred(2, x + 1);

check_any(x: int) -> bool = pred(-1, x) ||| pred(1, x);

main() -> (bool, bool, bool, bool) = (
    check_both(6),
    check_both(2),
    check_any(-5),
    check_any(6),
);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(
        FileId(0),
        par_spec_src,
        &mut interner,
        StageLimits::default(),
    )?;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );
    assert!(staged.spec_dedup.duplicates_eliminated >= 1);
    let wave_in = extract_staged_fact_wave_input(&staged);
    assert!(
        !wave_in.live_edges.is_empty(),
        "ParBool branches must expose live specialized calls"
    );
    let wave = verify_staged_fact_waves(&staged, &interner, StageLimits::default())?;
    assert!(wave.barrier_quiescence_verified);
    if let Some(res) = &staged.residual {
        let bta = analyze_bta(
            &res.residual_module,
            &BtaSeeds::default(),
            &interner,
            BtaConfig::default(),
        )?;
        assert!(!bta.funcs.is_empty());
        let vec_plan = plan_module_loop_vectorization(
            &res.residual_module,
            None,
            SimdTargetSpec::avx2(),
            SimdElemKind::I64,
            false,
        )?;
        assert_eq!(vec_plan.vectorized_loops.len(), 0);
    }

    let rep = verify_differential(
        "r6_spec_facts_par_bool",
        par_spec_src,
        &OracleConfig::default(),
    )?;
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        rep.kernel_canonical,
        "tuple:(bool:true,bool:false,bool:true,bool:true)"
    );
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);

    // 2. Multi-core temporal cancellation when a specialized pure call runs inside `&&&`!
    let cancel_src = r#"
heavy_spec(mode: int, limit: int) -> bool = {
    local step = if mode > 0 { 1 } else { 2 };
    local sim = loop t {
        while t < limit;
        initial acc = 0;
        acc' = acc + step;
    };
    sim.acc >= 0
};

fast_false(mode: int, x: int) -> bool =
    if mode > 0 { x < 0 } else { x > 0 };

main() -> bool = heavy_spec(1, 50_000_000) &&& fast_false(1, 7);
"#;
    let compiled = compile_source(
        "r6_spec_facts_par_cancel.zed",
        cancel_src,
        CompileConfig::default(),
    )?;
    assert!(!compiled.has_errors(), "errors: {:?}", compiled.diagnostics);
    let elab = compiled.elaborated().ok_or("missing elab")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: compiled.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(256);
    let t0 = Instant::now();
    let v = jit.call_func_owned(elab.module.entry.ok_or("entry")?, &mut ctx, &[])?;
    assert_eq!(v.as_bool(), Some(false));
    assert!(
        t0.elapsed() < Duration::from_secs(2),
        "specialized ParBool temporal cancellation took {:?}",
        t0.elapsed()
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn is_pure_guard(
    id: u32,
    owner: CanonicalSpecId,
    subject: CanonicalSpecId,
    else_facts: &FactSummary,
) -> FactWaveGuard {
    FactWaveGuard {
        id,
        owner,
        subject,
        predicate: FactGuardPred::IsPure,
        then_arm: GuardArmSpec {
            local_facts: FactSummary::empty(),
            callees: vec![],
        },
        else_arm: GuardArmSpec {
            local_facts: else_facts.clone(),
            callees: vec![],
        },
        span: Span::synthetic(),
    }
}

#[test]
fn r6_fact_wave_chained_guards_and_multi_guard_paradox_refusal() -> TestRes {
    let interner = Interner::new();
    let a = CanonicalSpecId::Base(DefId(201));
    let b = CanonicalSpecId::Base(DefId(202));
    let c = CanonicalSpecId::Base(DefId(203));
    let b_caller = CanonicalSpecId::Base(DefId(204));
    let d = CanonicalSpecId::Base(DefId(205));
    let pure = FactSummary::empty();
    let impure = make_facts(ExternalEffects::WRITES, &[], &[], &[]);

    // 1. 2-hop chained guards + indirect call-through-guard chain:
    //    C pure -> B owns G1(C.isPure) -> B_caller calls B -> A owns G0(B.isPure), D owns G2(B_caller.isPure).
    //    Wave 1 MUST defer G0 and G2 until G1 settles B pure, so A and D settle pure on Wave 2+.
    let chain_in = FactWaveInput {
        seeds: vec![
            make_seed(a, 201, pure.clone(), true),
            make_seed(b, 202, pure.clone(), true),
            make_seed(c, 203, pure.clone(), true),
            make_seed(b_caller, 204, pure.clone(), true),
            make_seed(d, 205, pure.clone(), true),
        ],
        live_edges: vec![(b_caller, b)],
        upstream_pruned_edges: 0,
        guards: vec![
            is_pure_guard(10, a, b, &impure),
            is_pure_guard(11, b, c, &impure),
            is_pure_guard(12, d, b_caller, &impure),
        ],
    };
    let rep = run_fact_waves(&chain_in, &interner, StageLimits::default())?;
    assert!(rep.waves_run >= 3, "chained guards must run >= 3 waves");
    assert_eq!(
        rep.guard_decisions,
        vec![(11, true), (10, true), (12, true)]
    );
    for id in [a, b, c, b_caller, d] {
        let sf = rep.get(id).ok_or("missing chained spec")?;
        assert!(sf.effects.is_pure(), "{id:?} must settle pure");
    }

    // 2. 2-guard mutual Wait-SCC paradox (A -G0-> B -G1-> A) MUST fail closed.
    let mutual_paradox = FactWaveInput {
        seeds: vec![
            make_seed(a, 211, pure.clone(), true),
            make_seed(b, 212, pure.clone(), true),
        ],
        live_edges: vec![],
        upstream_pruned_edges: 0,
        guards: vec![
            is_pure_guard(20, a, b, &impure),
            is_pure_guard(21, b, a, &impure),
        ],
    };
    assert!(matches!(
        run_fact_waves(&mutual_paradox, &interner, StageLimits::default()),
        Err(FactWaveError::SelfReferentialFactGuard { witness, .. }) if !witness.cycle_nodes.is_empty()
    ));

    // 3. Mixed call + guard Wait-SCC paradox (A -G0-> B -call-> C -G1-> A) MUST fail closed.
    let mixed_paradox = FactWaveInput {
        seeds: vec![
            make_seed(a, 221, pure.clone(), true),
            make_seed(b, 222, pure.clone(), true),
            make_seed(c, 223, pure, true),
        ],
        live_edges: vec![(b, c)],
        upstream_pruned_edges: 0,
        guards: vec![
            is_pure_guard(30, a, b, &impure),
            is_pure_guard(31, c, a, &impure),
        ],
    };
    assert!(matches!(
        run_fact_waves(&mixed_paradox, &interner, StageLimits::default()),
        Err(FactWaveError::SelfReferentialFactGuard { witness, .. }) if !witness.cycle_nodes.is_empty()
    ));
    Ok(())
}

#[test]
fn r6_fact_wave_cache_updated_edges_and_linear_cyclic_dirty_scc() -> TestRes {
    let mut interner = Interner::new();
    let taint = interner.intern("untrusted");
    let leaf = CanonicalSpecId::Base(DefId(301));
    let mid = CanonicalSpecId::Base(DefId(302));
    let top = CanonicalSpecId::Base(DefId(303));
    let pure = FactSummary::empty();
    let impure = make_facts(ExternalEffects::WRITES, &[], &[], &[]);

    // 1. Edge-only incremental updates with empty `edited_seeds` MUST recompute affected callers.
    let input = FactWaveInput {
        seeds: vec![
            make_seed(leaf, 301, impure, true),
            make_seed(mid, 302, pure.clone(), true),
            make_seed(top, 303, pure.clone(), true),
        ],
        live_edges: vec![(mid, leaf), (top, mid)],
        upstream_pruned_edges: 0,
        guards: vec![],
    };
    let report = run_fact_waves(&input, &interner, StageLimits::default())?;
    let mut cache = FactWaveCache::from_wave(&input, &report);
    assert!(
        cache
            .settled_facts(top)
            .is_some_and(|f| f.effects.writes_external)
    );
    let prev_top_digest = cache.settled_digest(top).ok_or("missing top digest")?;

    // Remove impure edge `(mid, leaf)` with empty `edited_seeds`: `mid` and `top` must become pure!
    let inc_rm = cache.apply_incremental_wave(
        &[],
        Some(&[(top, mid)]),
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(
        inc_rm.changed_settled,
        vec![leaf_or_sorted(mid, top).0, leaf_or_sorted(mid, top).1]
    );
    assert!(
        cache
            .settled_facts(mid)
            .is_some_and(|f| f.effects.is_pure())
    );
    assert!(
        cache
            .settled_facts(top)
            .is_some_and(|f| f.effects.is_pure())
    );
    assert_ne!(
        cache.settled_digest(top).ok_or("missing digest")?,
        prev_top_digest
    );

    // Re-add impure edge `(mid, leaf)` with empty `edited_seeds`: `mid` and `top` must re-acquire writes!
    let inc_add = cache.apply_incremental_wave(
        &[],
        Some(&[(mid, leaf), (top, mid)]),
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(inc_add.changed_settled.len(), 2);
    assert!(
        cache
            .settled_facts(top)
            .is_some_and(|f| f.effects.writes_external)
    );

    // 2. Linear `O(V + E)` cyclic dirty SCC (N = 256 cycle) with `@sanitizer` boundary + budget enforcement.
    let n = 256usize;
    let ids: Vec<CanonicalSpecId> = (0..n).map(|i| CanonicalSpecId::Shared(i as u32)).collect();
    let mut cyc_seeds = Vec::with_capacity(n);
    let mut cyc_edges = Vec::with_capacity(n);
    for (i, &id) in ids.iter().enumerate() {
        let lf = if i == 0 {
            make_facts(ExternalEffects::READS, &[taint], &[], &[])
        } else {
            pure.clone()
        };
        let mut seed = make_seed(id, 400 + i as u64, lf, true);
        seed.clears_taints = i == 128;
        cyc_seeds.push(seed);
        cyc_edges.push((id, ids[(i + 1) % n]));
    }
    let cyc_in = FactWaveInput {
        seeds: cyc_seeds.clone(),
        live_edges: cyc_edges,
        upstream_pruned_edges: 0,
        guards: vec![],
    };
    let cyc_rep = run_fact_waves(&cyc_in, &interner, StageLimits::default())?;
    assert!(
        cyc_rep
            .get(ids[128])
            .is_some_and(|s| s.facts.taints.is_empty() && s.effects.reads_external)
    );
    assert!(
        cyc_rep
            .get(ids[127])
            .is_some_and(|s| s.facts.taints.is_empty() && s.effects.reads_external)
    );
    assert!(
        cyc_rep
            .get(ids[129])
            .is_some_and(|s| s.facts.has_taint(taint) && s.effects.reads_external)
    );

    let mut cyc_cache = FactWaveCache::from_wave(&cyc_in, &cyc_rep);
    let mut edited_0 = cyc_seeds[0].clone();
    edited_0.canonical_hash = CanonicalSpecHash(digest_u64(99_001));
    edited_0.local_fact_digest = digest_u64(99_002);
    edited_0.local_facts = make_facts(ExternalEffects::WRITES, &[taint], &[], &[]);
    // Budget passes `collect_dirty_cone` (256) and trips inside `recompute_dirty_scc`.
    let tight = StageLimits {
        work_limit: 300,
        mem_limit_bytes: 1024 * 1024,
    };
    assert!(matches!(
        cyc_cache.apply_incremental_wave(std::slice::from_ref(&edited_0), None, &interner, tight),
        Err(FactWaveError::Stage(
            zed_stage::StageError::WorkLimitExceeded { .. }
        ))
    ));
    let mut cyc_cache2 = FactWaveCache::from_wave(&cyc_in, &cyc_rep);
    let inc_cyc =
        cyc_cache2.apply_incremental_wave(&[edited_0], None, &interner, StageLimits::default())?;
    assert_eq!(inc_cyc.dirty_cone_recomputed, n);
    assert!(
        cyc_cache2
            .settled_facts(ids[128])
            .is_some_and(|f| f.taints.is_empty() && f.effects.writes_external)
    );
    assert!(
        cyc_cache2
            .settled_facts(ids[127])
            .is_some_and(|f| f.taints.is_empty() && f.effects.writes_external)
    );
    assert!(
        cyc_cache2
            .settled_facts(ids[129])
            .is_some_and(|f| f.has_taint(taint) && f.effects.writes_external)
    );
    Ok(())
}

fn leaf_or_sorted(a: CanonicalSpecId, b: CanonicalSpecId) -> (CanonicalSpecId, CanonicalSpecId) {
    if a <= b { (a, b) } else { (b, a) }
}
