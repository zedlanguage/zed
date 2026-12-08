//! Edge and branch coverage tests for `zed-stage::fact_wave` (`fact_wave.rs`,
//! `cutoff.rs`, `dag_wave.rs`, `solve.rs`) and `spec_dedup::hash_plan`
//! (`NodeKind::ParBool` hashing inside specialized functions).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::{ExternalEffects, FactSummary};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::fact_wave::{
    EarlyCutoffOutcome, FactGuardPred, FactWaveCache, FactWaveError, FactWaveGuard, FactWaveInput,
    GuardArmSpec, SpecFactSeed, extract_staged_fact_wave_input, run_fact_waves,
    verify_staged_fact_waves,
};
use zed_stage::{
    CanonicalSpecHash, CanonicalSpecId, SpecKey, StageLimits, compile_unit_interleaved,
};

type TestRes = Result<(), Box<dyn Error>>;

fn dig(tag: u64) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_u64(tag);
    h.finish()
}

fn seed_of(
    id: CanonicalSpecId,
    tag: u64,
    local_facts: FactSummary,
    has_pe_barrier: bool,
    clears_taints: bool,
) -> SpecFactSeed {
    let source_def = match id {
        CanonicalSpecId::Base(d) => d,
        CanonicalSpecId::Shared(s) => DefId(s + 500),
    };
    SpecFactSeed {
        id,
        source_def,
        canonical_hash: CanonicalSpecHash(dig(tag)),
        local_fact_digest: dig(tag ^ 0x55AA),
        local_facts,
        merged_keys: vec![SpecKey {
            def: source_def,
            args_hash: dig(tag ^ 0xAA55),
        }],
        is_cryptosafe: false,
        clears_taints,
        has_pe_barrier,
        span: Span::synthetic(),
    }
}

#[test]
fn fact_wave_error_paths_false_guard_external_scc_callee_and_sanitizer_fast_path() -> TestRes {
    let mut interner = Interner::new();
    let taint = interner.intern("untrusted");
    let a = CanonicalSpecId::Base(DefId(1));
    let b = CanonicalSpecId::Base(DefId(2));
    let ext = CanonicalSpecId::Base(DefId(3));
    let missing = CanonicalSpecId::Base(DefId(99));
    let pure = FactSummary::empty();
    let mut tainted = FactSummary::empty();
    tainted.taints.push(taint);
    let mut writes = FactSummary::empty();
    writes.effects = ExternalEffects::WRITES;

    // 1. All-dynamic fast path (`has_pe_barrier = false`, zero edges/guards) with `@sanitizer`.
    let fast_in = FactWaveInput {
        seeds: vec![seed_of(a, 1, tainted.clone(), false, true)],
        live_edges: vec![],
        upstream_pruned_edges: 0,
        guards: vec![],
    };
    let fast_rep = run_fact_waves(&fast_in, &interner, StageLimits::default())?;
    assert!(fast_rep.zero_overhead_fast_path);
    assert!(fast_rep.facts_of(a).is_some_and(|f| f.taints.is_empty()));

    // 2. `UnknownSpec` error paths in `normalize_input` and `index_guards` (caller, owner, subject, arm callee).
    let bad_caller = FactWaveInput {
        seeds: vec![seed_of(a, 2, pure.clone(), true, false)],
        live_edges: vec![(missing, a)],
        upstream_pruned_edges: 0,
        guards: vec![],
    };
    assert!(matches!(
        run_fact_waves(&bad_caller, &interner, StageLimits::default()),
        Err(FactWaveError::UnknownSpec { id }) if id == missing
    ));

    let mk_guard = |owner, subject, then_c: Vec<CanonicalSpecId>| FactWaveGuard {
        id: 1,
        owner,
        subject,
        predicate: FactGuardPred::IsPure,
        then_arm: GuardArmSpec {
            local_facts: pure.clone(),
            callees: then_c,
        },
        else_arm: GuardArmSpec {
            local_facts: pure.clone(),
            callees: vec![],
        },
        span: Span::synthetic(),
    };
    for bad_guard in [
        mk_guard(missing, a, vec![]),
        mk_guard(a, missing, vec![]),
        mk_guard(a, a, vec![missing]),
    ] {
        let bad_in = FactWaveInput {
            seeds: vec![seed_of(a, 3, pure.clone(), true, false)],
            live_edges: vec![],
            upstream_pruned_edges: 0,
            guards: vec![bad_guard],
        };
        assert!(matches!(
            run_fact_waves(&bad_in, &interner, StageLimits::default()),
            Err(FactWaveError::UnknownSpec { id }) if id == missing
        ));
    }

    // 3. Multi-node SCC (`a <-> b`) calling external callee `ext` + false-branch guard pruning `then_callees`.
    let scc_in = FactWaveInput {
        seeds: vec![
            seed_of(a, 10, pure.clone(), true, false),
            seed_of(b, 11, pure.clone(), true, false),
            seed_of(ext, 12, writes.clone(), true, false),
        ],
        live_edges: vec![(a, b), (b, a), (a, ext), (ext, ext)],
        upstream_pruned_edges: 0,
        guards: vec![FactWaveGuard {
            id: 7,
            owner: a,
            subject: ext,
            predicate: FactGuardPred::IsPure,
            then_arm: GuardArmSpec {
                local_facts: pure.clone(),
                callees: vec![b],
            },
            else_arm: GuardArmSpec {
                local_facts: pure,
                callees: vec![],
            },
            span: Span::synthetic(),
        }],
    };
    let scc_rep = run_fact_waves(&scc_in, &interner, StageLimits::default())?;
    assert_eq!(scc_rep.guard_decisions, vec![(7, false)]);
    assert!(scc_rep.pruned_edges_severed >= 1);
    assert!(scc_rep.effects_of(b).writes_external);

    // 4. `FactWaveCache` unknown-key early cutoff, new incremental seed, multi-node SCC export,
    //    and edge update referencing an unknown spec id.
    let mut cache = FactWaveCache::from_wave(&scc_in, &scc_rep);
    let unknown_key = SpecKey {
        def: DefId(777),
        args_hash: dig(777),
    };
    assert_eq!(
        cache.check_key_early_cutoff(unknown_key, CanonicalSpecHash(dig(1)), dig(2)),
        EarlyCutoffOutcome::DirtyRecompute
    );
    let topo = cache.export_dirty_cone_topology();
    assert!(topo.nodes.iter().any(|n| n.members.len() == 2));
    assert_eq!(topo.edges.len(), 1);

    let fresh = CanonicalSpecId::Base(DefId(4));
    let s_fresh = seed_of(fresh, 44, FactSummary::empty(), true, false);
    let inc = cache.apply_incremental_wave(
        &[s_fresh],
        Some(&[(a, b), (b, a), (a, ext), (missing, fresh)]),
        &interner,
        StageLimits::default(),
    )?;
    assert!(inc.changed_settled.contains(&fresh));

    // Caller early cutoff + unchanged grandcaller + no-op seed cutoff + duplicate dirty roots:
    // grand -> san (clears_taints=true) -> leaf (changes taint).
    let leaf = CanonicalSpecId::Base(DefId(20));
    let san = CanonicalSpecId::Base(DefId(21));
    let grand = CanonicalSpecId::Base(DefId(22));
    let s_leaf0 = seed_of(leaf, 200, FactSummary::empty(), false, false);
    let s_san0 = seed_of(san, 201, FactSummary::empty(), false, true);
    let s_grand0 = seed_of(grand, 202, FactSummary::empty(), false, false);
    let base_in = FactWaveInput {
        seeds: vec![s_leaf0.clone(), s_san0.clone(), s_grand0.clone()],
        live_edges: vec![(grand, san), (san, leaf)],
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let base_rep = run_fact_waves(&base_in, &interner, StageLimits::default())?;
    let mut c2 = FactWaveCache::from_wave(&base_in, &base_rep);
    assert!(matches!(
        c2.check_early_cutoff(leaf, s_leaf0.canonical_hash, s_leaf0.local_fact_digest),
        EarlyCutoffOutcome::ReuseUnchanged(_)
    ));
    let noop = c2.apply_incremental_wave(
        std::slice::from_ref(&s_leaf0),
        None,
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(noop.seed_early_cutoffs, 1);
    assert_eq!(noop.dirty_cone_recomputed, 0);

    let net_sym = interner.intern("net");
    let mut net_tainted = FactSummary::empty();
    net_tainted.taints.push(net_sym);
    let mut dirty_leaf = seed_of(leaf, 209, net_tainted.clone(), false, false);
    dirty_leaf.local_fact_digest = dig(2099);
    let dup_inc = c2.apply_incremental_wave(
        &[dirty_leaf.clone(), dirty_leaf],
        None,
        &interner,
        StageLimits::default(),
    )?;
    assert!(dup_inc.changed_settled.contains(&leaf));
    assert!(dup_inc.caller_early_cutoffs >= 1);

    // Extra cutoff.rs edges:
    // - `from_wave` with a seed absent from `report`
    // - `export_dirty_cone_topology` with unknown caller & unknown callee edges
    // - dirty root whose settled digest does NOT change (`!root_set.contains(&cid)` false arm)
    // - `StageLimits` budget sweep through `collect_dirty_cone` and `recompute_dirty_scc`
    let orphan = CanonicalSpecId::Base(DefId(999));
    let mut extra_in = base_in.clone();
    extra_in
        .seeds
        .push(seed_of(orphan, 999, FactSummary::empty(), false, false));
    let mut c3 = FactWaveCache::from_wave(&extra_in, &base_rep);
    let _ = c3.apply_incremental_wave(
        &[],
        Some(&[(grand, san), (san, leaf), (orphan, leaf), (grand, orphan)]),
        &interner,
        StageLimits::default(),
    )?;
    let topo3 = c3.export_dirty_cone_topology();
    assert!(!topo3.nodes.is_empty());
    for work_limit in 0..=15u64 {
        let mut c_lim = c2.clone();
        let mut d_leaf = seed_of(leaf, 211 + work_limit, FactSummary::empty(), false, false);
        d_leaf.local_fact_digest = dig(3000 + work_limit);
        let _ = c_lim.apply_incremental_wave(
            &[d_leaf],
            None,
            &interner,
            StageLimits {
                work_limit,
                ..StageLimits::default()
            },
        );
    }

    // Guards: cryptosafe owner (skip pruning), true decision (prunes else_callees),
    // self-paradox (subject == owner), 3-node paradox cycle, and `dag_wave` budget sweep.
    let g_owner = CanonicalSpecId::Base(DefId(30));
    let g_subj = CanonicalSpecId::Base(DefId(31));
    let g_dead = CanonicalSpecId::Base(DefId(32));
    let mut cs_owner = seed_of(g_owner, 300, FactSummary::empty(), true, false);
    cs_owner.is_cryptosafe = true;
    let s_subj = seed_of(g_subj, 301, net_tainted, true, false);
    let s_dead = seed_of(g_dead, 302, FactSummary::empty(), true, false);
    let g_rep = run_fact_waves(
        &FactWaveInput {
            seeds: vec![cs_owner, s_subj.clone(), s_dead.clone()],
            live_edges: Vec::new(),
            upstream_pruned_edges: 0,
            guards: vec![FactWaveGuard {
                id: 77,
                owner: g_owner,
                subject: g_subj,
                predicate: FactGuardPred::HasTaint(net_sym),
                then_arm: GuardArmSpec::default(),
                else_arm: GuardArmSpec {
                    callees: vec![g_dead],
                    local_facts: FactSummary::empty(),
                },
                span: Span::synthetic(),
            }],
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(g_rep.guard_decisions, vec![(77, true)]);
    assert_eq!(g_rep.pruned_edges_severed, 0);

    // Self-paradox (`subject == owner`) and 3-node paradox cycle (`p0 -> p1 -> p2`, guard on p0 inspecting p2).
    let self_err = run_fact_waves(
        &FactWaveInput {
            seeds: vec![seed_of(g_owner, 310, FactSummary::empty(), true, false)],
            live_edges: Vec::new(),
            upstream_pruned_edges: 0,
            guards: vec![FactWaveGuard {
                id: 78,
                owner: g_owner,
                subject: g_owner,
                predicate: FactGuardPred::IsPure,
                then_arm: GuardArmSpec::default(),
                else_arm: GuardArmSpec::default(),
                span: Span::synthetic(),
            }],
        },
        &interner,
        StageLimits::default(),
    );
    assert!(matches!(
        self_err,
        Err(FactWaveError::SelfReferentialFactGuard { guard_id: 78, .. })
    ));

    let p0 = CanonicalSpecId::Base(DefId(40));
    let p1 = CanonicalSpecId::Base(DefId(41));
    let p2 = CanonicalSpecId::Base(DefId(42));
    let p3 = CanonicalSpecId::Base(DefId(43));
    let p4 = CanonicalSpecId::Base(DefId(44));
    let cyc3_err = run_fact_waves(
        &FactWaveInput {
            seeds: vec![
                seed_of(p0, 400, FactSummary::empty(), true, false),
                seed_of(p1, 401, FactSummary::empty(), true, false),
                seed_of(p2, 402, FactSummary::empty(), true, false),
                seed_of(p3, 403, FactSummary::empty(), true, false),
                seed_of(p4, 404, FactSummary::empty(), true, false),
            ],
            live_edges: vec![(p3, p2), (p3, p1), (p2, p1), (p1, p4), (p4, p0)],
            upstream_pruned_edges: 0,
            guards: vec![FactWaveGuard {
                id: 79,
                owner: p0,
                subject: p3,
                predicate: FactGuardPred::IsPure,
                then_arm: GuardArmSpec::default(),
                else_arm: GuardArmSpec::default(),
                span: Span::synthetic(),
            }],
        },
        &interner,
        StageLimits::default(),
    );
    assert!(matches!(
        cyc3_err,
        Err(FactWaveError::SelfReferentialFactGuard { guard_id: 79, .. })
    ));

    // Sweep `StageLimits.max_work` across a guarded 2-node SCC input to hit every `budget.tick`
    // propagation site in `dag_wave.rs` (`solve_sccs`, `evaluate_pending_guards`).
    let bud_in = FactWaveInput {
        seeds: vec![
            seed_of(a, 501, FactSummary::empty(), true, false),
            seed_of(b, 502, FactSummary::empty(), true, false),
            seed_of(ext, 503, writes, true, false),
        ],
        live_edges: vec![(a, b), (b, a), (a, ext), (ext, ext)],
        upstream_pruned_edges: 0,
        guards: vec![FactWaveGuard {
            id: 88,
            owner: b,
            subject: ext,
            predicate: FactGuardPred::IsPure,
            then_arm: GuardArmSpec {
                callees: vec![a],
                local_facts: FactSummary::empty(),
            },
            else_arm: GuardArmSpec::default(),
            span: Span::synthetic(),
        }],
    };
    for work_limit in 0..=80u64 {
        let _ = run_fact_waves(
            &bud_in,
            &interner,
            StageLimits {
                work_limit,
                ..StageLimits::default()
            },
        );
    }
    Ok(())
}

#[test]
fn staged_residual_walks_lambda_theta_else_and_hashes_par_bool_specs() -> TestRes {
    // Specialized function containing `&&&` (ParBool), `loop` (Theta), lambda (Lambda),
    // and `else` with both a named arm and wildcard default arm (ElseHandle) PLUS colliding-alpha
    // `@fuel` callees with swapped `ParBool` dataflow so `spec_dedup::hash_plan` (`step_df_node`
    // + `hash_df_node`) and `fact_wave::collect_live_residual_calls` hit every region form.
    let src = r#"
@fuel(1) fa(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { fa(n - 1) };
@fuel(100) fb(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { fb(n - 1) };

helper(x: int) -> int | #neg | #other =
    if x < 0 { #neg } else if x == 99 { #other } else { x + 1 };

spec_body(mode: int, x: int) -> int = {
    local base: int = if mode > 0 { x } else { 0 };
    local ok = (base >= 0) &&& (x < 100);
    local step = (v: int) -> ((helper(v) else #neg -> 0) else _ -> 1);
    local init: int = if ok { base } else { 0 };
    local sim = loop t {
        while t < 2;
        initial acc = init;
        acc' = acc + step(t);
    };
    sim.acc
};

pa(flag: bool, n: int) -> int = if flag {
    local r1 = fa(n) else #fuelExhausted -> 1;
    local r2 = fb(n) else #fuelExhausted -> 1;
    if (r1 > 0) &&& (r2 > 0) { r1 * 10 + r2 } else { 0 }
} else {
    log <- Utf8String(n);
    0
};

pb(flag: bool, n: int) -> int = if flag {
    local r1 = fa(n) else #fuelExhausted -> 1;
    local r2 = fb(n) else #fuelExhausted -> 1;
    if (r2 > 0) &&& (r1 > 0) { r2 * 10 + r1 } else { 0 }
} else {
    log <- Utf8String(n);
    0
};

main(x: int) -> (int, int, int, int) = (spec_body(1, x), spec_body(2, x), pa(true, x), pb(true, x));
"#;
    let mut interner = Interner::new();
    let mut staged =
        compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );
    assert!(staged.spec_dedup.duplicates_eliminated >= 1);
    let wave_in = extract_staged_fact_wave_input(&staged);
    assert!(!wave_in.live_edges.is_empty());
    let rep = verify_staged_fact_waves(&staged, &interner, StageLimits::default())?;
    assert!(rep.barrier_quiescence_verified);
    assert!(
        verify_staged_fact_waves(
            &staged,
            &interner,
            StageLimits {
                work_limit: 0,
                ..StageLimits::default()
            },
        )
        .is_err()
    );

    // Exercise `extract_staged_fact_wave_input` edge branch (`unit.residual == None`).
    staged.residual = None;
    let no_res = extract_staged_fact_wave_input(&staged);
    assert!(no_res.live_edges.is_empty());
    Ok(())
}
