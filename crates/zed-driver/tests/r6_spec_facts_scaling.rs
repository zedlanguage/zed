//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `R6-00b/fact-wave-verify`:
//! - `O(V + E)` quiescent barrier-gated dirty-node fact-wave convergence,
//! - `O(V_dirty + E_dirty)` incremental dirty-cone propagation,
//! - `O(1)` `ExpectZero` incremental early-cutoff reuse lookup,
//! - Quadratic work and `ExpectZero` negative controls proving every check can fail.

#![forbid(unsafe_code)]

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_fresh,
};
use zed_check::effects::{ExternalEffects, FactSummary};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::Span;
use zed_stage::fact_wave::{
    EarlyCutoffOutcome, FactGuardPred, FactWaveCache, FactWaveGuard, FactWaveInput, GuardArmSpec,
    SpecFactSeed, run_fact_waves,
};
use zed_stage::{CanonicalSpecHash, CanonicalSpecId, SpecKey, StageLimits};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const O1_MAX_RATIO: f64 = 1.5;

fn digest_u64(tag: u64) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_u64(tag);
    h.finish()
}

fn build_fact_wave_chain(n: usize) -> (FactWaveInput, Interner) {
    let mut interner = Interner::new();
    let taint_sym = interner.intern("untrusted");
    let grant_sym = interner.intern("ioCap");
    let mut seeds = Vec::with_capacity(n);
    let mut live_edges = Vec::with_capacity(n);

    for i in 0..n {
        let id = CanonicalSpecId::Shared(u32::try_from(i).unwrap_or(u32::MAX));
        let mut facts = FactSummary::empty();
        if i == 0 {
            facts.effects = ExternalEffects::READS;
            facts.taints.push(taint_sym);
        } else if i % 16 == 0 {
            facts.capability_grants.push(grant_sym);
        }
        seeds.push(SpecFactSeed {
            id,
            source_def: DefId(u32::try_from(i).unwrap_or(u32::MAX)),
            canonical_hash: CanonicalSpecHash(digest_u64(i as u64 + 1)),
            local_fact_digest: digest_u64((i as u64 + 1) ^ 0xA5A5),
            local_facts: facts,
            merged_keys: vec![SpecKey {
                def: DefId(u32::try_from(i).unwrap_or(u32::MAX)),
                args_hash: digest_u64((i as u64 + 1) ^ 0x5A5A),
            }],
            is_cryptosafe: false,
            clears_taints: false,
            has_pe_barrier: true,
            span: Span::synthetic(),
        });
        if i > 0 {
            let prev = CanonicalSpecId::Shared(u32::try_from(i - 1).unwrap_or(u32::MAX));
            live_edges.push((id, prev));
            // Periodically form 2-node cyclic Iterable SCCs to exercise Tarjan + WTO at scale.
            if i % 8 == 7 {
                live_edges.push((prev, id));
            }
        }
    }
    let guards = if n >= 4 {
        vec![FactWaveGuard {
            id: 1,
            owner: CanonicalSpecId::Shared(u32::try_from(n - 1).unwrap_or(u32::MAX)),
            subject: CanonicalSpecId::Shared(0),
            predicate: FactGuardPred::ReadsExternal,
            then_arm: GuardArmSpec::default(),
            else_arm: GuardArmSpec {
                local_facts: FactSummary {
                    effects: ExternalEffects::WRITES,
                    ..FactSummary::empty()
                },
                callees: Vec::new(),
            },
            span: Span::synthetic(),
        }]
    } else {
        Vec::new()
    };
    (
        FactWaveInput {
            seeds,
            live_edges,
            upstream_pruned_edges: 0,
            guards,
        },
        interner,
    )
}

fn build_cutoff_fixture(
    n: usize,
) -> (
    FactWaveCache,
    CanonicalSpecId,
    SpecKey,
    CanonicalSpecHash,
    Digest,
) {
    let (input, interner) = build_fact_wave_chain(n);
    let cache = match run_fact_waves(&input, &interner, StageLimits::default()) {
        Ok(report) => FactWaveCache::from_wave(&input, &report),
        Err(_) => FactWaveCache::default(),
    };
    let seed = &input.seeds[n / 2];
    (
        cache,
        seed.id,
        seed.merged_keys[0],
        seed.canonical_hash,
        seed.local_fact_digest,
    )
}

fn assert_linear(report: &ScalingReport) {
    eprintln!(
        "[r6_spec_facts_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "MustAllocate failed for `{}`: {report:?}",
        report.name
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {PREFERRED_RATIO}x in `{}`",
        report.work_ratio,
        report.name
    );
    assert!(
        report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "bytes ratio {:?} > {PREFERRED_RATIO}x in `{}`",
        report.bytes_ratio,
        report.name
    );
}

#[test]
fn r6_spec_facts_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn std::error::Error>> {
    let limits = StageLimits::default();

    // 1. O(V + E) quiescent barrier-gated fact-wave convergence (N = 64 -> 512).
    let r_wave = check_scaling(
        "fact_wave_quiescent_convergence_on",
        64,
        3,
        build_fact_wave_chain,
        |(input, interner)| {
            let report = run_fact_waves(input, interner, limits);
            assert!(report.is_ok(), "fact wave failed: {report:?}");
            std::hint::black_box(report)
        },
    )?;
    assert_linear(&r_wave);

    // 2. O(V_dirty + E_dirty) incremental dirty-cone recomputation (N = 64 -> 512, zero setup/teardown noise).
    let r_inc = check_scaling_fresh(
        "fact_wave_incremental_dirty_cone_on",
        64,
        3,
        |n| {
            let (input, interner) = build_fact_wave_chain(n);
            let cache = match run_fact_waves(&input, &interner, limits) {
                Ok(report) => FactWaveCache::from_wave(&input, &report),
                Err(_) => FactWaveCache::default(),
            };
            let mut edited = input.seeds[0].clone();
            edited.canonical_hash = CanonicalSpecHash(digest_u64(999_999));
            edited.local_fact_digest = digest_u64(888_888);
            edited.local_facts.effects = ExternalEffects::READ_WRITE;
            (cache, edited, interner)
        },
        |(mut cache, edited, interner)| {
            let rep = cache.apply_incremental_wave(
                std::slice::from_ref(&edited),
                None,
                &interner,
                limits,
            );
            assert!(rep.is_ok(), "incremental wave failed: {rep:?}");
            std::hint::black_box((cache, edited, interner, rep))
        },
    )?;
    assert_linear(&r_inc);

    // 3. O(1) zero-allocation early-cutoff reuse hit (N = 64 -> 512 cache entries).
    let r_o1 = check_scaling(
        "fact_wave_early_cutoff_hit_o1_zero_alloc",
        64,
        5,
        build_cutoff_fixture,
        |(cache, id, key, hash, local_digest)| {
            let mut hits = 0usize;
            for _ in 0..512 {
                if matches!(
                    cache.check_early_cutoff(*id, *hash, *local_digest),
                    EarlyCutoffOutcome::ReuseUnchanged(_)
                ) {
                    hits += 1;
                }
                if matches!(
                    cache.check_key_early_cutoff(*key, *hash, *local_digest),
                    EarlyCutoffOutcome::ReuseUnchanged(_)
                ) {
                    hits += 1;
                }
            }
            assert_eq!(hits, 1024);
            std::hint::black_box(hits)
        },
    )?;
    eprintln!(
        "[r6_spec_facts_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        r_o1.name,
        r_o1.metric,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.bytes_ratio,
        r_o1.bytes_small,
        r_o1.bytes_large,
    );
    assert!(
        r_o1.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "O(1) early-cutoff hit must perform zero heap allocations: {r_o1:?}"
    );
    assert!(
        r_o1.work_ratio <= O1_MAX_RATIO,
        "O(1) early-cutoff work ratio {:.2}x > {O1_MAX_RATIO}x",
        r_o1.work_ratio
    );

    // 4. Negative controls: quadratic work and ExpectZero mismatch MUST fail.
    let r_quad = check_scaling(
        "fact_wave_negative_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(std::hint::black_box(a) ^ b);
                }
            }
            std::hint::black_box(acc)
        },
    );
    assert!(
        r_quad.is_err(),
        "quadratic negative control must fail check_scaling, got {r_quad:?}"
    );
    eprintln!("[r6_spec_facts_scaling] negative_control_quadratic rejected: {r_quad:?}");
    assert!(
        r_wave.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating fact-wave run must fail ExpectZero"
    );
    Ok(())
}
