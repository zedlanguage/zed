//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R7-01/interleave-sched` (`design/05-02 §2.1–§2.10, §3.7, §4.5`).
//!
//! Compile in `zed-build` (`--profile bench-test --all-features --no-run`) and
//! execute ONLY the pre-compiled binary in `zed-test` on isolated CPUs
//! (`12-15,28-31`) with `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;
use std::sync::atomic::{AtomicBool, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_check::effects::FactSummary;
use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::fact_wave::{
    EarlyCutoffOutcome, FactWaveCache, FactWaveInput, SpecFactSeed, hash_settled_facts,
    run_fact_waves,
};
use zed_stage::interleave::{
    DagSettleHooks, DynamicDemandReq, InterleaveConfig, InterleaveDagScheduler, InterleaveOutcome,
    ParallelDagExecutor, ReadyConeItem, SerialConeRunner, UnitSource, interleave_unit_source,
};
use zed_stage::{
    CacheInsertRequest, CanonicalSpecHash, CanonicalSpecId, CompileDag, CompileNodeId,
    CompileNodeKind, EdgeKind, MixL1Key, MixResidualCache, StageLimits,
};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::{ConstVal, FuncId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !cfg!(debug_assertions) {
        assert!(
            report.work_ratio <= PREFERRED_RATIO,
            "{} work_ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            report.work_ratio,
            PREFERRED_RATIO,
        );
    }
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    if !cfg!(debug_assertions) {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO,
        );
    }
    Ok(())
}

struct ScalingDagCase {
    dag: CompileDag,
    unit_ids: Vec<u32>,
    demand_pairs: Vec<(CompileNodeId, CompileNodeId)>,
    guard_prunes: Vec<(CompileNodeId, CompileNodeId)>,
}

fn build_scaling_dag(n_cones: usize) -> ScalingDagCase {
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let mut unit_ids = Vec::with_capacity(n_cones * 4);
    let mut demand_pairs = Vec::new();
    let mut guard_prunes = Vec::new();

    for i in 0..n_cones {
        let k = i as u32;
        let pe = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(k * 4),
                def: Some(DefId(k * 4)),
                key_hash: Digest::ZERO,
            },
            "pe",
            sp,
        );
        let chk = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(k * 4 + 1),
                def: Some(DefId(k * 4 + 1)),
            },
            "chk",
            sp,
        );
        let guard = dag.add_node(
            CompileNodeKind::GuardSelect {
                decl: DeclId(k * 4 + 2),
                if_expr: ExprId(k * 4 + 2),
                then_node: None,
                else_node: None,
            },
            "grd",
            sp,
        );
        let dead = dag.add_node(
            CompileNodeKind::CheckExpr {
                decl: DeclId(k * 4 + 2),
                expr: ExprId(k * 4 + 3),
            },
            "dead",
            sp,
        );
        unit_ids.extend_from_slice(&[k & 7, k & 7, k & 7, k & 7]);
        dag.add_edge(pe, chk, EdgeKind::PeOutcome);
        dag.add_edge(pe, guard, EdgeKind::PeOutcome);
        dag.add_edge(guard, dead, EdgeKind::PeOutcome);
        guard_prunes.push((guard, dead));
        if i % 4 == 0 {
            let waiter = dag.add_node(
                CompileNodeKind::CheckDecl {
                    decl: DeclId(k * 4 + 3),
                    def: Some(DefId(k * 4 + 3)),
                },
                "w",
                sp,
            );
            unit_ids.push(k & 7);
            demand_pairs.push((waiter, chk));
        }
    }
    ScalingDagCase {
        dag,
        unit_ids,
        demand_pairs,
        guard_prunes,
    }
}

struct ScalingDagExec {
    demand_target: Vec<Option<CompileNodeId>>,
    guard_dead: Vec<Option<CompileNodeId>>,
    yielded: Vec<AtomicBool>,
}

impl ScalingDagExec {
    fn from_case(case: &ScalingDagCase) -> Self {
        let n = case.dag.len();
        let mut demand_target = vec![None; n];
        for &(w, t) in &case.demand_pairs {
            demand_target[w.0 as usize] = Some(t);
        }
        let mut guard_dead = vec![None; n];
        for &(g, d) in &case.guard_prunes {
            guard_dead[g.0 as usize] = Some(d);
        }
        let yielded = (0..n).map(|_| AtomicBool::new(false)).collect();
        Self {
            demand_target,
            guard_dead,
            yielded,
        }
    }
}

impl DagSettleHooks for ScalingDagExec {}

impl ParallelDagExecutor for ScalingDagExec {
    fn eval_once(&self, _dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
        let idx = item.node_id().0 as usize;
        if let Some(dead) = self.guard_dead[idx] {
            return InterleaveOutcome::PruneArms {
                guard_const: Some(ConstVal::Bool(true)),
                pruned: vec![dead],
            };
        }
        if let Some(target) = self.demand_target[idx]
            && !self.yielded[idx].swap(true, Ordering::Relaxed)
        {
            return InterleaveOutcome::YieldDynamicDemand {
                demands: vec![DynamicDemandReq::demand(target)],
            };
        }
        if item.is_pe {
            InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(1)))
        } else {
            InterleaveOutcome::SettledDynamic
        }
    }
}

fn build_multi_layer_unit(n_funcs: usize) -> UnitSource {
    let mut src = String::with_capacity(n_funcs * 96);
    src.push_str("FLAG = false;\n");
    for i in 0..n_funcs {
        let _ = writeln!(
            src,
            "f_{i}(k: int, x: int) -> int = if k > 0 {{ x + {i} }} else {{ x }};"
        );
    }
    src.push_str("main() -> int = ");
    for i in 0..n_funcs {
        if i > 0 {
            src.push_str(" + ");
        }
        let _ = write!(src, "f_{i}(1, {i})");
    }
    src.push_str(";\n");
    UnitSource {
        unit_id: n_funcs as u32,
        file_id: FileId(n_funcs as u32),
        name: format!("scale_{n_funcs}.zed"),
        source: src,
    }
}

struct O1QueryFixture {
    fact_cache: FactWaveCache,
    mix_cache: MixResidualCache,
    probe_id: CanonicalSpecId,
    probe_hash: CanonicalSpecHash,
    probe_local_digest: Digest,
    probe_l1: MixL1Key,
}

fn build_o1_query_fixture(n: usize) -> Result<O1QueryFixture, Box<dyn Error>> {
    let interner = Interner::new();
    let sp = Span::synthetic();
    let mut seeds = Vec::with_capacity(n);
    let mut mix_cache = MixResidualCache::new(64 * 1024 * 1024);
    let limits = StageLimits::default();
    let mut probe_id = CanonicalSpecId::Base(DefId(0));
    let mut probe_hash = CanonicalSpecHash(Digest::ZERO);
    let mut probe_local_digest = Digest::ZERO;
    let mut probe_l1 = MixL1Key {
        func: FuncId(0),
        def: Some(DefId(0)),
        args_hash: Digest::ZERO,
        bta_digest: Digest::ZERO,
        limits,
    };

    for i in 0..n {
        let id = CanonicalSpecId::Base(DefId(i as u32));
        let mut bytes = [0u8; 32];
        bytes[0..8].copy_from_slice(&(i as u64).to_le_bytes());
        let ch = CanonicalSpecHash(Digest::from_bytes(bytes));
        let facts = FactSummary::empty();
        let ld = hash_settled_facts(id, ch, &facts, false, false, &interner);
        seeds.push(SpecFactSeed {
            id,
            source_def: DefId(i as u32),
            canonical_hash: ch,
            local_fact_digest: ld,
            local_facts: facts,
            merged_keys: Vec::new(),
            is_cryptosafe: false,
            clears_taints: false,
            has_pe_barrier: false,
            span: sp,
        });
        let l1 = MixL1Key {
            func: FuncId(i as u32),
            def: Some(DefId(i as u32)),
            args_hash: ch.as_digest(),
            bta_digest: Digest::ZERO,
            limits,
        };
        let _ = mix_cache.insert(CacheInsertRequest {
            key: l1,
            canonical_hash: ch,
            specialized_func: FuncId(i as u32),
            surviving_params: vec![0],
            folded_const: None,
            estimated_bytes: 128,
        })?;
        if i == n / 2 {
            probe_id = id;
            probe_hash = ch;
            probe_local_digest = ld;
            probe_l1 = l1;
        }
    }
    let input = FactWaveInput {
        seeds,
        live_edges: Vec::new(),
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let rep = run_fact_waves(&input, &interner, limits)?;
    let fact_cache = FactWaveCache::from_wave(&input, &rep);
    Ok(O1QueryFixture {
        fact_cache,
        mix_cache,
        probe_id,
        probe_hash,
        probe_local_digest,
        probe_l1,
    })
}

#[test]
fn interleave_sched_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Linear O((V + E) log V) InterleaveDagScheduler over disjoint PE/Check + DynamicDemand + GuardSelect.
    let dag_report = check_scaling(
        "interleave_dag_sched_64_to_512",
        64,
        3,
        |n| {
            let pool: Vec<(ScalingDagCase, ScalingDagExec)> = (0..32)
                .map(|_| {
                    let c = build_scaling_dag(n);
                    let e = ScalingDagExec::from_case(&c);
                    (c, e)
                })
                .collect();
            (n, RefCell::new(pool))
        },
        |(n, pool)| {
            let (mut case, mut exec) = pool.borrow_mut().pop().unwrap_or_else(|| {
                let c = build_scaling_dag(*n);
                let e = ScalingDagExec::from_case(&c);
                (c, e)
            });
            let mut sched = InterleaveDagScheduler::new(
                &case.dag,
                Some(&case.unit_ids),
                StageLimits::default(),
            );
            let metrics = sched.run(&mut case.dag, &mut exec, &SerialConeRunner);
            black_box((case, exec, sched, metrics))
        },
    )?;
    assert_linear_report(&dag_report)?;

    // 2. Linear multi-layer Check <-> mix <-> Spec <-> FactWave + f::residual scan (`n = 16 -> 128`).
    let unit_report = check_scaling(
        "interleave_unit_multi_layer_16_to_128",
        16,
        3,
        build_multi_layer_unit,
        |unit| {
            let cfg = InterleaveConfig::default();
            let mut interner = Interner::new();
            let mut cache = MixResidualCache::with_limits(cfg.limits);
            let empty_ct = FastHashSet::default();
            let out = interleave_unit_source(unit, cfg, &[], &empty_ct, &mut cache, &mut interner);
            black_box((interner, cache, out))
        },
    )?;
    assert_linear_report(&unit_report)?;

    // 3. O(1) zero-allocation early-cutoff + MixResidualCache L1 peek (`n = 256 -> 2,048`).
    let o1_report = check_scaling(
        "interleave_o1_cutoff_and_l1_peek_256_to_2048",
        256,
        3,
        |n| build_o1_query_fixture(n).ok(),
        |opt_fix| {
            let mut hits = 0u64;
            if let Some(fix) = opt_fix.as_ref() {
                for _ in 0..2_048 {
                    let c = fix.fact_cache.check_early_cutoff(
                        black_box(fix.probe_id),
                        black_box(fix.probe_hash),
                        black_box(fix.probe_local_digest),
                    );
                    if matches!(c, EarlyCutoffOutcome::ReuseUnchanged(_)) {
                        hits += 1;
                    }
                    if fix.mix_cache.peek_l1(black_box(&fix.probe_l1)).is_some() {
                        hits += 1;
                    }
                }
            }
            black_box(hits)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        o1_report.name,
        o1_report.work_ratio,
        o1_report.work_small,
        o1_report.work_large,
        o1_report.bytes_small,
        o1_report.bytes_large,
        o1_report.metric,
    );
    o1_report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_report.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Negative controls proving work-cap, ExpectZero, MustAllocate, and Sublinear all catch regressions!
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_interleave",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_err:?}"
    );
    assert!(matches!(
        dag_report.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(
        o1_report
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    assert!(
        dag_report
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
