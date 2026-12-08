//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R7-01/interleave-sched` (`design/05-02 §2.1–§2.10, §3.7, §4.5`).
//!
//! Compile in `zed-build` (`--profile bench-test --all-features --no-run`) and
//! execute ONLY the pre-compiled binary in `zed-test` on isolated CPUs
//! (`12-15,28-31`) with `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1`.

#![forbid(unsafe_code)]

use std::cell::{Cell, RefCell};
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

fn assert_linear_report(r: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        r.name,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large,
    );
    r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        r.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x",
        r.name,
        r.work_ratio
    );
    r.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = r.bytes_ratio.ok_or("expected measurable bytes ratio")?;
    assert!(br <= PREFERRED_RATIO, "{} bytes {:.2}x", r.name, br);
    Ok(())
}

struct ScalingDagCase {
    dag: CompileDag,
    unit_ids: Vec<u32>,
    demand_pairs: Vec<(CompileNodeId, CompileNodeId)>,
    guard_prunes: Vec<(CompileNodeId, CompileNodeId)>,
}

fn chk_kind(i: u32, d: u32) -> CompileNodeKind {
    CompileNodeKind::CheckDecl {
        decl: DeclId(i),
        def: Some(DefId(d)),
    }
}

fn build_scaling_dag(n_cones: usize) -> ScalingDagCase {
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let (mut unit_ids, mut demand_pairs, mut guard_prunes) =
        (Vec::with_capacity(n_cones * 4), Vec::new(), Vec::new());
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
        let chk = dag.add_node(chk_kind(k * 4 + 1, k * 4 + 1), "chk", sp);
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
        unit_ids.extend_from_slice(&[k & 7; 4]);
        dag.add_edge(pe, chk, EdgeKind::PeOutcome);
        dag.add_edge(pe, guard, EdgeKind::PeOutcome);
        dag.add_edge(guard, dead, EdgeKind::PeOutcome);
        guard_prunes.push((guard, dead));
        if i % 4 == 0 {
            let w = dag.add_node(chk_kind(k * 4 + 3, k * 4 + 3), "w", sp);
            unit_ids.push(k & 7);
            demand_pairs.push((w, chk));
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
    let mut src = String::from("FLAG = false;\n");
    for i in 0..n_funcs {
        let _ = writeln!(
            src,
            "f_{i}(k: int, x: int) -> int = if k > 0 {{ x + {i} }} else {{ x }};"
        );
    }
    let calls: Vec<String> = (0..n_funcs).map(|i| format!("f_{i}(1, {i})")).collect();
    let _ = writeln!(src, "main() -> int = {};", calls.join(" + "));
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
    probe: (CanonicalSpecId, CanonicalSpecHash, Digest, MixL1Key),
}

fn build_o1_query_fixture(n: usize) -> Result<O1QueryFixture, Box<dyn Error>> {
    let (interner, sp, limits) = (Interner::new(), Span::synthetic(), StageLimits::default());
    let mut seeds = Vec::with_capacity(n);
    let mut mix_cache = MixResidualCache::new(64 * 1024 * 1024);
    let mk_l1 = |i: u32, h: Digest| MixL1Key {
        func: FuncId(i),
        def: Some(DefId(i)),
        args_hash: h,
        bta_digest: Digest::ZERO,
        limits,
    };
    let mut probe = (
        CanonicalSpecId::Base(DefId(0)),
        CanonicalSpecHash(Digest::ZERO),
        Digest::ZERO,
        mk_l1(0, Digest::ZERO),
    );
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
        let l1 = mk_l1(i as u32, ch.as_digest());
        let _ = mix_cache.insert(CacheInsertRequest {
            key: l1,
            canonical_hash: ch,
            specialized_func: FuncId(i as u32),
            surviving_params: vec![0],
            folded_const: None,
            estimated_bytes: 128,
        })?;
        if i == n / 2 {
            probe = (id, ch, ld, l1);
        }
    }
    let input = FactWaveInput {
        seeds,
        live_edges: Vec::new(),
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let rep = run_fact_waves(&input, &interner, limits)?;
    Ok(O1QueryFixture {
        fact_cache: FactWaveCache::from_wave(&input, &rep),
        mix_cache,
        probe,
    })
}

fn build_iter_pool(n: usize, mixed: bool) -> RefCell<Vec<(CompileDag, ScalingDagExec)>> {
    let sp = Span::synthetic();
    RefCell::new(
        (0..32)
            .map(|_| {
                let mut dag = CompileDag::new();
                for i in 0..n as u32 {
                    let s = dag.add_node(CompileNodeKind::Sig(DefId(i)), "s", sp);
                    if mixed {
                        let c = dag.add_node(chk_kind(i, i), "c", sp);
                        dag.add_edge(s, c, EdgeKind::HardDep);
                    }
                }
                let case = ScalingDagCase {
                    dag,
                    unit_ids: Vec::new(),
                    demand_pairs: Vec::new(),
                    guard_prunes: Vec::new(),
                };
                let ex = ScalingDagExec::from_case(&case);
                (case.dag, ex)
            })
            .collect(),
    )
}

fn build_fanin_pool(n: usize) -> RefCell<Vec<(ScalingDagCase, ScalingDagExec)>> {
    let sp = Span::synthetic();
    RefCell::new(
        (0..32)
            .map(|_| {
                let mut dag = CompileDag::new();
                let reqs: Vec<_> = (0..n as u32)
                    .map(|i| dag.add_node(chk_kind(i, i), "r", sp))
                    .collect();
                let pre = dag.add_node(CompileNodeKind::Sig(DefId(100_000)), "p", sp);
                let tgt = dag.add_node(CompileNodeKind::Sig(DefId(100_001)), "t", sp);
                dag.add_edge(pre, tgt, EdgeKind::HardDep);
                let demand_pairs = reqs.into_iter().map(|r| (r, tgt)).collect();
                let case = ScalingDagCase {
                    dag,
                    unit_ids: Vec::new(),
                    demand_pairs,
                    guard_prunes: Vec::new(),
                };
                let ex = ScalingDagExec::from_case(&case);
                (case, ex)
            })
            .collect(),
    )
}

fn run_iter_and_fanin_scaling() -> TestRes {
    for (name, mixed) in [
        ("interleave_acyclic_iterable_128_to_1024", false),
        ("interleave_sig_then_check_128_to_1024", true),
    ] {
        let pool_empty = Cell::new(false);
        let rep = check_scaling(
            name,
            128,
            3,
            |n| build_iter_pool(n, mixed),
            |pool| {
                let Some((mut d, mut e)) = pool.borrow_mut().pop() else {
                    pool_empty.set(true);
                    return None;
                };
                let mut s = InterleaveDagScheduler::new(&d, None, StageLimits::default());
                let m = s.run(&mut d, &mut e, &SerialConeRunner);
                Some(black_box((d, e, s, m)))
            },
        )?;
        assert!(!pool_empty.get(), "{name} pool exhausted");
        assert_linear_report(&rep)?;
    }
    let pool_empty = Cell::new(false);
    let r_fan = check_scaling(
        "interleave_fanin_dynamic_demand_128_to_1024",
        128,
        3,
        build_fanin_pool,
        |pool| {
            let Some((mut case, mut ex)) = pool.borrow_mut().pop() else {
                pool_empty.set(true);
                return None;
            };
            let mut s = InterleaveDagScheduler::new(&case.dag, None, StageLimits::default());
            let m = s.run(&mut case.dag, &mut ex, &SerialConeRunner);
            Some(black_box((case, ex, s, m)))
        },
    )?;
    assert!(!pool_empty.get(), "fanin DAG pool exhausted");
    assert_linear_report(&r_fan)
}

fn run_interleave_negative_controls(dag_report: &ScalingReport, o1_report: &ScalingReport) {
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
    assert!(matches!(
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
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
    assert!(
        o1_report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
}

fn run_o1_cutoff_report() -> Result<ScalingReport, Box<dyn Error>> {
    let o1_report = check_scaling(
        "interleave_o1_cutoff_and_l1_peek_256_to_2048",
        256,
        3,
        |n| build_o1_query_fixture(n).ok(),
        |opt_fix| {
            let mut hits = 0u64;
            if let Some(fix) = opt_fix.as_ref() {
                for _ in 0..2_048 {
                    let ok = fix.fact_cache.check_early_cutoff(
                        black_box(fix.probe.0),
                        black_box(fix.probe.1),
                        black_box(fix.probe.2),
                    );
                    hits += u64::from(matches!(ok, EarlyCutoffOutcome::ReuseUnchanged(_)));
                    hits += u64::from(fix.mix_cache.peek_l1(black_box(&fix.probe.3)).is_some());
                }
            }
            black_box(hits)
        },
    )?;
    o1_report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(o1_report)
}

#[test]
fn interleave_sched_pmu_scaling_and_negative_controls() -> TestRes {
    let pool_empty = Cell::new(false);
    let dag_report = check_scaling(
        "interleave_dag_sched_64_to_512",
        64,
        3,
        |n| {
            let mk = |_| {
                let c = build_scaling_dag(n);
                let e = ScalingDagExec::from_case(&c);
                (c, e)
            };
            RefCell::new((0..32).map(mk).collect::<Vec<_>>())
        },
        |pool| {
            let Some((mut case, mut exec)) = pool.borrow_mut().pop() else {
                pool_empty.set(true);
                return None;
            };
            let mut sched = InterleaveDagScheduler::new(
                &case.dag,
                Some(&case.unit_ids),
                StageLimits::default(),
            );
            let metrics = sched.run(&mut case.dag, &mut exec, &SerialConeRunner);
            Some(black_box((case, exec, sched, metrics)))
        },
    )?;
    assert!(!pool_empty.get(), "scaling DAG pool exhausted");
    assert_linear_report(&dag_report)?;
    run_iter_and_fanin_scaling()?;

    let unit_report = check_scaling(
        "interleave_unit_multi_layer_16_to_128",
        16,
        3,
        build_multi_layer_unit,
        |unit| {
            let cfg = InterleaveConfig::default();
            let (mut interner, mut cache) =
                (Interner::new(), MixResidualCache::with_limits(cfg.limits));
            let out = interleave_unit_source(
                unit,
                cfg,
                &[],
                &FastHashSet::default(),
                &mut cache,
                &mut interner,
            );
            black_box((interner, cache, out))
        },
    )?;
    assert_linear_report(&unit_report)?;

    let o1_report = run_o1_cutoff_report()?;
    run_interleave_negative_controls(&dag_report, &o1_report);
    Ok(())
}
