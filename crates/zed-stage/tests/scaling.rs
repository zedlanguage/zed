//! Strict `O(n log n)` 1x-vs-8x scaling tests for `zed-stage` using
//! `zed_benchkit` (`<= 9.0x` preferred ratio on BOTH `RetiredInstructions` and
//! `CountingAllocator` heap bytes across all 5 core & high-fan-out staging workloads).

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling, check_scaling_fresh,
};
use zed_check::standard_prelude_with_collections;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_stage::{StageLimits, compile_parsed_unit_interleaved};
use zed_syntax::ast::{DeclId, ExprId};
use zed_syntax::{ParseOutput, parse_module};
use zed_zir::ConstVal;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct BenchExec {
    promote_every: u32,
    guard_prune_map: Vec<Vec<CompileNodeId>>,
}

impl DagExecutor for BenchExec {
    fn execute_check(&mut self, _dag: &CompileDag, node: CompileNodeId) -> CheckOutcome {
        if self.promote_every > 0 && node.0.is_multiple_of(self.promote_every) {
            CheckOutcome::PromoteToPe
        } else {
            CheckOutcome::SettledDynamic
        }
    }

    fn execute_pe(&mut self, _dag: &CompileDag, node: CompileNodeId) -> PeOutcome {
        if let Some(dead) = self
            .guard_prune_map
            .get(node.0 as usize)
            .filter(|v| !v.is_empty())
        {
            PeOutcome::PrunedArms {
                value: ConstVal::Bool(false),
                pruned: dead.clone(),
            }
        } else {
            PeOutcome::Evaluated(ConstVal::Int(Int::from(node.0 as u64)))
        }
    }
}

fn build_layered_pe_dag(layers: usize) -> (CompileDag, Vec<Vec<CompileNodeId>>) {
    let mut dag = CompileDag::new();
    let mut prune_map = Vec::with_capacity(layers * 5);
    let mut prev_anchor: Option<CompileNodeId> = None;

    for i in 0..layers {
        let base = (i as u32) * 5;
        let chk = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(base),
                def: Some(DefId(base)),
            },
            "c",
            Span::synthetic(),
        );
        let pe = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(base + 1),
                def: Some(DefId(base + 1)),
                key_hash: Digest::from_bytes([(i & 0xff) as u8; 32]),
            },
            "p",
            Span::synthetic(),
        );
        let dead = dag.add_node(
            CompileNodeKind::CheckExpr {
                decl: DeclId(base),
                expr: ExprId(base + 2),
            },
            "dead",
            Span::synthetic(),
        );
        let live = dag.add_node(
            CompileNodeKind::CheckExpr {
                decl: DeclId(base),
                expr: ExprId(base + 3),
            },
            "live",
            Span::synthetic(),
        );
        let guard = dag.add_node(
            CompileNodeKind::GuardSelect {
                decl: DeclId(base),
                if_expr: ExprId(base + 4),
                then_node: Some(dead),
                else_node: Some(live),
            },
            "g",
            Span::synthetic(),
        );
        prune_map.extend([Vec::new(), Vec::new(), Vec::new(), Vec::new(), vec![dead]]);

        if let Some(prev) = prev_anchor {
            dag.add_edge(prev, chk, EdgeKind::HardDep);
        }
        dag.add_edge(chk, pe, EdgeKind::PePrecondition);
        dag.add_edge(pe, guard, EdgeKind::PeOutcome);
        dag.add_edge(guard, dead, EdgeKind::PeOutcome);
        dag.add_edge(guard, live, EdgeKind::PeOutcome);
        prev_anchor = Some(live);
    }
    (dag, prune_map)
}

fn build_iterable_and_cycle_dag(groups: usize) -> CompileDag {
    let mut dag = CompileDag::new();
    for i in 0..groups {
        let base = (i as u32) * 4;
        let pe = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(base),
                def: None,
                key_hash: Digest::from_bytes([(i & 0xff) as u8; 32]),
            },
            "p",
            Span::synthetic(),
        );
        let s1 = dag.add_node(
            CompileNodeKind::Sig(DefId(base + 1)),
            "s1",
            Span::synthetic(),
        );
        let s2 = dag.add_node(
            CompileNodeKind::Sig(DefId(base + 2)),
            "s2",
            Span::synthetic(),
        );
        let consumer = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(base + 3),
                def: None,
            },
            "chk",
            Span::synthetic(),
        );
        dag.add_edge(pe, s1, EdgeKind::PeOutcome);
        dag.add_edge(s1, s2, EdgeKind::HardDep);
        dag.add_edge(s2, s1, EdgeKind::HardDep);
        dag.add_edge(s2, consumer, EdgeKind::HardDep);
    }
    dag
}

fn gen_interleaved_module(n: usize) -> String {
    let mut s = String::with_capacity(n * 96);
    s.push_str("step(v: int) -> int = v + 1;\n");
    for i in 0..n {
        let _ = writeln!(s, "c{i} = step({i});");
        let _ = writeln!(
            s,
            "f{i}(x: int) -> int = if c{i} < 0 {{ x / 0 }} else {{ x + c{i} }};"
        );
    }
    s
}

fn gen_high_fanout_hub_module(n: usize) -> String {
    let mut s = String::with_capacity(n * 80 + 32);
    s.push_str("hub = 2 + 3;\n");
    for i in 0..n {
        let _ = writeln!(
            s,
            "f{i}(x: int) -> int = if hub == 5 {{ x + hub + {i} }} else {{ x / 0 }};"
        );
    }
    s
}

fn run_high_fanout_hub_dag(fanout: usize) -> usize {
    let mut dag = CompileDag::new();
    let guard = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: DeclId(0),
            if_expr: ExprId(0),
            then_node: None,
            else_node: None,
        },
        "hub_guard",
        Span::synthetic(),
    );
    let join = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(1),
            def: None,
        },
        "hub_join",
        Span::synthetic(),
    );
    let mut dead_roots = Vec::with_capacity(fanout);
    for i in 0..fanout {
        let arm = dag.add_node(
            CompileNodeKind::CheckExpr {
                decl: DeclId(0),
                expr: ExprId(i as u32 + 1),
            },
            "arm",
            Span::synthetic(),
        );
        // Duplicate insertions exercise O(1) HashSet edge dedup on high-degree hubs (`S4-19`).
        dag.add_edge(guard, arm, EdgeKind::PeOutcome);
        dag.add_edge(guard, arm, EdgeKind::PeOutcome);
        dag.add_edge(arm, join, EdgeKind::HardDep);
        dag.add_edge(arm, join, EdgeKind::HardDep);
        dead_roots.push(arm);
    }
    let mut exec = BenchExec {
        promote_every: 0,
        guard_prune_map: vec![dead_roots],
    };
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);
    assert_eq!(metrics.pruned_nodes, fanout + 1);
    metrics.pruned_nodes
}

struct PreparedStageUnit {
    n: usize,
    source: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare_stage_unit(file: FileId, n: usize, source: String) -> PreparedStageUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(file, &source, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    PreparedStageUnit {
        n,
        source,
        parsed,
        resolved,
        interner,
    }
}

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({:?} -> {:?}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    assert!(
        report.bytes_ratio.is_some(),
        "{} CountingAllocator must observe heap allocations",
        report.name,
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {:.2}x exceeded {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn zed_stage_o_n_log_n_scaling_suite() {
    let pe_barrier_rep = check_scaling(
        "compile_dag_pe_barrier",
        200,
        3,
        |n| (n, build_layered_pe_dag(n)),
        |(n, (dag, prune_map))| {
            let mut exec = BenchExec {
                promote_every: 5,
                guard_prune_map: prune_map.clone(),
            };
            let mut sched = PeBarrierScheduler::new(dag);
            let metrics = sched.run(dag, &mut exec);
            assert_eq!(metrics.max_check_executions, 1);
            assert_eq!(metrics.pruned_nodes, *n);
            black_box(metrics.pruned_nodes);
        },
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&pe_barrier_rep);

    let iter_wto_rep = check_scaling(
        "compile_dag_iterable_wto",
        200,
        3,
        build_iterable_and_cycle_dag,
        |dag| {
            let mut exec = BenchExec {
                promote_every: 0,
                guard_prune_map: Vec::new(),
            };
            let mut sched = PeBarrierScheduler::new(dag);
            let metrics = sched.run(dag, &mut exec);
            assert_eq!(metrics.max_check_executions, 1);
            black_box(metrics.check_executions.len());
        },
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&iter_wto_rep);

    let pipe_rep = check_scaling_fresh(
        "interleaved_r1_pipeline",
        64,
        3,
        |n| prepare_stage_unit(FileId(0), n, gen_interleaved_module(n)),
        |mut prep| {
            let staged = compile_parsed_unit_interleaved(
                prep.parsed,
                prep.resolved,
                Some(&prep.source),
                &mut prep.interner,
                StageLimits::default(),
            )
            .expect("staging ok");
            assert!(!staged.typed.has_errors());
            assert_eq!(staged.metrics.max_check_executions, 1);
            assert_eq!(staged.metrics.pruned_nodes, prep.n);
            black_box(staged.pre_spec_hash);
            (staged, prep.interner, prep.source)
        },
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&pipe_rep);

    let hub_dag_rep = check_scaling(
        "compile_dag_high_fanout_hub",
        500,
        3,
        |n| n,
        |&n| {
            black_box(run_high_fanout_hub_dag(n));
        },
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&hub_dag_rep);

    let hub_pipe_rep = check_scaling_fresh(
        "interleaved_high_fanout_hub_pipeline",
        64,
        3,
        |n| prepare_stage_unit(FileId(1), n, gen_high_fanout_hub_module(n)),
        |mut prep| {
            let staged = compile_parsed_unit_interleaved(
                prep.parsed,
                prep.resolved,
                Some(&prep.source),
                &mut prep.interner,
                StageLimits::default(),
            )
            .expect("hub staging ok");
            assert!(!staged.typed.has_errors());
            assert_eq!(staged.metrics.max_check_executions, 1);
            assert_eq!(staged.metrics.pruned_nodes, prep.n);
            black_box(staged.pre_spec_hash);
            (staged, prep.interner, prep.source)
        },
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&hub_pipe_rep);
}
