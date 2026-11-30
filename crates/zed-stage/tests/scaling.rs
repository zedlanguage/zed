//! Strict `O(n log n)` 1x-vs-8x scaling tests for `zed-stage` using
//! `zed_benchkit` (`<= 9.0x` preferred ratio on BOTH `RetiredInstructions` and
//! `CountingAllocator` heap bytes across all 3 core staging workloads).

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::ConstVal;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct BenchExec {
    promote_every: u32,
    guard_prune_map: Vec<Option<CompileNodeId>>,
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
        if let Some(Some(dead)) = self.guard_prune_map.get(node.0 as usize) {
            PeOutcome::PrunedArms {
                value: ConstVal::Bool(false),
                pruned: vec![*dead],
            }
        } else {
            PeOutcome::Evaluated(ConstVal::Int(Int::from(node.0 as u64)))
        }
    }
}

fn build_layered_pe_dag(layers: usize) -> (CompileDag, Vec<Option<CompileNodeId>>) {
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
        prune_map.extend([None, None, None, None, Some(dead)]);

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

    let pipe_rep = check_scaling(
        "interleaved_r1_pipeline",
        16,
        3,
        |n| (n, gen_interleaved_module(n)),
        |(n, src)| {
            let mut interner = Interner::new();
            let staged =
                compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())
                    .expect("staging ok");
            assert!(!staged.typed.has_errors());
            assert_eq!(staged.metrics.max_check_executions, 1);
            assert_eq!(staged.metrics.pruned_nodes, *n);
            black_box(staged.pre_spec_hash);
        },
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&pipe_rep);
}
