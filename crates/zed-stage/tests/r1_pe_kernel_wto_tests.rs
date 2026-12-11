//! Unit tests for `R1-07c/r1-pe-eval`: `zed-kernel`-backed metered R1 partial
//! evaluation (all pure prelude ops, rationals, `f32`, `StageLimits(W, M)`,
//! `PeCache`) and Bourdoncle WTO ordering inside `solve_iterable_scc`.

#![forbid(unsafe_code)]

use zed_check::standard_prelude_with_collections;
use zed_ds::{NodeId, WtoElem};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind, NodeStatus};
use zed_stage::interleave::{
    DagSettleHooks, InterleaveDagScheduler, InterleaveOutcome, NoopSettleHooks,
    ParallelDagExecutor, ReadyConeItem, SerialConeRunner,
};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_stage::{
    PeEvalOutcome, PureFnTable, ResidualReason, StageLimits, compile_unit_interleaved,
    eval_r1_expr, walk_wto_scc_members,
};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_zir::ConstVal;

fn eval_bind_expr(src: &str, decl_idx: usize, limits: StageLimits) -> PeEvalOutcome {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pure_fns = PureFnTable::default();
    for &d in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, d);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);
    let expr = match parsed.arena.decl(parsed.top_decls[decl_idx]) {
        Some(Decl::Bind { value, .. }) => *value,
        _ => ExprId(u32::MAX),
    };
    eval_r1_expr(
        &parsed.arena,
        &resolved,
        &interner,
        expr,
        &FastHashMap::default(),
        &pure_fns,
        limits,
    )
}

#[test]
fn kernel_backed_r1_pe_evaluates_extended_prelude_casts_bitwise_show_and_rats() {
    let src = "\
e_show_i = show(42);
e_show_b = show(true);
e_show_f32 = show(f32(0.1));
e_show_atom = show(#ready);
e_cast_i = int(-9.8);
e_cast_f64 = f64(7);
e_cast_f32 = f32(0.25);
e_cast_str = Utf8String(123);
e_bit = bitXor(bitOr(bitAnd(15, 6), 8), 3);
e_shift = shl(3, 4) + shr(64, 2);
e_cp = from_codepoint(65);
e_rat = 1.5r + 2.5r;
e_rat_div = 7r / 2r;
e_f32_math = (1.5f32 + 2.25f32) * 2.0f32;
e_huge_shr = shr(-5, 2000000);
e_huge_shl = shl(2, 2000000);
e_zero_shl = shl(0, 2000000);
";
    let lim = StageLimits::default();
    assert_eq!(
        eval_bind_expr(src, 0, lim),
        PeEvalOutcome::Evaluated(ConstVal::Str("42".to_owned()))
    );
    assert_eq!(
        eval_bind_expr(src, 1, lim),
        PeEvalOutcome::Evaluated(ConstVal::Str("true".to_owned()))
    );
    assert_eq!(
        eval_bind_expr(src, 2, lim),
        PeEvalOutcome::Evaluated(ConstVal::Str("0.1".to_owned()))
    );
    assert_eq!(
        eval_bind_expr(src, 3, lim),
        PeEvalOutcome::Evaluated(ConstVal::Str("#ready".to_owned()))
    );
    assert_eq!(
        eval_bind_expr(src, 4, lim),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(-9)))
    );
    assert_eq!(
        eval_bind_expr(src, 5, lim),
        PeEvalOutcome::Evaluated(ConstVal::F64(CanonF64::new(7.0)))
    );
    assert_eq!(
        eval_bind_expr(src, 6, lim),
        PeEvalOutcome::Evaluated(ConstVal::F32(CanonF32::new(0.25)))
    );
    assert_eq!(
        eval_bind_expr(src, 7, lim),
        PeEvalOutcome::Evaluated(ConstVal::Str("123".to_owned()))
    );
    assert_eq!(
        eval_bind_expr(src, 8, lim),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(((15 & 6) | 8) ^ 3)))
    );
    assert_eq!(
        eval_bind_expr(src, 9, lim),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(64)))
    );
    assert_eq!(
        eval_bind_expr(src, 10, lim),
        PeEvalOutcome::Evaluated(ConstVal::Str("A".to_owned()))
    );
    assert_eq!(
        eval_bind_expr(src, 11, lim),
        PeEvalOutcome::Evaluated(ConstVal::Rat(Rat::from_int(Int::from(4))))
    );
    assert_eq!(
        eval_bind_expr(src, 12, lim),
        PeEvalOutcome::Evaluated(ConstVal::Rat(Rat::new(Int::from(7), Int::from(2)).unwrap()))
    );
    assert_eq!(
        eval_bind_expr(src, 13, lim),
        PeEvalOutcome::Evaluated(ConstVal::F32(CanonF32::new(7.5)))
    );
    assert_eq!(
        eval_bind_expr(src, 14, lim),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(-1)))
    );
    assert_eq!(
        eval_bind_expr(src, 15, lim),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded
        }
    );
    assert_eq!(
        eval_bind_expr(src, 16, lim),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::zero()))
    );
}

#[test]
fn kernel_backed_r1_pe_respects_work_limit_and_prunes_staged_guards() {
    let mut interner = Interner::new();
    let src = "\
flag = show(shl(1, 3)) == \"8\";
main() -> int = if flag { 100 } else { 1 / 0 };
";
    let staged = compile_unit_interleaved(FileId(10), src, &mut interner, StageLimits::default())
        .expect("interleaved staging succeeds");
    assert!(!staged.typed.has_errors());
    assert_eq!(staged.metrics.pruned_nodes, 1);
    assert!(staged.metrics.max_check_executions <= 1);

    // Exhausting StageLimits::work_limit residualizes cleanly.
    let loop_src = "f(n: int) -> int = if n <= 0 { 0 } else { f(n - 1) + 1 };\nx = f(50);\n";
    let tiny = StageLimits {
        work_limit: 5,
        mem_limit_bytes: 64 * 1024,
    };
    assert_eq!(
        eval_bind_expr(loop_src, 1, tiny),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::WorkLimitExceeded
        }
    );

    // Unannotated mutual & self recursion infer converged return types via WTO in staged DAG.
    let mut rec_i = Interner::new();
    let rec_src = "\
c_shift = shl(3, 4) + shr(64, 2);
c_show = show(c_shift) == \"64\";
self_sum(n: int) = if n <= 0 { 0 } else { self_sum(n - 1) + n };
even_sum(n: int) = if n <= 0 { 0 } else { odd_sum(n - 1) + n };
odd_sum(n: int) = if n <= 0 { 0 } else { even_sum(n - 1) + n };
pick() -> int = if c_show { even_sum(6) + self_sum(3) } else { 1 / 0 };
main() -> int = pick();
";
    let rec_staged =
        compile_unit_interleaved(FileId(11), rec_src, &mut rec_i, StageLimits::default())
            .expect("unannotated mutual recursion stages cleanly");
    assert!(
        !rec_staged.typed.has_errors(),
        "unexpected errors: {:?}",
        rec_staged.typed.diags
    );
    assert!(rec_staged.metrics.max_check_executions <= 1);
    assert!(rec_staged.metrics.pruned_nodes >= 1);
    assert!(rec_staged.typed.rec_summary().fn_sccs.len() >= 2);
}

struct RecordingDefaultSccExecutor {
    visited: Vec<CompileNodeId>,
    poison_on: Option<CompileNodeId>,
}

impl DagExecutor for RecordingDefaultSccExecutor {
    fn execute_check(&mut self, _dag: &CompileDag, node: CompileNodeId) -> CheckOutcome {
        self.visited.push(node);
        if self.poison_on == Some(node) {
            CheckOutcome::Poisoned
        } else {
            CheckOutcome::SettledDynamic
        }
    }

    fn execute_pe(&mut self, _dag: &CompileDag, _node: CompileNodeId) -> PeOutcome {
        PeOutcome::Residualized
    }
    // Intentionally inherits default `DagExecutor::solve_iterable_scc`!
}

struct DefaultHooksParallelExec;

impl DagSettleHooks for DefaultHooksParallelExec {}

impl ParallelDagExecutor for DefaultHooksParallelExec {
    fn eval_once(&self, _dag: &CompileDag, _item: ReadyConeItem) -> InterleaveOutcome {
        InterleaveOutcome::SettledDynamic
    }
}

#[test]
fn default_solve_iterable_scc_follows_bourdoncle_wto_order_and_fails_closed() {
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let n0 = dag.add_node(CompileNodeKind::Domains(0), "d0", sp);
    let n1 = dag.add_node(CompileNodeKind::Domains(1), "d1", sp);
    let n2 = dag.add_node(CompileNodeKind::Domains(2), "d2", sp);
    // Cycle n0 -> n1 -> n2 -> n0 with inner cycle n1 <-> n2.
    dag.add_edge(n0, n1, EdgeKind::HardDep);
    dag.add_edge(n1, n2, EdgeKind::HardDep);
    dag.add_edge(n2, n1, EdgeKind::HardDep);
    dag.add_edge(n2, n0, EdgeKind::HardDep);

    let members = [n0, n1, n2];
    let wto = dag.compute_iterable_wto(&members);
    let expected_order: Vec<CompileNodeId> = walk_wto_scc_members(&members, &wto)
        .expect("valid WTO")
        .into_iter()
        .map(|(id, _)| id)
        .collect();
    assert_eq!(expected_order.len(), 3);

    // 1. PeBarrierScheduler default `DagExecutor::solve_iterable_scc` invokes `execute_check`
    //    in exact Bourdoncle WTO order!
    let mut exec = RecordingDefaultSccExecutor {
        visited: Vec::new(),
        poison_on: None,
    };
    let mut sched = PeBarrierScheduler::new(&dag);
    let metrics = sched.run(&dag, &mut exec);
    assert_eq!(exec.visited, expected_order);
    assert_eq!(metrics.max_check_executions, 1);
    for m in members {
        assert_eq!(sched.status(m), Some(&NodeStatus::FinalDynamic));
    }

    // 2. Poisoning inside default `solve_iterable_scc` stops and poisons the entire SCC!
    let mut fail_exec = RecordingDefaultSccExecutor {
        visited: Vec::new(),
        poison_on: Some(expected_order[1]),
    };
    let mut fail_sched = PeBarrierScheduler::new(&dag);
    let _ = fail_sched.run(&dag, &mut fail_exec);
    assert_eq!(fail_exec.visited, expected_order[..2]);
    for m in members {
        assert_eq!(fail_sched.status(m), Some(&NodeStatus::Poisoned));
    }

    // 3. InterleaveDagScheduler default `DagSettleHooks::solve_iterable_scc` succeeds on valid WTO
    //    and fails closed on malformed/incomplete/duplicate/out-of-bounds WTO inputs!
    let mut isched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
    let mut pexec = DefaultHooksParallelExec;
    let imetrics = isched
        .run(&mut dag, &mut pexec, &SerialConeRunner)
        .expect("interleave ok");
    assert_eq!(imetrics.iterable_sccs_solved, 1);
    assert_eq!(imetrics.base.poisoned_nodes, 0);

    let mut hooks = NoopSettleHooks;
    assert!(hooks.solve_iterable_scc(&dag, &[], &[]));
    assert!(hooks.solve_iterable_scc(&dag, &members, &wto));
    // Malformed: empty WTO for non-empty members.
    assert!(!hooks.solve_iterable_scc(&dag, &members, &[]));
    // Malformed: duplicate vertex in WTO.
    assert!(!hooks.solve_iterable_scc(
        &dag,
        &[n0, n1],
        &[WtoElem::Vertex(NodeId(0)), WtoElem::Vertex(NodeId(0))]
    ));
    // Malformed: out-of-bounds vertex index.
    assert!(!hooks.solve_iterable_scc(&dag, &[n0], &[WtoElem::Vertex(NodeId(5))]));
    // Malformed: node id missing from DAG.
    assert!(!hooks.solve_iterable_scc(&dag, &[CompileNodeId(99)], &[WtoElem::Vertex(NodeId(0))]));
}
