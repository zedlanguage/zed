//! Strict `O(n log n)` 1x-vs-8x hardware-PMU scaling tests for `zed-stage` using
//! `zed_benchkit` (`<= 9.0x` preferred ratio on BOTH `RetiredInstructions` and
//! `CountingAllocator` heap bytes, explicit `WorkExpectation` + `BytesExpectation`,
//! zero in-closure drops, and explicit quadratic + `ExpectZero` negative controls).

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_check::standard_prelude_with_collections;
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_stage::{
    StageLimits, StageTag, build_residual_zir_with_limits, compile_parsed_unit_interleaved,
    const_val_mem_bytes,
};
use zed_syntax::ast::{DeclId, ExprId};
use zed_syntax::{ParseOutput, parse_module};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, RegionKind, ValueId, ZirModule, ZirType,
};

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

fn build_layered_pe_dag(layers: usize) -> (usize, CompileDag, Vec<Vec<CompileNodeId>>) {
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
    (layers, dag, prune_map)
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

fn run_high_fanout_hub_dag(
    fanout: usize,
) -> (
    CompileDag,
    BenchExec,
    PeBarrierScheduler,
    zed_stage::ScheduleMetrics,
) {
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
    (dag, exec, sched, metrics)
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

struct RefusedBudgetFixture {
    module: ZirModule,
    settled: FastHashMap<FuncId, ConstVal>,
    interner: Interner,
    limits: StageLimits,
    probe_val: ValueId,
    expected_tag: StageTag,
}

const REFUSED_PAYLOAD_BYTES: usize = 65_536;

fn unwrap_refused_fixture(
    res: Result<RefusedBudgetFixture, zed_zir::ZirError>,
) -> RefusedBudgetFixture {
    assert!(res.is_ok(), "refused fixture build failed: {:?}", res.err());
    res.unwrap_or_else(|_| RefusedBudgetFixture {
        module: ZirModule::default(),
        settled: FastHashMap::default(),
        interner: Interner::new(),
        limits: StageLimits::default(),
        probe_val: ValueId(0),
        expected_tag: StageTag::Dynamic,
    })
}

/// `n` statically spliced `Gamma` nodes all referencing one shared `64 KiB` constant.
/// Budget fits the single root `Const` once (`payload + 512`), then rejects all `n`
/// spliced `Gamma` side-table entries in `record_side_table_const` (`R3-N01`).
fn build_refused_side_table_gamma_fixture(n: usize) -> RefusedBudgetFixture {
    unwrap_refused_fixture(try_build_refused_side_table_gamma_fixture(n))
}

fn try_build_refused_side_table_gamma_fixture(
    n: usize,
) -> Result<RefusedBudgetFixture, zed_zir::ZirError> {
    let sp = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let payload = "s".repeat(REFUSED_PAYLOAD_BYTES);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(interner.intern("gam_const_refuse"), &[], true, sp)?;
    let (_, big_c) = b.emit_const(r0, ConstVal::Str(payload), str_f.clone(), sp)?;
    let (_, cond) = b.emit_const(r0, ConstVal::Bool(true), bool_f, sp)?;
    let mut last_out = big_c;
    for _ in 0..n {
        let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br0, &[big_c])?;
        let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br1, &[big_c])?;
        let (_, g_outs) =
            b.emit_gamma(r0, cond, &[], &[br0, br1], std::slice::from_ref(&str_f), sp)?;
        last_out = g_outs[0];
    }
    b.set_region_results(r0, &[last_out])?;
    Ok(RefusedBudgetFixture {
        module: b.finish(),
        settled: FastHashMap::default(),
        interner,
        limits: StageLimits {
            work_limit: 100_000,
            mem_limit_bytes: REFUSED_PAYLOAD_BYTES + 512,
        },
        probe_val: last_out,
        expected_tag: StageTag::Dynamic,
    })
}

/// `n` direct calls to a 0-arg settled function whose `settled_fn_consts` entry holds
/// a `64 KiB` string under `mem_limit_bytes = 64` (`step_apply`, `R3-N01` + `R4-12`).
fn build_refused_settled_calls_fixture(n: usize) -> RefusedBudgetFixture {
    unwrap_refused_fixture(try_build_refused_settled_calls_fixture(n))
}

fn try_build_refused_settled_calls_fixture(
    n: usize,
) -> Result<RefusedBudgetFixture, zed_zir::ZirError> {
    let sp = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let payload = "c".repeat(REFUSED_PAYLOAD_BYTES);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f0, r0, _) = b.begin_function(interner.intern("big_settled_fn"), &[], true, sp)?;
    let (_, small_c) = b.emit_const(r0, ConstVal::Str(String::from("ok")), str_f.clone(), sp)?;
    b.set_region_results(r0, &[small_c])?;

    let (_, r1, _) = b.begin_function(interner.intern("caller"), &[], true, sp)?;
    let mut last = small_c;
    for _ in 0..n {
        let (_, outs) = b.emit_apply(
            r1,
            ApplyTarget::Direct(f0),
            &[],
            std::slice::from_ref(&str_f),
            sp,
        )?;
        last = outs[0];
    }
    b.set_region_results(r1, &[last])?;
    let mut settled = FastHashMap::default();
    settled.insert(f0, ConstVal::Str(payload));
    Ok(RefusedBudgetFixture {
        module: b.finish(),
        settled,
        interner,
        limits: StageLimits {
            work_limit: 100_000,
            mem_limit_bytes: 64,
        },
        probe_val: last,
        expected_tag: StageTag::Dynamic,
    })
}

/// `n` distinct 0-arg pure functions whose ZIR bodies return a tiny `Int`, while every
/// `settled_fn_consts[f_i]` holds a `64 KiB` string refused by `try_emit_settled_zero_arg_body`
/// (`R3-N01`).
fn build_refused_settled_bodies_fixture(n: usize) -> RefusedBudgetFixture {
    unwrap_refused_fixture(try_build_refused_settled_bodies_fixture(n))
}

fn try_build_refused_settled_bodies_fixture(
    n: usize,
) -> Result<RefusedBudgetFixture, zed_zir::ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let payload = "b".repeat(REFUSED_PAYLOAD_BYTES);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut settled = FastHashMap::default();
    let mut last_val = ValueId(0);
    for i in 0..n {
        let (fid, rid, _) = b.begin_function(interner.intern(&format!("f_{i}")), &[], true, sp)?;
        let (_, cv) = b.emit_const(rid, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)?;
        b.set_region_results(rid, &[cv])?;
        settled.insert(fid, ConstVal::Str(payload.clone()));
        last_val = cv;
    }
    Ok(RefusedBudgetFixture {
        module: b.finish(),
        settled,
        interner,
        limits: StageLimits {
            work_limit: 100_000,
            mem_limit_bytes: 64,
        },
        probe_val: last_val,
        expected_tag: StageTag::Dynamic,
    })
}

fn assert_scaling(report: &ScalingReport, bytes_exp: BytesExpectation) {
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
    let work_check = report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 });
    assert!(
        work_check.is_ok(),
        "{} failed WorkExpectation::Linear: {:?}",
        report.name,
        work_check.err()
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    let bytes_check = report.assert_bytes(bytes_exp);
    assert!(
        bytes_check.is_ok(),
        "{} failed BytesExpectation::{bytes_exp:?}: {:?}",
        report.name,
        bytes_check.err()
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
    let pe_barrier_rep = check_scaling_fresh(
        "compile_dag_pe_barrier",
        200,
        3,
        build_layered_pe_dag,
        |(n, dag, prune_map)| {
            let mut exec = BenchExec {
                promote_every: 5,
                guard_prune_map: prune_map,
            };
            let mut sched = PeBarrierScheduler::new(&dag);
            let metrics = sched.run(&dag, &mut exec);
            assert_eq!(metrics.max_check_executions, 1);
            assert_eq!(metrics.pruned_nodes, n);
            black_box((dag, exec, sched, metrics))
        },
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&pe_barrier_rep, BytesExpectation::MustAllocate);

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
            black_box((exec, sched, metrics))
        },
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&iter_wto_rep, BytesExpectation::MustAllocate);

    // `S4-18`: pipeline base >= 128 (`128 -> 1,024`).
    let pipe_rep = check_scaling_fresh(
        "interleaved_r1_pipeline",
        128,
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
    assert_scaling(&pipe_rep, BytesExpectation::MustAllocate);

    let hub_dag_rep = check_scaling(
        "compile_dag_high_fanout_hub",
        500,
        3,
        |n| n,
        |&n| black_box(run_high_fanout_hub_dag(n)),
    )
    .expect("scaling benchmark succeeds");
    assert_scaling(&hub_dag_rep, BytesExpectation::MustAllocate);

    // `S4-18`: high-fanout hub pipeline base >= 128 (`128 -> 1,024`).
    let hub_pipe_rep = check_scaling_fresh(
        "interleaved_high_fanout_hub_pipeline",
        128,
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
    assert_scaling(&hub_pipe_rep, BytesExpectation::MustAllocate);

    // `R3-N01` (1/3): refused oversized side-table constants across `16 -> 128` spliced Gammas
    // must NOT clone the `64 KiB` payload (total `bytes_large << 128 * 64 KiB = 8 MiB`).
    let refused_gamma_rep = check_scaling_fresh(
        "residual_refused_oversized_const_side_table",
        16,
        3,
        build_refused_side_table_gamma_fixture,
        |fix| {
            let res = build_residual_zir_with_limits(
                &fix.module,
                &fix.settled,
                &fix.interner,
                fix.limits,
            )
            .expect("refused gamma const build ok");
            assert_eq!(res.side_table.get(fix.probe_val), Some(&fix.expected_tag));
            assert_eq!(res.folded_values, 0);
            black_box((res, fix))
        },
    )
    .expect("refused gamma const benchmark succeeds");
    assert_scaling(&refused_gamma_rep, BytesExpectation::MustAllocate);
    assert!(
        refused_gamma_rep.bytes_large < (REFUSED_PAYLOAD_BYTES as u64) * 8,
        "refused gamma side-table cloned oversized payload: {:?} B",
        refused_gamma_rep.bytes_large
    );

    // `R3-N01` + `R4-12` (2/3): `16 -> 128` refused oversized settled calls must NOT clone payload.
    let refused_calls_rep = check_scaling_fresh(
        "residual_refused_oversized_settled_calls",
        16,
        3,
        build_refused_settled_calls_fixture,
        |fix| {
            let res = build_residual_zir_with_limits(
                &fix.module,
                &fix.settled,
                &fix.interner,
                fix.limits,
            )
            .expect("refused settled calls build ok");
            assert_eq!(res.side_table.get(fix.probe_val), Some(&fix.expected_tag));
            assert_eq!(res.folded_values, 0);
            black_box((res, fix))
        },
    )
    .expect("refused settled calls benchmark succeeds");
    assert_scaling(&refused_calls_rep, BytesExpectation::MustAllocate);
    assert!(
        refused_calls_rep.bytes_large < (REFUSED_PAYLOAD_BYTES as u64) * 16,
        "refused settled calls cloned oversized payload: {:?} B",
        refused_calls_rep.bytes_large
    );

    // `R3-N01` (3/3): `8 -> 64` refused oversized settled 0-arg bodies must NOT clone payload.
    let refused_bodies_rep = check_scaling_fresh(
        "residual_refused_oversized_settled_bodies",
        8,
        3,
        build_refused_settled_bodies_fixture,
        |fix| {
            let res = build_residual_zir_with_limits(
                &fix.module,
                &fix.settled,
                &fix.interner,
                fix.limits,
            )
            .expect("refused settled bodies build ok");
            assert_eq!(res.folded_values, 0);
            black_box((res, fix))
        },
    )
    .expect("refused settled bodies benchmark succeeds");
    assert_scaling(&refused_bodies_rep, BytesExpectation::MustAllocate);
    assert!(
        refused_bodies_rep.bytes_large < (REFUSED_PAYLOAD_BYTES as u64) * 16,
        "refused settled bodies cloned oversized payload: {:?} B",
        refused_bodies_rep.bytes_large
    );

    // `R4-12`: `const_val_mem_bytes(Rat)` on a 2,048-bit rational MUST be `ExpectZero` (`0 -> 0` B).
    let big_num = Int::from(2)
        .pow_checked(&Int::from(2_048), 4_096)
        .expect("pow");
    let big_den = big_num.add(&Int::from(1));
    let big_rat = ConstVal::Rat(Rat::new(big_num, big_den).expect("rat"));
    let rat_zero_rep = check_scaling(
        "const_val_mem_bytes_big_rat_zero_alloc",
        256,
        5,
        |n| (n, big_rat.clone()),
        |(n, rat)| {
            let mut acc = 0usize;
            for _ in 0..*n {
                acc = acc.wrapping_add(const_val_mem_bytes(black_box(rat)));
            }
            assert!(acc >= *n * 500);
            black_box(acc)
        },
    )
    .expect("big rat zero-alloc benchmark succeeds");
    assert_scaling(&rat_zero_rep, BytesExpectation::ExpectZero);

    // Negative controls: quadratic `O(n^2)` AND `ExpectZero` violation MUST fail loudly!
    let quad_neg = check_scaling(
        "zed_stage_scaling_quadratic_neg_control",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x517c_c1b7);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail WorkLimitExceeded, got {quad_neg:?}"
    );

    let alloc_neg_rep = check_scaling(
        "zed_stage_expect_zero_neg_control",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )
    .expect("alloc neg control runs");
    assert!(
        alloc_neg_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "expected ExpectZero negative control to reject non-zero allocation"
    );
}
