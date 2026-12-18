//! Core-0 Hardware-PMU, 4-Way `< 1 MB` Stripped ELF Parity & Soundness Suite
//! for Multi-Stage Stream & Pipeline Deforestation (`stream_fuse*` + `stream_fuse_check*`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, MiddleEndLevel, OracleConfig, SyntaxMode, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_opt::stream_fuse::{
    DEFAULT_OVERFLOW_ATOM, FusedPipelineStep as Step, FusedShortCircuitOutcome as Out,
    FusedShortCircuitTerminal as Term, StreamEvalOutcome, StreamFuseConfig, StreamPlanExecutor,
    StreamRow, StreamValue, eval_fused_pipeline_zero_alloc, eval_fused_push_pull_fold_zero_alloc,
    optimize_stream_plan, verify_stream_fuse_parity,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_verify::{
    Grade, StreamFuseCert, StreamFuseCheckError as CheckErr, StreamFuseStep,
    StreamFuseStepKind as StepKind, compute_stream_fuse_cert_digest,
    compute_stream_fuse_step_digest, decode_stream_fuse_cert, encode_stream_fuse_cert,
    verify_stream_fuse_cert,
};
use zed_zir::{
    FusedChainStep as CStep, FusedTerminalFold, OrderTag, StreamEffect, StreamFoldOp as FoldOp,
    StreamMapOp as MapOp, StreamPlan, StreamPredOp as Pred, StreamStage, StreamStageId as Id,
    StreamStageKind as Kind, WaveScopeDepth, ZirEdgeInvertibility, compute_stream_plan_digest,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PURE: StreamEffect = StreamEffect::Pure;

const SRC_ZED: &str = r#"
bench_text_pipeline(n: int[0..=200000]) -> int =
  (0..<n)
    .where(x -> (x mod 3) != 0)
    .map(x -> ((x * 7 + 3) mod 1009) + 1)
    .fold(0, (acc, v) -> (acc + v) mod 1000003);

bench_shortcircuit_predicates(n: int[0..=200000]) -> int {
  wm = (0..<n).whereMap(x -> if (x mod 5) == 0 { #none } else { x + 1 }).fold(0, (a, v) -> a + v);
  a = (0..<n).takeWhile(x -> x < 32).fold(0, (acc, x) -> acc + x);
  has_hit = (0..<n).any(x -> x == 25);
  all_nonneg = (0..<n).all(x -> x >= 0);
  found = (0..<n).find(x -> x > 10 && (x mod 7) == 0) else #none -> -1;
  wm + a + (if has_hit { 100 } else { 0 }) + (if all_nonneg { 10 } else { 0 }) + found
}

main() -> int = bench_text_pipeline(96) + bench_shortcircuit_predicates(96);
"#;

fn st(id: u32, kind: Kind) -> StreamStage {
    let (id, scope, order) = (Id(id), WaveScopeDepth(0), OrderTag::Lex);
    StreamStage {
        id,
        region_id: 0,
        scope,
        order,
        effect: PURE,
        kind,
    }
}

fn plan(stages: Vec<StreamStage>, out: u32) -> StreamPlan {
    StreamPlan {
        stages,
        outputs: vec![Id(out)],
    }
}

fn src(id: u32, d: bool) -> StreamStage {
    st(
        id,
        Kind::Source {
            source_id: 0,
            initially_distinct: d,
        },
    )
}

fn map_s(id: u32, i: u32, op: MapOp) -> StreamStage {
    let (input, invertibility) = (Id(i), ZirEdgeInvertibility::Injective);
    st(
        id,
        Kind::Map {
            input,
            op,
            invertibility,
            witness: None,
        },
    )
}

fn fused(id: u32, i: u32, steps: Vec<CStep>, f: Option<FoldOp>) -> StreamStage {
    let terminal_fold = f.map(|op| FusedTerminalFold { op, effect: PURE });
    st(
        id,
        Kind::FusedPushPull {
            input: Id(i),
            steps,
            terminal_fold,
        },
    )
}

fn seal_one(p: &StreamPlan, kind: StepKind) -> StreamFuseCert {
    let d = compute_stream_plan_digest(p);
    let after = compute_stream_fuse_step_digest(d, &kind);
    let s = StreamFuseStep {
        kind,
        before_chain_digest: d,
        after_chain_digest: after,
    };
    let mut c = StreamFuseCert {
        before_digest: d,
        after_digest: d,
        final_chain_digest: after,
        steps: vec![s],
        cert_digest: Digest::ZERO,
    };
    c.cert_digest = compute_stream_fuse_cert_digest(&c);
    c
}

fn build_text_plan() -> StreamPlan {
    let wh = |pred| CStep::Where { pred, effect: PURE };
    let mp = |op| CStep::Map { op, effect: PURE };
    let m2 = Pred::ValueModEq { modulus: 2, rem: 0 };
    let f1 = fused(1, 0, vec![wh(Pred::KeyGe(0)), wh(Pred::ValueGt(0))], None);
    let f3 = fused(
        3,
        2,
        vec![wh(Pred::ValueLt(10_000)), mp(MapOp::AddConst(3))],
        None,
    );
    let w5 = st(
        5,
        Kind::Where {
            input: Id(4),
            pred: m2,
        },
    );
    let fl6 = st(
        6,
        Kind::Fold {
            input: Id(5),
            op: FoldOp::SumWeighted,
        },
    );
    plan(
        vec![
            src(0, true),
            f1,
            st(2, Kind::Distinct { input: Id(1) }),
            f3,
            map_s(4, 3, MapOp::MulConst(2)),
            w5,
            fl6,
        ],
        6,
    )
}

fn build_rows(n: usize) -> Vec<StreamRow> {
    (0..=n)
        .map(|i| StreamRow::new(i as i64, ((i * 13 + 5) % 9000) as i64 + 1, 1))
        .collect()
}

#[test]
fn stream_fuse_multistage_chaining_distinct_elision_and_cert_parity() -> TestRes {
    let p = build_text_plan();
    let res = optimize_stream_plan(&p, &StreamFuseConfig::all())?;
    assert_eq!((res.stats.distincts_elided, res.stats.chains_fused), (1, 1));
    assert_eq!(res.optimized.stages.len(), 2);

    let a = verify_stream_fuse_cert(&p, &res.optimized, &res.cert)?;
    assert_eq!(
        (a.grade, a.distincts_elided, a.chains_fused),
        (Grade::Proved, 1, 1)
    );
    assert_eq!(
        decode_stream_fuse_cert(&encode_stream_fuse_cert(&res.cert))?,
        res.cert
    );

    let wave = BTreeMap::from([(0u32, build_rows(128))]);
    let par = verify_stream_fuse_parity(&p, &res.optimized, &[wave])?;
    assert_eq!(par.after_stats.intermediate_batches_allocated, 0);
    assert_eq!(par.after_stats.zero_alloc_fused_folds, 1);
    assert!(par.before_stats.intermediate_batches_allocated >= 4);

    let gt5 = CStep::Where {
        pred: Pred::ValueGt(5),
        effect: PURE,
    };
    let tail = plan(
        vec![
            src(0, true),
            map_s(1, 0, MapOp::AddConst(1)),
            fused(2, 1, vec![gt5], Some(FoldOp::CountWeighted)),
        ],
        2,
    );
    let tr = optimize_stream_plan(&tail, &StreamFuseConfig::all())?;
    assert_eq!((tr.stats.chains_fused, tr.optimized.stages.len()), (1, 2));
    let _ = verify_stream_fuse_cert(&tail, &tr.optimized, &tr.cert)?;

    let mut bad = res.cert.clone();
    bad.cert_digest = Digest::ZERO;
    let r = verify_stream_fuse_cert(&p, &res.optimized, &bad);
    assert!(matches!(r, Err(CheckErr::CertDigestMismatch)));

    let km = CStep::Map {
        op: MapOp::KeyMod { modulus: 2 },
        effect: PURE,
    };
    let md = plan(
        vec![
            src(0, true),
            fused(1, 0, vec![km], None),
            st(2, Kind::Distinct { input: Id(1) }),
        ],
        2,
    );
    let fd = seal_one(
        &md,
        StepKind::ElideDistinct {
            distinct_stage: Id(2),
            upstream_stage: Id(1),
            witness_stage: None,
            witness: None,
        },
    );
    assert!(matches!(
        verify_stream_fuse_cert(&md, &md, &fd),
        Err(CheckErr::InvalidDistinctElision { .. })
    ));

    let bf = plan(
        vec![
            src(0, false),
            fused(1, 0, vec![km], None),
            st(
                2,
                Kind::Fold {
                    input: Id(1),
                    op: FoldOp::MinValue,
                },
            ),
        ],
        2,
    );
    for has_terminal_fold in [true, false] {
        let f = seal_one(
            &bf,
            StepKind::PushPullFuse {
                stage_ids: vec![Id(1), Id(2)],
                has_terminal_fold,
            },
        );
        assert!(matches!(
            verify_stream_fuse_cert(&bf, &bf, &f),
            Err(CheckErr::InvalidPushPullFuse { .. })
        ));
    }
    Ok(())
}

#[test]
fn stream_fuse_shortcircuit_pipeline_zero_alloc_order_and_failure_atoms() -> TestRes {
    let r = StreamRow::new;
    let rows = [
        r(0, 10, 0),
        r(1, 10, 1),
        r(2, 20, 1),
        r(3, 60, 1),
        r(4, i64::MAX, 1),
    ];
    let wm = |pred, map, map_effect| Step::WhereMap {
        pred,
        map,
        pred_effect: PURE,
        map_effect,
    };
    let any = |pred| Term::Any { pred, effect: PURE };
    let all = |pred| Term::All { pred, effect: PURE };
    let find = |pred| Term::Find { pred, effect: PURE };
    let mf99 = StreamEffect::MayFailPure { failure_tag: 99 };
    let steps = [
        Step::TakeWhile {
            pred: Pred::ValueLt(50),
            effect: PURE,
        },
        wm(Pred::ValueGt(5), MapOp::AddConst(2), mf99),
        Step::from_chain_step(CStep::Map {
            op: MapOp::MulConst(2),
            effect: PURE,
        }),
        Step::from_chain_step(CStep::Where {
            pred: Pred::ValueGt(20),
            effect: PURE,
        }),
    ];
    let fold_sum = Term::Fold(FusedTerminalFold {
        op: FoldOp::SumWeighted,
        effect: PURE,
    });
    for (term, exp_out, exp_seen) in [
        (fold_sum, Out::Scalar(68), 3usize),
        (any(Pred::ValueGt(20)), Out::Bool(true), 1),
        (all(Pred::ValueLt(30)), Out::Bool(false), 2),
        (
            find(Pred::ValueGt(30)),
            Out::Found(Some(StreamRow::new(2, 44, 1))),
            2,
        ),
    ] {
        let (o, s) = eval_fused_pipeline_zero_alloc(&rows, &steps, term);
        assert_eq!(
            (o, s.rows_examined, s.short_circuited),
            (exp_out, exp_seen, true)
        );
    }

    let neg = [StreamRow::new(1, 10, -1)];
    for (term, exp) in [
        (any(Pred::AlwaysTrue), Out::Bool(false)),
        (all(Pred::ValueLt(0)), Out::Bool(true)),
        (find(Pred::AlwaysTrue), Out::Found(None)),
    ] {
        assert_eq!(eval_fused_pipeline_zero_alloc(&neg, &[], term).0, exp);
    }

    let mf77 = StreamEffect::MayFailPure { failure_tag: 77 };
    let wm_fail = [wm(Pred::AlwaysTrue, MapOp::AddConst(1), mf77)];
    let r1 = eval_fused_pipeline_zero_alloc(&[r(1, i64::MAX, 1)], &wm_fail, fold_sum).0;
    let r2 = eval_fused_pipeline_zero_alloc(&[r(1, i64::MAX, 2)], &[], fold_sum).0;
    assert_eq!(r1, Out::FailureAtom(77));
    assert_eq!(r2, Out::FailureAtom(DEFAULT_OVERFLOW_ATOM));
    Ok(())
}

#[test]
fn stream_fuse_4way_elf_parity_text_and_shortcircuit_pipelines() -> TestRes {
    let cfg = OracleConfig::default();
    let m = SyntaxMode::DotAssign;
    verify_differential_with_mode("perf_sf_4way", SRC_ZED, &cfg, m)?;
    Ok(())
}

#[test]
fn stream_fuse_pmu_1x_to_8x_zero_alloc_and_negative_controls() -> TestRes {
    let p = build_text_plan();
    let opt = optimize_stream_plan(&p, &StreamFuseConfig::all())?;
    let Kind::FusedPushPull {
        steps,
        terminal_fold: Some(fold),
        ..
    } = &opt.optimized.stages[1].kind
    else {
        return Err("expected single flat FusedPushPull with terminal_fold".into());
    };
    let fused_rep = check_scaling(
        "stream_fuse_multistage_fold_zero_alloc",
        2048,
        3,
        build_rows,
        |rows| match eval_fused_push_pull_fold_zero_alloc(rows, steps, *fold) {
            StreamEvalOutcome::Value(StreamValue::Scalar(v)) => black_box(v),
            _ => black_box(-1),
        },
    )?;
    let unfused_rep = check_scaling(
        "stream_fuse_multistage_unfused_materialized",
        2048,
        3,
        |n| BTreeMap::from([(0u32, build_rows(n))]),
        |wave| {
            let Ok(mut exec) = StreamPlanExecutor::new(p.clone()) else {
                return black_box(-1);
            };
            match exec.step_wave(wave).ok().and_then(|v| v.into_iter().next()) {
                Some(StreamEvalOutcome::Value(StreamValue::Scalar(s))) => black_box(s),
                _ => black_box(-1),
            }
        },
    )?;
    let speedup = unfused_rep.work_large as f64 / fused_rep.work_large.max(1) as f64;
    eprintln!(
        "[perf-stream-fuse] fused={:.2}x speedup={:.2}x",
        fused_rep.work_ratio, speedup
    );
    fused_rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(fused_rep.work_ratio <= PREFERRED_RATIO && speedup >= 2.0);
    fused_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    unfused_rep.assert_bytes(BytesExpectation::MustAllocate)?;

    let sc_steps = [
        Step::TakeWhile {
            pred: Pred::KeyLt(64),
            effect: PURE,
        },
        Step::WhereMap {
            pred: Pred::ValueGt(0),
            map: MapOp::AddConst(1),
            pred_effect: PURE,
            map_effect: PURE,
        },
    ];
    let sc_term = Term::Find {
        pred: Pred::KeyGe(32),
        effect: PURE,
    };
    let sc_rep = check_scaling(
        "stream_fuse_shortcircuit_o1_find",
        4096,
        3,
        build_rows,
        |rows| {
            let (out, stats) = eval_fused_pipeline_zero_alloc(rows, &sc_steps, sc_term);
            black_box((out, stats.rows_examined))
        },
    )?;
    assert!(
        sc_rep.work_ratio <= 1.5,
        "O(1) ratio {:.2}x",
        sc_rep.work_ratio
    );
    sc_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_jit_and_neg_controls(&fused_rep)
}

fn assert_jit_and_neg_controls(fused_rep: &ScalingReport) -> TestRes {
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode("sf_jit", SRC_ZED, cfg, SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get("bench_text_pipeline")
        .ok_or("missing symbol")?;
    let funcs = &res.residual_module.funcs;
    let fid = funcs
        .iter_enumerated()
        .find_map(|(i, f)| (f.name == sym).then_some(i))
        .ok_or("fn")?;
    let jcfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (n_s, n_l) = (OwnedWord::int(2048), OwnedWord::int(16384));
    let run = |&n: &usize| {
        let a = if n == 2048 { &n_s } else { &n_l };
        let w = jit
            .call_func_owned(fid, &mut ctx, &[a])
            .unwrap_or_else(|_| OwnedWord::int(0));
        black_box(w.as_int().unwrap_or(0))
    };
    let jit_rep = check_scaling("stream_fuse_zed_jit_text_pipeline", 2048, 3, |n| n, run)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    jit_rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(jit_rep.work_ratio <= PREFERRED_RATIO);
    assert!(jit_rep.bytes_ratio.is_none_or(|r| r <= PREFERRED_RATIO));

    let quad = |&n: &usize| {
        black_box(
            (0..=n)
                .flat_map(|i| (0..=n).map(move |j| (i ^ j) as u64))
                .sum::<u64>(),
        )
    };
    let err_w = check_scaling("neg_ctrl_quadratic", 64, 3, |n| n, quad);
    assert!(matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc_fn = |&n: &usize| black_box(vec![1u64; n].len());
    let alloc_rep = check_scaling("neg_ctrl_alloc", 64, 3, |n| n, alloc_fn)?;
    let r1 = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    let r2 = fused_rep.assert_bytes(BytesExpectation::MustAllocate);
    assert!(matches!(r1, Err(BenchError::UnexpectedAllocation { .. })));
    assert!(matches!(r2, Err(BenchError::UnexpectedZeroBytes { .. })));
    Ok(())
}
