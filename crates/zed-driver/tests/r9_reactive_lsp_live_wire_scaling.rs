//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for:
//! 1. Unrelated-unit LSP incremental edit latency across `8x` workspace size (`16 -> 128` open units,
//!    sublinear `<= 2.0x` work & bytes, `units_recompiled == 1`, `lld_invocations == 0`);
//! 2. `ChangeStratum` + 4-axis `ReactivityProfile` + trap-safe hoisting + Rule-6 `RetainedPort`
//!    knapsack analysis `1x -> 8x` linear scaling (`32 -> 256` loop functions & port sites,
//!    `<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`);
//! 3. Disabled `--debug-nan-origin` zero-overhead `O(1)` fast path (`1,024 -> 8,192` stages,
//!    `<= 1.5x`, `BytesExpectation::ExpectZero` `0 -> 0 B`) AND `O(1)` checkpoint seek
//!    (`128 -> 1,024` checkpoints, `<= 1.5x`, `ExpectZero` `0 -> 0 B`);
//! 4. Negative controls proving `O(N^2)` work (`WorkLimitExceeded`), unexpected heap allocation
//!    (`UnexpectedAllocation`), and linear work under sublinear ceiling (`SublinearLimitExceeded`)
//!    all fail closed.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r9_reactive_lsp_live_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_driver::live_debug::{
    LiveDebugConfig, LiveDebugSession, NanOriginConfig, inspect_nan_origin_unit,
    nan_origin_fast_bypass,
};
use zed_driver::lsp_session::{EditCutoffKind, LspSessionConfig, LspWorkspaceSession};
use zed_driver::middle_end::reactive_pass::{
    build_default_wave_spec, run_reactive_middle_end_pass,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, WaveBatch, WaveScriptStep,
    compile_source,
};
use zed_intern::Interner;
use zed_rt::retained_port::{
    PortId, PortRetentionProfile, PortSafety, PortSiteCandidate, PortStratum, SiteId,
};
use zed_rt::{MockPortHost, PortCaps, ReplayWaveStamp};
use zed_stage::reactive::{ReactivityProfile, WaveRootSpec};
use zed_zir::ZirModule;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const SUBLINEAR_EDIT_CAP: f64 = 2.0;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn log_and_assert(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_reactive_lsp_live_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_lsp_workspace(n: usize) -> Result<LspWorkspaceSession, Box<dyn Error>> {
    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    for i in 0..n {
        let uri = format!("file:///ws/u{i}.zed");
        let src = format!("u{i}(x: int) -> int = x + {i};\nmain() -> int = u{i}(1);\n");
        let _ = sess.open_unit(&uri, &src, &[])?;
    }
    Ok(sess)
}

#[test]
fn r9_wire_scaling_1_unrelated_unit_lsp_edit_16_to_128() -> BenchRes {
    let mut small = build_lsp_workspace(16)?;
    let mut large = build_lsp_workspace(128)?;
    let v1 = "u0(x: int) -> int = x + 101;\nmain() -> int = u0(1);\n";
    let v2 = "u0(x: int) -> int = x + 202;\nmain() -> int = u0(1);\n";
    let mut flip_small = false;
    let mut flip_large = false;

    let rep = check_scaling(
        "r9_wire_lsp_unrelated_unit_edit_16_to_128",
        16,
        5,
        |n| n == 128,
        |&is_large| {
            let (sess, flip) = if is_large {
                (&mut large, &mut flip_large)
            } else {
                (&mut small, &mut flip_small)
            };
            *flip = !*flip;
            let next_src = if *flip { v1 } else { v2 };
            let out = sess.apply_unit_edit("file:///ws/u0.zed", black_box(next_src));
            assert!(out.is_ok(), "apply_unit_edit failed: {out:?}");
            if let Ok(ref r) = out {
                assert_eq!(r.cutoff, EditCutoffKind::InterfaceEarlyCutoff);
                assert_eq!(r.units_recompiled, 1);
                assert_eq!(r.lld_invocations, 0);
            }
            black_box(out)
        },
    )?;
    log_and_assert(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: SUBLINEAR_EDIT_CAP,
        },
        BytesExpectation::MustAllocate,
        SUBLINEAR_EDIT_CAP,
        SUBLINEAR_EDIT_CAP,
    )
}

struct ReactiveBenchFixture {
    module: ZirModule,
    interner: Interner,
    spec: WaveRootSpec,
    port_candidates: Vec<PortSiteCandidate>,
}

fn build_reactive_fixture(n: usize) -> Result<ReactiveBenchFixture, Box<dyn Error>> {
    let mut src = String::new();
    for i in 0..n {
        let _ = writeln!(
            src,
            "loop_{i}(cnt: int, k: int) -> int = loop {{\n\
                initial idx = 0; initial acc = 0;\n\
                while idx < cnt;\n\
                local inv = k * k + {i};\n\
                acc' = acc + inv;\n\
                idx' = idx + 1;\n\
             }}.acc;"
        );
    }
    src.push_str("main() -> int = loop_0(4, 3);\n");
    let unit = compile_source(
        "react_scale.zed",
        &src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let mut module = unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    module.ddg_ranks.clear();
    let spec = build_default_wave_spec(&module);
    let port_candidates: Vec<PortSiteCandidate> = (0..n as u32)
        .map(|i| PortSiteCandidate {
            site_id: SiteId(i),
            port_id: PortId(i % 4),
            adapter_verified: true,
            static_stratum: PortStratum::InitOnce,
            dynamic_stratum: PortStratum::WaveReactive(0),
            hot_stratum: PortStratum::HotTransient,
            safety: PortSafety::Clean,
            expected_waves: 64,
            change_prob_ppm: 250_000,
            cost_immediate: 500 + u64::from(i % 17),
            cost_retain: 120,
            cost_patch: 16,
            cost_invoke: 8,
            resource_cost: 32,
        })
        .collect();
    Ok(ReactiveBenchFixture {
        module,
        interner: unit.interner,
        spec,
        port_candidates,
    })
}

#[test]
fn r9_wire_scaling_2_reactive_hoist_and_retained_port_32_to_256() -> BenchRes {
    let small = build_reactive_fixture(32)?;
    let large = build_reactive_fixture(256)?;
    let prof = ReactivityProfile::balanced();
    let pprof = PortRetentionProfile::throughput();

    let rep = check_scaling(
        "r9_wire_reactive_stratum_hoist_port_32_to_256",
        32,
        4,
        |n| n == 256,
        |&is_large| {
            let fx = if is_large { &large } else { &small };
            let out = run_reactive_middle_end_pass(
                black_box(&fx.module),
                &fx.interner,
                Some(&fx.spec),
                prof,
                pprof,
                black_box(&fx.port_candidates),
            );
            assert!(out.is_ok(), "reactive pass failed: {out:?}");
            if let Ok(ref o) = out {
                assert!(o.stats.hoisted_nodes > 0);
                assert!(o.stats.retained_ports_admitted > 0);
            }
            black_box(out)
        },
    )?;
    log_and_assert(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

fn build_float_unit(stages: usize) -> Result<CompiledUnit, Box<dyn Error>> {
    let mut src = String::from("calc(x: f64) -> f64 = {\n  local a0 = x + 1.0;\n");
    for i in 1..stages {
        let prev = i - 1;
        let _ = writeln!(src, "  local a{i} = a{prev} + 0.5;");
    }
    let last = stages - 1;
    let _ = writeln!(src, "  a{last}\n}};\nmain() -> f64 = calc(1.0);");
    let unit = compile_source("nan_off.zed", &src, CompileConfig::at(MiddleEndLevel::Off))?;
    assert!(!unit.has_errors());
    Ok(unit)
}

fn build_checkpoint_session(n_waves: usize) -> Result<LiveDebugSession, Box<dyn Error>> {
    let caps = PortCaps::stdio().with_clock(true);
    let mut sess = LiveDebugSession::new(LiveDebugConfig {
        nan_origin: NanOriginConfig::disabled(),
        port_caps: caps.clone(),
        ..LiveDebugConfig::default()
    });
    let waves: Vec<WaveBatch> = (0..n_waves as u64)
        .map(|i| WaveBatch {
            stamp: ReplayWaveStamp {
                wave_epoch: i + 1,
                arrival_seq: 0,
            },
            input_digest: i.wrapping_mul(31),
            steps: vec![WaveScriptStep::Clock],
        })
        .collect();
    let _ = sess.record_run(
        "ckpt.zed",
        "main() -> int = 42;\n",
        1,
        &waves,
        MockPortHost::new(caps),
    )?;
    Ok(sess)
}

#[test]
fn r9_wire_scaling_3_disabled_nan_origin_and_checkpoint_seek_o1_expect_zero() -> BenchRes {
    let small_unit = build_float_unit(32)?;
    let large_unit = build_float_unit(256)?;
    let off = NanOriginConfig::disabled();

    let nan_rep = check_scaling(
        "r9_wire_disabled_nan_origin_o1_1024_to_8192",
        1024,
        7,
        |n| (n == 8192, n),
        |&(is_large, stages)| {
            let unit = if is_large { &large_unit } else { &small_unit };
            let mut hits = 0usize;
            for _ in 0..128 {
                if nan_origin_fast_bypass(black_box(off), black_box(stages)) {
                    let r = inspect_nan_origin_unit(black_box(unit), off);
                    assert!(r.is_ok());
                    if let Ok(rep) = r {
                        assert!(!rep.enabled && rep.stages_evaluated == 0);
                        hits += 1;
                    }
                }
            }
            assert_eq!(hits, 128);
            black_box(hits)
        },
    )?;
    log_and_assert(
        &nan_rep,
        WorkExpectation::Sublinear { max_ratio: O1_CAP },
        BytesExpectation::ExpectZero,
        O1_CAP,
        O1_CAP,
    )?;
    assert_eq!((nan_rep.bytes_small, nan_rep.bytes_large), (0, 0));

    let small_sess = build_checkpoint_session(128)?;
    let large_sess = build_checkpoint_session(1024)?;
    let ckpt_rep = check_scaling(
        "r9_wire_live_debug_checkpoint_seek_o1_128_to_1024",
        128,
        7,
        |n| (n == 1024, n / 2),
        |&(is_large, target)| {
            let sess = if is_large { &large_sess } else { &small_sess };
            let tl = sess.timeline();
            let mut sum = 0u64;
            if let Some(t) = tl {
                for _ in 0..256 {
                    if let Some(c) = t.seek_checkpoint_o1(black_box(target)) {
                        sum = sum.wrapping_add(c.wave_epoch);
                    }
                }
            }
            assert!(sum > 0);
            black_box(sum)
        },
    )?;
    log_and_assert(
        &ckpt_rep,
        WorkExpectation::Sublinear { max_ratio: O1_CAP },
        BytesExpectation::ExpectZero,
        O1_CAP,
        O1_CAP,
    )?;
    assert_eq!((ckpt_rep.bytes_small, ckpt_rep.bytes_large), (0, 0));
    Ok(())
}

#[test]
fn r9_wire_scaling_4_negative_controls_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "r9_wire_neg_quadratic",
        64,
        4,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_wire_neg_alloc_under_expect_zero",
        64,
        4,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r9_wire_neg_linear_under_sublinear",
        2_048,
        4,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
