//! Hardware-PMU & heap-allocation `1x -> 8x` scaling benchmarks for `R5-02b`
//! (`@memoized` native `MemoArena` lowering + `DirtyConeEngine`
//! `IncrementalWorkspaceSession`), plus fail-closed negative controls.
//!
//! Enforces:
//! 1. `r5_memo_dp_128_to_1024_linear`: compiled `@memoized fib_mod(n)` scales
//!    linearly (`<= 9.0x` preferred work & heap bytes) on `n = 128 -> 1,024`
//!    (exponential `2^n` without `@memoized`)!
//! 2. `r5_memo_cache_hit_o1_zero_alloc`: warm `@memoized` cache-hit lookup
//!    across `128 -> 1,024` cached entries stays `O(1)` (`<= 1.5x` work AND
//!    `BytesExpectation::ExpectZero` `0 -> 0 B`)!
//! 3. `r5_dirty_cone_fixed_leaf_edit_8x_repo`: `IncrementalWorkspaceSession`
//!    localized edit to a constant 4-unit dirty cone stays `<= 2.0x` work as
//!    total workspace size scales `64 -> 512` (`8x`)!
//! 4. `r5_dirty_cone_early_cutoff_8x_fanout`: comment-only root edit in
//!    `IncrementalWorkspaceSession` cuts off in `<= 2.0x` work as downstream
//!    fanout scales `32 -> 256` (`8x`)!
//! 5. Negative controls proving `O(n^2)` (`WorkLimitExceeded`), unexpected heap
//!    allocation (`UnexpectedAllocation`), and `O(n)` under `Sublinear`
//!    (`SublinearLimitExceeded`) fail closed!

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, IncrementalSessionConfig, IncrementalUnitInput,
    IncrementalWorkspaceSession, MiddleEndLevel, compile_source,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const OLOG_WORK_CAP: f64 = 2.0;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const FIB_MOD_SRC: &str = r#"
@memoized
fib_mod(n: int) -> int =
    if n <= 1 { n } else { (fib_mod(n - 1) + fib_mod(n - 2)) mod 1000000007 };
main() -> int = fib_mod(10);
"#;

fn compile_fib_mod_jit() -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let unit = compile_source(
        "memo_dp_bench.zed",
        FIB_MOD_SRC,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = unit.interner.get("fib_mod").ok_or("missing fib_mod sym")?;
    let fid = jit.func_by_name(sym).ok_or("missing fib_mod FuncId")?;
    Ok((jit, fid))
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r5_memo_dirty_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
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

#[test]
fn r5_memo_dp_128_to_1024_linear_pmu_scaling() -> BenchRes {
    let (jit, fid) = compile_fib_mod_jit()?;
    let rep = check_scaling_fresh(
        "r5_memo_dp_128_to_1024_linear",
        128,
        3,
        |n| (RtContext::default(), OwnedWord::int(n as i64)),
        |(mut ctx, arg)| {
            let res = jit.call_func_owned(fid, &mut ctx, &[&arg]);
            assert!(res.is_ok(), "fib_mod failed: {res:?}");
            let v = res.ok().and_then(|w| w.as_int()).unwrap_or(0);
            assert!(v > 0);
            black_box((v, ctx, arg))
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )
}

#[test]
fn r5_memo_cache_hit_o1_zero_alloc_pmu_scaling() -> BenchRes {
    let (jit, fid) = compile_fib_mod_jit()?;
    // Pre-warm two persistent arenas with 129 vs 1,025 cached entries completely outside measurement.
    let build_warm = |n: usize| -> Result<(RtContext, Vec<OwnedWord>), Box<dyn Error>> {
        let mut ctx = RtContext::default();
        ctx.memo.enter_scope();
        let top = OwnedWord::int(n as i64);
        let res = jit.call_func_owned(fid, &mut ctx, &[&top])?;
        ctx.heap.release(res)?;
        let probes: Vec<OwnedWord> = (1..=64i64).map(OwnedWord::int).collect();
        Ok((ctx, probes))
    };
    let (mut small_ctx, small_probes) = build_warm(128)?;
    let (mut large_ctx, large_probes) = build_warm(1024)?;

    let rep = check_scaling(
        "r5_memo_cache_hit_o1_zero_alloc",
        128,
        5,
        |n| n == 1024,
        |&is_large| {
            let (ctx, probes) = if is_large {
                (&mut large_ctx, &large_probes)
            } else {
                (&mut small_ctx, &small_probes)
            };
            let mut acc = 0i64;
            for arg in probes {
                if let Ok(w) = jit.call_func_owned(fid, ctx, &[arg]) {
                    acc = acc.wrapping_add(w.as_int().unwrap_or(0));
                }
            }
            black_box(acc)
        },
    )?;
    let _ = small_ctx.memo.exit_scope(&mut small_ctx.heap)?;
    let _ = large_ctx.memo.exit_scope(&mut large_ctx.heap)?;
    assert_eq!(small_ctx.heap.live_objects(), 0);
    assert_eq!(large_ctx.heap.live_objects(), 0);

    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

fn build_disjoint_unit_chains(total_units: usize, chain_len: usize) -> Vec<IncrementalUnitInput> {
    let mut units = Vec::with_capacity(total_units);
    let chains = total_units / chain_len;
    for c in 0..chains {
        for j in 0..chain_len {
            let name = format!("c{c}.u{j}");
            let deps = if j == 0 {
                Vec::new()
            } else {
                vec![format!("c{c}.u{}", j - 1)]
            };
            units.push(IncrementalUnitInput {
                name,
                source: format!("f_{c}_{j}(x: int) -> int = x + {};\n", c + j + 1),
                deps,
            });
        }
    }
    units
}

#[test]
fn r5_dirty_cone_session_fixed_leaf_edit_8x_repo_pmu_scaling() -> BenchRes {
    let rep = check_scaling_fresh(
        "r5_dirty_cone_fixed_leaf_edit_8x_repo",
        64,
        3,
        |total| {
            let units = build_disjoint_unit_chains(total, 4);
            let sess =
                IncrementalWorkspaceSession::from_units(units, IncrementalSessionConfig::default())
                    .ok()
                    .map(|(s, _)| s);
            let edits: Vec<String> = (1..=8)
                .map(|step| format!("f_0_0(x: int) -> int = x + {};\n", 100 + step))
                .collect();
            (sess, edits)
        },
        |(mut sess, edits)| {
            let mut evals = 0usize;
            if let Some(s) = sess.as_mut() {
                for src in &edits {
                    if let Ok(sum) = s.apply_edits(&[("c0.u0", src.as_str())]) {
                        evals += sum.evaluated_units.len();
                    }
                }
            }
            assert_eq!(evals, 32, "8 waves * 4-unit fixed dirty cone == 32 evals");
            black_box((evals, sess, edits))
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: OLOG_WORK_CAP,
        },
        BytesExpectation::MustAllocate,
        OLOG_WORK_CAP,
        OLOG_WORK_CAP,
    )
}

#[test]
fn r5_dirty_cone_session_early_cutoff_8x_fanout_pmu_scaling() -> BenchRes {
    let rep = check_scaling_fresh(
        "r5_dirty_cone_early_cutoff_8x_fanout",
        32,
        3,
        |fanout| {
            let mut units = Vec::with_capacity(fanout + 1);
            units.push(IncrementalUnitInput {
                name: "root".to_owned(),
                source: "root_fn(x: int) -> int = x + 1;\n".to_owned(),
                deps: vec![],
            });
            for i in 0..fanout {
                units.push(IncrementalUnitInput {
                    name: format!("leaf_{i}"),
                    source: format!("leaf_{i}(x: int) -> int = x + {i};\n"),
                    deps: vec!["root".to_owned()],
                });
            }
            let sess =
                IncrementalWorkspaceSession::from_units(units, IncrementalSessionConfig::default())
                    .ok()
                    .map(|(s, _)| s);
            let edits: Vec<String> = (1..=8)
                .map(|step| format!("// comment {step}\nroot_fn(x: int) -> int = x + 1;\n"))
                .collect();
            (sess, edits)
        },
        |(mut sess, edits)| {
            let mut cutoffs = 0usize;
            if let Some(s) = sess.as_mut() {
                for src in &edits {
                    if let Ok(sum) = s.apply_edits(&[("root", src.as_str())]) {
                        assert_eq!(sum.evaluated_units.len(), 1);
                        cutoffs += sum.cutoff_units.len();
                    }
                }
            }
            assert_eq!(cutoffs, 8);
            black_box((cutoffs, sess, edits))
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: OLOG_WORK_CAP,
        },
        BytesExpectation::MustAllocate,
        OLOG_WORK_CAP,
        OLOG_WORK_CAP,
    )
}

#[test]
fn r5_memo_dirty_scaling_negative_controls_3_of_3() -> BenchRes {
    let quad = check_scaling(
        "r5_memo_dirty_neg_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x5a5a);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail with WorkLimitExceeded, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "r5_memo_dirty_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "r5_memo_dirty_neg_linear_under_sublinear",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n as u64 {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i) ^ 0x9e37_79b9_7f4a_7c15);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
