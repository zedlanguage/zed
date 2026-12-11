//! Pinned hardware-PMU `1x -> 8x` scaling verification for
//! `zed/bootstrap/equiv_scale_bench.zed`.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_equiv_scale_bench_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn compile_zed_jit_named(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let mut unit =
        compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "bench compile error for {tag}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let mut fids = Vec::with_capacity(names.len());
    for &nm in names {
        let sym = unit
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing symbol `{nm}`"))?;
        let fid = residual_mod
            .funcs
            .iter_enumerated()
            .find_map(|(id, f)| (f.name == sym).then_some(id))
            .ok_or_else(|| format!("missing residual func `{nm}`"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok((jit, fids))
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    eprintln!(
        "[r8_equiv_scale_bench_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

struct PreparedHeapWord {
    ctx: RtContext,
    word: OwnedWord,
    n: i64,
}

impl Drop for PreparedHeapWord {
    fn drop(&mut self) {
        let owned = std::mem::replace(&mut self.word, OwnedWord::int(0));
        let _ = self.ctx.heap.release(owned);
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

const BENCH_DRIVER_WRAPPER: &str = "main() -> int = 0;\n";

fn bench_linear_equiv_and_scale(jit: &JitModule, f_build_in: FuncId, f_linear: FuncId) -> BenchRes {
    let make_in = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let n_arg = OwnedWord::int(n as i64);
        let word = jit.call_func_owned(f_build_in, &mut ctx, &[&n_arg])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            n: n as i64,
        })
    };
    let mut small = make_in(64)?;
    let mut large = make_in(512)?;
    let rep = check_scaling(
        "r8_esb_equiv_and_scale_linear_64_to_512",
        64,
        3,
        |n| n == 512,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let before = st.ctx.heap.live_objects();
            let res = jit.call_func_owned(f_linear, &mut st.ctx, &[&st.word]);
            assert!(
                res.is_ok(),
                "esb_bench_equiv_and_scale_linear failed: {res:?}"
            );
            let mut out_val = -1i64;
            if let Ok(w) = res {
                assert_eq!(w.as_int(), Some(st.n));
                out_val = w.as_int().unwrap_or(-1);
            }
            assert_eq!(st.ctx.heap.live_objects(), before);
            black_box(out_val)
        },
    )?;
    drop(small);
    drop(large);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

fn bench_o1_slot_probe(
    jit: &JitModule,
    f_build: FuncId,
    f_o1: FuncId,
    f_neg_scan: FuncId,
) -> BenchRes {
    let make_tbl = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let n_arg = OwnedWord::int(n as i64);
        let word = jit.call_func_owned(f_build, &mut ctx, &[&n_arg])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            n: n as i64,
        })
    };
    let mut small = make_tbl(512)?;
    let mut large = make_tbl(4096)?;

    let rep = check_scaling(
        "r8_esb_o1_slot_probe_512_to_4096",
        512,
        3,
        |n| n == 4096,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let mut ok_cnt = 0i64;
            for step in 0..64i64 {
                let idx = OwnedWord::int((st.n - 1 - step * 7).rem_euclid(st.n));
                let res = jit.call_func_owned(f_o1, &mut st.ctx, &[&st.word, &idx]);
                assert!(res.is_ok(), "esb_o1_check_slot failed: {res:?}");
                if let Ok(w) = res {
                    assert_eq!(w.as_int(), Some(0));
                    ok_cnt += 1;
                }
            }
            assert_eq!(ok_cnt, 64);
            black_box(ok_cnt)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    )?;

    // Pure-Zed negative control: O(N) linear scan MUST fail Sublinear { max_ratio: 1.5 }!
    let neg_lin = check_scaling(
        "r8_esb_neg_pure_zed_linear_scan",
        512,
        3,
        |n| n == 4096,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let res = jit.call_func_owned(f_neg_scan, &mut st.ctx, &[&st.word]);
            assert!(res.is_ok(), "esb_bench_linear_scan_neg failed: {res:?}");
            let mut val = -1i64;
            if let Ok(w) = res {
                assert_eq!(w.as_int(), Some(st.n));
                val = w.as_int().unwrap_or(-1);
            }
            black_box(val)
        },
    )?;
    match neg_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }) {
        Err(BenchError::SublinearLimitExceeded { work_ratio, .. }) => {
            eprintln!(
                "[r8_equiv_scale_bench_scaling] pure-Zed Sublinear negative control rejected at {work_ratio:.2}x"
            );
            assert!(work_ratio > 5.0);
        }
        other => return Err(format!("expected SublinearLimitExceeded, got {other:?}").into()),
    }

    drop(small);
    drop(large);
    Ok(())
}

fn run_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_esb_neg_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add((x ^ y).wrapping_mul(7));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "[r8_equiv_scale_bench_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "r8_esb_neg_alloc_zero",
        32,
        2,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!(
                "[r8_equiv_scale_bench_scaling] ExpectZero negative control rejected cleanly"
            );
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn r8_equiv_scale_bench_hardware_pmu_scaling_and_negative_controls() -> BenchRes {
    let esb_src = read_rel("zed/bootstrap/equiv_scale_bench.zed")?;
    let full_src = format!("{esb_src}\n{BENCH_DRIVER_WRAPPER}");
    let (jit, fids) = compile_zed_jit_named(
        "r8_esb_scaling",
        &full_src,
        &[
            "esb_build_equiv_input",
            "esb_bench_equiv_and_scale_linear",
            "esb_build_equiv_table",
            "esb_o1_check_slot",
            "esb_bench_linear_scan_neg",
        ],
    )?;
    bench_linear_equiv_and_scale(&jit, fids[0], fids[1])?;
    bench_o1_slot_probe(&jit, fids[2], fids[3], fids[4])?;
    run_negative_controls()
}
