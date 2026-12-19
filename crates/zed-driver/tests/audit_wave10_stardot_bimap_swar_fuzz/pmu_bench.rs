//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks (`RetiredInstructions` +
//! `CountingAllocator` bytes, `ExpectZero` + `MustAllocate`, `O(1)` & `O(n)`) plus
//! fail-closed negative controls proving every check can fail.

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, PREFERRED_RATIO, ScalingReport, WorkExpectation, WorkMetric,
    black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_rt::abi_dbsp_ops::{FILTER_VAL_GT, MAP_ADD_VAL};
use zed_rt::codec_archive::{ArchiveLimits, crc32_ieee, gzip_decode, gzip_encode};
use zed_rt::codec_text::{CsvConfig, decode_csv};
use zed_rt::dbsp::{DbspPlanBuilder, DbspPlanHandle, JoinColumn, JoinProjection, PlanOp};
use zed_rt::zset::{ZBatch, ZEntry};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

use super::harness::TestRes;

const SRC_PMU_STARDOT: &str = r#"
struct Counter { n: int, step: int }

Counter.bump(d: int) -> Counter = this with { n = this.n + d };

Counter.take(d: int) -> (Counter, int) = (this with { n = this.n + d }, this.n);

bench_stardot_sroa_zero_alloc(k: int[0..=200000]) -> int {
  r = loop i {
    initial .c = Counter(n: 0, step: 3);
    initial seen = 0;
    while i < k;
    old = c*.take(c.step);
    .seen' = (seen + old) mod 1000003;
  };
  r.c.n + r.seen'
}

main() -> int = bench_stardot_sroa_zero_alloc(32);
"#;

fn compile_jit(name: &str, src: &str) -> Result<(JitModule, zed_intern::Interner), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "PMU compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, unit.interner))
}

fn lookup_fn(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    jit.func_by_name(sym)
        .ok_or_else(|| format!("missing compiled fn `{name}`").into())
}

fn log_and_assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_seeded_dbsp(rows: usize) -> Result<DbspPlanHandle, Box<dyn Error>> {
    let mut b = DbspPlanBuilder::new();
    let in_l = b.input("left")?;
    let in_r = b.input("right")?;
    let mapped = b.push(PlanOp::Map {
        src: in_l,
        tag: MAP_ADD_VAL,
        param: 5,
    })?;
    let filt = b.push(PlanOp::Filter {
        src: mapped,
        tag: FILTER_VAL_GT,
        param: 0,
    })?;
    let joined = b.push(PlanOp::Join {
        left: filt,
        right: in_r,
        proj: JoinProjection {
            key: JoinColumn::Key,
            val: JoinColumn::Left,
        },
    })?;
    let _out = b.output("joined", joined)?;
    let plan = b.build()?;
    let mut handle = plan.instantiate()?;
    let sl = ZBatch::from_unsorted((0..rows as i64).map(|i| ZEntry::new(i, i + 1, 1)))?;
    let sr = ZBatch::from_unsorted((0..rows as i64).map(|i| ZEntry::new(i, i * 2, 1)))?;
    handle.stage(&[sl, sr])?;
    let _ = handle.prepare()?;
    let _ = handle.commit()?;
    Ok(handle)
}

/// Runs Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls.
pub fn run_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. ExpectZero + Linear: `inst*.method()` loop SROA (0 B heap allocation).
    let (jit, interner) = compile_jit("wave10_pmu_stardot.zed", SRC_PMU_STARDOT)?;
    let f_stardot = lookup_fn(&jit, &interner, "bench_stardot_sroa_zero_alloc")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let base_k = 2_048usize;
    let arg_s = OwnedWord::int(base_k as i64);
    let arg_l = OwnedWord::int((base_k * 8) as i64);
    let warm = jit.call_func_owned(f_stardot, &mut ctx, &[&arg_s])?;
    ctx.heap.release(warm)?;

    let r_stardot = check_scaling(
        "wave10_stardot_sroa_zero_alloc",
        base_k,
        5,
        |n| n,
        |&n| {
            let arg = if n == base_k { &arg_s } else { &arg_l };
            let val = match jit.call_func_owned(f_stardot, &mut ctx, &[arg]) {
                Ok(w) => {
                    let v = w.as_int().unwrap_or(0);
                    let _ = ctx.heap.release(w);
                    v
                }
                Err(_) => -1,
            };
            black_box(val)
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    log_and_assert_linear(
        &r_stardot,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. ExpectZero + O(1): DBSP empty-delta noop bypass (`<= 1.5x`).
    let r_dbsp = check_scaling(
        "wave10_dbsp_empty_delta_noop_o1",
        512,
        3,
        |n| {
            let mut h = match build_seeded_dbsp(n) {
                Ok(h) => h,
                Err(e) => return Err(e.to_string()),
            };
            let empty = [ZBatch::empty(), ZBatch::empty()];
            let _ = h.stage(&empty);
            let _ = h.prepare();
            let _ = h.commit();
            Ok(RefCell::new(h))
        },
        |res| {
            let Ok(cell) = res else {
                return 0usize;
            };
            let mut h = cell.borrow_mut();
            let empty = [ZBatch::empty(), ZBatch::empty()];
            let mut acc = 0usize;
            for _ in 0..64 {
                if h.stage(black_box(&empty)).is_ok()
                    && h.prepare().is_ok()
                    && let Ok(outs) = h.commit()
                {
                    acc += outs.len();
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[PMU O(1)] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?}",
        r_dbsp.name,
        r_dbsp.metric,
        r_dbsp.work_ratio,
        r_dbsp.work_small,
        r_dbsp.work_large,
        r_dbsp.bytes_ratio,
    );
    assert_eq!(r_dbsp.metric, WorkMetric::RetiredInstructions);
    r_dbsp.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_dbsp.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. ExpectZero + Linear: CRC32 IEEE slicing-by-8 (`#129`).
    let r_crc = check_scaling(
        "wave10_swar_crc32_ieee_zero_alloc",
        4_096,
        5,
        |n| {
            (0..n)
                .map(|i| ((i * 31 + 7) & 0xFF) as u8)
                .collect::<Vec<u8>>()
        },
        |buf| black_box(crc32_ieee(black_box(buf))),
    )?;
    log_and_assert_linear(
        &r_crc,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. MustAllocate + Linear: SWAR CSV decode (`#129`).
    let csv_cfg = CsvConfig::rfc4180();
    let r_csv = check_scaling_fresh(
        "wave10_swar_csv_decode_linear",
        256,
        3,
        |rows| {
            let mut s = String::with_capacity(rows * 80);
            for i in 0..rows {
                let _ = std::fmt::Write::write_fmt(
                    &mut s,
                    format_args!("alpha_{i},plain_val_12345678,\"quoted,val\"\"ok\",end\r\n"),
                );
            }
            s
        },
        |input| {
            let mut rows = Vec::new();
            let count = decode_csv(&input, &csv_cfg, 0, None, &mut rows).unwrap_or(0);
            black_box((count, rows))
        },
    )?;
    log_and_assert_linear(
        &r_csv,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. MustAllocate + Linear: GZIP/DEFLATE roundtrip (`#129`).
    let limits = ArchiveLimits::default();
    let r_gz = check_scaling_fresh(
        "wave10_swar_gzip_roundtrip_linear",
        1_024,
        3,
        |n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(b'A' + ((i * 7 + (i >> 3)) % 26) as u8);
            }
            v
        },
        |payload| {
            let gz = gzip_encode(&payload);
            let dec = gzip_decode(&gz, &limits).unwrap_or_default();
            black_box((gz.len(), dec.len()))
        },
    )?;
    log_and_assert_linear(
        &r_gz,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 6. Fail-closed negative controls proving every check can fail.
    verify_negative_controls()?;
    Ok(())
}

fn verify_negative_controls() -> TestRes {
    // Control A: O(n^2) quadratic workload must trigger WorkLimitExceeded.
    let quad = check_scaling(
        "wave10_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail with WorkLimitExceeded, got {quad:?}"
    );

    // Control B: ExpectZero on an allocating closure must fail with UnexpectedAllocation.
    let alloc_rep = check_scaling_fresh(
        "wave10_neg_expect_zero_fails",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero must reject allocating closure"
    );

    // Control C: MustAllocate on a zero-alloc closure must fail with UnexpectedZeroBytes.
    let zero_rep = check_scaling(
        "wave10_neg_must_alloc_fails",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 0usize;
            for i in 0..n {
                s = s.wrapping_add(i);
            }
            black_box(s)
        },
    )?;
    assert!(
        matches!(
            zero_rep.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ),
        "MustAllocate must reject zero-alloc closure"
    );

    // Control D: O(1) workload checked as Linear must fail with WorkBelowMinimum.
    let o1_rep = check_scaling(
        "wave10_neg_o1_as_linear_fails",
        64,
        3,
        |n| n,
        |&n| black_box(n.wrapping_mul(3)),
    )?;
    assert!(
        matches!(
            o1_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
            Err(BenchError::WorkBelowMinimum { .. })
        ),
        "Linear check must reject O(1) workload"
    );
    eprintln!("[PMU negative controls] all 4 fail-closed controls PASS");
    Ok(())
}
