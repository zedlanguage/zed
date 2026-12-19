//! UMP-8 `zed/lib/{net,formats}/` `1 B/byte` `Bytes`/`SmallBytes` (`O(1)` slicing), single-pass
//! reverse-buffer `RevBytesWriter` (`0 memmove`, strictly `O(N)`), and grouped constant-map /
//! `K <-> V` BiMap sweep:
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, `0` RPATHs, `0` `COMPILER_SYMBOL_DENYLIST` symbols, `live_objects() == 0`)
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`RetiredInstructions` + heap bytes) comparing
//!   `1 B/byte` `Bytes`/`RevBytesWriter` against legacy `8 B/byte` `[int]` loops
//! - All 3 fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `WorkBelowMinimum`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_ump8_net_revwriter_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct RtFixture {
    n_word: OwnedWord,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n_word: OwnedWord::int(i64::try_from(n).unwrap_or(i64::MAX)),
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

fn repo_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..");
    Ok(fs::read_to_string(root.join(rel))?)
}

fn assert_4way_and_elf(tag: &str, rel_path: &str, expected: &str) -> TestRes {
    let src = repo_file(rel_path)?;
    let rep = verify_differential_with_mode(tag, &src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "{tag}: pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode(rel_path, &src, cfg, DotAssign)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(format!("{tag}_aot"));
    let built = build_aot(&unit, &BuildConfig::new(&exe_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(summary.debug_bytes, 0, "{tag}: non-zero debug_bytes");
    eprintln!(
        "[4way+elf] {tag}: canonical={} size={} B debug_bytes=0",
        rep.aot_canonical, summary.total_bytes
    );
    Ok(())
}

fn compile_jit_fn(rel_path: &str, fn_name: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let src = repo_file(rel_path)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source_with_mode(rel_path, &src, cfg, DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}` in `{rel_path}`"))?;
    let fid = jit
        .func_by_name(sym)
        .ok_or_else(|| format!("compiled module missing `{fn_name}`"))?;
    Ok((jit, fid))
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[ump8-net-pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(
            rep.metric,
            WorkMetric::RetiredInstructions,
            "{}: must measure hardware PMU RetiredInstructions",
            rep.name
        );
    }
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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

#[test]
fn ump8_net_formats_4way_parity_and_stripped_elf() -> TestRes {
    assert_4way_and_elf(
        "net_rev_bytes_writer",
        "zed/lib/net/rev_bytes_writer.zed",
        "int:42",
    )?;
    assert_4way_and_elf("net_protobuf", "zed/lib/net/protobuf.zed", "int:11")?;
    assert_4way_and_elf(
        "formats_protobuf_wire",
        "zed/lib/formats/protobuf_wire.zed",
        "int:42",
    )?;
    assert_4way_and_elf(
        "formats_protobuf_bytes",
        "zed/lib/formats/protobuf_bytes.zed",
        "int:42",
    )?;
    Ok(())
}

#[test]
fn ump8_net_rev_bytes_writer_core0_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Zero-alloc inline `SmallBytes` RevBytesWriter header encoding (ExpectZero).
    let (jit_rev, fid_small) = compile_jit_fn(
        "zed/lib/net/rev_bytes_writer.zed",
        "rev_bench_small_zero_alloc",
    )?;
    let r_small = check_scaling(
        "rev_bytes_writer_small_zero_alloc",
        512,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let Ok(out) = jit_rev.call_func_owned(fid_small, &mut ctx, &[&fx.n_word]) else {
                return 0;
            };
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_pmu_report(
        &r_small,
        BytesExpectation::ExpectZero,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 2. Single-pass reverse-buffer `RevBytesWriter` nested LEN encoding (MustAllocate, 0 memmove).
    let (jit_rev_lin, fid_lin) = compile_jit_fn(
        "zed/lib/net/rev_bytes_writer.zed",
        "rev_bench_nested_len_linear",
    )?;
    let r_rev_lin = check_scaling_fresh(
        "rev_bytes_writer_nested_len_linear",
        128,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let Ok(out) = jit_rev_lin.call_func_owned(fid_lin, &mut ctx, &[&fx.n_word]) else {
                return 0;
            };
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        },
    )?;
    assert_pmu_report(
        &r_rev_lin,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 3. Before (`8 B/byte` `[int]` `protobuf_wire`) vs After (`1 B/byte` `Bytes` `protobuf_bytes`).
    let (jit_old, fid_old) = compile_jit_fn(
        "zed/lib/formats/protobuf_wire.zed",
        "pbw_bench_roundtrip_linear",
    )?;
    let (jit_new, fid_new) = compile_jit_fn(
        "zed/lib/formats/protobuf_bytes.zed",
        "pbwb_bench_decode_linear",
    )?;
    let r_old = check_scaling_fresh(
        "legacy_int_protobuf_wire_roundtrip",
        128,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let Ok(out) = jit_old.call_func_owned(fid_old, &mut ctx, &[&fx.n_word]) else {
                return 0;
            };
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        },
    )?;
    let r_new = check_scaling_fresh(
        "bytes_protobuf_bytes_decode_linear",
        128,
        5,
        RtFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let Ok(out) = jit_new.call_func_owned(fid_new, &mut ctx, &[&fx.n_word]) else {
                return 0;
            };
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        },
    )?;
    assert_pmu_report(
        &r_new,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;
    let work_speedup = r_old.work_large as f64 / r_new.work_large.max(1) as f64;
    let heap_reduction = r_old.bytes_large as f64 / r_new.bytes_large.max(1) as f64;
    eprintln!(
        "[ump8-before-after] legacy_int work={} bytes={} vs bytes work={} bytes={} \
         (speedup={work_speedup:.2}x heap_reduction={heap_reduction:.2}x)",
        r_old.work_large, r_old.bytes_large, r_new.work_large, r_new.bytes_large
    );

    // 4. Negative control #1: synthetic O(n^2) workload MUST fail closed with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "ump8_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {neg_quad:?}"
    );

    // 5. Negative control #2: unexpected heap allocation MUST fail closed with UnexpectedAllocation.
    let neg_alloc_rep = check_scaling(
        "ump8_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation on allocating workload"
    );

    // 6. Negative control #3: O(1) LCG work MUST fail closed on Linear(min_ratio=4.0).
    let neg_sub_rep = check_scaling(
        "ump8_neg_ctrl_sublinear_lcg",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = (n as u64) | 1;
            for i in 0..64usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        matches!(
            neg_sub_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
            Err(BenchError::WorkBelowMinimum { .. })
        ),
        "expected WorkBelowMinimum on constant-work LCG negative control"
    );
    Ok(())
}
