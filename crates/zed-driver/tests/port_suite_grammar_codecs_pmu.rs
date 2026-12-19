//! Pure-Zed Grammar & Codec Test Port: 4-Way Differential Parity, Stripped `< 1 MB` AOT ELF Audit,
//! Poisoned-Heap Zero-Leak Verification (`ZED_RT_ASSERT_UNIQUE=1`), and Core-0 Hardware-PMU
//! `1x -> 8x` Scaling + Fail-Closed Negative Controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, build_aot, compile_source_with_mode, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_CASES: &[(&str, &str)] = &[
    ("t01_binary_endian_widths_test.zed", "int:4"),
    ("t02_bitfield_tcp_ip_test.zed", "int:3"),
    ("t03_length_prefix_tagged_test.zed", "int:3"),
    ("t04_text_grammar_http_test.zed", "int:3"),
    ("t05_json_csv_text_codecs_test.zed", "int:3"),
    ("t06_protobuf_wire_test.zed", "int:2"),
    ("t07_archive_codecs_test.zed", "int:3"),
    ("t08_pmu_codec_workloads_test.zed", "int:1"),
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_port_grammar_codecs_{tag}_{}_{seq}",
            std::process::id()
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

fn suite_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/tests/port_rust_suites/grammar_codecs")
}

fn compile_unit(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "[{name}] compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
    }
    Ok(unit)
}

fn verify_poisoned_heap_zero_leaks(
    tag: &str,
    unit: &CompiledUnit,
    expected_canonical: &str,
) -> TestRes {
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
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let out = jit.call_entry_owned(&mut rt)?;
    let canonical = {
        let wref = out.as_ref(&rt.heap)?;
        format_word_canonical(&rt, wref)
    };
    rt.heap.release(out)?;
    if canonical != expected_canonical {
        return Err(format!(
            "[{tag}] poisoned-heap JIT mismatch: got {canonical}, want {expected_canonical}"
        )
        .into());
    }
    if rt.heap.unique_poison_trips() != 0 {
        return Err(format!(
            "[{tag}] ZED_RT_ASSERT_UNIQUE poison tripped {} times",
            rt.heap.unique_poison_trips()
        )
        .into());
    }
    if rt.heap.live_objects() != 0 {
        return Err(format!(
            "[{tag}] heap leak: live_objects() == {}",
            rt.heap.live_objects()
        )
        .into());
    }
    Ok(())
}

fn audit_stripped_elf(tag: &str, unit: &CompiledUnit) -> Result<u64, Box<dyn Error>> {
    let guard = TempDirGuard::new(tag)?;
    let elf_path = guard.0.join(tag);
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    build_cfg.opt_level = OptLevel::Speed;
    build_cfg.enable_proof_opts = true;
    let _ = build_aot(unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    if audit.total_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!("[{tag}] stripped ELF {} B >= 1 MB", audit.total_bytes).into());
    }
    if audit.debug_bytes != 0 {
        return Err(format!("[{tag}] stripped ELF debug_bytes == {}", audit.debug_bytes).into());
    }
    if !extract_elf_rpaths(&elf_bytes)?.is_empty() {
        return Err(format!("[{tag}] stripped ELF retained RPATH").into());
    }
    Ok(audit.total_bytes)
}

fn verify_suite_file_4way(file_name: &str, expected: &str) -> Result<u64, Box<dyn Error>> {
    let path = suite_dir().join(file_name);
    let src = fs::read_to_string(&path)?;
    let mut unit = compile_unit(file_name, &src)?;
    let oracle_cfg = OracleConfig {
        middle_end: MiddleEndLevel::Release,
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential(file_name, &mut unit, &oracle_cfg)?;
    if rep.max_check_executions > 1 {
        return Err(format!(
            "[{file_name}] duplicate check executions: {}",
            rep.max_check_executions
        )
        .into());
    }
    if rep.kernel_canonical != expected
        || rep.jit_pre_pe_canonical != expected
        || rep.jit_post_pe_canonical != expected
        || rep.aot_canonical != expected
    {
        return Err(format!(
            "[{file_name}] 4-way mismatch: want={expected} kernel={} pre={} post={} aot={}",
            rep.kernel_canonical,
            rep.jit_pre_pe_canonical,
            rep.jit_post_pe_canonical,
            rep.aot_canonical
        )
        .into());
    }
    if rep.aot_size_bytes >= MAX_STANDALONE_AOT_BYTES {
        return Err(format!(
            "[{file_name}] AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
            rep.aot_size_bytes
        )
        .into());
    }
    verify_poisoned_heap_zero_leaks(file_name, &unit, expected)?;
    let stem = file_name.trim_end_matches(".zed");
    audit_stripped_elf(stem, &unit)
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

fn call_int_fn(jit: &JitModule, func: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    match jit.call_func_owned(func, ctx, args) {
        Ok(w) => {
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            v
        }
        Err(_) => -1,
    }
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
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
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

fn bench_linear_int_kernel(
    name: &str,
    jit: &JitModule,
    func: FuncId,
    ctx: &mut RtContext,
    small_n: usize,
    max_ratio: f64,
) -> Result<ScalingReport, Box<dyn Error>> {
    let arg_s = OwnedWord::int(small_n as i64);
    let arg_l = OwnedWord::int((small_n * 8) as i64);
    let report = check_scaling_allocating(
        name,
        small_n,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_n { &arg_s } else { &arg_l };
            black_box(call_int_fn(jit, func, ctx, &[arg]))
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    log_and_assert_linear(
        &report,
        BytesExpectation::MustAllocate,
        max_ratio,
        max_ratio,
    )?;
    Ok(report)
}

fn run_linear_pmu_kernels(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    ctx: &mut RtContext,
) -> Result<(ScalingReport, ScalingReport), Box<dyn Error>> {
    let f_gram = lookup_fn(jit, interner, "bench_small_grammar_14b")?;
    let f_bit = lookup_fn(jit, interner, "bench_small_bitfield_4b")?;
    let f_seed = lookup_fn(jit, interner, "make_small_seed14")?;
    let f_sb = lookup_fn(jit, interner, "bench_small_bytes_slice_14b")?;
    let f_heap = lookup_fn(jit, interner, "bench_heap_codec_linear")?;

    let small_n = 512usize;
    let warm = jit.call_func_owned(f_gram, ctx, &[&OwnedWord::int(small_n as i64)])?;
    ctx.heap.release(warm)?;

    bench_linear_int_kernel(
        "port_grammar_14b_roundtrip",
        jit,
        f_gram,
        ctx,
        small_n,
        PREFERRED_RATIO,
    )?;
    bench_linear_int_kernel(
        "port_bitfield_4b_roundtrip",
        jit,
        f_bit,
        ctx,
        small_n,
        PREFERRED_RATIO,
    )?;

    let seed14 = jit.call_func_owned(f_seed, ctx, &[])?;
    assert!(
        seed14.is_small_bytes(),
        "14 B seed must be inline SmallBytes"
    );
    let arg_s = OwnedWord::int(small_n as i64);
    let arg_l = OwnedWord::int((small_n * 8) as i64);
    let r_sb = check_scaling(
        "port_smallbytes_14b_slice_zero_alloc",
        small_n,
        5,
        |n| n,
        |&n| {
            let arg = if n == small_n { &arg_s } else { &arg_l };
            black_box(call_int_fn(jit, f_sb, ctx, &[&seed14, arg]))
        },
    )?;
    ctx.heap.release(seed14)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    log_and_assert_linear(
        &r_sb,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let r_heap = bench_linear_int_kernel(
        "port_heap_rope_utf8_linear",
        jit,
        f_heap,
        ctx,
        256,
        HARD_LIMIT_RATIO,
    )?;
    Ok((r_sb, r_heap))
}

fn run_o1_slice_kernel(
    jit: &JitModule,
    interner: &zed_intern::Interner,
    ctx: &mut RtContext,
) -> TestRes {
    let f_mk = lookup_fn(jit, interner, "make_heap_bytes")?;
    let f_o1 = lookup_fn(jit, interner, "bench_bytes_slice_o1")?;
    let buf_s = jit.call_func_owned(f_mk, ctx, &[&OwnedWord::int(1024)])?;
    let buf_l = jit.call_func_owned(f_mk, ctx, &[&OwnedWord::int(8192)])?;
    let r_o1 = check_scaling(
        "port_bytes_slice_o1_zero_alloc",
        1024,
        5,
        |n| n,
        |&n| {
            let buf = if n == 1024 { &buf_s } else { &buf_l };
            black_box(call_int_fn(jit, f_o1, ctx, &[buf]))
        },
    )?;
    ctx.heap.release(buf_s)?;
    ctx.heap.release(buf_l)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    eprintln!(
        "[PMU O(1)] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {}",
        r_o1.name,
        r_o1.metric,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.bytes_small,
        r_o1.bytes_large,
    );
    assert_eq!(r_o1.metric, WorkMetric::RetiredInstructions);
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        r_o1.work_ratio <= 1.5,
        "O(1) BytesSlice {:.2}x > 1.5x",
        r_o1.work_ratio
    );
    Ok(())
}

fn verify_negative_controls(r_zero: &ScalingReport, r_alloc: &ScalingReport) -> TestRes {
    let neg_quad = check_scaling(
        "port_neg_ctrl_quadratic",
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
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {neg_quad:?}"
    );
    assert!(r_alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_zero.assert_bytes(BytesExpectation::MustAllocate).is_err());
    assert!(
        r_zero.work_ratio > 1.5,
        "linear workload unexpectedly <= 1.5x"
    );
    assert!(
        compile_unit(
            "neg_ctrl_bad_codec.zed",
            r#"main() -> int = bin_u8().encode("bad");"#
        )
        .is_err()
    );
    eprintln!("[port-grammar-codecs-neg-ctrl] 5/5 fail-closed negative controls verified PASS");
    Ok(())
}

#[test]
fn port_grammar_codecs_all_8_files_4way_parity_and_elf_audit() -> TestRes {
    let mut max_elf = 0u64;
    for &(file_name, expected) in SUITE_CASES {
        let elf_bytes = verify_suite_file_4way(file_name, expected)?;
        if elf_bytes > max_elf {
            max_elf = elf_bytes;
        }
        eprintln!(
            "[port-grammar-codecs 4way] {file_name}: PASS (out={expected}, stripped_elf={elf_bytes} B < 1 MB, live=0)"
        );
    }
    eprintln!(
        "[port-grammar-codecs 4way] ALL {}/{} PASS | max_stripped_elf={max_elf} B (< {MAX_STANDALONE_AOT_BYTES} B)",
        SUITE_CASES.len(),
        SUITE_CASES.len()
    );
    Ok(())
}

#[test]
fn port_grammar_codecs_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let path = suite_dir().join("t08_pmu_codec_workloads_test.zed");
    let src = fs::read_to_string(&path)?;
    let unit = compile_unit("t08_pmu_codec_workloads_test.zed", &src)?;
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
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    ctx.heap.set_assert_unique_poison(true);
    let (r_zero, r_alloc) = run_linear_pmu_kernels(&jit, &unit.interner, &mut ctx)?;
    run_o1_slice_kernel(&jit, &unit.interner, &mut ctx)?;
    verify_negative_controls(&r_zero, &r_alloc)
}
