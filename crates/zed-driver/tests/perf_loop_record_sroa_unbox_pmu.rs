//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler dynamic
//! symbols, `debug_bytes == 0`, `live_objects() == 0` under
//! `ZED_RT_ASSERT_UNIQUE=1`) and Core-0 Hardware-PMU `1x -> 8x` scaling
//! (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls for `Theta` loop
//! record SROA and interprocedural record SROA unboxing.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_loop_sroa_unbox_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[loop_sroa_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn compile_jit(
    name: &str,
    src: &str,
    entry: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit.interner.get(entry).ok_or("missing entry symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fn_sym))
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[loop_sroa_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

const PHYSICS_BODY_SRC: &str = r#"
local step_body(
  b: {
    pos: { x: f64, y: f64, z: f64 },
    vel: { x: f64, y: f64, z: f64 },
    inv_mass: f64,
    active: bool,
    ticks: int,
  },
  dt: f64,
) -> {
  pos: { x: f64, y: f64, z: f64 },
  vel: { x: f64, y: f64, z: f64 },
  inv_mass: f64,
  active: bool,
  ticks: int,
} {
  np = {
    .x = b.pos.x + b.vel.x * dt;
    .y = b.pos.y + b.vel.y * dt;
    .z = b.pos.z + b.vel.z * dt;
  };
  nv = {
    .x = b.vel.x;
    .y = b.vel.y - 9.81 * b.inv_mass * dt;
    .z = b.vel.z;
  };
  { .pos = np; .vel = nv; .inv_mass = b.inv_mass; .active = b.active; .ticks = b.ticks + 1; }
}

bench_body(n: int) -> int {
  init = {
    .pos = { .x = 0.0; .y = 100.0; .z = 0.0; };
    .vel = { .x = 1.5; .y = 0.0; .z = -0.5; };
    .inv_mass = 0.5;
    .active = true;
    .ticks = 0;
  };
  fin = loop i {
    initial .b = init;
    while i < n;
    b' = if (i mod 2) == 0 { step_body(b, 0.01) } else { b };
  }.b;
  fin.ticks
}

main() -> int = bench_body(16);
"#;

const DECODER_CURSOR_SRC: &str = r#"
local advance_cursor(
  c: { pos: int, bits: int, crc: f64, active: bool },
  v: int,
) -> { pos: int, bits: int, crc: f64, active: bool } {
  { .pos = c.pos + 1; .bits = c.bits + v; .crc = c.crc + 0.25; .active = c.active; }
}

bench_cursor(n: int) -> int {
  c0 = { .pos = 0; .bits = 0; .crc = 0.0; .active = true; };
  fin = loop i {
    initial .c = c0;
    while i < n;
    c' = if (i mod 3) == 0 { advance_cursor(c, i mod 7) } else { c };
  }.c;
  fin.pos + fin.bits
}

main() -> int = bench_cursor(18);
"#;

const ESCAPED_RECORD_SRC: &str = r#"
bench_escape(n: int) -> int {
  xs = loop i {
    initial .arr: [{ a: int, b: int }] = [];
    while i < n;
    arr' = arr.push({ .a = i; .b = i * 2; });
  }.arr;
  loop i {
    initial .acc = 0;
    while i < xs.len;
    p = xs[i] else #outOfBounds -> { .a = 0; .b = 0; };
    acc' = acc + p.a + p.b;
  }.acc
}

main() -> int = bench_escape(8);
"#;

#[test]
fn loop_record_sroa_4way_parity_and_stripped_elf() -> TestRes {
    audit_4way_and_stripped_elf("sroa_physics_body", PHYSICS_BODY_SRC, "int:8")?;
    audit_4way_and_stripped_elf("sroa_decoder_cursor", DECODER_CURSOR_SRC, "int:23")?;
    audit_4way_and_stripped_elf("sroa_escaped_record", ESCAPED_RECORD_SRC, "int:84")?;
    Ok(())
}

#[test]
fn loop_record_sroa_core0_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Nested 2-level Body { pos: Vec3, vel: Vec3, inv_mass, active, ticks }: ExpectZero.
    let (body_jit, body_sym) = compile_jit("pmu_body", PHYSICS_BODY_SRC, "bench_body")?;
    let body_rep = check_scaling(
        "sroa_nested_body_gamma_1024_to_8192",
        1024,
        8192,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            if let Ok(out) = body_jit.call_by_name_owned(body_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &body_rep,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    );

    // 2. Mixed int/f64/bool DecoderCursor with Gamma + helper: ExpectZero.
    let (cur_jit, cur_sym) = compile_jit("pmu_cursor", DECODER_CURSOR_SRC, "bench_cursor")?;
    let cur_rep = check_scaling(
        "sroa_decoder_cursor_gamma_1024_to_8192",
        1024,
        8192,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            if let Ok(out) = cur_jit.call_by_name_owned(cur_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(&cur_rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);

    // 3. Escaped record soundness path: MustAllocate linear 1024 -> 8192 (above FlatSlab 64-slot pool).
    let (esc_jit, esc_sym) = compile_jit("pmu_escape", ESCAPED_RECORD_SRC, "bench_escape")?;
    let esc_rep = check_scaling_allocating(
        "sroa_escaped_record_alloc_1024_to_8192",
        1024,
        8192,
        |n| {
            (
                RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                OwnedWord::int(n as i64),
            )
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            if let Ok(out) = esc_jit.call_by_name_owned(esc_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &esc_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    // 4. All 3 fail-closed negative controls (LCG in neg_sub prevents LLVM O(1) folding).
    let quad = check_scaling(
        "sroa_neg_quadratic_trap",
        32,
        256,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling_allocating(
        "sroa_neg_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = check_scaling(
        "sroa_neg_missing_alloc_lcg",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&black_box(s));
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
