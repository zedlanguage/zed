//! Core-0 hardware-PMU `1x -> 8x` scaling, BEFORE/AFTER (`Off` vs `Release`)
//! instruction & heap reduction, 4-way `< 1 MB` stripped ELF parity, and
//! fail-closed negative controls for hot-loop `inline_small`/`inline_leaf`
//! and multi-level nested-record `loop_record_sroa`.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport, WorkMetric,
    check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, SyntaxMode,
    build_aot, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PHYSIKA_HOT_CORE: &str = r#"
local vec3_scale(x: f64, y: f64, z: f64, s: f64) -> { x: f64, y: f64, z: f64 } {
  { .x = x * s; .y = y * s; .z = z * s; }
}

local vec3_add(
  a: { x: f64, y: f64, z: f64 },
  b: { x: f64, y: f64, z: f64 },
) -> { x: f64, y: f64, z: f64 } {
  { .x = a.x + b.x; .y = a.y + b.y; .z = a.z + b.z; }
}

local body_step(
  b: { pos: { x: f64, y: f64, z: f64 }, vel: { x: f64, y: f64, z: f64 } },
  dt: f64,
) -> { pos: { x: f64, y: f64, z: f64 }, vel: { x: f64, y: f64, z: f64 } } {
  dv = vec3_scale(0.0, -9.81, 0.25, dt);
  v1 = vec3_add(b.vel, dv);
  dp = vec3_scale(v1.x, v1.y, v1.z, dt);
  p1 = vec3_add(b.pos, dp);
  { .pos = p1; .vel = v1; }
}

physika_integrate(steps: int) -> f64 {
  dt = 0.01;
  init_pos = { .x = 1.0; .y = 2.0; .z = 3.0; };
  init_vel = { .x = 0.5; .y = 1.5; .z = -0.25; };
  init_body = { .pos = init_pos; .vel = init_vel; };
  out = loop i {
    initial .body = init_body;
    while i < steps;
    body' = body_step(body, dt);
  }.body;
  out.pos.x + out.pos.y + out.pos.z + out.vel.x + out.vel.y + out.vel.z
}

main() -> f64 {
  physika_integrate(64)
}
"#;

const CODEC_CURSOR_SRC: &str = r#"
local cursor_step(c: { pos: int, acc: int }, byte_val: int) -> { pos: int, acc: int } {
  next_pos = c.pos + 1;
  next_acc = if c.acc > 1000000 { c.acc - 1000000 + byte_val + next_pos } else { c.acc + byte_val + next_pos };
  { .pos = next_pos; .acc = next_acc; }
}

codec_scan(steps: int) -> int {
  init = { .pos = 0; .acc = 7; };
  out = loop i {
    initial .cur = init;
    while i < steps;
    b = (i * 17 + 13) - (i / 16) * 251;
    cur' = cursor_step(cur, b);
  }.cur;
  out.acc + out.pos
}

main() -> int {
  codec_scan(64)
}
"#;

fn build_physika_with_cold_siblings(cold_count: usize) -> String {
    let mut s = String::with_capacity(cold_count * 120 + PHYSIKA_HOT_CORE.len());
    for k in 0..cold_count {
        s.push_str(&format!(
            "local cold_helper_{k}(a: int, b: int) -> int {{ (a + {k}) * 3 + b * 5 + 1 }}\n"
        ));
        s.push_str(&format!(
            "cold_caller_{k}(x: int) -> int {{ cold_helper_{k}(x, x + 1) + cold_helper_{k}(x + 2, x + 3) }}\n"
        ));
    }
    s.push_str(PHYSIKA_HOT_CORE);
    s
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_{tag}_{}_{seq}.elf", std::process::id()))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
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
    assert_eq!(
        zed_codegen::ffi_call::extract_elf_rpaths(&bytes),
        Ok(Vec::new())
    );
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[hot_sroa_4way] {name}: 4-way={}, stripped_elf={} B (< 1 MB), live_objects=0",
        report.kernel_canonical,
        bytes.len()
    );
    Ok(())
}

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: n as i64,
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

fn compile_jit_with_level(
    name: &str,
    src: &str,
    fn_name: &str,
    level: MiddleEndLevel,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: level,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode(name, src, cfg, SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "{name}: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym = unit.interner.get(fn_name).ok_or("missing fn symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, sym))
}

fn run_jit_scaling(
    bench_name: &str,
    jit: &JitModule,
    sym: zed_intern::SymId,
    small: usize,
    large: usize,
) -> Result<ScalingReport, Box<dyn Error>> {
    let rep = check_scaling(bench_name, small, large, RtFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let arg = OwnedWord::int(fx.n);
        if let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&arg]) {
            let val = out
                .as_int()
                .map_or_else(|| out.as_f64().unwrap_or(0.0).to_bits(), |v| v as u64);
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val);
        } else {
            assert!(ctx.heap.live_objects() == u64::MAX, "jit call failed");
        }
    })?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[hot_sroa_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(rep)
}

#[test]
fn hot_inline_nested_sroa_4way_parity_and_stripped_aot_elf() -> TestRes {
    let physika_src = build_physika_with_cold_siblings(84);
    audit_4way_and_stripped_elf("physika_body_vec3_84_cold", &physika_src)?;
    audit_4way_and_stripped_elf("codec_cursor_state", CODEC_CURSOR_SRC)?;
    Ok(())
}

#[test]
fn pmu_physika_and_codec_zero_alloc_and_before_after_speedup() -> TestRes {
    let physika_src = build_physika_with_cold_siblings(84);

    let (jit_phys_off, sym_phys_off) = compile_jit_with_level(
        "physika_off",
        &physika_src,
        "physika_integrate",
        MiddleEndLevel::Off,
    )?;
    let (jit_phys_rel, sym_phys_rel) = compile_jit_with_level(
        "physika_rel",
        &physika_src,
        "physika_integrate",
        MiddleEndLevel::Release,
    )?;
    let rep_phys_off = run_jit_scaling(
        "physika_body_vec3_opt_off_1000_to_8000",
        &jit_phys_off,
        sym_phys_off,
        1_000,
        8_000,
    )?;
    let rep_phys_rel = run_jit_scaling(
        "physika_body_vec3_release_1000_to_8000",
        &jit_phys_rel,
        sym_phys_rel,
        1_000,
        8_000,
    )?;
    assert!(rep_phys_rel.work_ratio <= HARD_LIMIT_RATIO);
    rep_phys_rel.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_phys_rel.work_large < rep_phys_off.work_large,
        "expected Release retired insns ({}) < Off ({})",
        rep_phys_rel.work_large,
        rep_phys_off.work_large
    );
    let phys_speedup = rep_phys_off.work_large as f64 / rep_phys_rel.work_large.max(1) as f64;
    eprintln!(
        "[hot_sroa_delta] physika_body_vec3 (n=8000): Off={} insns ({} B) -> Release={} insns ({} B), {:.2}x fewer retired insns",
        rep_phys_off.work_large,
        rep_phys_off.bytes_large,
        rep_phys_rel.work_large,
        rep_phys_rel.bytes_large,
        phys_speedup
    );

    let (jit_cod_off, sym_cod_off) = compile_jit_with_level(
        "codec_off",
        CODEC_CURSOR_SRC,
        "codec_scan",
        MiddleEndLevel::Off,
    )?;
    let (jit_cod_rel, sym_cod_rel) = compile_jit_with_level(
        "codec_rel",
        CODEC_CURSOR_SRC,
        "codec_scan",
        MiddleEndLevel::Release,
    )?;
    let rep_cod_off = run_jit_scaling(
        "codec_cursor_opt_off_1000_to_8000",
        &jit_cod_off,
        sym_cod_off,
        1_000,
        8_000,
    )?;
    let rep_cod_rel = run_jit_scaling(
        "codec_cursor_release_1000_to_8000",
        &jit_cod_rel,
        sym_cod_rel,
        1_000,
        8_000,
    )?;
    assert!(rep_cod_rel.work_ratio <= HARD_LIMIT_RATIO);
    rep_cod_rel.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_cod_rel.work_large < rep_cod_off.work_large,
        "expected Release retired insns ({}) < Off ({})",
        rep_cod_rel.work_large,
        rep_cod_off.work_large
    );
    let cod_speedup = rep_cod_off.work_large as f64 / rep_cod_rel.work_large.max(1) as f64;
    eprintln!(
        "[hot_sroa_delta] codec_cursor (n=8000): Off={} insns ({} B) -> Release={} insns ({} B), {:.2}x fewer retired insns",
        rep_cod_off.work_large,
        rep_cod_off.bytes_large,
        rep_cod_rel.work_large,
        rep_cod_rel.bytes_large,
        cod_speedup
    );
    Ok(())
}

#[test]
fn pmu_hot_inline_sroa_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_fail_closed",
        128,
        1024,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc_fail_closed",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
