//! Wave O20 end-to-end verification suite:
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `live_objects() == 0`).
//! - 1-core == N-core (`1, 2, 4, 8` workers) deterministic exact equality across tile sizes
//!   (`16x16`, `37x53`, `256x256`) on both `BytesU8` and dense unboxed `FlatI64` (`&[i64]`) inputs.
//! - `@cryptosafe`, `--no-threads`, and single-core PE zero-scheduler negative controls.
//! - `zed-benchkit` `1x -> 8x` scaling with `CountingAllocator`,
//!   `BytesExpectation::{ExpectZero, MustAllocate}`, and negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, keep,
};
use zed_codegen::strategy::TargetKind;
use zed_codegen::wavefront_tiled::{
    SerialFallbackReason, WavefrontDispatchDecision, WavefrontDispatchPolicy, WavefrontElemKind,
    WavefrontTiled2DPlan, compile_wavefront_tiled_2d_jit_ex, decide_wavefront_2d_dispatch_guarded,
    dump_wavefront_tiled_2d_clif_ex, emit_wavefront_tiled_2d_object_ex,
    exec_wavefront_tiled_edit_jit, exec_wavefront_tiled_flat_i64_jit,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel, check_standalone_elf, list_elf_symbols};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, TileSpec, edit_distance_serial_omin,
    edit_distance_serial_omin_i64, edit_distance_tiled, edit_distance_tiled_boundaries,
    edit_distance_tiled_i64, edit_distance_tiled_i64_boundaries, edit_distance_tiled_with_sched,
    plan_wavefront_hyperplane,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const MASK56: u64 = 0x00FF_FFFF_FFFF_FFFF;
const O1_CAP: f64 = 1.5;
const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r10-o20-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn gen_lev_lcg_u8(m: usize, n: usize) -> (Vec<u8>, Vec<u8>) {
    let mut s = 42u64;
    let mut draw = |len| {
        (0..len)
            .map(|_| {
                s = (s.wrapping_mul(1_103_515_245).wrapping_add(12_345)) & 0x7FFF_FFFF;
                ((s >> 16) & 3) as u8
            })
            .collect::<Vec<u8>>()
    };
    let a = draw(m);
    let b = draw(n);
    (a, b)
}

fn fold_chk56(vals: &[i64]) -> u64 {
    vals.iter().fold(0u64, |acc, &v| {
        (acc.wrapping_mul(31).wrapping_add(v as u64)) & MASK56
    })
}

fn make_o20_plan(
    sym: &str,
    tile_r: usize,
    tile_c: usize,
    min_q: usize,
) -> Result<WavefrontTiled2DPlan, Box<dyn Error>> {
    let sched = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    Ok(WavefrontTiled2DPlan {
        symbol: sym.to_owned(),
        schedule: sched,
        body: None,
        policy: WavefrontDispatchPolicy {
            target: TargetKind::X86_64Avx2,
            no_threads: false,
            tile_r,
            tile_c,
            min_work_quantum: min_q,
        },
        static_dims: None,
    })
}

fn assert_scaling(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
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

const PURE_ZED_LEV_2D: &str = r#"
local type Sym = int[0..=3];
local type U31 = int[0..=2147483647];
local type U56 = int[0..=72057594037927935];
local MASK56 = 72057594037927935;

local gen_seq(len: int[0..=10000], seed: U31) = loop i {
  initial .syms: [Sym] = [];
  initial .state: U31 = seed;
  while i < len;
  s = bitAnd(state * 1103515245 + 12345, 2147483647);
  state' = s;
  syms' = syms.push(bitAnd(shr(s, 16), 3));
};

local edit_dist_2d(a: [Sym], b: [Sym], m: int[0..=10000], n: int[0..=10000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(
    min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1),
  )
    with d[0][j in 0..=n] = j,
    d[i in 1..=m][0] = i;
  dist = d[m][n] else #notFound -> 0;
  row_chk = loop j { initial chk: U56 = 0; while j <= n;
    v = d[m][j] else #notFound -> 0; chk' = bitAnd(chk * 31 + min(max(v, 0), 10000), MASK56); chk' };
  col_chk = loop i { initial chk: U56 = 0; while i <= m;
    v = d[i][n] else #notFound -> 0; chk' = bitAnd(chk * 31 + min(max(v, 0), 10000), MASK56); chk' };
  dist * 1000 + bitAnd(row_chk, 255) + bitAnd(col_chk, 255)
}

main() -> int {
  sa = gen_seq(24, 42);
  sb = gen_seq(18, sa.state);
  edit_dist_2d(sa.syms, sb.syms, 24, 18)
}
"#;

#[test]
fn o20_four_way_differential_parity_and_stripped_aot_elf() -> TestRes {
    let report = verify_differential_with_mode(
        "o20_lev_2d.zed",
        PURE_ZED_LEV_2D,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);
    assert!(report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "o20_lev_2d.zed",
        PURE_ZED_LEV_2D,
        CompileConfig::at(MiddleEndLevel::default()),
        DotAssign,
    )?;
    let tmp = TempDir::new("aot")?;
    let bin = tmp.0.join("o20_lev_2d");
    let mut cfg = BuildConfig::new(&bin);
    cfg.strip = true;
    cfg.emit_dwarf = false;
    cfg.opt_level = OptLevel::Speed;
    let _res = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&bin)?;
    assert!(
        elf_bytes.len() < MAX_STANDALONE_AOT_BYTES as usize,
        "stripped AOT ELF {} B >= {} B",
        elf_bytes.len(),
        MAX_STANDALONE_AOT_BYTES
    );
    let _info = inspect_elf64(&elf_bytes)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let out = Command::new(&bin).output()?;
    assert!(out.status.success(), "AOT binary failed: {:?}", out.status);

    let (au, bu) = gen_lev_lcg_u8(24, 18);
    let ai: Vec<i64> = au.iter().copied().map(i64::from).collect();
    let bi: Vec<i64> = bu.iter().copied().map(i64::from).collect();
    let r = edit_distance_tiled_i64_boundaries(&ai, &bi, TileSpec::new(8, 8)?, None)?;
    let expected = r.corner * 1000
        + (fold_chk56(&r.last_row) & 255) as i64
        + (fold_chk56(&r.last_col) & 255) as i64;
    assert_eq!(report.kernel_canonical, format!("int:{expected}"));
    Ok(())
}

#[test]
fn o20_deterministic_1_core_vs_n_core_across_tiles_and_flat_i64() -> TestRes {
    let (au, bu) = gen_lev_lcg_u8(320, 240);
    let ai: Vec<i64> = au.iter().copied().map(i64::from).collect();
    let bi: Vec<i64> = bu.iter().copied().map(i64::from).collect();
    let serial_u8 = edit_distance_serial_omin(&au, &bu);
    let serial_i64 = edit_distance_serial_omin_i64(&ai, &bi);
    assert_eq!(serial_u8, serial_i64);
    assert_eq!(edit_distance_serial_omin(&[], &bu), bu.len() as i64);
    assert_eq!(edit_distance_serial_omin(&au, &[]), au.len() as i64);
    assert_eq!(edit_distance_serial_omin_i64(&[], &bi), bi.len() as i64);
    assert_eq!(edit_distance_serial_omin_i64(&ai, &[]), ai.len() as i64);
    // Exercise heap_buf (> STACK_ROW_CAP=256) and edit_distance_tiled_with_sched serial/parallel paths.
    let (au300, bu300) = gen_lev_lcg_u8(300, 270);
    let ai300: Vec<i64> = au300.iter().copied().map(i64::from).collect();
    let bi300: Vec<i64> = bu300.iter().copied().map(i64::from).collect();
    let d300 = edit_distance_serial_omin(&au300, &bu300);
    assert_eq!(edit_distance_serial_omin_i64(&ai300, &bi300), d300);
    assert_eq!(
        edit_distance_tiled_with_sched(&au300, &bu300, TileSpec::new(64, 64)?, None)?,
        d300
    );

    let ref_plan = make_o20_plan("o20_ref", 64, 64, 1024)?;
    let k_ref = compile_wavefront_tiled_2d_jit_ex(
        &ref_plan,
        WavefrontElemKind::DenseI64,
        false,
        OptLevel::Speed,
    )?;
    let (ref_d, ref_row, ref_col) = exec_wavefront_tiled_flat_i64_jit(&k_ref, &ai, &bi, 1)?;
    assert_eq!(ref_d, serial_u8);

    for &(tr, tc) in &[(16usize, 16usize), (37, 53), (256, 256)] {
        let plan = make_o20_plan(&format!("o20_t_{tr}_{tc}"), tr, tc, 1024)?;
        let k_u8 = compile_wavefront_tiled_2d_jit_ex(
            &plan,
            WavefrontElemKind::BytesU8,
            false,
            OptLevel::Speed,
        )?;
        let k_i64 = compile_wavefront_tiled_2d_jit_ex(
            &plan,
            WavefrontElemKind::DenseI64,
            false,
            OptLevel::Speed,
        )?;
        let tile = TileSpec::new(tr, tc)?;
        for workers in [1usize, 2, 4, 8] {
            let (du, ru, cu) = exec_wavefront_tiled_edit_jit(&k_u8, &au, &bu, workers)?;
            let (di, ri, ci) = exec_wavefront_tiled_flat_i64_jit(&k_i64, &ai, &bi, workers)?;
            assert_eq!((du, &ru, &cu), (ref_d, &ref_row, &ref_col));
            assert_eq!((di, &ri, &ci), (ref_d, &ref_row, &ref_col));
            assert_eq!(edit_distance_tiled(&au, &bu, tile, workers)?, ref_d);
            assert_eq!(edit_distance_tiled_i64(&ai, &bi, tile, workers)?, ref_d);
        }
        let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4))?;
        let rb_u8 = edit_distance_tiled_boundaries(&au, &bu, tile, Some(&sched))?;
        let rb_i64 = edit_distance_tiled_i64_boundaries(&ai, &bi, tile, Some(&sched))?;
        sched.shutdown();
        assert_eq!(
            (rb_u8.corner, &rb_u8.last_row, &rb_u8.last_col),
            (ref_d, &ref_row, &ref_col)
        );
        assert_eq!(
            (rb_i64.corner, &rb_i64.last_row, &rb_i64.last_col),
            (ref_d, &ref_row, &ref_col)
        );
    }
    Ok(())
}

#[test]
fn o20_cryptosafe_and_no_threads_zero_scheduler_negative_controls() -> TestRes {
    let plan = make_o20_plan("o20_ctrl", 64, 64, 1024)?;
    assert_eq!(
        decide_wavefront_2d_dispatch_guarded(&plan.schedule, 512, 512, plan.policy, true),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::CryptosafeBarrier,
        }
    );
    let clif_par = dump_wavefront_tiled_2d_clif_ex(&plan, WavefrontElemKind::DenseI64, false)?;
    assert!(clif_par.contains("zed_rt_wavefront_tiled_2d_run"));

    let clif_crypto = dump_wavefront_tiled_2d_clif_ex(&plan, WavefrontElemKind::DenseI64, true)?;
    assert!(!clif_crypto.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(clif_crypto.contains("inline_serial_ring2"));

    let mut no_thr = plan.clone();
    no_thr.policy.no_threads = true;
    let clif_no_thr = dump_wavefront_tiled_2d_clif_ex(&no_thr, WavefrontElemKind::DenseI64, false)?;
    assert!(!clif_no_thr.contains("zed_rt_wavefront_tiled_2d_run"));

    let mut wasm = plan.clone();
    wasm.policy.target = TargetKind::WasmScalar;
    let clif_wasm = dump_wavefront_tiled_2d_clif_ex(&wasm, WavefrontElemKind::DenseI64, false)?;
    assert!(!clif_wasm.contains("zed_rt_wavefront_tiled_2d_run"));

    let obj = emit_wavefront_tiled_2d_object_ex(
        &plan,
        WavefrontElemKind::DenseI64,
        true,
        OptLevel::Speed,
    )?;
    let syms = list_elf_symbols(&obj)?;
    assert!(
        !syms
            .iter()
            .any(|s| s.contains("zed_rt_wavefront_tiled_2d_run"))
    );
    Ok(())
}

#[test]
fn o20_benchkit_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let (au_s, bu_s) = gen_lev_lcg_u8(128, 128);
    let (au_l, bu_l) = gen_lev_lcg_u8(1024, 128);
    let ai_s: Vec<i64> = au_s.iter().copied().map(i64::from).collect();
    let bi_s: Vec<i64> = bu_s.iter().copied().map(i64::from).collect();
    let ai_l: Vec<i64> = au_l.iter().copied().map(i64::from).collect();
    let bi_l: Vec<i64> = bu_l.iter().copied().map(i64::from).collect();

    let rep_zero = check_scaling(
        "o20_serial_flat_i64_stack_zero_alloc",
        128,
        5,
        |n| n == 1024,
        |&is_large| {
            let (a, b) = if is_large {
                (&ai_l, &bi_l)
            } else {
                (&ai_s, &bi_s)
            };
            black_box(edit_distance_serial_omin_i64(black_box(a), black_box(b)))
        },
    )?;
    assert_scaling(
        &rep_zero,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::ExpectZero,
        LINEAR_CAP,
        O1_CAP,
    )?;

    let tile = TileSpec::new(64, 64)?;
    let rep_alloc = check_scaling(
        "o20_tiled_flat_i64_boundaries",
        128,
        3,
        |n| n == 1024,
        |&is_large| {
            let (a, b) = if is_large {
                (&ai_l, &bi_l)
            } else {
                (&ai_s, &bi_s)
            };
            let Ok(r) = edit_distance_tiled_i64_boundaries(a, b, tile, None) else {
                return 0;
            };
            keep(&r);
            black_box(r.corner)
        },
    )?;
    assert_scaling(
        &rep_alloc,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::MustAllocate,
        LINEAR_CAP,
        LINEAR_CAP,
    )?;

    Ok(())
}

#[test]
fn o20_benchkit_negative_controls() -> TestRes {
    let rep_neg_alloc = check_scaling(
        "o20_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1i64; n];
            keep(&v);
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        rep_neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let res_neg_quad = check_scaling(
        "o20_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        res_neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn o20_bench_levenshtein_c_parity() -> TestRes {
    if std::env::var("ZED_O20_BENCH").as_deref() != Ok("1") {
        return Ok(());
    }
    let plan = make_o20_plan("o20_bench", 256, 256, 65_536)?;
    let k_i64 = compile_wavefront_tiled_2d_jit_ex(
        &plan,
        WavefrontElemKind::DenseI64,
        false,
        OptLevel::Speed,
    )?;
    for &(m, n, exp_dist, exp_rchk, exp_cchk) in &[
        (
            2000usize,
            1500usize,
            1012i64,
            0x00c6_e86d_b20e_84ccu64,
            0x0039_9231_cc41_c43du64,
        ),
        (
            8000usize,
            6000usize,
            3998i64,
            0x00e1_ef01_94ef_5ca1u64,
            0x009f_a161_9432_7d9eu64,
        ),
    ] {
        let (au, bu) = gen_lev_lcg_u8(m, n);
        let ai: Vec<i64> = au.iter().copied().map(i64::from).collect();
        let bi: Vec<i64> = bu.iter().copied().map(i64::from).collect();
        for workers in [1usize, 4, 8] {
            let mut times = Vec::new();
            for _ in 0..5 {
                let t0 = Instant::now();
                let (d, row, col) = exec_wavefront_tiled_flat_i64_jit(&k_i64, &ai, &bi, workers)?;
                let ms = t0.elapsed().as_secs_f64() * 1e3;
                assert_eq!(d, exp_dist);
                assert_eq!(fold_chk56(&row), exp_rchk);
                assert_eq!(fold_chk56(&col), exp_cchk);
                times.push(ms);
            }
            times.sort_by(|a, b| a.total_cmp(b));
            eprintln!(
                "O20_BENCH N={m} (m={m} n={n}) workers={workers} median_ms={:.3} all={times:.3?}",
                times[2]
            );
        }
    }
    Ok(())
}
