//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), Rust `zed-rt` oracle
//! lockstep parity, and Core-0 Hardware-PMU `1x -> 8x` scaling
//! (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls for
//! `zed/selfhost/rt/wavefront_full/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::wavefront::{
    AffineSimdTarget, AffineTilePolicy, CellOutcome, DpDep2D, TileSpec, edit_distance_memo_pull,
    edit_distance_serial_omin, edit_distance_tiled, edit_distance_tiled_boundaries,
    edit_distance_wavefront, plan_affine_wavefront, plan_wavefront_hyperplane,
    plan_wavefront_skew_2d, wavefront_grid_step, wavefront_hyperplane_step,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_wavefront_full_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn strip_imports(src: &str) -> String {
    let (mut out, mut skip) = (String::with_capacity(src.len()), false);
    for line in src.lines() {
        let t = line.trim();
        if skip || t.starts_with("import ") {
            skip = !t.ends_with(';');
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn load_wavefront_bundle(rel_paths: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root().join("zed/selfhost/rt/wavefront_full");
    let mut combined = String::new();
    for rel in rel_paths {
        let raw = fs::read_to_string(root.join(rel))?;
        combined.push_str(&strip_imports(&raw));
        combined.push('\n');
    }
    combined.push_str(driver);
    Ok(combined)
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
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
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
        "[wavefront_full_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[wavefront_full_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        "bytes {bytes:?} failed: {rep:?}"
    );
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {:.2}x > {max_bytes:.2}x", br);
    }
}

#[test]
fn selfhost_wavefront_full_core_hyperplane_4way_and_oracle() -> TestRes {
    // Rust oracle: 3D trinomial paths on [3, 3, 3] with normal [1, 1, 1].
    let deps_3d: [&[i32]; 3] = [&[1, 0, 0], &[0, 1, 0], &[0, 0, 1]];
    let sched_3d = plan_wavefront_hyperplane(&[1, 1, 1], &deps_3d)?;
    let mut grid_3d = vec![0i64; 27];
    wavefront_hyperplane_step(None, &[3, 3, 3], &sched_3d, &mut grid_3d, &|cs, _, g| {
        let (i, j, k) = (cs[0], cs[1], cs[2]);
        if i == 0 && j == 0 && k == 0 {
            CellOutcome::Ok(1)
        } else {
            let a = if i > 0 { g[(i - 1) * 9 + j * 3 + k] } else { 0 };
            let b = if j > 0 { g[i * 9 + (j - 1) * 3 + k] } else { 0 };
            let c = if k > 0 { g[i * 9 + j * 3 + (k - 1)] } else { 0 };
            CellOutcome::Ok(a + b + c)
        }
    })?;
    assert_eq!(grid_3d[26], 90);

    let driver = r#"
main() -> int = run_tests_core_hyperplane();
"#;
    let combined = load_wavefront_bundle(
        &[
            "common.zed",
            "core.zed",
            "hyperplane_sort.zed",
            "hyperplane.zed",
            "tests_core_hyperplane.zed",
        ],
        driver,
    )?;
    audit_4way_and_stripped_elf("wavefront_full_core_hyperplane", &combined, "int:0")
}

#[test]
fn selfhost_wavefront_full_grid_stencil_tile_4way_and_oracle() -> TestRes {
    // Rust oracle cross-check: 2D binomial grid + 5-way Levenshtein parity.
    let deps_2d = [DpDep2D { di: 1, dj: 0 }, DpDep2D { di: 0, dj: 1 }];
    let skew_2d = plan_wavefront_skew_2d(&deps_2d, 2, 2)?;
    let mut grid_2d = vec![0i64; 20];
    wavefront_grid_step(None, 4, 5, skew_2d, &mut grid_2d, &|r, c, g| {
        if r == 0 || c == 0 {
            CellOutcome::Ok(1)
        } else {
            CellOutcome::Ok(g[(r - 1) * 5 + c] + g[r * 5 + (c - 1)])
        }
    })?;
    assert_eq!(grid_2d[19], 35);

    let a = b"kittens";
    let b = b"sitting";
    let tile = TileSpec::new(3, 2)?;
    let d_pull = edit_distance_memo_pull(a, b);
    let d_wf = edit_distance_wavefront(a, b, None)?;
    let d_ser = edit_distance_serial_omin(a, b);
    let d_tiled = edit_distance_tiled(a, b, tile, 1)?;
    let b_res = edit_distance_tiled_boundaries(a, b, tile, None)?;
    assert_eq!(d_pull, 3);
    assert_eq!(d_wf, d_pull);
    assert_eq!(d_ser, d_pull);
    assert_eq!(d_tiled, d_pull);
    assert_eq!(b_res.corner, d_pull);

    let driver = r#"
main() -> int = run_tests_grid_stencil_tile();
"#;
    let combined = load_wavefront_bundle(
        &[
            "common.zed",
            "core.zed",
            "hyperplane_sort.zed",
            "hyperplane.zed",
            "grid_geom.zed",
            "grid.zed",
            "stencil.zed",
            "tile_layout.zed",
            "tile_exec.zed",
            "tests_grid_stencil_tile.zed",
        ],
        driver,
    )?;
    audit_4way_and_stripped_elf("wavefront_full_grid_stencil_tile", &combined, "int:0")
}

fn oracle_affine_cone_corner() -> Result<i64, Box<dyn std::error::Error>> {
    let pol = AffineTilePolicy::for_threads(1)
        .with_simd(AffineSimdTarget::AVX2_I32X8)
        .with_min_work_quantum(16);
    let cone_deps: [&[i32]; 3] = [&[1, 0], &[1, -1], &[0, 1]];
    let cone_plan = plan_affine_wavefront(&[6, 7], &[2, 1], &cone_deps, &pol)?;
    let cone_kernel = |cs: &[usize], _: usize, v: &zed_rt::wavefront::AffineGridView<'_>| {
        let (i, j) = (cs[0], cs[1]);
        if i == 0 && j == 0 {
            CellOutcome::Ok(1)
        } else {
            let a = if i > 0 {
                v.get(&[i - 1, j]).unwrap_or(0)
            } else {
                0
            };
            let b = if i > 0 {
                v.get(&[i - 1, j + 1]).unwrap_or(0)
            } else {
                0
            };
            let c = if j > 0 {
                v.get(&[i, j - 1]).unwrap_or(0)
            } else {
                0
            };
            CellOutcome::Ok(a + b + c)
        }
    };
    let cone_full = cone_plan.run(None, &cone_kernel)?;
    let cone_ring = cone_plan.run_ring(None, &cone_kernel)?;
    assert_eq!(cone_full.grid[41], cone_ring.corner);

    let deps_3d: [&[i32]; 3] = [&[1, 0, 0], &[0, 1, 0], &[0, 0, 1]];
    let plan_3d = plan_affine_wavefront(&[4, 4, 4], &[1, 1, 1], &deps_3d, &pol)?;
    let k3 = |cs: &[usize], _: usize, v: &zed_rt::wavefront::AffineGridView<'_>| {
        let (i, j, k) = (cs[0], cs[1], cs[2]);
        if i == 0 && j == 0 && k == 0 {
            CellOutcome::Ok(1)
        } else {
            let a = if i > 0 {
                v.get(&[i - 1, j, k]).unwrap_or(0)
            } else {
                0
            };
            let b = if j > 0 {
                v.get(&[i, j - 1, k]).unwrap_or(0)
            } else {
                0
            };
            let c = if k > 0 {
                v.get(&[i, j, k - 1]).unwrap_or(0)
            } else {
                0
            };
            CellOutcome::Ok(a + b + c)
        }
    };
    assert_eq!(plan_3d.run(None, &k3)?.grid[63], 1680);
    assert_eq!(plan_3d.run_ring(None, &k3)?.corner, 1680);
    Ok(cone_ring.corner)
}

#[test]
fn selfhost_wavefront_full_affine_4way_and_oracle() -> TestRes {
    let corner = oracle_affine_cone_corner()?;
    let driver = format!(
        r#"
main() -> int {{
  t = run_tests_affine();
  pol = affine_tile_policy_with_quantum(
    affine_tile_policy_with_simd(affine_tile_policy_for_threads(1), affine_simd_avx2_i32x8()), 16);
  cone_v = match plan_affine_wavefront([6, 7], [2, 1], [[1, 0], [1, -1], [0, 1]], pol) {{
    #ok(p) -> match affine_tile_plan_run_ring(p, (cs: [int], _fl: int, v: AffineGridView) -> {{
      i = wf_get(cs, 0);
      j = wf_get(cs, 1);
      if i == 0 && j == 0 {{ #ok(1) }} else {{
        a = match affine_grid_view_get(v, [i - 1, j]) {{ #some(x) -> x, #none -> 0 }};
        b = match affine_grid_view_get(v, [i - 1, j + 1]) {{ #some(x) -> x, #none -> 0 }};
        c = match affine_grid_view_get(v, [i, j - 1]) {{ #some(x) -> x, #none -> 0 }};
        #ok(a + b + c)
      }}
    }}) {{ #ok(o) -> o.corner, _ -> -1 }},
    _ -> -2,
  }};
  if t != 0 {{ -t }} else if cone_v != {corner} {{ -999 }} else {{ cone_v }}
}}
"#
    );
    let combined = load_wavefront_bundle(
        &[
            "common.zed",
            "core.zed",
            "hyperplane_sort.zed",
            "hyperplane.zed",
            "tile_layout.zed",
            "affine_skew.zed",
            "affine_policy.zed",
            "affine_tiles.zed",
            "affine_exec.zed",
            "affine_ring.zed",
            "tests_affine.zed",
        ],
        &driver,
    )?;
    audit_4way_and_stripped_elf("wavefront_full_affine", &combined, &format!("int:{corner}"))
}

#[test]
fn pmu_selfhost_wavefront_full_1x_to_8x_scaling() -> TestRes {
    let bench_driver = r#"
bench_stencil_1d(n: int) -> int {
  halo = StencilHalo1D(max_lookback: 1, left_halo: 1, right_halo: 1);
  out0 = wf_zeros(n);
  match par_stencil_1d_step_unswitched(
    out0, halo, 0, (i: int) -> #ok(i + 1), (i: int) -> #ok(i * 2 + 1),
  ) { #ok(res) -> res.len, #err(_) -> -1 }
}
main() -> int = bench_stencil_1d(16);
"#;
    let bench_src = load_wavefront_bundle(
        &["common.zed", "core.zed", "grid_geom.zed", "stencil.zed"],
        bench_driver,
    )?;
    let unit = compile_source_with_mode(
        "wavefront_full_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_stencil_1d")
        .ok_or("missing bench_stencil_1d")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let rep_alloc = check_scaling_fresh(
        "wavefront_full_stencil_1d_jit_128_to_1024",
        128,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    let rep_zero = check_scaling(
        "wavefront_full_tile_layout_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let spec = TileSpec::or_default(64, 64);
            let acc = (0..128usize).fold(0usize, |a, i| {
                zed_rt::wavefront::TileGridLayout::plan(n + i, n + i, spec)
                    .map_or(a, |l| a + l.diagonals)
            });
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);
    Ok(())
}

#[test]
fn pmu_wavefront_full_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "wavefront_full_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));

    let alloc_violation = check_scaling_allocating(
        "wavefront_full_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "wavefront_full_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
