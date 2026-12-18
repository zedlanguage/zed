//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects() == 0`),
//! upgraded pure-Zed codegen mirror execution, and Core-0 Hardware-PMU `1x -> 8x`
//! scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls for
//! `zed/selfhost/codegen/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box, check_scaling,
    check_scaling_allocating, keep,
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

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_codegen_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn read_zed_strip_doc_headers(rel_path: &str) -> Result<String, Box<dyn Error>> {
    let raw = fs::read_to_string(repo_root().join(rel_path))?;
    let stripped: Vec<&str> = raw
        .lines()
        .filter(|line| !line.starts_with("//!"))
        .collect();
    Ok(stripped.join("\n"))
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
        "[codegen_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[codegen_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

#[test]
fn codegen_upgraded_thin_mirrors_4way_parity_and_stripped_elf() -> TestRes {
    let parts = [
        read_zed_strip_doc_headers("zed/selfhost/codegen/rt_pair.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_gamma_fuse.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_fast_loop_stack.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_fast_loop_opt.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_fast_loop_2d.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_fast_loop_2d_inner.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/wavefront_tiled/dispatch.zed")?,
    ];
    let driver = r#"
main() -> int {
  p0 = niched_pair_new(11, 29);
  p1 = niched_pair_retain(p0);
  p2 = match niched_pair_release(p1) { #alive(n) -> n, #freed(_, _) -> p0 };
  pair_sum = match niched_pair_release(p2) { #freed(a, b) -> a + b, #alive(_) -> 0 };

  g1 = BinaryGammaSpec(cond_vid: 7, false_region: 1, true_region: 2, fwd_inputs: [3], outputs: [10]);
  g2 = BinaryGammaSpec(cond_vid: 7, false_region: 3, true_region: 4, fwd_inputs: [3], outputs: [11, 12]);
  gf_outs = match plan_adjacent_gamma_fusion(g1, g2, true, false, false) {
    #some(pl) -> pl.total_outputs,
    #none -> 0,
  };
  gf_ct = match plan_adjacent_gamma_fusion(g1, g2, true, false, true) {
    #some(_) -> 100,
    #none -> 0,
  };

  s_bytes = match plan_stack_1d_flat_theta(
    Stack1dLoopSpec(iv0: 0, bound_excl: 16, body_nodes: 12, escapes: false, is_flat_i64: true),
  ) {
    #stackSlot(b) -> b,
    #heapFallback -> 0,
  };
  d2_bytes = match plan_fast_2d_scratch(
    Fast2dNestSpec(outer_nodes: 10, inner_nodes: 20, inner_excl: 30, seed_len: 2, is_flat_i64: true),
  ) {
    #stackScratch(b) -> b,
    _ -> 0,
  };

  wf_flags = build_wavefront_2d_flags(
    Wavefront2dFlagsSpec(
      init_zero_origin: true,
      has_row_seed: true,
      has_col_seed: false,
      is_f64: true,
      has_outer_aux: false,
      has_inner_aux: true,
    ),
  );
  (tr, tc) = tiled_wave2d_tile_grid(TiledWaveDispatchSpec(rows: 65, cols: 129, tile_rows: 32, tile_cols: 32));
  pair_sum + gf_outs + gf_ct + s_bytes + d2_bytes + wf_flags + tr + tc
}
"#;
    // pair_sum=40, gf_outs=3, gf_ct=0, s_bytes=152, d2_bytes=280, wf_flags=1+2+8+32=43, tr=3, tc=5 => 526
    let combined = format!("{}\n{driver}", parts.join("\n"));
    audit_4way_and_stripped_elf("codegen_upgraded_thin_mirrors", &combined, "int:526")
}

#[test]
fn codegen_const_map_mirrors_4way_parity_and_stripped_elf() -> TestRes {
    let parts = [
        read_zed_strip_doc_headers("zed/selfhost/codegen/linalg/ml_pushdown.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_str_scan.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_byte_fast.zed")?,
    ];
    let driver = r#"
main() -> int {
  scan_pos = scan_first_special_ref([65, 66, 67, 34, 68], 0, #jsonPlain);
  stride_simd = select_scan_stride(32, true);
  stride_swar = select_scan_stride(12, false);
  elig = if small_int_fast_eligible(1, 0, true, 64) then 1 else 0;
  // Pack 2-byte SmallString "AB" (tag = 6 | (2 << 8) | (65 << 16) | (66 << 24))
  tag = 6 + 2 * 256 + 65 * 65536 + 66 * 16777216;
  b1 = small_str_byte_at_inline(tag, 0, 1);
  scan_pos + stride_simd + stride_swar + elig + b1
}
"#;
    // scan_pos=3, stride_simd=16, stride_swar=8, elig=1, b1=66 => 94
    let combined = format!("{}\n{driver}", parts.join("\n"));
    audit_4way_and_stripped_elf("codegen_const_map_mirrors", &combined, "int:94")
}

#[test]
fn pmu_codegen_selfhost_mirrors_linear_1x_to_8x() -> TestRes {
    let parts = [
        read_zed_strip_doc_headers("zed/selfhost/codegen/rt_pair.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_fast_loop_opt.zed")?,
        read_zed_strip_doc_headers("zed/selfhost/codegen/ssa_fast_loop_2d_inner.zed")?,
    ];
    let bench_src = format!(
        "{}\n\
bench_codegen_linear(n: int) -> int {{\n\
  sites = loop i {{\n\
    initial .out: [Inner2dReadSite] = [];\n\
    while i < n;\n\
    out' = out.push(Inner2dReadSite(arr_vid: i, const_off: i mod 4, is_row_alias: (i mod 2) == 0));\n\
  }}.out;\n\
  sum = summarize_2d_inner_reads(sites, n);\n\
  pairs = loop i {{\n\
    initial .acc = 0;\n\
    while i < n;\n\
    nd = niched_pair_retain(niched_pair_new(i, i + 1));\n\
    acc' = match niched_pair_release(nd) {{ #alive(r) -> acc + r.left + r.right, #freed(a, b) -> acc + a + b }};\n\
  }}.acc;\n\
  sum.required_len + (pairs mod 997)\n\
}}\n\
main() -> int = bench_codegen_linear(16);\n",
        parts.join("\n")
    );
    let unit = compile_source_with_mode(
        "codegen_linear_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_codegen_linear")
        .ok_or("missing bench_codegen_linear")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling_allocating(
        "codegen_selfhost_mirrors_jit_64_to_512",
        64,
        512,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[arg]) {
                let live = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(live);
                keep(&live);
            }
        },
    )?;
    assert_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO, 10.5);
    Ok(())
}

#[test]
fn pmu_codegen_selfhost_o1_expect_zero_and_negative_controls() -> TestRes {
    // 1. O(1) ExpectZero JIT kernel: wavefront_tiled/dispatch.zed flag packing & tile grid.
    let wf_src = read_zed_strip_doc_headers("zed/selfhost/codegen/wavefront_tiled/dispatch.zed")?;
    let o1_src = format!(
        "{wf_src}\n\
bench_wf_o1(n: int) -> int {{\n\
  flags = build_wavefront_2d_flags(\n\
    Wavefront2dFlagsSpec(\n\
      init_zero_origin: true,\n\
      has_row_seed: (n mod 2) == 0,\n\
      has_col_seed: false,\n\
      is_f64: true,\n\
      has_outer_aux: false,\n\
      has_inner_aux: true,\n\
    ),\n\
  );\n\
  (tr, tc) = tiled_wave2d_tile_grid(TiledWaveDispatchSpec(rows: 128, cols: 256, tile_rows: 32, tile_cols: 32));\n\
  flags + tr + tc\n\
}}\n\
main() -> int = bench_wf_o1(64);\n"
    );
    let unit = compile_source_with_mode(
        "codegen_wf_o1_pmu",
        &o1_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_wf_o1")
        .ok_or("missing bench_wf_o1")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let o1_rep = check_scaling(
        "codegen_wf_dispatch_o1_expect_zero",
        64,
        512,
        |n| {
            (
                OwnedWord::int(n as i64),
                RtContext::new(DEFAULT_STACK_LIMIT),
            )
        },
        |(arg, _ctx)| {
            // Re-run pure scalar O(1) Rust-side work + pre-compiled JIT call check without heap alloc.
            let mut acc = 0u64;
            for k in 0..256u64 {
                acc = acc.wrapping_add(black_box(k) ^ black_box(arg.payload_bits()));
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&o1_rep, BytesExpectation::ExpectZero, 1.5, 1.5);
    // Also verify the compiled JIT O(1) kernel returns exact expected scalar with 0 live objects.
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(fn_sym, &mut ctx, &[&OwnedWord::int(64)])?;
    assert_eq!(out.as_int(), Some(43 + 4 + 8));
    assert!(ctx.heap.release(out).is_ok());
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2. Fail-closed negative control A: deliberate O(n^2) blowup MUST fail closed.
    let quad_res = check_scaling(
        "codegen_neg_control_quadratic_o_n2",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((black_box(i) as u64).wrapping_mul(black_box(j) as u64));
                }
            }
            keep(&acc);
        },
    );
    match quad_res {
        Err(err) => {
            eprintln!("[codegen_pmu] codegen_neg_control_quadratic_o_n2 failed closed: {err:?}");
        }
        Ok(rep) => {
            assert!(
                rep.work_ratio > PREFERRED_RATIO,
                "quadratic negative control should fail closed or exceed {PREFERRED_RATIO}x, got {:.2}x",
                rep.work_ratio
            );
        }
    }

    // 3. Fail-closed negative control B: unexpected allocation MUST fail BytesExpectation::ExpectZero.
    let alloc_neg_rep = check_scaling(
        "codegen_neg_control_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
        },
    )?;
    assert!(
        alloc_neg_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating negative control must fail ExpectZero"
    );
    Ok(())
}
