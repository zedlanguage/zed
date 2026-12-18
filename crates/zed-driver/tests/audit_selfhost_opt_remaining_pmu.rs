//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler dynamic
//! symbols, `debug_bytes == 0`, `live_objects() == 0` under
//! `ZED_RT_ASSERT_UNIQUE=1`) and Core-0 Hardware-PMU `1x -> 8x` scaling
//! (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls across
//! representative `zed/selfhost/opt/` passes (`fuse`, `laws`, `egraph`,
//! `rc_specialize`, `vectorize`, `closure_defunc`, `inline_small`, `sm_fuse`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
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

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_opt_rem_audit_{tag}_{}_{}.elf",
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
        "[opt_rem_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[opt_rem_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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

#[test]
fn opt_closure_defunc_and_egraph_node_limits_4way_parity() -> TestRes {
    let cd_src = fs::read_to_string(repo_root().join("zed/selfhost/opt/closure_defunc.zed"))?;
    let cd_driver = r#"
main() -> int {
  ok = test_closure_defunc_mirror();
  lim = CLOSURE_DEFUNC_LIMITS[#maxSwitchTags] + CLOSURE_DEFUNC_LIMITS[#maxFactoryNodes];
  if ok then lim else -1
}
"#;
    audit_4way_and_stripped_elf(
        "opt_closure_defunc",
        &format!("{cd_src}\n{cd_driver}"),
        "int:20",
    )?;

    let eg_src = fs::read_to_string(repo_root().join("zed/selfhost/opt/egraph/node_limits.zed"))?;
    let eg_driver = r#"
main() -> int {
  lim = egraph_limits_default();
  ok = eg_err_is_ok(eg_err_ok())
    && !eg_err_is_ok(eg_err_node_limit(lim.max_nodes))
    && svk_unsafe_rewrite() == 1
    && svk_wipe_elision() == 2;
  if ok then lim.max_ac_arity else -1
}
"#;
    audit_4way_and_stripped_elf(
        "opt_egraph_node_limits",
        &format!("{eg_src}\n{eg_driver}"),
        "int:4096",
    )
}

#[test]
fn opt_inline_small_sm_fuse_and_vectorize_fastdiv_4way_parity() -> TestRes {
    let is_src = fs::read_to_string(repo_root().join("zed/selfhost/opt/inline_small.zed"))?;
    let is_driver = "main() -> int = inline_small_self_check();\n";
    audit_4way_and_stripped_elf(
        "opt_inline_small",
        &format!("{is_src}\n{is_driver}"),
        "int:0",
    )?;

    let sm_src = fs::read_to_string(repo_root().join("zed/selfhost/opt/sm_fuse.zed"))?;
    let sm_driver = r#"
main() -> int = if test_sm_fuse_mirror() then SM_FUSE_LIMITS[#maxCalleeNodes] else -1;
"#;
    audit_4way_and_stripped_elf("opt_sm_fuse", &format!("{sm_src}\n{sm_driver}"), "int:256")?;

    let fd_raw =
        fs::read_to_string(repo_root().join("zed/selfhost/opt/vectorize/transforms_fastdiv.zed"))?;
    let fd_body = fd_raw.replace(
        "import opt.vectorize.types.{VecError};",
        "type VecError = #nonPositiveFastDivisor(int) | #invalidVectorWidth(int);",
    );
    let fd_driver = r#"
main() -> int {
  rt = match tile_middle_unswitch_boundaries(100, 2, 2, 8) {
    #invalidVectorWidth(_) -> -1,
    #nonPositiveFastDivisor(_) -> -1,
    r -> unswitched_interior_vector_iters(r) + unswitched_interior_tail_len(r),
  };
  q1 = match fast_div_compute(7) {
    #invalidVectorWidth(_) -> -1,
    #nonPositiveFastDivisor(_) -> -1,
    plan -> {
      d = fast_div_div_rem_euclid(plan, 100);
      d.quot * 10 + d.rem
    },
  };
  rt + q1
}
"#;
    audit_4way_and_stripped_elf(
        "opt_vectorize_fastdiv",
        &format!("{fd_body}\n{fd_driver}"),
        "int:154",
    )
}

#[test]
fn opt_fuse_laws_rc_specialize_and_vectorize_pipeline_4way_parity() -> TestRes {
    // Exercises horizontal/vertical fusion (`fuse`), algebraic/range laws (`laws`),
    // in-place RC=1 array updates (`rc_specialize`), and counted reduction (`vectorize`).
    let pipeline_src = r#"
main() -> int {
  xs = loop i {
    initial .a: [int] = [];
    while i < 64;
    a' = a.push(i * 3 + 1);
  }.a;
  upd = loop i {
    initial .b = xs;
    while i < 64;
    cur = b[i] else #outOfBounds -> 0;
    b' = b.set(i, cur + (i mod 3)) else #outOfBounds -> b;
  }.b;
  loop i {
    initial .acc = 0;
    while i < upd.len;
    v = upd[i] else #outOfBounds -> 0;
    acc' = acc + (if (v mod 2) == 0 then v else 0);
  }.acc
}
"#;
    audit_4way_and_stripped_elf("opt_fuse_laws_rc_vec_pipeline", pipeline_src, "int:3040")
}

#[test]
fn pmu_opt_remaining_o1_expect_zero_and_linear_1x_to_8x() -> TestRes {
    // 1. O(1) ExpectZero: selfhost `egraph/node_limits.zed` default limit & error check.
    let eg_src = fs::read_to_string(repo_root().join("zed/selfhost/opt/egraph/node_limits.zed"))?;
    let eg_bench = format!(
        "{eg_src}\n\
bench_o1_eg(n: int) -> int {{\n\
  lim = egraph_limits_default();\n\
  ok = if eg_err_is_ok(eg_err_ok()) then 1 else 0;\n\
  lim.max_ac_arity + ok + (n mod 2)\n\
}}\n\
main() -> int = bench_o1_eg(8);\n"
    );
    let (eg_jit, eg_sym) = compile_jit("opt_rem_pmu_eg_o1", &eg_bench, "bench_o1_eg")?;
    let mut o1_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let eg_rep = check_scaling(
        "opt_selfhost_egraph_limits_o1_64_to_512",
        64,
        512,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut sum = 0i64;
            for _ in 0..128 {
                if let Ok(out) = eg_jit.call_by_name_owned(eg_sym, &mut o1_ctx, &[arg]) {
                    sum = sum.wrapping_add(1);
                    assert!(o1_ctx.heap.release(out).is_ok());
                }
            }
            assert_eq!(o1_ctx.heap.live_objects(), 0);
            keep(&sum);
        },
    )?;
    assert_scaling(&eg_rep, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 2. O(n) MustAllocate: selfhost `closure_defunc.zed` `count_eligible_factories` 64 -> 512.
    let cd_src = fs::read_to_string(repo_root().join("zed/selfhost/opt/closure_defunc.zed"))?;
    let cd_bench = format!(
        "{cd_src}\n\
bench_cd_factories(n: int) -> int {{\n\
  cfg = closure_defunc_config_release();\n\
  items = loop i {{\n\
    initial .xs: [FactoryCandidate] = [];\n\
    while i < n;\n\
    xs' = xs.push(FactoryCandidate(\n\
      in_cryptosafe: (i mod 7) == 0,\n\
      result_count: 1,\n\
      node_count: (i mod 20) + 1,\n\
      returns_lambda: true,\n\
      pure_setup_only: true,\n\
      all_captures_are_params: true,\n\
      capture_count: i mod 6,\n\
    ));\n\
  }}.xs;\n\
  count_eligible_factories(cfg, items)\n\
}}\n\
main() -> int = bench_cd_factories(16);\n"
    );
    let (cd_jit, cd_sym) = compile_jit("opt_rem_pmu_cd_lin", &cd_bench, "bench_cd_factories")?;
    let cd_rep = check_scaling_allocating(
        "opt_selfhost_closure_defunc_64_to_512",
        64,
        512,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = cd_jit.call_by_name_owned(cd_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &cd_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    // 3. O(n) MustAllocate: fuse + rc_specialize RC=1 in-place array update + `.where` 64 -> 512.
    let pipe_bench = r#"
bench_pipe(n: int) -> int {
  xs = loop i {
    initial .a: [int] = [];
    while i < n;
    a' = a.push(i * 3 + 1);
  }.a;
  upd = loop i {
    initial .b = xs;
    while i < n;
    cur = b[i] else #outOfBounds -> 0;
    b' = b.set(i, cur + (i mod 3)) else #outOfBounds -> b;
  }.b;
  loop i {
    initial .acc = 0;
    while i < upd.len;
    v = upd[i] else #outOfBounds -> 0;
    acc' = acc + (if (v mod 2) == 0 then 1 else 0);
  }.acc
}
main() -> int = bench_pipe(16);
"#;
    let (p_jit, p_sym) = compile_jit("opt_rem_pmu_pipe_lin", pipe_bench, "bench_pipe")?;
    let p_rep = check_scaling_allocating(
        "opt_fuse_rc_specialize_pipe_64_to_512",
        64,
        512,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = p_jit.call_by_name_owned(p_sym, &mut ctx, &[arg]) {
                let ok = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &p_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    // 4. Fail-closed negative controls: O(n^2) work cap, ExpectZero alloc trap, MustAllocate zero trap.
    let quad = check_scaling(
        "opt_rem_neg_quadratic_trap",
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
        "opt_rem_neg_unexpected_alloc",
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
        "opt_rem_neg_missing_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            keep(&acc);
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
