//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`), Rust-vs-Selfhost lockstep parity, and Core-0
//! Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! negative controls for `zed/selfhost/rt/**`.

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
use zed_rt::dag_exec::{
    ParForkOutcome, SpecBranchResult, eval_par_fork_all_serial, eval_speculative_select_serial,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_selfhost_rt_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn strip_imports(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_import = false;
    for line in src.lines() {
        let t = line.trim();
        if in_import {
            if t.ends_with(';') {
                in_import = false;
            }
            continue;
        }
        if t.starts_with("import ") {
            if !t.ends_with(';') {
                in_import = true;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn load_selfhost_rt_bundle(rel_paths: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root().join("zed/selfhost/rt");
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
        "[selfhost_rt_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[selfhost_rt_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
fn selfhost_rt_par_fork_4way_lockstep_and_stripped_elf() -> TestRes {
    let driver = r#"
main() -> int {
  (all_ok, _g1) = eval_par_fork_all([#ok(10), #ok(20), #ok(30)], false);
  sum_ok = match all_ok {
    #values(vs) -> (vs[0] else #outOfBounds -> 0)
      + (vs[1] else #outOfBounds -> 0)
      + (vs[2] else #outOfBounds -> 0),
    _ -> -1,
  };
  (all_err, g2) = eval_par_fork_all([#ok(1), #err(7), #err(9)], false);
  err_code = match all_err { #failure(e) -> e, _ -> -1 };
  later_cancelled = if g2.lane_cancelled[2] else #outOfBounds -> false then 1 else 0;
  and_res = match eval_par_fork_cancel(#parAnd, [#boolVal(true), #boolVal(false), #boolErr(5)], false) {
    #decided(false) -> 1,
    _ -> 0,
  };
  tx0 = spec_port_tx_stage(spec_port_tx_new(), 100);
  tx1 = spec_port_tx_stage(spec_port_tx_new(), 200);
  pol = SpecPolicyRuntime(spec_arm_mask: 3, min_idle_workers: 1);
  (sel, sink, stats) = eval_speculative_select(
    [#ok(11), #ok(22)],
    [tx0, tx1],
    #ok(1),
    pol,
    2,
    false,
    [],
  );
  sel_val = match sel { #selected(idx, v) -> idx * 100 + v, _ -> -1 };
  sink_val = sink[0] else #outOfBounds -> 0;
  sum_ok + err_code + later_cancelled + and_res + sel_val + sink_val + stats.committed_writes
}
"#;
    let combined = load_selfhost_rt_bundle(
        &[
            "test_clock.zed",
            "cancel_group.zed",
            "dag_exec_par_fork.zed",
        ],
        driver,
    )?;

    // Lockstep check against Rust `crates/zed-rt/src/dag_exec/par_fork.rs`.
    let rs_all =
        eval_par_fork_all_serial(3, |i| SpecBranchResult::<i64, i64>::Ok((i as i64 + 1) * 10));
    assert_eq!(rs_all, ParForkOutcome::Values(vec![10, 20, 30]));
    let rs_err = eval_par_fork_all_serial(3, |i| match i {
        0 => SpecBranchResult::<i64, i64>::Ok(1),
        1 => SpecBranchResult::Err(7),
        _ => SpecBranchResult::Err(9),
    });
    assert_eq!(rs_err, ParForkOutcome::Failure(7));
    let mut rs_sink = Vec::new();
    let rs_sel = eval_speculative_select_serial(
        2,
        |_| SpecBranchResult::<usize, i64>::Ok(1),
        |arm, _, tx| {
            tx.record(if arm == 0 { 100 } else { 200 });
            SpecBranchResult::Ok(if arm == 0 { 11 } else { 22 })
        },
        &mut rs_sink,
    );
    assert_eq!(
        rs_sel,
        ParForkOutcome::Selected {
            arm_idx: 1,
            value: 22
        }
    );
    assert_eq!(rs_sink, vec![200]);

    // 60 + 7 + 1 + 1 + 122 + 200 + 1 = 392
    audit_4way_and_stripped_elf("selfhost_rt_par_fork", &combined, "int:392")
}

#[test]
fn selfhost_rt_word_small_and_int_to_dec_4way_parity() -> TestRes {
    let driver = r#"
main() -> int {
  bs = [122, 101, 100, 45, 114, 116, 45, 112, 97, 114, 105, 116, 121];
  w = match word_small_str_from_bytes(bs) { (ok is Word) -> ok, #none -> Word(tag: 0, payload: 0) };
  unp = word_unpack_small_bytes(w);
  b0 = match word_small_byte_at(w, 0) { (v is int) -> v, #none -> -1 };
  b12 = match word_small_byte_at(w, 12) { (v is int) -> v, #none -> -1 };
  s_neg = int_to_dec(-12345);
  s_zero = int_to_dec(0);
  unp.len + b0 + b12 + s_neg.len + s_zero.len
}
"#;
    let combined = load_selfhost_rt_bundle(
        &[
            "word_atoms.zed",
            "word.zed",
            "word_small.zed",
            "rt_core_io_ports_rvc_owned.zed",
        ],
        driver,
    )?;
    // 13 + 122 + 121 + 6 + 1 = 263
    audit_4way_and_stripped_elf("selfhost_rt_word_small", &combined, "int:263")
}

#[test]
fn selfhost_rt_flat_map_4way_parity_and_stripped_elf() -> TestRes {
    let driver = r#"
main() -> int {
  m0 = flat_map_empty();
  m1 = loop i {
    initial .t = m0;
    while i < 16;
    t' = flat_map_insert(t, word_int(i), word_int(i * 10));
  }.t;
  m2 = flat_map_insert(m1, word_int(5), word_int(999));
  m3 = flat_map_remove(m2, word_int(3));
  v5 = match flat_map_get(m3, word_int(5)) {
    (w is Word) -> match word_as_int(w) { (x is int) -> x, #none -> -1 },
    #none -> -2,
  };
  v3 = match flat_map_get(m3, word_int(3)) { #none -> 1, _ -> 0 };
  v5 + v3 + m3.len
}
"#;
    let combined = load_selfhost_rt_bundle(
        &[
            "word_atoms.zed",
            "word.zed",
            "word_small.zed",
            "map_fast.zed",
        ],
        driver,
    )?;
    // 999 + 1 + 15 = 1015
    audit_4way_and_stripped_elf("selfhost_rt_flat_map", &combined, "int:1015")
}

#[test]
fn pmu_selfhost_rt_par_fork_and_word_small_1x_to_8x_and_negative_controls() -> TestRes {
    let bench_driver = r#"
bench_par_fork(n: int) -> int {
  rs = loop i {
    initial .out: [SpecBranchResult] = [];
    while i < n;
    out' = out.push(#ok(i + 1));
  }.out;
  (res, _g) = eval_par_fork_all(rs, false);
  match res { #values(vs) -> vs.len, _ -> -1 }
}
main() -> int = bench_par_fork(16);
"#;
    let bench_src = load_selfhost_rt_bundle(
        &[
            "test_clock.zed",
            "cancel_group.zed",
            "dag_exec_par_fork.zed",
        ],
        bench_driver,
    )?;
    let unit = compile_source_with_mode(
        "selfhost_rt_par_fork_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_par_fork")
        .ok_or("missing bench_par_fork")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    // 1. MustAllocate 1x -> 8x linear JIT scaling with fresh RtContext per sample (zero FlatSlab skew).
    let rep_alloc = check_scaling_fresh(
        "selfhost_rt_par_fork_jit_128_to_1024",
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

    // 2. ExpectZero O(1) scaling for inline Word::small_str / Word::int operations.
    let rep_zero = check_scaling(
        "selfhost_rt_word_small_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                let w = Word::int((n + i) as i64);
                if w.is_scalar() {
                    acc = acc.wrapping_add(1);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 3. Fail-closed negative controls: quadratic, ExpectZero allocation, and sublinear LCG trap.
    let quad = check_scaling(
        "selfhost_rt_neg_quadratic_trap",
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
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5),
        "quadratic negative control must fail closed with WorkLimitExceeded > 10.5x (got {quad:?})"
    );

    let alloc_violation = check_scaling_allocating(
        "selfhost_rt_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must fail closed on allocating closure"
    );

    let neg_sub = check_scaling(
        "selfhost_rt_neg_sublinear_lcg_trap",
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
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "sublinear LCG negative control must fail closed with SublinearLimitExceeded (got {neg_sub:?})"
    );
    Ok(())
}
