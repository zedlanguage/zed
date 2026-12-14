//! Pre-retirement Rust-vs-Selfhost behavioral parity adversarial audit regression suite.
//!
//! Covers every confirmed behavioral discrepancy between `crates/` and `zed/selfhost/`:
//! 1. `@foreign` & special-function exclusion masks in `inline_small.zed` and `scalar_ret.zed`.
//! 2. `ssa_flat_mut.zed` off-by-one `rc == i64::MAX` decrement bound and `LARGE_MODULE_INLINE_CAP`.
//! 3. `contify_scc_analyze.rs` & `contify_scc.zed` `foreign_imports` / `linalg_tags` / `ad_sites`
//!    protection and `#elseHandle` lambda-escape traversal.
//! 4. `stage1_driver/const_eval.zed` fail-closed negative/overflowing shifts and signed 64-bit overflow.
//! 5. `ssa_range_opt.zed` lockstep `ssa_select_opt.rs` pure-select eligibility guards.
//! 6. 4-way differential parity + `zed-benchkit` `1x -> 8x` scaling with negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, RunConfig,
    compile_source, run_jit, verify_differential,
};
use zed_intern::Interner;
use zed_opt::{ContifySccConfig, contify_scc_module};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_zir::{FuncId, ZirFfiPrim, ZirForeignImport};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

static SERIAL: Mutex<()> = Mutex::new(());

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> Result<PathBuf, Box<dyn Error>> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .ok_or_else(|| "missing repo root".into())
}

fn run_zed_release(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Release,
        ..CompileConfig::default()
    };
    let compiled = compile_source(&format!("{name}.zed"), src, cfg)?;
    assert!(
        !compiled.has_errors(),
        "compile failed for {name}:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "heap leak in {name}");
    Ok(out.canonical)
}

fn compile_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let atoms = AtomTable::from_interner(&mut interner);
    Ok(JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?)
}

#[test]
fn bug1_and_bug2_selfhost_inline_small_and_scalar_ret_exclude_foreign_and_specials() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let root = repo_root()?;

    let mut inl_src = fs::read_to_string(root.join("zed/selfhost/opt/inline_small.zed"))?;
    inl_src.push_str(
        r#"
main() -> int {
  mask = inline_build_special_func_mask(
    SpecialFuncTables(
      func_count: 8,
      memoized_funcs: [0],
      intrinsic_funcs: [1],
      c_export_funcs: [2],
      foreign_import_funcs: [3],
      linalg_tag_funcs: [4],
      ad_site_funcs: [5],
      tier_variant_pairs: [(6, 7)],
    ),
  );
  all_masked = loop i {
    initial .ok = true;
    while i < 8;
    ok' = ok && (mask[i] else #outOfBounds -> false);
  }.ok;
  if all_masked && inline_small_self_check() == 0 then 0 else 1
}
"#,
    );
    assert_eq!(run_zed_release("parity_inline_small", &inl_src)?, "int:0");

    let mut sr_src = fs::read_to_string(root.join("zed/selfhost/codegen/scalar_ret.zed"))?;
    sr_src.push_str(
        r#"
main() -> int {
  mask = scalar_ret_build_excluded_mask(
    ScalarRetExclTables(
      func_count: 9,
      memoized_funcs: [0],
      intrinsic_funcs: [1],
      foreign_import_funcs: [2],
      c_export_funcs: [3],
      linalg_tag_funcs: [4],
      ad_site_funcs: [5],
      tier_variant_pairs: [(6, 7)],
      tail_borrow_funcs: [8],
    ),
  );
  all_excl = loop i {
    initial .ok = true;
    while i < 9;
    ok' = ok && (mask[i] else #outOfBounds -> false);
  }.ok;
  if all_excl && scalar_ret_self_check() == 0 then 0 else 1
}
"#,
    );
    assert_eq!(run_zed_release("parity_scalar_ret", &sr_src)?, "int:0");
    Ok(())
}

#[test]
fn bug3_selfhost_ssa_flat_mut_rc_i64_max_and_large_module_cap() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let root = repo_root()?;
    let raw = fs::read_to_string(root.join("zed/selfhost/codegen/ssa_flat_mut.zed"))?;
    let stripped: String = raw
        .lines()
        .filter(|l| !l.trim_start().starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");
    let src = format!(
        r#"
type ValRepr = #unboxedI64 | #boxedWord | #unboxedUnit;
type PrimOp = #recordGet(int) | #recordWith(int) | #strByteLen | #strByteAt | #bytesLen | #bytesGet | #other;
{stripped}
main() -> int {{
  dec_max = rc_qualifies_inline_fast(9223372036854775807, false);
  inc_max = rc_qualifies_inline_fast(9223372036854775807, true);
  inc_lim = rc_qualifies_inline_fast(9223372036854775806, true);
  inc_one = rc_qualifies_inline_fast(1, true);
  dec_one = rc_qualifies_inline_fast(1, false);
  dec_two = rc_qualifies_inline_fast(2, false);
  cap_ok = large_module_inline_cap() == 64 && prefer_inline_fast_path(64) && !prefer_inline_fast_path(65);
  if dec_max && !inc_max && inc_lim && inc_one && !dec_one && dec_two && cap_ok then 0 else 1
}}
"#
    );
    assert_eq!(run_zed_release("parity_ssa_flat_mut", &src)?, "int:0");
    Ok(())
}

#[test]
fn bug4_rust_and_selfhost_contify_scc_protect_foreign_imports() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = concat!(
        "even_s(n: int) -> int = if n <= 0 then 1 else odd_s(n - 1);\n",
        "odd_s(n: int) -> int = if n <= 0 then 0 else even_s(n - 1);\n",
        "main() -> int = even_s(10);\n",
    );
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags);
    let mut elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let baseline = contify_scc_module(&elab.module, &interner, &ContifySccConfig::release())?;
    assert_eq!(
        baseline.stats.sccs_contified, 1,
        "unprotected SCC should contify"
    );

    elab.module.foreign_imports.push(ZirForeignImport {
        func: FuncId(1),
        library: "c".into(),
        symbol: "odd_s_ext".into(),
        isolated: false,
        commutes_all: false,
        params: vec![ZirFfiPrim::I64],
        param_consumes: vec![false],
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    let guarded = contify_scc_module(&elab.module, &interner, &ContifySccConfig::release())?;
    assert_eq!(
        guarded.stats.sccs_contified, 0,
        "SCC containing a @foreign import must never be contified"
    );

    let root = repo_root()?;
    let selfhost_src = fs::read_to_string(root.join("zed/selfhost/opt/contify_scc.zed"))?;
    assert!(selfhost_src.contains("m.foreign_imports"));
    assert!(selfhost_src.contains("m.linalg_tags"));
    assert!(selfhost_src.contains("m.ad_sites"));
    assert!(selfhost_src.contains("#elseHandle("));
    Ok(())
}

#[test]
fn bug5_and_bug6_const_eval_overflow_shifts_and_select_opt_parity() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let root = repo_root()?;

    // Bug 6: ssa_range_opt.zed now mirrors ssa_select_opt.rs guards in full.
    let mut ro_src = fs::read_to_string(root.join("zed/selfhost/codegen/ssa_range_opt.zed"))?;
    ro_src.push_str(
        r#"
main() -> int {
  ok = test_ssa_range_opt_selfhost()
    && max_select_gamma_depth() == 2
    && max_select_arm_ops() == 3
    && !is_pure_select_prim_op(#shl, true, #some(2))
    && !is_pure_select_prim_op(#mod, true, #some(2));
  if ok then 0 else 1
}
"#,
    );
    assert_eq!(
        run_zed_release("parity_ssa_range_select", &ro_src)?,
        "int:0"
    );

    // Bug 5: stage1_driver/const_eval.zed enforces i64 overflow and 0..64 shift bounds.
    let ce_src = fs::read_to_string(root.join("zed/selfhost/stage1_driver/const_eval.zed"))?;
    assert!(ce_src.contains("check_const_i64("));
    assert!(ce_src.contains("shift width out of 0..64 range in top-level constant"));
    assert!(!ce_src.contains("if b >= 0 then b else 0"));
    Ok(())
}

#[test]
fn four_way_differential_parity_cryptosafe_select_euclid_and_primed_loop() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = concat!(
        "@cryptosafe ct_clamp(x: int, lo: int, hi: int) -> int = if x < lo then lo else if x > hi then hi else x;\n",
        "@cryptosafe ct_signum(x: int) -> int = if x < 0 then -1 else if x > 0 then 1 else 0;\n",
        "main() -> int {\n",
        "  total = loop i {\n",
        "    initial .acc = 0;\n",
        "    while i < 64;\n",
        "    v = i - 32;\n",
        "    c = ct_clamp(v * 3, -40, 40);\n",
        "    s = ct_signum(v);\n",
        "    q = v div 7;\n",
        "    r = v mod 7;\n",
        "    sh = shr(c + 64, 2);\n",
        "    acc' = acc + c + s + q + r + sh;\n",
        "  }.acc;\n",
        "  total\n",
        "}\n",
    );
    let compiled = compile_source("parity_4way.zed", src, CompileConfig::default())?;
    assert!(!compiled.has_errors());
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0);

    let speed = verify_differential("parity_4way_speed", src, &OracleConfig::default())?;
    let fast = verify_differential(
        "parity_4way_fast",
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(speed.kernel_canonical, jit_out.canonical);
    assert_eq!(speed.jit_pre_pe_canonical, jit_out.canonical);
    assert_eq!(speed.jit_post_pe_canonical, jit_out.canonical);
    assert_eq!(speed.aot_canonical, jit_out.canonical);
    assert_eq!(fast.kernel_canonical, jit_out.canonical);
    assert_eq!(fast.aot_canonical, jit_out.canonical);
    Ok(())
}

#[test]
fn benchkit_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let require_pmu = std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1");
    let make_hot = |n: usize| {
        format!(
            concat!(
                "@cryptosafe ct_clamp(x: int, lo: int, hi: int) -> int = if x < lo then lo else if x > hi then hi else x;\n",
                "main() -> int = loop i {{\n",
                "  initial acc = 0;\n",
                "  while i < {n};\n",
                "  c = ct_clamp(i - 256, -128, 128);\n",
                "  acc' = acc + bitAnd(c + 256, 511) + (i mod 7);\n",
                "  acc'\n",
                "}};\n",
            ),
            n = n
        )
    };
    let jit_small = compile_jit(&make_hot(1_024))?;
    let jit_large = compile_jit(&make_hot(8_192))?;

    let mut rt = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
    let rep: ScalingReport = check_scaling(
        "parity_audit_zero_alloc_hot_1x_to_8x",
        1_024,
        5,
        |n| if n == 1_024 { &jit_small } else { &jit_large },
        |jit| {
            let w = jit.call_entry(&mut rt).expect("jit call");
            black_box(w);
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    if require_pmu {
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        assert!(rep.work_ratio <= 9.0, "work ratio {:.2}x", rep.work_ratio);
    }

    let alloc_rep = check_scaling(
        "parity_audit_must_alloc_1x_to_8x",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v);
        },
    )?;
    alloc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
