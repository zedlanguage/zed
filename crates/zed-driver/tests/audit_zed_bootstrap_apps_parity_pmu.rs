//! 4-way differential parity (`zed-kernel` == Pre-PE JIT == Post-PE JIT == stripped AOT ELF `< 1 MB`,
//! `0` compiler/debug/RPATH symbols, `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + fail-closed negative-control audit for
//! `zed/{bootstrap,bootstrap_full,compiler,rt,verify,apps}/`.
//!
//! Run with `taskset -c 0 env ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 \
//!   cargo test --profile bench-test -p zed-driver \
//!   --test audit_zed_bootstrap_apps_parity_pmu -- --test-threads=1`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn run_four_way_and_aot(src: &str, tag: &str, expected: i64) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(
        out.as_ref(&ctx.heap)?.as_word().as_int(),
        Some(expected),
        "[{tag}] JIT result mismatch"
    );
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_boot_audit_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn compile_release_jit(
    tag: &str,
    src: &str,
    entry: &str,
    expect_zero_maps: bool,
) -> Result<(JitModule, zed_zir::FuncId, zed_driver::CompiledUnit), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    if expect_zero_maps {
        let makes = res
            .residual_module
            .nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapMake)))
            .count();
        let gets = res
            .residual_module
            .nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapGet)))
            .count();
        assert_eq!(makes, 0, "[{tag}] expected 0 residual MapMake, got {makes}");
        assert_eq!(gets, 0, "[{tag}] expected 0 residual MapGet, got {gets}");
    }
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some(entry))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid, unit))
}

struct BytesFixture {
    ctx: RefCell<RtContext>,
    payload: Option<OwnedWord>,
    expected_len: i64,
}

impl Drop for BytesFixture {
    fn drop(&mut self) {
        if let Some(w) = self.payload.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0, "BytesFixture drop leaked heap");
        }
    }
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

/// 1. 4-way differential parity + stripped AOT ELF `< 1 MB` + `0` compiler/debug symbols
///    across `zed/verify/self_proofs.zed`, `zed/bootstrap/stage1/report.zed`, and
///    `zed/bootstrap/ddc/elf_audit.zed`.
#[test]
fn bootstrap_apps_four_way_parity_and_aot_elf_audit() -> TestRes {
    let self_proofs_src = read_zed_file("zed/verify/self_proofs.zed")?;
    run_four_way_and_aot(&self_proofs_src, "verify_self_proofs", 756)?;

    let report_main = r#"

main() -> int {
  a = s1_json_escape_bytes("ab\n\"\\\t".bytes());
  b = s1_json_escape_bytes("abc123".bytes());
  if a == "ab\\n\\\"\\\\\\t" && b == "abc123" then a.byte_len * 100 + b.byte_len else -1
}
"#;
    let report_src = format!(
        "{}{report_main}",
        read_zed_file("zed/bootstrap/stage1/report.zed")?
    );
    run_four_way_and_aot(&report_src, "bootstrap_stage1_report", 1006)?;

    let elf_audit_main = r#"

main() -> int {
  bad = ddc_audit_elf64_image("NOT_ELF_HEADER_01234567890123456789012345678901234567890123456789".bytes());
  short_img = ddc_audit_elf64_image("ELF".bytes());
  if !bad.ok && bad.error_code == 1 && !short_img.ok && short_img.error_code == 1 {
    201
  } else {
    -1
  }
}
"#;
    let elf_audit_src = format!(
        "{}{elf_audit_main}",
        read_zed_file("zed/bootstrap/ddc/elf_audit.zed")?
    );
    run_four_way_and_aot(&elf_audit_src, "bootstrap_ddc_elf_audit", 201)?;
    Ok(())
}

/// 2. Core-0 Hardware-PMU `1x -> 8x` scaling proving `s1_json_escape_bytes` (fixed from
///    `O(n^2)` string `++` to `O(n)` `.parts.concat("")`) scales linearly with
///    `BytesExpectation::MustAllocate` and `live_objects == 0`.
#[test]
fn pmu_scaling_stage1_report_json_escape_linear() -> TestRes {
    let harness = r#"

make_escape_payload(n: int) -> Bytes = loop i {
  initial .parts: [Utf8String] = [];
  while i < n;
  ch = if i mod 8 == 0 then "\"" else if i mod 8 == 1 then "\n" else "a";
  parts' = parts.push(ch);
}.parts.concat("").bytes();

bench_s1_json_escape(bs: Bytes) -> int = s1_json_escape_bytes(bs).byte_len;
"#;
    let src = format!(
        "{}{harness}",
        read_zed_file("zed/bootstrap/stage1/report.zed")?
    );
    let (jit, bench_fid, unit) =
        compile_release_jit("pmu_s1_json_escape", &src, "bench_s1_json_escape", false)?;
    let make_sym = unit
        .interner
        .get("make_escape_payload")
        .ok_or("missing make_escape_payload")?;

    let rep = check_scaling(
        "bootstrap_s1_json_escape_linear",
        2048,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let n_arg = OwnedWord::int(n as i64);
            let payload = jit
                .call_by_name_owned(make_sym, &mut ctx, &[&n_arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let expected_len = (n + 2 * (n / 8)) as i64;
            BytesFixture {
                ctx: RefCell::new(ctx),
                payload: Some(payload),
                expected_len,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let base_live = ctx.heap.live_objects();
            let arg = fx.payload.as_ref().expect("payload initialized");
            let out = jit
                .call_func_owned(bench_fid, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(-1));
            let len = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(len, fx.expected_len);
            assert_eq!(ctx.heap.live_objects(), base_live);
            black_box(len)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

/// 3. Core-0 Hardware-PMU `1x -> 8x` scaling proving `zed/verify/self_proofs.zed` with our
///    `SP_ERR` singleton-key constant map folds to `0` residual map ops, allocates `0 B`,
///    and scales linearly in `RetiredInstructions`.
#[test]
fn pmu_scaling_self_proofs_const_map_zero_alloc() -> TestRes {
    let harness = r#"

bench_sp_attest(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  bad = if i mod 3 == 0 {
    sp_attest_all_pillars(-1, 8, 40, 6, 2, 0, 0, 12345, 67890).status
  } else if i mod 3 == 1 {
    sp_attest_all_pillars(0, 8, -1, 6, 2, 0, 0, 12345, 67890).status
  } else {
    sp_attest_all_pillars(0, 8, 40, 6, 2, 0, 0, 12345, 67890).pillars_passed
  };
  acc' = acc + bad;
}.acc;
"#;
    let src = format!("{}{harness}", read_zed_file("zed/verify/self_proofs.zed")?);
    let (jit, fid, _unit) =
        compile_release_jit("pmu_self_proofs_const_map", &src, "bench_sp_attest", true)?;

    let rep = check_scaling(
        "verify_self_proofs_const_map_zero_alloc",
        4096,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit
                .call_func_owned(fid, &mut ctx, &[&fx.arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let val = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

/// 4. Fail-closed negative controls verifying the PMU harness rejects quadratic `O(n^2)` work and
///    unexpected heap allocations under `BytesExpectation::ExpectZero`.
#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let alloc_rep = check_scaling(
        "boot_neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "boot_neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
