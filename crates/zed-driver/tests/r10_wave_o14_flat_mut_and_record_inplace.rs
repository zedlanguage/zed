//! Wave O14 integration, CLIF, 4-way differential parity, shared-COW negative
//! controls, `zed-benchkit` `1x -> 8x` scaling, and selfhost lockstep suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{WorkExpectation, WorkMetric, black_box, check_scaling_fresh};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    dump_module_clif, emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_o14_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn compile_dot(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(unit)
}

fn clif_of(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_dot(tag, src)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?)
}

fn compile_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?)
}

fn run_jit_int(tag: &str, src: &str, entry: &str) -> Result<i64, Box<dyn Error>> {
    let unit = compile_dot(tag, src)?;
    let jit = compile_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym = unit
        .interner
        .get(entry)
        .ok_or_else(|| format!("missing symbol `{entry}`"))?;
    let args: [&OwnedWord; 0] = [];
    let out = jit.call_by_name_owned(sym, &mut ctx, &args)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or_else(|| format!("expected int return from {entry}"))?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {entry}");
    Ok(val)
}

fn build_and_run_aot_int(tag: &str, src: &str) -> Result<(i64, usize), Box<dyn Error>> {
    let unit = compile_dot(tag, src)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join("app");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let bytes = fs::read(&exe_path)?;
    assert!(
        (bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF too large: {} bytes",
        bytes.len()
    );
    let elf = inspect_elf64(&bytes)?;
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.contains(denied),
                "leaked compiler symbol `{}` matching `{denied}`",
                sym.name
            );
        }
    }
    let out = Command::new(&exe_path).output()?;
    assert!(out.status.success(), "AOT binary failed: {:?}", out.stderr);
    let stdout = String::from_utf8(out.stdout)?.trim().to_string();
    let num_str = stdout.strip_prefix("int:").unwrap_or(&stdout);
    Ok((num_str.parse::<i64>()?, bytes.len()))
}

fn verify_four_way(src: &str, expected: i64, tag: &str) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    let want = format!("int:{expected}");
    assert_eq!(rep.kernel_canonical, want, "kernel mismatch in {tag}");
    assert_eq!(rep.jit_pre_pe_canonical, want, "pre-PE mismatch in {tag}");
    assert_eq!(rep.jit_post_pe_canonical, want, "post-PE mismatch in {tag}");
    assert_eq!(rep.aot_canonical, want, "AOT oracle mismatch in {tag}");
    assert_eq!(run_jit_int(tag, src, "main")?, expected, "JIT in {tag}");
    let (aot_val, _) = build_and_run_aot_int(tag, src)?;
    assert_eq!(aot_val, expected, "AOT in {tag}");
    Ok(())
}

const RECORD_INPLACE_SRC: &str = r#"
record_loop(n: int[1..=200000]) -> int {
  st0 = { a: 0, b: 1, c: 2, d: 3 };
  fin = loop i {
    initial .r: { a: int, b: int, c: int, d: int } = st0;
    while i < n;
    na = r.a + r.b;
    nb = r.c + 1;
    r1 = r with { a = na };
    r' = r1 with { b = nb };
  }.r;
  fin.a + fin.b + fin.c + fin.d
}
main() -> int = record_loop(1000);
"#;

const STR_BYTES_SRC: &str = r#"
local scan_str(s: Utf8String) -> int {
  n = s.byte_len;
  loop i {
    initial .acc = 0;
    while i < n;
    b = s.byte_at(i) else #outOfBounds -> 0;
    acc' = acc + b;
  }.acc
}
local scan_bytes(bs: Bytes) -> int {
  n = bs.len;
  loop i {
    initial .acc = 0;
    while i < n;
    b = bs[i] else #outOfBounds -> 0;
    acc' = acc + b;
  }.acc
}
str_bytes_bench(n: int[1..=200000]) -> int {
  short_s = "abcdefghij";
  long_s = "0123456789abcdefghijklmnopqrstuvwxyz";
  short_b = Bytes(10, 20, 30, 40, 50, 60, 70, 80, 90, 100);
  long_b = short_b ++ short_b;
  sl_b = long_b.slice(2, 10);
  oob_s = short_s.byte_at(99) else #outOfBounds -> 7;
  oob_b = short_b[99] else #outOfBounds -> 11;
  base = scan_str(short_s) + scan_str(long_s) + scan_bytes(short_b) + scan_bytes(long_b) + scan_bytes(sl_b) + oob_s + oob_b;
  loop i {
    initial .acc = 0;
    while i < n;
    b = long_s.byte_at(i mod 36) else #outOfBounds -> 0;
    acc' = acc + b;
  }.acc + base
}
main() -> int = str_bytes_bench(200);
"#;

const COW_AND_FALLBACK_SRC: &str = r#"
local shared_cow_check(x: int) -> int {
  r1 = { a: x, b: x + 1, label: "hello_world_long_string" };
  r2 = r1;
  r3 = r2 with { a = 999 };
  r4 = r3 with { label = "updated_heap_label_value" };
  r5 = r1 with { b = 42 };
  r1.a * 1000 + r5.b * 10 + r4.a
}
local dyn_idx_check(s: Utf8String, k: int | bool) -> int {
  idx = match k { true -> 1, false -> 2, n -> n };
  s.byte_at(idx) else #outOfBounds -> -1
}
main() -> int {
  c1 = shared_cow_check(7);
  c2 = dyn_idx_check("abcdef012345", 8);
  c3 = dyn_idx_check("0123456789abcdef0123", 15);
  c4 = dyn_idx_check("hi", 50);
  c1 + c2 + c3 + c4
}
"#;

const CONST_ACCESS_SRC: &str = r#"
const_record_str(n: int[1..=200000]) -> int {
  r = { a: n, b: 10, c: 20, d: 30 };
  s = "0123456789abcdefghijklmnopqrstuvwxyz";
  b = s.byte_at(5) else #outOfBounds -> 0;
  r.a + r.d + s.byte_len + b
}
main() -> int = const_record_str(100);
"#;

#[test]
fn clif_proves_o14_c_abi_calls_eliminated() -> TestRes {
    let rec_clif = clif_of("o14_rec_clif", RECORD_INPLACE_SRC)?;
    assert!(
        rec_clif.contains("iconst.i64 24")
            && rec_clif.contains("imul")
            && rec_clif.contains("cold:"),
        "RecordGet/RecordWith missing inline O(log F) search or cold fallback:\n{rec_clif}"
    );

    let sb_clif = clif_of("o14_sb_clif", STR_BYTES_SRC)?;
    assert!(
        sb_clif.contains("uload8") && sb_clif.contains("cold:"),
        "StrByteAt/BytesGet missing inline SmallString/RopeLeaf fast path:\n{sb_clif}"
    );

    // Negative control: simple scalar function must NOT emit record binary-search stride 24.
    let neg_clif = clif_of(
        "o14_neg_clif",
        "main() -> int { x = 7; if x > 3 then x + 1 else 0 }",
    )?;
    assert!(
        !neg_clif.contains("imul") && !neg_clif.contains("iconst.i64 24"),
        "negative control unexpectedly emitted record search"
    );
    Ok(())
}

#[test]
fn four_way_parity_record_str_bytes_and_cow_fallbacks() -> TestRes {
    let exp_rec = run_jit_int("rec_ref", RECORD_INPLACE_SRC, "main")?;
    verify_four_way(RECORD_INPLACE_SRC, exp_rec, "record_inplace")?;

    let exp_sb = run_jit_int("sb_ref", STR_BYTES_SRC, "main")?;
    verify_four_way(STR_BYTES_SRC, exp_sb, "str_bytes_fast")?;

    // Shared COW negative control: r1.a must remain 7 (not 999!), r5.b == 42, r4.a == 999.
    let exp_cow = run_jit_int("cow_ref", COW_AND_FALLBACK_SRC, "main")?;
    verify_four_way(COW_AND_FALLBACK_SRC, exp_cow, "cow_and_fallback")?;
    assert_eq!(exp_cow, 7 * 1000 + 42 * 10 + 999 + 50 + 102 - 1);
    Ok(())
}

#[test]
fn benchkit_scaling_and_negative_controls() -> TestRes {
    let require_pmu = std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1");

    // 1. O(N) linear scaling for in-place RecordWith loop (`1x -> 8x`)
    let rec_unit = compile_dot("scale_rec", RECORD_INPLACE_SRC)?;
    let rec_jit = compile_jit(&rec_unit)?;
    let rec_sym = rec_unit
        .interner
        .get("record_loop")
        .ok_or("missing record_loop")?;
    let lin_rep = check_scaling_fresh(
        "o14_record_inplace_linear",
        256,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut ctx, n)| {
            let arg = OwnedWord::int(black_box(n));
            let Ok(out) = rec_jit.call_by_name_owned(rec_sym, &mut ctx, &[&arg]) else {
                return (ctx, -1);
            };
            let v = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0, "RC leak in record_loop");
            (ctx, black_box(v))
        },
    )?;
    if require_pmu {
        assert!(
            matches!(lin_rep.metric, WorkMetric::RetiredInstructions),
            "ZED_BENCH_REQUIRE_PMU=1 requested hardware PMU"
        );
    }
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    // Negative control: O(1) bound MUST reject the O(N) workload.
    assert!(
        lin_rep
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "negative control: linear workload unexpectedly passed O(1) bound"
    );

    // 2. O(1) constant scaling for RecordGet + StrByteLen + StrByteAt (`1x -> 8x`)
    let c_unit = compile_dot("scale_const", CONST_ACCESS_SRC)?;
    let c_jit = compile_jit(&c_unit)?;
    let c_sym = c_unit
        .interner
        .get("const_record_str")
        .ok_or("missing const_record_str")?;
    let const_rep = check_scaling_fresh(
        "o14_const_record_str_o1",
        256,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut ctx, n)| {
            let arg = OwnedWord::int(black_box(n));
            let Ok(out) = c_jit.call_by_name_owned(c_sym, &mut ctx, &[&arg]) else {
                return (ctx, -1);
            };
            let v = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0, "RC leak in const_record_str");
            (ctx, black_box(v))
        },
    )?;
    const_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    // Negative control: O(N) linear bound MUST reject the O(1) workload.
    assert!(
        const_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 3.5 })
            .is_err(),
        "negative control: O(1) workload unexpectedly passed Linear bound"
    );
    Ok(())
}

#[test]
fn selfhost_o14_lockstep_hygiene() -> TestRes {
    let rel = "zed/selfhost/codegen/ssa_flat_mut.zed";
    let src = fs::read_to_string(repo_root().join(rel))?;
    assert!(
        src.contains("Mirrors: crates/zed-codegen/src/ssa_flat_mut.rs"),
        "{rel} missing Mirrors header"
    );
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "{rel} > 500 LOC ({})", lines.len());
    for (i, line) in lines.iter().enumerate() {
        assert!(
            line.chars().count() <= 110,
            "{rel}:{} > 110 cols ({})",
            i + 1,
            line.chars().count()
        );
    }
    let canon = format_source_canonical_with_mode(FileId(0), &src, DotAssign)?;
    assert_eq!(src, canon.formatted, "{rel} is not 0-drift CanonFmt");
    Ok(())
}
