//! Adversarial codegen & backend audit regressions:
//! 1. Wave O15-B `ssa_o15b_push::prealloc_seeded_array` heap-element RC retention
//!    (prevents UAF / double-free / glibc tcache corruption on seeded 3-push loops).
//! 2. Wave O15-B post-tested `Theta` minimum trip count (`>= 1`) and loop-variant
//!    bound rejection (prevents `FlatVec` heap buffer overflow).
//! 3. Lockstep `alg_wrap_pi` signed-zero parity (`sin(-0.0) == -0.0`,
//!    `tan(-0.0) == -0.0`) across all 4 execution tiers.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_cg_audit_{tag}_{}_{}",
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

fn compile_dot(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    if unit.has_errors() || unit.diagnostics.warning_count() > 0 {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(unit)
}

fn run_jit_unary_int(tag: &str, src: &str, entry: &str, arg: i64) -> Result<i64, Box<dyn Error>> {
    let unit = compile_dot(tag, src)?;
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
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym = unit
        .interner
        .get(entry)
        .ok_or_else(|| format!("missing symbol `{entry}`"))?;
    let a = OwnedWord::int(arg);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[&a])?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or_else(|| format!("expected int return from {entry}"))?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {entry}");
    Ok(val)
}

fn verify_4way_int(tag: &str, src: &str, expected: i64) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    let want = format!("int:{expected}");
    assert_eq!(rep.kernel_canonical, want, "kernel mismatch in {tag}");
    assert_eq!(rep.jit_pre_pe_canonical, want, "pre-PE mismatch in {tag}");
    assert_eq!(rep.jit_post_pe_canonical, want, "post-PE mismatch in {tag}");
    assert_eq!(rep.aot_canonical, want, "AOT oracle mismatch in {tag}");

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
        "stripped AOT ELF for {tag} exceeded 1 MiB: {} bytes",
        bytes.len()
    );
    let info = inspect_elf64(&bytes)?;
    for sym in &info.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.contains(denied),
                "forbidden compiler symbol `{}` matching `{denied}` in {tag}",
                sym.name
            );
        }
    }
    let out = Command::new(&exe_path).output()?;
    assert!(out.status.success(), "AOT ELF {tag} failed: {:?}", out);
    let stdout = String::from_utf8(out.stdout)?.trim().to_string();
    let num_str = stdout.strip_prefix("int:").unwrap_or(&stdout);
    let got: i64 = num_str.parse()?;
    assert_eq!(got, expected, "AOT ELF mismatch in {tag}");
    Ok(())
}

#[test]
fn o15b_seeded_heap_elem_three_push_loop_4way_parity_no_uaf() -> TestRes {
    let src = r#"
struct ScopeId { raw: int }
struct Span { lo: int, hi: int }

build_scopes(n: int) -> int {
  root_sc = #some(ScopeId(raw: 7));
  root_sp = Span(lo: 11, hi: 29);
  st = loop i {
    initial .ps: [#none | #some(ScopeId)] = [root_sc];
    initial .ds: [int] = [0];
    initial .ss: [Span] = [root_sp];
    while i < n;
    ps' = ps.push(#some(ScopeId(raw: i + 1)));
    ds' = ds.push(i + 1);
    ss' = ss.push(Span(lo: i, hi: i + 2));
  };
  p0 = match st.ps[0] else #outOfBounds -> #none {
    #some(sc) -> sc.raw,
    #none -> -1,
  };
  plast = match st.ps[n] else #outOfBounds -> #none {
    #some(sc) -> sc.raw,
    #none -> -1,
  };
  s0 = st.ss[0] else #outOfBounds -> Span(lo: 0, hi: 0);
  slast = st.ss[n] else #outOfBounds -> Span(lo: 0, hi: 0);
  dlast = st.ds[n] else #outOfBounds -> -1;
  p0 + plast + s0.lo + s0.hi + slast.lo + slast.hi + dlast + st.ps.len + st.ds.len + st.ss.len
}

main() -> int = build_scopes(128);
"#;
    // n = 128: p0=7, plast=128, s0=(11,29), slast=(127,129), dlast=128, lens=129*3=387
    let expected = 7 + 128 + 11 + 29 + 127 + 129 + 128 + 129 * 3;
    assert_eq!(
        run_jit_unary_int("o15b_seeded_heap_jit", src, "build_scopes", 128)?,
        expected
    );
    verify_4way_int("o15b_seeded_heap_3push", src, expected)
}

#[test]
fn o15b_post_tested_theta_zero_trip_and_loop_variant_bound_4way_parity() -> TestRes {
    let src = r#"
grow_variant(n: int) -> int {
  xs = loop {
    initial i = 0;
    initial lim = 2;
    initial .arr: [int] = [10];
    while i < lim;
    arr' = arr.push(i);
    lim' = if i < n then lim + 1 else lim;
    i' = i + 1;
  }.arr;
  xs.len + (xs[xs.len - 1] else #outOfBounds -> 0)
}

zero_trip_seed(n: int) -> int {
  xs = loop {
    initial i = 5;
    initial .arr: [int] = [42];
    while i < n;
    arr' = arr.push(i);
    i' = i + 1;
  }.arr;
  xs.len * 100 + (xs[0] else #outOfBounds -> 0)
}

main() -> int = grow_variant(12) + zero_trip_seed(5);
"#;
    // grow_variant(12): i=0..13 (14 pushes, last elem 13), len=15 -> 15 + 13 = 28
    // zero_trip_seed(5): while i < 5 with i=5 runs 0 times -> len=1, xs[0]=42 -> 142
    assert_eq!(
        run_jit_unary_int("o15b_grow_jit", src, "grow_variant", 12)?,
        28
    );
    assert_eq!(
        run_jit_unary_int("o15b_zero_jit", src, "zero_trip_seed", 5)?,
        142
    );
    verify_4way_int("o15b_theta_bounds", src, 28 + 142)
}

#[test]
fn signed_zero_sin_and_tan_4way_bit_exact_parity() -> TestRes {
    let src = r#"
check_signed_zero(k: int) -> int {
  scale = if k > 0 then 1.0 else 2.0;
  nz = -0.0 * scale;
  pz = 0.0 * scale;
  s_neg = sin(nz);
  s_pos = sin(pz);
  t_neg = tan(nz);
  t_pos = tan(pz);
  c_neg = cos(nz);
  b0 = if s_neg == 0.0 && 1.0 / s_neg < 0.0 then 1 else 0;
  b1 = if s_pos == 0.0 && 1.0 / s_pos > 0.0 then 2 else 0;
  b2 = if t_neg == 0.0 && 1.0 / t_neg < 0.0 then 4 else 0;
  b3 = if t_pos == 0.0 && 1.0 / t_pos > 0.0 then 8 else 0;
  b4 = if c_neg == 1.0 then 16 else 0;
  b0 + b1 + b2 + b3 + b4
}

main() -> int = check_signed_zero(1);
"#;
    assert_eq!(
        run_jit_unary_int("signed_zero_jit", src, "check_signed_zero", 1)?,
        31
    );
    verify_4way_int("signed_zero_sin_tan", src, 31)
}
