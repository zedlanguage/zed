//! Wave O15 & O15-B C-parity optimization integration, CLIF, 4-way differential
//! parity, negative-control, and AOT ELF binary verification suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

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

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_o15_{tag}_{}_{}",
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

fn run_jit_int(tag: &str, src: &str, entry: &str) -> Result<i64, Box<dyn Error>> {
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

fn verify_four_way(tag: &str, src: &str, expected: i64) -> TestRes {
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

#[test]
fn wave_o15_leaf_inline_4way_and_clif() -> TestRes {
    let src = r#"
clamp_pos(x: int) -> int = if x < 0 { 0 } else { x };
mix(a: int, b: int) -> int = clamp_pos(a * 3 - b) + clamp_pos(b - a);
rec_sum(n: int, acc: int) -> int = if n <= 0 { acc } else { rec_sum(n - 1, acc + n) };

main() -> int {
  total = loop i {
    initial .acc: int = 0;
    while i < 40;
    acc' = acc + mix(i, 15);
  }.acc;
  total + rec_sum(10, 0)
}
"#;
    let clif = clif_of("o15_leaf_inline_clif", src)?;
    assert!(clif.contains("function "), "expected CLIF output");
    verify_four_way("o15_leaf_inline", src, 1960)
}

#[test]
fn wave_o15_boxed_f64_arith_cmp_and_slow_fallback_4way() -> TestRes {
    let src = r#"
boxed_arith(a: f64, b: f64) -> f64 = ((a + b) * (a - b)) / (b + 1.0);
boxed_cmp(a: f64, b: f64) -> int {
  s0 = if a < b { 1 } else { 0 };
  s1 = if a <= b { 2 } else { 0 };
  s2 = if a > b { 4 } else { 0 };
  s3 = if a >= b { 8 } else { 0 };
  s4 = if a == b { 16 } else { 0 };
  s5 = if a != b { 32 } else { 0 };
  s0 + s1 + s2 + s3 + s4 + s5
}
wrap_pair(x: f64, y: f64) -> (f64, f64) = (x, y);

main() -> int {
  p1 = wrap_pair(2.5, 1.5);
  p2 = wrap_pair(4.0, 2.5);
  v = match p1 { (a, b) -> boxed_arith(a, b) };
  c1 = match p1 { (a, b) -> boxed_cmp(b, a) };
  c2 = match p1 { (a, _) -> match p2 { (_, d) -> boxed_cmp(a, d) } };
  c3 = match p2 { (c, _) -> match p1 { (_, b) -> boxed_cmp(c, b) } };
  v_ok = if v > 1.5 { 160 } else { 0 };
  v_ok + c1 * 1000 + c2 * 100 + c3 * 10
}
"#;
    verify_four_way("o15_boxed_f64", src, 38200)
}

#[test]
fn wave_o15_checked_i64_overflow_and_bool_binops_4way() -> TestRes {
    let src = r#"
bool_mix(a: bool, b: bool) -> int {
  x = (a && b) || (!a && b);
  y = (a == b) && (a != (!b));
  if x && y { 1 } else { if x || y { 2 } else { 3 } }
}

chk_ops(x: int[0..=9000000000000000000], y: int[0..=4000000000]) -> bool {
  ov_add = x + x;
  ov_sub = (-x) - x;
  ov_mul = y * y;
  (ov_add > x) && (ov_sub < -x) && (ov_mul == 9000000000000000000)
}

main() -> int {
  ok = chk_ops(9000000000000000000, 3000000000);
  b = bool_mix(true, true)
    + bool_mix(true, false) * 10
    + bool_mix(false, true) * 100
    + bool_mix(false, false) * 1000;
  if ok { b } else { -1 }
}
"#;
    verify_four_way("o15_checked_i64_bool", src, 2231)
}

#[test]
fn wave_o15b_self_tail_licm_flat_arrays_4way() -> TestRes {
    let src = r#"
sum_int_tail(arr: [int], i: int, n: int, acc: int) -> int =
  if i >= n { acc } else {
    v = arr[i] else #outOfBounds -> 0;
    sum_int_tail(arr, i + 1, n, acc + v)
  };

sum_f64_tail(arr: [f64], i: int, n: int, acc: f64) -> f64 =
  if i >= n { acc } else {
    v = arr[i] else #outOfBounds -> 0.0;
    sum_f64_tail(arr, i + 1, n, acc + v)
  };

main() -> int {
  ia = [10, 20, 30, 40];
  fa = [1.5, 2.5, 3.5, 4.5];
  s1 = sum_int_tail(ia, 0, 4, 0);
  s2 = sum_f64_tail(fa, 0, 4, 0.0);
  s1 + (if s2 == 12.0 { 12 } else { 0 })
}
"#;
    let clif = clif_of("o15b_self_tail_clif", src)?;
    assert!(clif.contains("function "));
    verify_four_way("o15b_self_tail_licm", src, 112)
}

#[test]
fn wave_o15b_borrowed_tuple_get_and_negative_controls_4way() -> TestRes {
    let src = r#"
inspect_pair(p: (int, int)) -> int =
  match p { (a, b) -> a + b * 3 };

escape_pair(p: (Utf8String, Utf8String)) -> [Utf8String] =
  match p { (a, b) -> [a, b] };

main() -> int {
  total = loop i {
    initial .acc: int = 0;
    while i < 50;
    p = (i, i + 1);
    acc' = acc + inspect_pair(p);
  }.acc;
  e = escape_pair(("hi", "ok"));
  s0 = e[0] else #outOfBounds -> "";
  s1 = e[1] else #outOfBounds -> "";
  total + len(s0) + len(s1)
}
"#;
    verify_four_way("o15b_borrowed_tuple", src, 5054)
}

#[test]
fn wave_o15b_seeded_prealloc_fast_push_and_cow_negative_4way() -> TestRes {
    let src = r#"
build_seeded_int(n: int[1..=1000]) -> [int] {
  loop i {
    initial .out: [int] = [n - 2, n + 8];
    while i < n;
    out' = out.push(i * 2 + 1);
  }.out
}

build_seeded_f64_gamma(n: int[1..=1000], flag: bool) -> [f64] {
  x = if flag { 1.5 } else { 2.5 };
  seed = [x];
  if flag {
    loop i {
      initial .out: [f64] = seed;
      while i < n;
      out' = out.push(0.5);
    }.out
  } else {
    loop i {
      initial .out: [f64] = [x, x + 1.0];
      while i <= n;
      out' = out.push(0.5);
    }.out
  }
}

build_seeded_word(n: int[1..=1000]) -> int {
  res = loop i {
    initial .out: [Utf8String] = ["seed"];
    while i < n;
    out' = out.push("x");
  }.out;
  len(res)
}

shared_cow_control(n: int[1..=1000]) -> int {
  base = [7, 8];
  a = loop i {
    initial .cur: [int] = base;
    while i < n;
    cur' = cur.push(i);
  }.cur;
  b0 = base[0];
  b1 = base[1];
  b0 + b1 + len(base) * 100 + len(a)
}

main() -> int {
  a = build_seeded_int(12);
  b = build_seeded_f64_gamma(10, true);
  c = build_seeded_f64_gamma(10, false);
  w = build_seeded_word(8);
  cow = shared_cow_control(6);
  a0 = a[0] else #outOfBounds -> 0;
  a13 = a[13] else #outOfBounds -> 0;
  b0 = b[0] else #outOfBounds -> 0.0;
  b_ok = if b0 == 1.5 { 15 } else { 0 };
  a0 + a13 + b_ok + len(c) + w + cow
}
"#;
    verify_four_way("o15b_seeded_prealloc", src, 293)
}

#[test]
fn wave_o15b_shallow_tuple2_tree_alloc_drop_4way() -> TestRes {
    let src = r#"
type Tree = #leaf | (Tree, Tree);

make_tree(d: int) -> Tree =
  if d <= 0 { #leaf } else { (make_tree(d - 1), make_tree(d - 1)) };

check_tree(t: Tree) -> int =
  match t {
    #leaf -> 1,
    (l, r) -> 1 + check_tree(l) + check_tree(r),
  };

main() -> int {
  loop i {
    initial .acc: int = 0;
    while i < 8;
    t = make_tree(6);
    acc' = acc + check_tree(t);
  }.acc
}
"#;
    verify_four_way("o15b_shallow_tuple2", src, 1016)
}

#[test]
fn wave_o15b_range_fusion_and_bool_order_4way() -> TestRes {
    let src = r#"
in_band(x: int[0..=200], a: bool, b: bool) -> int {
  ok = (x >= 10) && (x <= 50);
  eq = (a == b) || (a != b);
  (if ok { 100 } else { 0 }) + (if eq { 15 } else { 0 })
}
main() -> int = in_band(25, false, true) + in_band(5, true, false);
"#;
    verify_four_way("o15b_range_bool", src, 130)
}

#[test]
fn wave_o15b_seeded_non_push_accumulator_4way() -> TestRes {
    let src = r#"
keep_seeded_no_push(n: int[1..=100]) -> int {
  r = loop i {
    initial .a: [int] = [10, 20];
    initial .b: [int] = [3, 4];
    while i < n;
    a' = a.push(i);
    b' = if i == 0 { [5, 6] } else { b };
  };
  len(r.a) + len(r.b)
}
main() -> int = keep_seeded_no_push(8);
"#;
    verify_four_way("o15b_seeded_no_push", src, 12)
}
