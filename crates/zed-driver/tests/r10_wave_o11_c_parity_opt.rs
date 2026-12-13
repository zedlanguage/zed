//! Wave O11 compiler-pushdown C-parity integration, CLIF, differential parity,
//! `zed-benchkit` scaling, and negative-control test suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{WorkExpectation, black_box, check_scaling_fresh};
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
            "zed_r10_o11_{tag}_{}_{}",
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

const REGEX_SRC: &str = r#"
local step_dfa(st: int[0..=3], ch: int) -> int[0..=3] = match st {
  0 -> match ch { 97 -> 1, 98 -> 0, 99 -> 2, _ -> 0 },
  1 -> match ch { 97 -> 1, 98 -> 2, 99 -> 3, _ -> 0 },
  2 -> match ch { 97 -> 3, 98 -> 2, 99 -> 0, _ -> 1 },
  _ -> match ch { 97 -> 1, 98 -> 0, 99 -> 3, _ -> 2 },
};
regex_bench(n: int[1..=200000]) -> int {
  buf = loop i {
    initial .a: [int] = [];
    while i < n;
    a' = a.push(97 + ((i * 7 + 3) mod 4));
  }.a;
  loop i {
    initial st: int[0..=3] = 0;
    initial .hits = 0;
    while i < n;
    ch = buf[i] else #outOfBounds -> 0;
    ns = step_dfa(st, ch);
    st' = ns;
    hits' = hits + (if ns == 3 then 1 else 0);
  }.hits
}
main() -> int = regex_bench(2000);
"#;

const SIEVE_SRC: &str = r#"
sieve_count(n: int[2..=200000]) -> int {
  arr0 = loop i {
    initial .a: [int] = [];
    while i <= n;
    a' = a.push(1);
  }.a;
  marked = loop p {
    initial .a = arr0;
    while p * p <= n;
    if p >= 2 {
      is_p = a[p] else #outOfBounds -> 0;
      if is_p == 1 {
        a' = loop _k {
          initial j = p * p;
          initial .s = a;
          while j <= n;
          s' = s.set(j, 0) else #outOfBounds -> [];
          j' = j + p;
        }.s;
      };
    };
  }.a;
  loop i {
    initial .cnt = 0;
    while i <= n;
    if i >= 2 {
      v = marked[i] else #outOfBounds -> 0;
      cnt' = cnt + v;
    };
  }.cnt
}
main() -> int = sieve_count(2000);
"#;

const JSON_PARSE_SRC: &str = r#"
local parse_uint(s: [int], pos: int[0..=200000], len: int[0..=200000]) -> (int, int) {
  st = loop _k {
    initial .p = pos;
    initial .v = 0;
    while p < len;
    b = s[p] else #outOfBounds -> 0;
    if b >= 48 && b <= 57 { v' = v * 10 + (b - 48); p' = p + 1; } else { break; };
  };
  (st.p, st.v)
}
local parse_token(s: [int], pos: int[0..=200000], len: int[0..=200000]) -> (int, int) {
  b = s[pos] else #outOfBounds -> 0;
  match b {
    32 -> (pos + 1, 0), 9 -> (pos + 1, 0), 10 -> (pos + 1, 0), 13 -> (pos + 1, 0),
    44 -> (pos + 1, 1), 58 -> (pos + 1, 2), 91 -> (pos + 1, 3), 93 -> (pos + 1, 4),
    123 -> (pos + 1, 5), 125 -> (pos + 1, 6), 34 -> (pos + 1, 7),
    _ -> if b >= 48 && b <= 57 { parse_uint(s, pos, len) } else { (pos + 1, 0) },
  }
}
json_bench(n: int[1..=200000]) -> int {
  buf = loop i {
    initial .a: [int] = [];
    while i < n;
    ch = match (i mod 12) {
      0 -> 123, 1 -> 34, 2 -> 58, 3 -> 49, 4 -> 50, 5 -> 51,
      6 -> 44, 7 -> 91, 8 -> 52, 9 -> 53, 10 -> 93, _ -> 125,
    };
    a' = a.push(ch);
  }.a;
  loop _k {
    initial pos: int[0..=200000] = 0;
    initial .acc = 0;
    while pos < n;
    (np, dv) = parse_token(buf, pos, n);
    pos' = if np > pos && np <= n then np else n;
    acc' = acc + dv;
  }.acc
}
main() -> int = json_bench(1200);
"#;

const MERGESORT_SRC: &str = r#"
local merge_run(
  src: [int], dst: [int], left: int[0..=20000], mid: int[0..=20000], right: int[0..=20000],
) -> [int] = loop _k {
  initial i = left;
  initial j = mid;
  initial k = left;
  initial .out = dst;
  while k < right;
  take_left = if i < mid {
    if j >= right { true } else {
      vi = src[i] else #outOfBounds -> 0;
      vj = src[j] else #outOfBounds -> 0;
      vi <= vj
    }
  } else { false };
  if take_left {
    vi = src[i] else #outOfBounds -> 0;
    out' = out.set(k, vi) else #outOfBounds -> [];
    i' = i + 1; k' = k + 1;
  } else {
    vj = src[j] else #outOfBounds -> 0;
    out' = out.set(k, vj) else #outOfBounds -> [];
    j' = j + 1; k' = k + 1;
  };
}.out;
mergesort_bench(n: int[1..=20000]) -> int {
  a0 = loop i {
    initial .a: [int] = [];
    initial x = 1234567;
    while i < n;
    nx = (x * 1103515245 + 12345) mod 2147483647;
    a' = a.push(nx); x' = nx;
  }.a;
  b0 = loop i { initial .b: [int] = []; while i < n; b' = b.push(0); }.b;
  sorted = loop _p {
    initial width: int[1..=40000] = 1;
    initial .src = a0;
    initial .dst = b0;
    while width < n;
    next_dst = loop _r {
      initial left: int[0..=20000] = 0;
      initial .d = dst;
      while left < n;
      mid = min(left + width, n);
      right = min(left + width * 2, n);
      d' = merge_run(src, d, left, mid, right);
      left' = right;
    }.d;
    src' = next_dst; dst' = src; width' = min(width * 2, 40000);
  }.src;
  v0 = sorted[0] else #outOfBounds -> 0;
  vn = sorted[n - 1] else #outOfBounds -> 0;
  v0 + vn
}
main() -> int = mergesort_bench(512);
"#;

#[test]
fn clif_proves_o11_bottlenecks_eliminated() -> TestRes {
    let rx_clif = clif_of("clif_rx", REGEX_SRC)?;
    let step_fn = rx_clif
        .split("\nfunction ")
        .nth(1)
        .ok_or("missing step_dfa function in CLIF")?;
    assert!(step_fn.contains("br_table"), "step_dfa missing br_table");
    assert!(step_fn.contains("symbol_value"), "step_dfa missing LUT");
    assert!(
        !step_fn.contains("call fn"),
        "step_dfa still contains C-ABI call:\n{step_fn}"
    );

    let sv_clif = clif_of("clif_sv", SIEVE_SRC)?;
    assert!(sv_clif.contains("smulhi"), "sieve missing inline smulhi");
    assert!(sv_clif.contains("cold:"), "sieve missing cold fallbacks");

    let js_clif = clif_of("clif_js", JSON_PARSE_SRC)?;
    assert!(js_clif.contains("smulhi"), "json_parse missing smulhi");
    assert!(js_clif.contains("cold:"), "json_parse missing cold blocks");

    let neg_clif = clif_of(
        "clif_neg",
        "main() -> int { x = 7; if x > 3 then 1 else 0 }",
    )?;
    assert!(
        !neg_clif.contains("br_table"),
        "negative control unexpected br_table"
    );
    Ok(())
}

#[test]
fn four_way_parity_all_o11_benchmarks() -> TestRes {
    verify_four_way(REGEX_SRC, 250, "regex_match")?;
    verify_four_way(SIEVE_SRC, 303, "primes_sieve")?;
    verify_four_way(JSON_PARSE_SRC, 19600, "json_parse")?;
    let expected_ms = run_jit_int("ms_ref", MERGESORT_SRC, "main")?;
    verify_four_way(MERGESORT_SRC, expected_ms, "mergesort")?;
    Ok(())
}

#[test]
fn boxed_int_overflow_and_dynamic_fallback_parity() -> TestRes {
    let src = r#"
local dyn_eq(a: int | Utf8String, b: int | Utf8String) -> int {
  same = a == b;
  diff = a != b;
  (if same then 1 else 0) + (if diff then 2 else 0)
}
local boxed_cmp(x: int, y: int, flag: bool) -> bool | int = if flag then x < y else 0;
local big_ops(x: int, y: int) -> int {
  p = x * y;
  q = p + x;
  r = q - y;
  c1 = if r > x then 1 else 0;
  c2 = if r >= y then 2 else 0;
  c3 = if x < r then 4 else 0;
  c4 = if y <= r then 8 else 0;
  c5 = if r == r then 16 else 0;
  c6 = if r != 0 then 32 else 0;
  c7 = if p == 0 then 64 else 0;
  c8 = if 0 < r then 128 else 0;
  c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8
}
local shared_tuple_take(x: int) -> int {
  t = (x, x + 1);
  t2 = t;
  (a, b) = t;
  (c, d) = t2;
  a + b + c + d
}
main() -> int {
  big = 9000000000000000000;
  m1 = big_ops(big, 3);
  m2 = big_ops(10, 20);
  d1 = dyn_eq(10, 20);
  d2 = dyn_eq("hi", "hi");
  d3 = dyn_eq(10, "hi");
  b1 = match boxed_cmp(3, 5, true) { true -> 1, false -> 2, _ -> 3 };
  b2 = match boxed_cmp(big, 3, true) { true -> 1, false -> 2, _ -> 3 };
  s1 = shared_tuple_take(5);
  m1 * 100 + m2 + d1 * 10 + d2 + d3 + b1 + b2 + s1
}
"#;
    let expected = run_jit_int("box_ref", src, "main")?;
    verify_four_way(src, expected, "boxed_overflow_fallback")?;
    Ok(())
}

#[test]
fn benchkit_scaling_and_negative_controls() -> TestRes {
    let unit = compile_dot("scale_rx", REGEX_SRC)?;
    let jit = compile_jit(&unit)?;
    let sym = unit
        .interner
        .get("regex_bench")
        .ok_or("missing regex_bench symbol")?;
    let rep = check_scaling_fresh(
        "o11_regex_dfa_linear",
        256,
        5,
        |n| (RtContext::new(DEFAULT_STACK_LIMIT), n as i64),
        |(mut ctx, n)| {
            let arg = OwnedWord::int(black_box(n));
            let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&arg]) else {
                return (ctx, -1);
            };
            let v = out.as_int().unwrap_or(-1);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0, "RC leak in bench");
            (ctx, black_box(v))
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    // Negative control: `O(1)` expectation MUST reject the linear `1x -> 8x` scaling report.
    assert!(
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "negative control: linear workload unexpectedly passed O(1) bound"
    );
    Ok(())
}

#[test]
fn selfhost_o11_lockstep_hygiene() -> TestRes {
    let root = repo_root();
    let files = [
        "zed/selfhost/codegen/ssa_prim_boxed.zed",
        "zed/selfhost/codegen/ssa_prim.zed",
        "zed/selfhost/codegen/match_plan/skip.zed",
        "zed/selfhost/zir/rc_outcomes_prim.zed",
    ];
    for rel in files {
        let src = fs::read_to_string(root.join(rel))?;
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
    }
    Ok(())
}
