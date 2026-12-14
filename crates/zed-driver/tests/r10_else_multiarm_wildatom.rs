//! End-to-end 4-way differential parity, stripped `< 1 MB` AOT ELF audit,
//! Perceus RC zero-leak verification, checker/syntax negative controls, and
//! `zed-benchkit` `1x -> 8x` scaling suite for single-`else` multi-arm atom
//! pattern matching and `#_` atom wildcard (`E_SYNTAX_CHAINED_ELSE`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, ValRepr,
    analyze_module_opts,
};
use zed_diag::{Severity, lookup_rule};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode, compile_source_with_mode, emit_aot_object, format_source_verified, inspect_elf64,
    link_aot_object, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};
use zed_zir::NodeKind;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_else_multiarm_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const PARITY_DOT: &str = r#"compute_rate(divisors: [int], slot: int) -> int | #noSuchSlot | #emptySlot {
  d = divisors[slot] else #outOfBounds -> -999;
  if d == -999 { #noSuchSlot } else { 120 div d else #divByZero -> #emptySlot }
}

rate_comma(divisors: [int], slot: int, extra: bool) -> int {
  raw = if extra { #mystery } else { compute_rate(divisors, slot) };
  raw else #noSuchSlot -> -1, #emptySlot -> -2, #_ -> -3
}

may_fail(k: int) -> int | #a | #b | #err(Utf8String) | #arr([int]) | #tail =
  if k == 0 { #a }
  else if k == 1 { #b }
  else if k == 2 { #err("012345678901234567890123456789") }
  else if k == 3 { #arr([10, 20, 30, 40]) }
  else if k == 4 { #tail }
  else { k * 10 };

handle_braced(k: int) -> int = may_fail(k) else {
  (#a | #b) -> 11,
  #err(msg) -> msg.len,
  #_ -> 77,
};

only_a(c: int) -> int | #a = if c == 0 { #a } else { c };
both_ab(c: int) -> int | #a | #b = if c == 0 { #a } else if c == 1 { #b } else { c };

disambig_match(sel: int | #b, c: int) -> int = match sel {
  0 -> only_a(c) else #a -> 10,
  #b -> 200,
  1 -> both_ab(c) else { #a -> 30, #b -> 40 },
  _ -> -1,
};

emit_a(flag: bool) -> int | #a | #b = if flag { #a } else { #b };

non_recatch(flag: bool) -> int {
  r1 = emit_a(flag) else #a -> #b, #b -> 99;
  r2 = emit_a(flag) else #a -> #emitted, #_ -> 88;
  (match r1 { #b -> 500, n -> n }) + (match r2 { #emitted -> 600, n -> n })
}

match_wild_atom(x: int | #ping | #pong | #wrap(#innerA | #innerB)) -> int = match x {
  #wrap(#_) -> 300,
  #_ -> 400,
  n -> n,
};

delim_in_match(sel: int, k: int) -> int = match sel {
  0 -> (both_ab(k) else #a -> 7, #b -> 8),
  _ -> [both_ab(k) else #a -> 9, #b -> 12][0],
};

main() -> (int, int, int, int, int, int, int, int) = (
  rate_comma([6, 0], 0, false),
  rate_comma([6, 0], 5, false) * 100
    + rate_comma([6, 0], 1, false) * 10
    + rate_comma([6, 0], 0, true),
  handle_braced(0) + handle_braced(1) + handle_braced(2)
    + handle_braced(3) + handle_braced(4) + handle_braced(5),
  disambig_match(0, 0) + disambig_match(#b, 9)
    + disambig_match(1, 0) + disambig_match(1, 1) + disambig_match(1, 5),
  non_recatch(true),
  non_recatch(false),
  match_wild_atom(#wrap(#innerA)) + match_wild_atom(#wrap(#innerB))
    + match_wild_atom(#ping) + match_wild_atom(#pong) + match_wild_atom(42),
  delim_in_match(0, 0) + delim_in_match(0, 1)
    + delim_in_match(1, 0) + delim_in_match(1, 1),
);
"#;

const MULTIARM_LEGACY_CLEAN: &str = r#"step_leg(k: int) -> int | #a | #b | #c =
  if k == 0 { #a } else if k == 1 { #b } else if k == 2 { #c } else { k * 3 };

catch_leg(k: int) -> int = step_leg(k) else #a -> 10, #_ -> 20;

in_match_leg(sel: int | #b, k: int) -> int = match sel {
  0 -> step_leg(k) else { #a -> 1, #b -> 2, #c -> 3 },
  #b -> 90,
  _ -> 0,
};

main() -> (int, int, int, int, int) = (
  catch_leg(0),
  catch_leg(1),
  catch_leg(4),
  in_match_leg(0, 2),
  in_match_leg(#b, 0),
);
"#;

const BENCH_MULTIARM_SRC: &str = r#"local add_acc(a: int, b: int) -> int = a + b;

bench_multiarm_loop(n: int) -> int = {
  res = loop i {
    initial .acc = 0;
    while i < n;
    r = i mod 4;
    raw = if r == 0 { #outOfBounds }
      else if r == 1 { #divByZero }
      else if r == 2 { #other }
      else { i };
    v = raw else #outOfBounds -> 1, #divByZero -> 2, #_ -> 3;
    acc' = add_acc(acc, v);
  }.acc;
  res
};

main(m: MainArgs) -> int = bench_multiarm_loop(m.args.len + 16);
"#;

fn verify_4way_and_stripped_elf(tag: &str, src: &str, mode: SyntaxMode, expected: &str) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] zed-kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "[{tag}] Pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, expected, "[{tag}] Post-PE JIT");
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig {
            middle_end: MiddleEndLevel::Release,
            ..CompileConfig::default()
        },
        mode,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{tag}] unexpected diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out_word = jit.call_entry_owned(&mut ctx)?;
    ctx.heap.release(out_word)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT leaked RC objects");

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    assert!(linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.binary.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] compiler symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run_out = Command::new(&linked.binary.path).output()?;
    assert!(run_out.status.success(), "[{tag}] AOT exited non-zero");
    assert_eq!(String::from_utf8(run_out.stdout)?.trim(), expected);
    Ok(())
}

#[test]
fn multiarm_else_and_wild_atom_4way_differential_parity_and_unboxed_scalars() -> TestRes {
    let formatted = format_source_verified("r10_multiarm.zed", PARITY_DOT)?;
    let want_dot = "tuple:(int:20,int:-123,int:256,int:285,int:1100,int:187,int:1442,int:36)";
    verify_4way_and_stripped_elf(
        "else_multiarm_dot",
        &formatted.formatted,
        SyntaxMode::DotAssign,
        want_dot,
    )?;

    let want_leg = "tuple:(int:10,int:20,int:12,int:3,int:90)";
    verify_4way_and_stripped_elf(
        "else_multiarm_legacy",
        MULTIARM_LEGACY_CLEAN,
        SyntaxMode::Legacy,
        want_leg,
    )?;

    let scalar_src = "fi(xs: [int[0..=255]], i: int[0..=64]) -> int[0..=255] = \
        xs[i] else #_ -> 9;\n\
        ff(c: bool, x: f64) -> f64 = (if c then #nanErr else x) else #_ -> 2.5;\n\
        fb(c: bool, b: bool) -> bool = (if c then #bad else b) else #_ -> true;\n\
        main() -> (int, f64, bool) = (fi([4], 3), ff(true, 1.0), fb(true, false));\n";
    let unit = compile_source_with_mode(
        "wild_atom_unbox.zed",
        scalar_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let plan = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, true);
    let mut reprs = Vec::new();
    for (nid, node) in res.residual_module.nodes.iter_enumerated() {
        if matches!(
            node.kind,
            NodeKind::ElseHandle {
                default_arm: Some(_),
                ..
            }
        ) && let Some(&v) = res
            .residual_module
            .node_outputs(nid)
            .and_then(|o| o.first())
        {
            reprs.push(plan.repr(v));
        }
    }
    assert!(reprs.contains(&ValRepr::UnboxedI64));
    assert!(reprs.contains(&ValRepr::UnboxedF64));
    assert!(reprs.contains(&ValRepr::UnboxedBool));
    assert!(!reprs.contains(&ValRepr::BoxedWord));
    Ok(())
}

fn assert_has_diag(src: &str, mode: SyntaxMode, expect_err: bool, code: &str) -> TestRes {
    let unit = compile_source_with_mode("neg_ctrl.zed", src, CompileConfig::default(), mode)?;
    assert_eq!(unit.has_errors(), expect_err, "unexpected error status");
    assert!(
        unit.diagnostics.as_slice().iter().any(|d| d.code == code),
        "expected `{code}`, got {:?}",
        unit.diagnostics
    );
    Ok(())
}

#[test]
fn syntax_and_checker_negative_controls_reject_and_warn_as_specified() -> TestRes {
    let rule = lookup_rule("E_SYNTAX_CHAINED_ELSE").ok_or("missing E_SYNTAX_CHAINED_ELSE")?;
    assert_eq!(rule.severity, Severity::Error);
    assert!(rule.render_plain().contains("E_SYNTAX_CHAINED_ELSE"));
    assert!(rule.render_json().contains("E_SYNTAX_CHAINED_ELSE"));

    let chained = "g(x: int) -> int | #a | #b = if x == 0 { #a } else if x == 1 { #b } else { x };\n\
        f(x: int) -> int = g(x) else #a -> 1 else #b -> 2;\nmain() -> int = f(0);\n";
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        assert_has_diag(chained, mode, true, "E_SYNTAX_CHAINED_ELSE")?;
    }

    let unhandled = "g(k: int) -> int | #a | #b | #c = \
        if k == 0 then #a else if k == 1 then #b else if k == 2 then #c else k;\n\
        f(k: int) -> int = g(k) else #a -> 1, #b -> 2;\nmain() -> int = f(0);\n";
    assert_has_diag(
        unhandled,
        SyntaxMode::DotAssign,
        true,
        "E_UNHANDLED_FAILURE",
    )?;

    let unreach = "g(k: int) -> int | #a | #b = if k == 0 then #a else if k == 1 then #b else k;\n\
        f(k: int) -> int = g(k) else #_ -> 0, #b -> 2;\nmain() -> int = f(0);\n";
    assert_has_diag(
        unreach,
        SyntaxMode::DotAssign,
        false,
        "W_UNREACHABLE_HANDLER",
    )?;

    for bad_pat in [
        "g(k: int) -> int | #a | #b = if k == 0 then #a else if k == 1 then #b else k;\n\
         f(k: int) -> int = g(k) else (#a | #_) -> 0;\nmain() -> int = f(0);\n",
        "f(xs: [int | #stored], i: int) -> int = xs[i] else #_ -> 0;\n\
         main() -> int = f([1, #stored], 0);\n",
    ] {
        assert_has_diag(bad_pat, SyntaxMode::DotAssign, true, "E_INVALID_ELSE_PAT")?;
    }
    Ok(())
}

fn gen_multiarm_module(n_fns: usize) -> String {
    let mut out = String::with_capacity(n_fns * 140);
    for i in 0..n_fns {
        let _ = writeln!(
            out,
            "f_{i}(xs: [int], k: int) -> int = \
             (xs[k] else #outOfBounds -> 1) div (k + 1) else #divByZero -> 2, #_ -> 3;"
        );
    }
    out
}

#[test]
fn zed_benchkit_1x_8x_jit_and_canon_fmt_scaling() -> TestRes {
    let unit = compile_source_with_mode(
        "bench_multiarm.zed",
        BENCH_MULTIARM_SRC,
        CompileConfig {
            middle_end: MiddleEndLevel::Release,
            ..CompileConfig::default()
        },
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let sym = unit
        .interner
        .get("bench_multiarm_loop")
        .ok_or("missing sym")?;
    let fid = jit.func_by_name(sym).ok_or("missing func")?;

    let rep_jit = check_scaling_fresh(
        "r10_else_multiarm_jit_linear",
        256,
        5,
        |n| (RtContext::default(), n as i64),
        |(mut rt, n)| {
            let arg = OwnedWord::int(black_box(n));
            let Ok(out) = jit.call_func_owned(fid, &mut rt, &[&arg]) else {
                return (rt, -1);
            };
            let v = out.as_int().unwrap_or(-1);
            let _ = rt.heap.release(out);
            assert_eq!(rt.heap.live_objects(), 0);
            assert!(v >= 0);
            (rt, black_box(v))
        },
    )?;
    rep_jit.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep_jit.work_ratio < 10.5);
    rep_jit.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_fmt = check_scaling_fresh(
        "r10_else_multiarm_parse_canon_fmt",
        32,
        5,
        gen_multiarm_module,
        |src| {
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
            assert!(parsed.errors.is_empty());
            let Ok(fmt) = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)
            else {
                return 0;
            };
            assert!(!fmt.formatted.is_empty());
            black_box(fmt.formatted.len())
        },
    )?;
    assert!(rep_fmt.work_ratio < 10.5);
    rep_fmt.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn zed_benchkit_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling_fresh(
        "r10_else_multiarm_neg_quadratic",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let unexpected_alloc = check_scaling_fresh(
        "r10_else_multiarm_neg_alloc",
        64,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        unexpected_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
