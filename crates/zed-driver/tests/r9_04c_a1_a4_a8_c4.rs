//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`),
//! M3 live-eval parity, `@preallocated` checks, and capability-diagnostic
//! verification for `R9-04c` (`A1`, `A4`, `A8`, `C4`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::{ElabError, elaborate_module_source};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, DiagFormat, EvalCap, MAX_STANDALONE_AOT_BYTES,
    OracleConfig, RunConfig, SyntaxMode, build_aot, compile_source, compile_source_with_mode,
    interpret_source, run_jit, verify_cli_differential_with_mode, verify_differential,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r9-04c-a1a4a8c4-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_4way(name: &str, src: &str, expect_exact: &str) -> TestRes {
    assert_4way_mode(name, src, expect_exact, SyntaxMode::Legacy)
}

fn assert_4way_mode(name: &str, src: &str, expect_exact: &str, mode: SyntaxMode) -> TestRes {
    let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), mode)?;
    assert!(
        rep.max_check_executions <= 1,
        "{name}: expected <= 1 check pass, got {}",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{name}: AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.kernel_canonical, expect_exact,
        "{name}: canonical mismatch"
    );
    Ok(())
}

fn assert_standalone_elf_clean(tag: &str, src: &str, mode: SyntaxMode) -> TestRes {
    let compiled =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    assert!(
        !compiled.has_errors(),
        "{tag}: unexpected errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let tmp = TmpDir::new(tag)?;
    let exe = tmp.0.join(tag);
    let cfg = BuildConfig {
        strip: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe)
    };
    let built = build_aot(&compiled, &cfg)?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&built.binary.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    Ok(())
}

#[test]
fn a1_numeric_and_string_casts_four_way_and_elf() -> TestRes {
    let src = r#"
to_i(x: f64) -> int = int(x) else #notFinite -> -999;
to_i32(x: f32) -> int = int(x) else #notFinite -> -888;
dyn_union(flag: bool) -> int | f64 = if flag { 7 } else { -4.75 };
dyn_err(flag: bool) -> int | #err = if flag { #err } else { 11 };
main() -> (f64, f64, f32, f32, int, int, int, int, int, int, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {
    local d_from_i = f64(42);
    local d_from_f32 = f64(f32(1.5));
    local s_from_i = f32(7);
    local s_from_d = f32(0.1);
    local i_id = int(123);
    local i_neg = to_i(-3.9);
    local i_pos = to_i(3.9);
    local i_nan = to_i(0.0 / 0.0);
    local i_inf = to_i(1.0 / 0.0);
    local i_f32 = to_i32(f32(-9.8));
    local str_i = Utf8String(-42);
    local str_d = Utf8String(1.5);
    local str_f32 = Utf8String(s_from_d);
    local str_f64_of_f32 = Utf8String(f64(s_from_d));
    local str_b = Utf8String(true) ++ ":" ++ Utf8String(false);
    local str_id = Utf8String("exact");
    local str_u = Utf8String(dyn_union(true)) ++ "|" ++ Utf8String(dyn_union(false));
    local str_interp = "n=${99},b=${true},f=${f32(0.1)}";
    local str_err = Utf8String(dyn_err(true)) else #err -> "bubbled";
    (d_from_i, d_from_f32, s_from_i, s_from_d, i_id, i_neg, i_pos, i_nan, i_inf, i_f32, str_i, str_d, str_f32, str_f64_of_f32, str_b, str_id, str_u, str_interp, str_err)
};
"#;
    let expect = concat!(
        "tuple:(",
        "f64:0x4045000000000000,f64:0x3ff8000000000000,f64:0x401c000000000000,f64:0x3fb99999a0000000,",
        "int:123,int:-3,int:3,int:-999,int:-999,int:-9,",
        "str:\"-42\",str:\"1.5\",str:\"0.1\",str:\"0.10000000149011612\",",
        "str:\"true:false\",str:\"exact\",str:\"7|-4.75\",",
        "str:\"n=99,b=true,f=0.1\",str:\"bubbled\")"
    );
    assert_4way("a1_casts_4way", src, expect)?;
    assert_standalone_elf_clean("a1_casts_elf", src, SyntaxMode::Legacy)?;

    // Exact BigInt, rational (`Utf8String(3.5r)`), and special float formatting across all 4 tiers.
    let big_rat_src = r#"
main() -> (int, Utf8String, int, f64, f32, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {
    local big = int(100000000000000000000.0) else #notFinite -> 0;
    local r = 3.5r;
    (big, Utf8String(big), int(r), f64(r), f32(r), Utf8String(r), Utf8String(0.0 / 0.0), Utf8String(1.0 / 0.0), Utf8String(-1.0 / 0.0), Utf8String(-0.0))
};
"#;
    assert_4way(
        "a1_big_rat_special_4way",
        big_rat_src,
        "tuple:(int:100000000000000000000,str:\"100000000000000000000\",int:3,f64:0x400c000000000000,f64:0x400c000000000000,str:\"7/2\",str:\"NaN\",str:\"inf\",str:\"-inf\",str:\"-0\")",
    )
}

#[test]
fn a1_casts_ufcs_and_m3() -> TestRes {
    // 4-way UFCS cast calls (`x.Utf8String()` preserving `f32` precision and `42.int()`).
    let ufcs_src = r#"
main() -> (Utf8String, int) = {
    local x = f32(0.1);
    (x.Utf8String(), 42.int())
};
"#;
    assert_4way("a1_ufcs_casts_4way", ufcs_src, "tuple:(str:\"0.1\",int:42)")?;

    let cap = EvalCap::pure(1, "a1-m3");
    let m3_src = r#"
main(n: int) -> (f64, f64, int, Utf8String, Utf8String) = {
    local s32 = f32(0.1);
    local ti = int(-3.9) else #notFinite -> 0;
    (f64(n), f64(s32), ti, Utf8String(n), Utf8String(s32))
};
"#;
    let m3_val = interpret_source(&cap, m3_src, &[Value::Int(Int::from(7))])?;
    assert_eq!(
        m3_val,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(7.0)),
            Value::F64(CanonF64::new(f64::from(0.1_f32))),
            Value::Int(Int::from(-3)),
            Value::Str("7".to_owned()),
            Value::Str("0.1".to_owned()),
        ])
    );
    Ok(())
}

#[test]
fn a1_casts_preallocated_and_not_finite() -> TestRes {
    let bad_nf = compile_source(
        "bad_nf.zed",
        "f(x: f64) -> int = int(x);\n",
        CompileConfig::default(),
    )?;
    assert!(
        bad_nf.has_errors(),
        "unhandled #notFinite on int(f64) must fail"
    );

    for (tag, ok_src) in [
        (
            "prealloc_f64",
            "@preallocated\nf(n: int[0..=100]) -> f64 = f64(n);\n",
        ),
        (
            "prealloc_f32",
            "@preallocated\nf(n: int[0..=100]) -> f32 = f32(n);\n",
        ),
        (
            "prealloc_int_id",
            "@preallocated\nf(n: int[0..=100]) -> int[0..=100] = int(n);\n",
        ),
        (
            "prealloc_int_ufcs_id",
            "@preallocated\nf(x: int[0..=100]) -> int[0..=100] = x.int();\n",
        ),
        (
            "prealloc_str_id",
            "@preallocated\nf(s: Utf8String) -> Utf8String = Utf8String(s);\n",
        ),
        (
            "prealloc_str_ufcs_id",
            "@preallocated\nf(x: Utf8String) -> Utf8String = x.Utf8String();\n",
        ),
    ] {
        let u = compile_source(tag, ok_src, CompileConfig::default())?;
        assert!(
            !u.has_errors(),
            "{tag} must pass @preallocated:\n{}",
            u.render_diagnostics(DiagFormat::Plain)
        );
    }
    for (tag, bad_src) in [
        (
            "prealloc_int_f64",
            "@preallocated\nf(x: f64) -> int | #notFinite = int(x);\n",
        ),
        (
            "prealloc_int_f64_ufcs",
            "@preallocated\nf(x: f64) -> int | #notFinite = x.int();\n",
        ),
        (
            "prealloc_int_f64_pun",
            "@preallocated\nf(x: f64) -> int | #notFinite = int(x:);\n",
        ),
        (
            "prealloc_str_int",
            "@preallocated\nf(n: int) -> Utf8String = Utf8String(n);\n",
        ),
        (
            "prealloc_str_int_ufcs",
            "@preallocated\nf(x: int) -> Utf8String = x.Utf8String();\n",
        ),
        (
            "prealloc_str_int_pun",
            "@preallocated\nf(x: int) -> Utf8String = Utf8String(x:);\n",
        ),
    ] {
        let u = compile_source(tag, bad_src, CompileConfig::default())?;
        assert!(u.has_errors(), "{tag} must fail @preallocated check");
    }
    Ok(())
}

#[test]
fn a4_string_views_and_methods_four_way_and_elf() -> TestRes {
    let src = r#"
may_str(flag: bool) -> Utf8String | #miss = if flag { #miss } else { "  Äß🚀  " };
main() -> (int, int, Utf8String, int, Utf8String, int, int, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, int) = {
    local s = "aé中🚀";
    local cps = s::codepoints;
    local cp0 = cps[0] else #outOfBounds -> 0;
    local cp3 = cps[3] else #outOfBounds -> 0;
    local rt_cp = from_codepoint(cp3);
    local raw = s::u8;
    local b0 = raw[0] else #outOfBounds -> 0;
    local rt_u8 = str_from_bytes(raw) else #badEncoding -> "err";
    local slen = s::len;
    local sim = loop t {
        initial acc = 0;
        while t < 3;
        acc' = acc + t;
    };
    local loop_len = sim::len;
    local parts = ",a,,b,".split(",");
    local p_len = parts.len;
    local p1 = parts[1] else #outOfBounds -> "bad";
    local p3 = parts[3] else #outOfBounds -> "bad";
    local chars = "aé🚀".split("");
    local ch1 = chars[1] else #outOfBounds -> "bad";
    local sample = " \t\u{00A0}Äß🚀 \n";
    local lo = sample.trim().lower();
    local up = sample.trim.upper;
    local tr = sample.trim;
    local atom_prop = may_str(true).trim else #miss -> "missed";
    local atom_sp = (may_str(true).split(",") else #miss -> []).len;
    (cp0, cp3, rt_cp, b0, rt_u8, slen, loop_len, p1 ++ ":" ++ p3 ++ ":" ++ Utf8String(p_len + atom_sp), ch1, lo, up, tr, atom_prop, "  Hi  ".lower().trim(), sim.acc)
};
"#;
    let expect = concat!(
        "tuple:(int:97,int:128640,str:\"🚀\",int:97,str:\"aé中🚀\",",
        "int:4,int:3,str:\"a:b:5\",str:\"é\",str:\"äß🚀\",str:\"ÄSS🚀\",",
        "str:\"Äß🚀\",str:\"missed\",str:\"hi\",int:3)"
    );
    assert_4way("a4_str_views_methods_4way", src, expect)?;
    assert_standalone_elf_clean("a4_str_views_elf", src, SyntaxMode::Legacy)
}

#[test]
fn a4_string_views_m3_and_preallocated() -> TestRes {
    let cap = EvalCap::pure(2, "a4-m3");
    let m3_src = r#"
main(s: Utf8String) -> (int, int, Utf8String, Utf8String, Utf8String, Utf8String) = {
    local cps = s::codepoints;
    local c0 = cps[0] else #outOfBounds -> 0;
    local sp = s.trim.split(",");
    local p1 = sp[1] else #outOfBounds -> "";
    (s::len, c0, p1, s.lower, s.upper, s.trim)
};
"#;
    let m3_val = interpret_source(&cap, m3_src, &[Value::Str("  Ab,Cd  ".to_owned())])?;
    assert_eq!(
        m3_val,
        Value::Tuple(vec![
            Value::Int(Int::from(9)),
            Value::Int(Int::from(32)),
            Value::Str("Cd".to_owned()),
            Value::Str("  ab,cd  ".to_owned()),
            Value::Str("  AB,CD  ".to_owned()),
            Value::Str("Ab,Cd".to_owned()),
        ])
    );

    let prealloc_len = compile_source(
        "prealloc_slen.zed",
        "@preallocated\nf(s: Utf8String) -> int = s::len;\n",
        CompileConfig::default(),
    )?;
    assert!(!prealloc_len.has_errors());
    for (tag, bad) in [
        (
            "pre_cp",
            "@preallocated\nf(s: Utf8String) -> [int] = s::codepoints;\n",
        ),
        (
            "pre_u8",
            "@preallocated\nf(s: Utf8String) -> Bytes = s::u8;\n",
        ),
        (
            "pre_split",
            "@preallocated\nf(s: Utf8String) -> [Utf8String] = s.split(\",\");\n",
        ),
        (
            "pre_lower",
            "@preallocated\nf(s: Utf8String) -> Utf8String = s.lower;\n",
        ),
        (
            "pre_upper",
            "@preallocated\nf(s: Utf8String) -> Utf8String = s.upper;\n",
        ),
        (
            "pre_trim",
            "@preallocated\nf(s: Utf8String) -> Utf8String = s.trim;\n",
        ),
        (
            "split_bad_arity",
            "f(s: Utf8String) -> [Utf8String] = s.split();\n",
        ),
        (
            "split_bad_sep",
            "f(s: Utf8String) -> [Utf8String] = s.split(42);\n",
        ),
    ] {
        let u = compile_source(tag, bad, CompileConfig::default())?;
        assert!(u.has_errors(), "{tag} must fail compilation");
    }
    Ok(())
}

#[test]
fn a8_two_phase_sibling_defaults_four_way_and_elf() -> TestRes {
    let src = r#"
struct Scale { base: int }
Scale.calc(scale: int = this.base, off: int = scale + this.base) -> int = scale * 10 + off;
double_v(n: int) -> int = n * 2;
g(a: int = 1, b: int = a + 10, c: int = b * 2, d: int) -> int = a * 1000 + b * 100 + c * 10 + d;
inner(a: int = 2, b: int = a + 5) -> int = a * 10 + b;
outer(x: int = 3, y: int = inner(a: x + 1)) -> int = x * 100 + y;
dep_bubble(a: int, b: int = double_v(a)) -> int = a + b;
accept_atom(a: int | #err, b: int = a else #err -> 99) -> int = b;
may_fail(flag: bool) -> int | #err = if flag { #err } else { 4 };
main() -> (int, int, int, int, int, int, int, int, int, int) = {
    local f(x: int = 4, y: int = x * 3) -> int = x + y;
    local sc = Scale(base: 3);
    local bub = dep_bubble(may_fail(true)) else #err -> -7;
    local ok_dep = dep_bubble(may_fail(false)) else #err -> -7;
    (
        g(d: 5), g(3, d: 5), g(d: 5, a: 2), g(d: 5, b: 20),
        f() + f(10), sc.calc() + sc.calc(scale: 5),
        outer(), bub, ok_dep, accept_atom(may_fail(true))
    )
};
"#;
    assert_4way(
        "a8_sibling_defaults_4way",
        src,
        "tuple:(int:2325,int:4565,int:3445,int:3405,int:56,int:94,int:349,int:-7,int:12,int:99)",
    )?;
    assert_standalone_elf_clean("a8_sibling_defaults_elf", src, SyntaxMode::Legacy)
}

#[test]
fn a8_option2_eval_order_bubble_priority_and_local_fn_defaults() -> TestRes {
    // 1. Observable Option-2 evaluation order across all 4 tiers via `m.stdout <-`.
    let order_src = r#"
g(
    a: int = { stdout <- "DEF:a;"; 1 },
    b: int = { stdout <- "P2:b=" ++ Utf8String(a) ++ ";"; a + 10 },
    c: int = { stdout <- "P2:c=" ++ Utf8String(b) ++ ";"; b * 2 },
    d: int = 0
) -> int = a * 1000 + b * 100 + c * 10 + d;

main(m: MainArgs) {
    res = g(
        d: { m.stdout <- "P1:d;"; 5 },
        a: { m.stdout <- "P1:a;"; 2 }
    );
    m.stdout <- "res=" ++ Utf8String(res) ++ "\n";
}
"#;
    let cli_rep = verify_cli_differential_with_mode(
        "a8_option2_eval_order",
        order_src,
        &["./order"],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(cli_rep.exit_code, 0);
    assert!(cli_rep.aot_stderr.is_empty());
    assert!(cli_rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(
        String::from_utf8_lossy(&cli_rep.aot_stdout),
        "P1:d;P1:a;P2:b=2;P2:c=12;res=3445\n"
    );

    // 2. Formal-slot bubbling priority when a later slot is referenced by a default,
    //    punned record default dependency, and local-fn punned sibling default.
    let reg_src = r#"
struct Boxed { a: int }
may_e1(flag: bool) -> int | #e1 = if flag { #e1 } else { 1 };
may_e2(flag: bool) -> int | #e2 = if flag { #e2 } else { 2 };
g(a: int, x: int, b: int = x + 1) -> int = a + b + x;
dep_pun(a: int, b: Boxed = Boxed(a:)) -> int = a + b.a;
main() -> (Utf8String, Utf8String, Utf8String, int, int) = {
    local o1 = Utf8String(g(a: may_e1(true), x: may_e2(true))) else #e1 -> "e1" else #e2 -> "e2";
    local o2 = Utf8String(g(a: may_e1(true), x: may_e2(true), b: 0)) else #e1 -> "e1" else #e2 -> "e2";
    local o3 = Utf8String(dep_pun(may_e1(true))) else #e1 -> "e1";
    local o4 = dep_pun(7);
    local lf(a: int = 1, b: Boxed = Boxed(a:)) -> int = b.a;
    local o5 = lf() + lf(a: 5);
    (o1, o2, o3, o4, o5)
};
"#;
    assert_4way(
        "a8_bubble_priority_and_pun_defaults",
        reg_src,
        "tuple:(str:\"e1\",str:\"e1\",str:\"e1\",int:14,int:6)",
    )?;

    // 3. Local-fn forward-referencing default MUST be rejected at compile time.
    let bad_fwd = compile_source(
        "local_fn_fwd_default.zed",
        "main() -> int = { local f(a: int = b + 1, b: int = 2) -> int = a + b; f() };\n",
        CompileConfig::default(),
    )?;
    assert!(
        bad_fwd.has_errors(),
        "local-fn forward-referencing default must fail"
    );
    Ok(())
}

#[test]
fn c4_ambient_stdio_rejected_with_cap_diag() -> TestRes {
    for (idx, src) in [
        "main() -> int { print(\"hi\"); 0 }\n",
        "main() -> int { \"hi\".print(); 0 }\n",
    ]
    .iter()
    .enumerate()
    {
        let mut interner = Interner::new();
        let elab = elaborate_module_source(FileId(idx as u32), src, &mut interner);
        assert!(
            matches!(elab, Err(ElabError::AmbientStdioCapability { ref name, .. }) if name == "print"),
            "elaborate_module_source must reject `{src}` with AmbientStdioCapability(print), got {elab:?}"
        );
        assert!(
            elab.as_ref()
                .err()
                .is_some_and(|e| e.to_string().contains("m.stdout <-"))
        );

        let compiled = compile_source(
            &format!("c4_print_{idx}.zed"),
            src,
            CompileConfig::default(),
        )?;
        assert!(compiled.has_errors(), "compile_source must fail on `{src}`");
        assert!(
            compiled
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == "E_CAP_UNGRANTED"),
            "expected E_CAP_UNGRANTED for `{src}`, got:\n{}",
            compiled.render_diagnostics(DiagFormat::Plain)
        );
        let rendered = compiled.render_diagnostics(DiagFormat::Plain);
        assert!(
            rendered.contains("m.stdout <-") && rendered.contains("m.stderr <-"),
            "diagnostic must guide user to explicit capability ports, got:\n{rendered}"
        );
    }

    for (idx, src) in [
        "main() -> int { println(\"hi\"); 0 }\n",
        "main() -> int { eprint(\"err\"); 0 }\n",
        "main() -> int { eprintln(\"err\"); 0 }\n",
        "main() -> int { \"hi\".println(); 0 }\n",
    ]
    .iter()
    .enumerate()
    {
        let compiled = compile_source(
            &format!("c4_other_{idx}.zed"),
            src,
            CompileConfig::default(),
        )?;
        assert!(
            compiled.has_errors(),
            "ambient stdio `{src}` must not compile"
        );
    }
    Ok(())
}

#[test]
fn c4_explicit_stdio_ports_four_way_and_zero_leak() -> TestRes {
    let explicit_src = r#"
main(m: MainArgs) {
    raw = m.args[1] else #outOfBounds -> "  zed  ";
    clean = raw.trim.upper;
    m.stdout <- "out:" ++ clean ++ ":" ++ Utf8String(clean::len) ++ "\n";
    m.stderr <- "err:" ++ clean.lower ++ "\n";
}
"#;
    let rep = verify_cli_differential_with_mode(
        "c4_explicit_stdio_4way",
        explicit_src,
        &["./app", "  Hello  "],
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.exit_code, 0);
    assert_eq!(rep.aot_stdout, b"out:HELLO:5\n");
    assert_eq!(rep.aot_stderr, b"err:hello\n");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source(
        "c4_zero_leak.zed",
        "main() -> Utf8String = \"  Ab  \".trim.upper ++ Utf8String(42);\n",
        CompileConfig::default(),
    )?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0);
    assert_eq!(jit_out.canonical, "str:\"AB42\"");

    let base = verify_differential(
        "c4_smoke",
        "main() -> int = int(9.9) else #notFinite -> 0;\n",
        &OracleConfig::default(),
    )?;
    assert_eq!(base.kernel_canonical, "int:9");
    Ok(())
}

#[test]
fn a8_block_void_overload_map_ctor_closure_and_atom_wrap_parity() -> TestRes {
    let src = r#"
top_c = 7;
use_top(top_c: int) -> int = top_c + 1;
dbl_i(n: int) -> int = n * 2;
mk_err(n: int) -> int | #tag(int) = if n < 0 { #tag(n) } else { n };
main() -> (int, int, int, int, int, int, int, bool, int) = {
    local m0 = {};
    local m1 = { "a" -> 1, "b" -> 2 };
    local p = ("c", 3);
    local m2 = Map(p:, ("d", 4));
    local inc: (int) -> int = x -> x + 1;
    local e = mk_err(-5) else #tag(v) -> v * -10;
    local bub = dbl_i(#err) else #err -> 55;
    local not_in_r = 20 not in (1..<10);
    local raw = "abcd"::u8;
    local bs = raw.slice(1, 3) ++ raw;
    (m0.len, m1.len, m2.len, inc(6), e, use_top(top_c:), bub, not_in_r, bs.len)
};
"#;
    assert_4way(
        "a8_map_ctor_closure_atom_wrap",
        src,
        "tuple:(int:0,int:2,int:2,int:7,int:50,int:8,int:55,bool:true,int:6)",
    )
}
