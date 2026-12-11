//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//! across BOTH `SyntaxMode::Legacy` AND `SyntaxMode::DotAssign` for Chunk N1:
//! - `R1-02a/wto-solver`: recursive & mutually-recursive SCC WTO widening via `zed-domains`;
//! - `R1-02b/preimage`: relational UTVPI & acyclic-linear guard narrowing;
//! - `R1-07b/lower-expr`: `show(x)`, multi-arm overloads (selected arms,
//!   trailing-default arms, punned args/records, overloaded UFCS receivers),
//!   and dynamic non-atom `is` / `is not` checks (int/bool/f64/string/bytes/
//!   unit/record/tuple/array/range/union/interval);
//! - `R1-07c/r1-pe-eval`: `zed-kernel`-backed metered R1 PE & zero-duplication.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    AotOutputMode, BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    RunConfig, SyntaxMode, build_aot, compile_source, compile_source_with_mode, run_jit,
    verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r1-core-wire-{tag}-{}-{seq}",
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

fn assert_4way_mode(tag: &str, src: &str, expected: &str, mode: SyntaxMode) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert!(
        rep.max_check_executions <= 1,
        "{tag}: expected <= 1 check pass, got {}",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.kernel_canonical, expected, "{tag}: canonical mismatch");
    Ok(())
}

fn assert_elf_clean_and_zero_leaks(tag: &str, src: &str, mode: SyntaxMode) -> TestRes {
    let compiled =
        compile_source_with_mode(&format!("{tag}.zed"), src, CompileConfig::default(), mode)?;
    assert!(
        !compiled.has_errors(),
        "{tag}: compile errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked RtHeap objects");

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
fn show_primitives_atoms_records_tuples_arrays_unions_and_any_4way_both_modes() -> TestRes {
    let legacy_src = r#"
struct Point { x: int, y: int }
mk_union(k: int) -> int | bool | #ok | #err(int) | Point =
    if k == 0 { 42 }
    else if k == 1 { true }
    else if k == 2 { #ok }
    else if k == 3 { #err(9) }
    else { Point(x: 1, y: 2) };
show_any(v: Any) -> Utf8String = show(v);
main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {
    local empty_arr: [int] = [];
    local nums = [10, 20, 30];
    local pts = [Point(x: 1, y: 2), Point(x: 3, y: 4)];
    (
        show(-42) ++ "|" ++ show(1.5) ++ "|" ++ show(f32(0.1)) ++ "|" ++ show(true) ++ "|" ++ show(false),
        show(3.5r) ++ "|" ++ show("hi") ++ "|" ++ show(()),
        show(#ok) ++ "|" ++ show(#err(7)),
        show(Point(x: 5, y: 6)),
        show((1, false)),
        show(empty_arr) ++ "|" ++ show([99]) ++ "|" ++ show(nums),
        show(pts),
        show(mk_union(0)) ++ "|" ++ show(mk_union(1)) ++ "|" ++ show(mk_union(2)),
        show(mk_union(3)) ++ "|" ++ show(mk_union(4)),
        show_any(77) ++ "|" ++ show_any(false) ++ "|" ++ show_any(()),
        show_any(#boom),
        show_any((1, 2))
    )
};
"#;
    let dot_src = r#"
struct Point { x: int, y: int }
mk_union(k: int) -> int | bool | #ok | #err(int) | Point =
    if k == 0 { 42 }
    else if k == 1 { true }
    else if k == 2 { #ok }
    else if k == 3 { #err(9) }
    else { Point(x: 1, y: 2) };
show_any(v: Any) -> Utf8String = show(v);
main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {
    empty_arr: [int] = [];
    nums = [10, 20, 30];
    pts = [Point(x: 1, y: 2), Point(x: 3, y: 4)];
    (
        show(-42) ++ "|" ++ show(1.5) ++ "|" ++ show(f32(0.1)) ++ "|" ++ show(true) ++ "|" ++ show(false),
        show(3.5r) ++ "|" ++ show("hi") ++ "|" ++ show(()),
        show(#ok) ++ "|" ++ show(#err(7)),
        show(Point(x: 5, y: 6)),
        show((1, false)),
        show(empty_arr) ++ "|" ++ show([99]) ++ "|" ++ show(nums),
        show(pts),
        show(mk_union(0)) ++ "|" ++ show(mk_union(1)) ++ "|" ++ show(mk_union(2)),
        show(mk_union(3)) ++ "|" ++ show(mk_union(4)),
        show_any(77) ++ "|" ++ show_any(false) ++ "|" ++ show_any(()),
        show_any(#boom),
        show_any((1, 2))
    )
};
"#;
    let expect = concat!(
        "tuple:(",
        "str:\"-42|1.5|0.1|true|false\",",
        "str:\"7/2|hi|()\",",
        "str:\"#ok|#err(7)\",",
        "str:\"{ x: 5, y: 6 }\",",
        "str:\"(1, false)\",",
        "str:\"[]|[99]|[10, 20, 30]\",",
        "str:\"[{ x: 1, y: 2 }, { x: 3, y: 4 }]\",",
        "str:\"42|true|#ok\",",
        "str:\"#err(9)|{ x: 1, y: 2 }\",",
        "str:\"77|false|()\",",
        "str:\"#atom\",",
        "str:\"<value>\")"
    );
    assert_4way_mode("show_legacy", legacy_src, expect, SyntaxMode::Legacy)?;
    assert_4way_mode("show_dot", dot_src, expect, SyntaxMode::DotAssign)?;
    assert_elf_clean_and_zero_leaks("show_elf_legacy", legacy_src, SyntaxMode::Legacy)?;
    assert_elf_clean_and_zero_leaks("show_elf_dot", dot_src, SyntaxMode::DotAssign)
}

#[test]
fn dynamic_non_atom_is_type_tests_all_carriers_shapes_intervals_and_match_4way() -> TestRes {
    let legacy_src = r#"
struct Pt { x: int, y: int }
struct Tag { name: Utf8String }
mk(k: int) -> int | bool | f64 | Utf8String | Pt | Tag | (int, bool) | [int] | Range(int) | #none =
    if k == 0 { 15 }
    else if k == 1 { -5 }
    else if k == 2 { true }
    else if k == 3 { 2.5 }
    else if k == 4 { "zed" }
    else if k == 5 { Pt(x: 3, y: 4) }
    else if k == 6 { Tag(name: "ok") }
    else if k == 7 { (7, false) }
    else if k == 8 { [1, 2, 3] }
    else if k == 9 { 0..<5 }
    else { #none };
classify(v: int | bool | f64 | Utf8String | Pt | Tag | (int, bool) | [int] | Range(int) | #none) -> int =
    match v {
        (n is int[0..]) -> n - 5,
        (is int) -> 11,
        (is bool) -> 20,
        (is f64) -> 30,
        (is Utf8String) -> 40,
        (is Pt) -> 50,
        (is Tag) -> 55,
        (is (int, bool)) -> 60,
        (is [int]) -> 70,
        (is Range(int)) -> 80,
        (is #none) -> 90
    };
main() -> (bool, bool, bool, bool, bool, bool, bool, bool, bool, int, int, int, int, int, int, int, int, int, int, int) = {
    local v0 = mk(0);
    local v1 = mk(1);
    local v2 = mk(2);
    local v3 = mk(3);
    local v4 = mk(4);
    local v5 = mk(5);
    local v7 = mk(7);
    local v8 = mk(8);
    local v9 = mk(9);
    (
        v0 is int && v0 is int[0..] && (v1 is not int[0..]),
        v2 is bool && (v0 is not bool),
        v3 is f64 && (v0 is not f64),
        v4 is Utf8String && (v3 is not Utf8String),
        v5 is Pt && (v5 is not Tag),
        v7 is (int, bool) && (v8 is not (int, bool)),
        v8 is [int] && (v7 is not [int]),
        v9 is Range(int) && (v8 is not Range(int)),
        (v0 is int | bool) && (v2 is int | bool) && (v4 is not int | bool),
        classify(v0), classify(v1), classify(v2), classify(v3), classify(v4),
        classify(v5), classify(mk(6)), classify(v7), classify(v8), classify(v9), classify(mk(10))
    )
};
"#;
    let dot_src = legacy_src.replace("local ", "");
    let expect = concat!(
        "tuple:(",
        "bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,",
        "int:10,int:11,int:20,int:30,int:40,int:50,int:55,int:60,int:70,int:80,int:90)"
    );
    assert_4way_mode("dyn_is_legacy", legacy_src, expect, SyntaxMode::Legacy)?;
    assert_4way_mode("dyn_is_dot", &dot_src, expect, SyntaxMode::DotAssign)?;
    assert_elf_clean_and_zero_leaks("dyn_is_elf_legacy", legacy_src, SyntaxMode::Legacy)?;
    assert_elf_clean_and_zero_leaks("dyn_is_elf_dot", &dot_src, SyntaxMode::DotAssign)
}

#[test]
fn multi_arm_overloads_trailing_defaults_ufcs_receivers_and_punning_4way() -> TestRes {
    let legacy_src = r#"
struct A { x: int }
struct B { flag: bool }
A.run(cb: (int) -> int) -> int = cb(this.x);
B.run(cb: (bool) -> int) -> int = cb(this.flag);
A.run_pun(ov: (int) -> int) -> int = ov(this.x);
B.run_pun(ov: (bool) -> int) -> int = ov(this.flag);
ov(n: int, step: int = n + 10) -> int = n + step;
ov(b: bool) -> int = if b { 100 } else { 200 };
ov(s: Utf8String) -> int = s.len;
ap_int(cb: (int) -> int, v: int) -> int = cb(v);
ap_pun(ov: (int) -> int, v: int) -> int = ov(v);
main() -> (int, int, int, int, int, int, int, int) = {
    local g = ov;
    local r: { ov: (int) -> int } = { ov: };
    (
        ap_int(ov, 5),
        ap_int(g, 6),
        ap_pun(ov:, v: 7),
        A(x: 4).run(ov),
        B(flag: true).run(ov),
        A(x: 3).run_pun(ov:),
        B(flag: false).run_pun(ov:),
        match r { { ov: f } -> f(8) }
    )
};
"#;
    let dot_src = legacy_src.replace("local ", "");
    // ov(n, step = n + 10) = 2*n + 10:
    // n=5 -> 20, n=6 -> 22, n=7 -> 24, n=4 -> 18, true -> 100, n=3 -> 16, false -> 200, n=8 -> 26.
    let expect = "tuple:(int:20,int:22,int:24,int:18,int:100,int:16,int:200,int:26)";
    assert_4way_mode("overloads_legacy", legacy_src, expect, SyntaxMode::Legacy)?;
    assert_4way_mode("overloads_dot", &dot_src, expect, SyntaxMode::DotAssign)?;
    assert_elf_clean_and_zero_leaks("overloads_elf", legacy_src, SyntaxMode::Legacy)
}

#[test]
fn kernel_backed_r1_pe_and_mutual_rec_wto_4way_both_modes() -> TestRes {
    let legacy_src = r#"
c_shift = shl(3, 4) + shr(64, 2);
c_show = show(c_shift) == "64";
even_sum(n: int) = if n <= 0 { 0 } else { odd_sum(n - 1) + n };
odd_sum(n: int) = if n <= 0 { 0 } else { even_sum(n - 1) + n };
guarded_sum() -> int = if c_show { even_sum(6) } else { 1 / 0 };
main() -> (int, int, Utf8String) = {
    local guarded = guarded_sum();
    (c_shift, guarded, show(guarded))
};
"#;
    let dot_src = legacy_src.replace("local ", "");
    let expect = "tuple:(int:64,int:21,str:\"21\")";
    assert_4way_mode("pe_wto_legacy", legacy_src, expect, SyntaxMode::Legacy)?;
    assert_4way_mode("pe_wto_dot", &dot_src, expect, SyntaxMode::DotAssign)?;
    assert_elf_clean_and_zero_leaks("pe_wto_elf", dot_src.as_str(), SyntaxMode::DotAssign)
}

#[test]
fn fail_closed_negative_controls_ambient_stdio_ambiguous_overload_and_cyclic_bind() -> TestRes {
    // 1. Ambient stdio `print`/`println` MUST still fail closed with E_CAP_UNGRANTED!
    for bad_io in [
        "main() -> int { print(\"hi\"); 0 }\n",
        "main() -> int { println(\"hi\"); 0 }\n",
    ] {
        let u = compile_source("neg_io.zed", bad_io, CompileConfig::default())?;
        assert!(u.has_errors(), "ambient stdio `{bad_io}` must fail closed");
    }

    // 2. Ambiguous escaping multi-arm overload value MUST still fail closed!
    let ambig = "f(x: int) -> int = x;\nf(s: Utf8String) -> int = s.len;\nmain() -> Any = f;\n";
    let u_ambig = compile_source("neg_ambig.zed", ambig, CompileConfig::default())?;
    assert!(u_ambig.has_errors(), "ambiguous overload value must fail");

    // 3. Static value binding cycle MUST fail closed (not silently diverge in WTO)!
    let cyc = "a = b + 1;\nb = a + 1;\nmain() -> int = a;\n";
    let u_cyc = compile_source("neg_cyc.zed", cyc, CompileConfig::default())?;
    assert!(u_cyc.has_errors(), "static value cycle must fail closed");
    Ok(())
}
