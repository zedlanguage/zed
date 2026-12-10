//! Adversarial regression suite for `R2-04` Track A (`prelude-core` -> `prelude-load`):
//! 1. Prelude struct (`Pair`) binding in type namespace only (no hijacking of user `struct Pair` / `type Pair`).
//! 2. Zero-arg UFCS (`recv.fn`) vs genuine structural record fields (`{ is_even: true }.is_even`)
//!    across single-file, cross-unit shadowing, and explicit manifest `prelude = "..."`.
//! 3. Lexer-faithful scanner for nested `/* ... */` comments, `"""..."""` triple strings, and `${...}` interpolations.
//! 4. Strict value vs type namespace separation (`Ordering = 42`, `Pair = 42`, `type clamp = int`).
//! 5. Multi-target & wildcard-first `Decl::Bind` (`a, is_even = ...`, `_, is_even = ...`).
//! 6. Multi-unit `Pat::Ctor` rewriting & forced-mangled emission (`__zed_prel_Pair(...)`).

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DiagFormat, OracleConfig, PackageConfig, RunConfig, compile_source,
    compile_workspace_file, might_reference_embedded_prelude, run_jit, run_workspace_jit,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

static REG_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Self {
        let seq = REG_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r2-prel-reg-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        assert!(fs::create_dir_all(&dir).is_ok());
        Self(dir)
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.0.join(rel);
        if let Some(p) = full.parent() {
            assert!(fs::create_dir_all(p).is_ok());
        }
        assert!(fs::write(&full, content).is_ok());
        full
    }
}

impl Drop for TempPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_single_surface(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{name} failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(run_jit(&unit, &RunConfig::default(), None)?.surface)
}

#[test]
fn bug1_prelude_struct_never_hijacks_user_struct_or_type_alias() -> TestRes {
    // Multi-unit: `helper.zed` defines its own `struct Pair { x: int }` and calls `Pair(x: 1)`.
    let pkg = TempPkg::new("bug1-pair-struct");
    pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg.write(
        "helper.zed",
        "struct Pair { x: int }\nmake_x() -> int = Pair(x: 1).x;\n",
    );
    let main_file = pkg.write(
        "main.zed",
        "import helper.{make_x};\nmain() -> int = make_x();\n",
    );
    let out = run_workspace_jit(
        &main_file,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.surface, "1");

    // Single-file: user `struct Pair { x: int }` coexists cleanly with prelude `swap_pair`.
    let single_src = "\
struct Pair { x: int }
main() -> int = Pair(x: 7).x + swap_pair({ first: 1, second: 2 }).first;
";
    let rep = verify_differential("bug1_struct_pair", single_src, &OracleConfig::default())?;
    assert_eq!(rep.aot_canonical, "int:9");

    // Single-file: user `type Pair = int;` shadows prelude struct -> `Pair(first: 1, second: 2)` fails.
    let bad = compile_source(
        "bug1_type_pair.zed",
        "type Pair = int;\nmain() -> int = Pair(first: 1, second: 2).first;\n",
        CompileConfig::default(),
    )?;
    assert!(
        bad.has_errors(),
        "user `type Pair = int` must prevent prelude struct ctor lookup"
    );
    assert!(run_jit(&bad, &RunConfig::default(), None).is_err());
    Ok(())
}

#[test]
fn bug2_zero_arg_ufcs_works_across_single_multi_and_manifest_preserving_records() -> TestRes {
    // 1. Single-file zero-arg UFCS + genuine record field named `is_even`.
    let single_src = "\
main() -> (bool, bool, int) = (42.is_even, { is_even: false }.is_even, Pair(first: 3, second: 9).swap_pair.first);
";
    let rep = verify_differential("bug2_single_ufcs", single_src, &OracleConfig::default())?;
    assert_eq!(rep.aot_canonical, "tuple:(bool:true,bool:false,int:9)");

    // 2. Multi-unit silent miscompilation guard: `helper.zed` uses both `n.is_even` (prelude UFCS)
    //    and `r.is_even` (genuine record field) while `main.zed` shadows `is_even` to return `false`.
    let pkg = TempPkg::new("bug2-cross-shadow");
    pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg.write(
        "helper.zed",
        "check_even(n: int) -> bool = n.is_even;\ncheck_rec(r: { is_even: bool }) -> bool = r.is_even;\n",
    );
    let main_file = pkg.write(
        "main.zed",
        "import helper.{check_even, check_rec};\nis_even(n: int) -> bool = false;\nmain() -> (bool, bool, bool) = (check_even(42), check_rec({ is_even: true }), is_even(42));\n",
    );
    let out = run_workspace_jit(
        &main_file,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.surface, "(true, true, false)");

    // 3. Multi-unit where `main.zed` shadows `is_even` with a different parameter type (`Utf8String`).
    let pkg_diff = TempPkg::new("bug2-diff-param");
    pkg_diff.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg_diff.write("helper.zed", "check_even(n: int) -> bool = n.is_even;\n");
    let main_diff = pkg_diff.write(
        "main.zed",
        "import helper.{check_even};\nis_even(s: Utf8String) -> bool = false;\nmain() -> bool = check_even(42);\n",
    );
    let out_diff = run_workspace_jit(
        &main_diff,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out_diff.surface, "true");

    // 4. Explicit manifest `prelude = "custom.prel"` with zero-arg UFCS, genuine record field,
    //    chained UFCS->record (`75.wrap_big.is_big`), single & chained `let`-bound UFCS->record,
    //    alternating record->UFCS->record, union-with-atom record field, and non-fn `is_even = true` shadow.
    let ovr = TempPkg::new("bug2-manifest-ufcs");
    ovr.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"custom.prel\";\n",
    );
    ovr.write(
        "custom/prel.zed",
        "\
@checked
is_big(n: int) -> bool = n > 100;
wrap_big(n: int) -> { is_big: bool } = { is_big: n > 50 };
same_rec(r: { same_rec: bool }) -> bool = false;
read_other(r: { other: int }) -> int = r.other;
",
    );
    let ovr_main = ovr.write(
        "main.zed",
        "\
opt_rec(flag: bool) -> { is_big: bool } | #none = if flag { { is_big: true } } else { #none };
main() -> (bool, bool, bool, bool, bool, bool, bool, int) = {
    local v = 75.wrap_big;
    local r = { wrap_big: 75 };
    local a = r.wrap_big;
    local b = a.wrap_big;
    local u = opt_rec(true).is_big else #none -> false;
    local sr = { same_rec: true }.same_rec;
    local ro = { other: 9 }.read_other;
    (200.is_big, { is_big: false }.is_big, 75.wrap_big.is_big, v.is_big, b.is_big, u, sr, ro)
};
",
    );
    let ovr_out = run_workspace_jit(
        &ovr_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(
        ovr_out.surface,
        "(true, false, true, true, true, true, true, 9)"
    );

    // 5. Non-function value shadow `is_even = true;` in `main.zed` while `helper.zed` uses `n.is_even` & `r.is_even`.
    let pkg_val = TempPkg::new("bug2-nonfn-shadow");
    pkg_val.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg_val.write(
        "helper.zed",
        "check_even(n: int) -> bool = n.is_even;\ncheck_rec(r: { is_even: bool }) -> bool = r.is_even;\n",
    );
    let main_val = pkg_val.write(
        "main.zed",
        "import helper.{check_even, check_rec};\nis_even = true;\nmain() -> (bool, bool, bool) = (is_even, check_even(42), check_rec({ is_even: false }));\n",
    );
    let out_val = run_workspace_jit(
        &main_val,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out_val.surface, "(true, true, false)");
    Ok(())
}

#[test]
fn bug3_scanner_handles_nested_block_comments_triple_strings_and_interpolation() -> TestRes {
    // Nested block comments with stray `"` never swallow subsequent prelude calls.
    let block_src =
        "/* don't forget \"quote /* nested \"still */ */\nmain() -> int = clamp(50, 0, 10);\n";
    assert_eq!(run_single_surface("bug3_block.zed", block_src)?, "10");

    // Triple-quoted string with odd embedded `"` never swallows subsequent prelude calls.
    let triple_src = "msg() -> Utf8String = \"\"\"say \"hi\"\"\";\nmain() -> (Utf8String, int) = (msg(), clamp(50, 0, 10));\n";
    assert_eq!(
        run_single_surface("bug3_triple.zed", triple_src)?,
        "(\"say \\\"hi\", 10)"
    );

    // String interpolation `${...}` (including nested braces) triggers prelude detection.
    assert!(might_reference_embedded_prelude(
        "f(x: int) -> Utf8String = \"val=${ { local y = clamp(x, 0, 10); y } }\";\n"
    ));
    assert!(might_reference_embedded_prelude(
        "f(x: int) -> Utf8String = \"\"\"val=${clamp(x, 0, 10)}\"\"\";\n"
    ));
    assert!(might_reference_embedded_prelude(
        "\"unterminated ${x\nmain() -> int = clamp(50, 0, 10);\n"
    ));
    assert!(might_reference_embedded_prelude(
        "\"unterminated\nmain() -> int = clamp(50, 0, 10);\n"
    ));
    // Comments, triple strings, annotations, and atoms must NOT falsely trigger fast path.
    assert!(!might_reference_embedded_prelude(
        "/* outer /* clamp */ gcd */\n@clamp\ntype T = #clamp;\nmsg() -> Utf8String = \"\"\"clamp \"gcd\" \"\"\";\nmain() -> int = 1;\n"
    ));
    Ok(())
}

#[test]
fn bug4_value_and_type_namespaces_stay_strictly_separate() -> TestRes {
    // Single-file: value `Ordering = 42` does not break prelude type `Ordering`.
    let ord_src = "\
Ordering = 42;
f(o: Ordering) -> int = ordering_to_int(o);
main() -> int = Ordering + f(#lt);
";
    assert_eq!(run_single_surface("bug4_ord.zed", ord_src)?, "41");

    // Single-file: value `Pair = 42` preserves type `Pair` AND keeps `swap_pair`'s internal `Pair(...)` ctor hygienic.
    let pair_src = "\
Pair = 42;
f(p: Pair) -> int = p.first;
main() -> int = Pair + f({ first: 1, second: 2 }) + swap_pair({ first: 1, second: 2 }).first;
";
    assert_eq!(run_single_surface("bug4_pair.zed", pair_src)?, "45");

    // Single-file: `type clamp = int` does not break prelude function `clamp`.
    let clamp_src = "\
type clamp = int;
f(x: clamp) -> int = clamp(x, 0, 5);
main() -> int = f(9);
";
    assert_eq!(run_single_surface("bug4_clamp.zed", clamp_src)?, "5");

    // Multi-unit: `main.zed` shadows `type clamp`, value `Ordering`, and value `Pair`,
    // while both `main.zed` and `helper.zed` continue using the unshadowed opposite namespaces.
    let pkg = TempPkg::new("bug4-multi-ns");
    pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg.write(
        "helper.zed",
        "\
h(x: int) -> int = clamp(x, 0, 10);
o_fn() -> Ordering = compare(1, 2);
mk_pair() -> Pair = Pair(first: 4, second: 8);
",
    );
    let main_file = pkg.write(
        "main.zed",
        "\
import helper.{h, o_fn, mk_pair};
type clamp = int;
Ordering = 10;
Pair = 100;
use_ord(o: Ordering) -> int = ordering_to_int(o);
use_pair(p: Pair) -> int = p.first;
main() -> (int, int, int) = (clamp(9, 0, 5) + h(9), Ordering + use_ord(o_fn()), Pair + use_pair(mk_pair()));
",
    );
    let compiled = compile_workspace_file(&main_file, PackageConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "multi-unit ns errors:\n{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_workspace_jit(
        &main_file,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.surface, "(14, 9, 104)");
    Ok(())
}

#[test]
fn bug5_and_bug6_multi_target_binds_and_multi_unit_pat_ctor_mangling() -> TestRes {
    // Bug #5a: multi-target bind `a, is_even = (1, true)`.
    let multi_bind = "\
a, is_even = (1, true);
main() -> (int, bool, int) = (a, is_even, pow_int(2, 10));
";
    assert_eq!(
        run_single_surface("bug5_multi.zed", multi_bind)?,
        "(1, true, 1024)"
    );

    // Bug #5b: wildcard-first bind `_, is_even = (1, true)`.
    let wild_bind = "\
_, is_even = (1, true);
main() -> (bool, int) = (is_even, pow_int(2, 10));
";
    assert_eq!(
        run_single_surface("bug5_wild.zed", wild_bind)?,
        "(true, 1024)"
    );

    // Bug #6a: multi-unit `helper.zed` uses `Pat::Ctor` on prelude `Pair` while `main.zed` shadows `struct Pair`.
    let pkg = TempPkg::new("bug6-pat-ctor-struct");
    pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg.write(
        "helper.zed",
        "sum_pair(p: Pair) -> int = match p { Pair(first: a, second: b) -> a + b };\nmk() -> Pair = Pair(first: 3, second: 4);\n",
    );
    let main_file = pkg.write(
        "main.zed",
        "import helper.{sum_pair, mk};\nstruct Pair { x: int }\nmain() -> int = Pair(x: 10).x + sum_pair(mk());\n",
    );
    let out = run_workspace_jit(
        &main_file,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out.surface, "17");

    // Bug #6b: same when `main.zed` shadows with `type Pair = int;` and `helper.zed` only matches `Pair(...)` ctor!
    let pkg2 = TempPkg::new("bug6-pat-ctor-type");
    pkg2.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg2.write(
        "helper.zed",
        "sum_pair(p: { first: int, second: int }) -> int = match p { Pair(first: a, second: b) -> a + b };\n",
    );
    let main_file2 = pkg2.write(
        "main.zed",
        "import helper.{sum_pair};\ntype Pair = int;\nmain() -> Pair = sum_pair({ first: 5, second: 6 });\n",
    );
    let out2 = run_workspace_jit(
        &main_file2,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(out2.surface, "11");
    Ok(())
}

#[test]
fn bug7_field_access_never_injects_multi_arg_or_safe_field_prelude() -> TestRes {
    // 1. Struct field `s.complex` shares a name with 2-arg prelude `complex(r, i) -> ComplexInt`;
    //    bare field projection cannot UFCS-call a 2-arg function, so the algebra prelude must NOT
    //    be injected and plain integer division `a / b else #divByZero -> 0` must compile cleanly.
    let src_legacy = "\
struct S { complex: bool }
g(s: S) -> bool = s.complex;
f(a: int, b: int) -> int = a / b else #divByZero -> 0;
main() -> int = if g(S(complex: true)) { f(4, 2) } else { 0 };
";
    let prep = zed_driver::prepare_source_with_prelude(src_legacy, true);
    assert!(
        !prep.prelude_used,
        "s.complex must not inject 2-arg prelude `complex` (included_decls={})",
        prep.included_decls
    );
    let rep = verify_differential("bug7_field_complex", src_legacy, &OracleConfig::default())?;
    assert_eq!(rep.aot_canonical, "int:2");

    // Same program under SyntaxMode::DotAssign.
    let src_dot = "\
struct S { complex: bool }
g(s: S) -> bool = s.complex;
f(a: int, b: int) -> int = a / b else #divByZero -> 0;
main() -> int = if g(S(complex: true)) { f(4, 2) } else { 0 };
";
    let unit = zed_driver::compile_source_with_mode(
        "bug7_field_complex_dot.zed",
        src_dot,
        CompileConfig::default(),
        zed_syntax::SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "dot-assign s.complex + int div failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(run_jit(&unit, &RunConfig::default(), None)?.surface, "2");

    // 2. Safe field access `s?.is_even` never invokes UFCS and must not inject prelude `is_even`.
    let src_safe = "\
struct Flag { is_even: bool }
read_flag(x: Flag | #none) -> bool | #none = x?.is_even;
main() -> bool = read_flag(Flag(is_even: true)) else #none -> false;
";
    let prep_safe = zed_driver::prepare_source_with_prelude(src_safe, true);
    assert!(
        !prep_safe.prelude_used,
        "safe field access `?.is_even` must not inject prelude `is_even`"
    );
    assert_eq!(run_single_surface("bug7_safe_field.zed", src_safe)?, "true");

    // 3. Genuine method-call UFCS `3.complex(4)` still injects 2-arg prelude `complex(r, i)`.
    let src_method = "main() -> int = 3.complex(4).c_re + 3.complex(4).c_im;\n";
    let prep_method = zed_driver::prepare_source_with_prelude(src_method, true);
    assert!(
        prep_method.prelude_used,
        "method-call UFCS `3.complex(4)` must still inject prelude `complex`"
    );
    assert_eq!(
        run_single_surface("bug7_method_complex.zed", src_method)?,
        "7"
    );
    Ok(())
}
