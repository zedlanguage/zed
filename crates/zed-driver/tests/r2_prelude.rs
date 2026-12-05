//! End-to-end `R2-04` Track A integration & differential oracle suite:
//! - Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
//!   across every public helper in `zed/prelude/core.zed` and `zed/prelude/math.zed`.
//! - UFCS calls on prelude functions & structs (`150.clamp(0, 100)`, `p.swap_pair()`, `o.flip_ordering()`).
//! - Hygienic user shadowing (single-file and cross-unit), `local` prelude privacy, inline `test { ... }`.
//! - Explicit `zed.manifest` `prelude = "..."` override and missing prelude unit diagnostics.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, build_workspace_aot, compile_source, compile_workspace_file,
    embedded_prelude_exports, embedded_prelude_hash, load_workspace_from_file,
    might_reference_embedded_prelude, prepare_source_with_prelude, run_tests_source,
    run_workspace_jit, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

static PRELUDE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Self {
        let seq = PRELUDE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r2-prelude-{tag}-{}-{seq}", std::process::id()));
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

#[test]
fn prelude_core_and_math_pass_4way_differential_oracle_with_ufcs() -> TestRes {
    let core_src = r#"
maybe_inc(x: int) -> IntOption = if x > 0 { x + 1 } else { #none };

main() -> (int, bool, f64, Utf8String, int, int, int, int, Utf8String, Pair) = {
    local i = identity(42);
    local b = bool_not(identity(false)) && always(true, false);
    local f = identity(-0.0);
    local s = always(identity("zed"), "ignored");

    local o1 = compare(3, 5);
    local o2 = compare(2.5, 2.5);
    local o_score = (if is_lt(o1) { 1 } else { 0 })
        + (if is_eq(o2) { 2 } else { 0 })
        + (if is_gt(o1.flip_ordering()) { 4 } else { 0 })
        + ordering_to_int(compare(9, 4));

    local opt_some: IntOption = 10;
    local opt_none: IntOption = #none;
    local opt_val = unwrap_or(map_option(opt_some, (n: int) -> n * 2), -1)
        + unwrap_or(and_then_option(opt_some, maybe_inc), -1)
        + unwrap_or(opt_none, 5)
        + (if is_some(opt_some) && is_none(opt_none) { 1 } else { 0 })
        + (if unwrap_or(#none, true) { 1 } else { 0 });

    local res_ok: IntResult = 15;
    local res_err: IntResult = #err("bad");
    local res_val = result_or(map_result(res_ok, (n: int) -> n + 3), 0)
        + result_or(res_err, 7)
        + (if is_ok(res_ok) && is_err(res_err) { 1 } else { 0 });

    local div_val = (checked_div(20, 4) else #divByZero -> -1)
        + div_or(10, 0, 9)
        + mod_or(17, 5, 0)
        + mod_or(17, 0, 3);

    local msg = err_message(res_err, "ok") ++ ":" ++ err_message(res_ok, "ok")
        ++ ":" ++ result_or(#err("x"), "fb")
        ++ ":" ++ unwrap_or(#none, "sfb");
    local swapped = Pair(first: 11, second: 22).swap_pair();

    (i + always(0, 99), b, f, s, o_score, opt_val, res_val, div_val, msg, swapped)
};
"#;
    let rep_core = verify_differential("prelude_core_4way", core_src, &OracleConfig::default())?;
    assert_eq!(rep_core.max_check_executions, 1);
    assert!(rep_core.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep_core.aot_canonical, rep_core.jit_post_pe_canonical);
    assert!(rep_core.kernel_canonical.contains("f64:0x8000000000000000"));
    assert!(rep_core.kernel_canonical.contains("str:\"bad:ok:fb:sfb\""));

    let math_src = r#"
main() -> (int, f64, int, f64, bool, bool, int, f64, int, int, int, int, int, int, f64) = {
    local c_i = 150.clamp(0, 100) + clamp(-5, 0, 100) + clamp(42, 0, 100);
    local c_f = clamp(3.5, 0.0, 2.0);
    local s_i = sign(-9) + sign(0) + sign(8) + 10;
    local s_f = sign(-2.5) + sign(2.5) + sign(0.0);
    local parity_ok = 42.is_even() && is_odd(7) && !is_even(9) && !is_odd(8);
    local range_ok = in_range(5, 1, 10) && !in_range(11, 1, 10) && in_range(0.5, 0.0, 1.0);
    local diff_i = abs_diff(10, 3) + abs_diff(3, 10);
    local diff_f = abs_diff(1.5, 4.0) + square(2.0);
    local sq_cb = square(6) + cube(3);
    local mid = midpoint(10, 20);
    local g = gcd(-48, 18);
    local l = lcm(12, 18) + lcm(0, 5);
    local p = pow_int(2, 10);
    local f_sat = factorial(6) + sat_sub(10, 3) + sat_sub(3, 10);
    local lrp = lerp(10.0, 20.0, 0.25);
    (c_i, c_f, s_i, s_f, parity_ok, range_ok, diff_i, diff_f, sq_cb, mid, g, l, p, f_sat, lrp)
};
"#;
    let rep_math = verify_differential("prelude_math_4way", math_src, &OracleConfig::default())?;
    assert_eq!(rep_math.max_check_executions, 1);
    assert!(rep_math.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep_math.aot_canonical, rep_math.jit_post_pe_canonical);
    assert!(rep_math.kernel_canonical.contains("int:1024"));
    assert!(rep_math.kernel_canonical.contains("int:727"));

    // Verify deterministic BLAKE3 prelude hash & inline `test { ... }` runner with prelude calls.
    assert_eq!(embedded_prelude_hash(), embedded_prelude_hash());
    assert!(embedded_prelude_exports().contains(&"clamp"));
    let test_src = "\
bounded(x: int) -> int = clamp(x, 0, 10)
test { -5 -> 0, 4 -> 4, 99 -> 10 }
test_gcd_ok() -> bool = gcd(48, 18) == 6;
";
    let trep = run_tests_source("prel_test.zed", test_src, &RunConfig::default())?;
    assert_eq!((trep.passed, trep.failed), (4, 0));
    Ok(())
}

#[test]
fn prelude_hygienic_shadowing_local_privacy_and_span_preservation() -> TestRes {
    // 1. User shadows `is_even` AND calls prelude `pow_int` (which internally calls prelude `is_even`)!
    let shadow_src = r#"
is_even(n: int) -> bool = n == 0;
clamp(x: int) -> int = x + 1000;
type Ordering = int;

main() -> (Ordering, bool, int, int) = (clamp(7), is_even(4), pow_int(2, 10), gcd(24, 36));
"#;
    let rep = verify_differential("prelude_shadow_4way", shadow_src, &OracleConfig::default())?;
    assert_eq!(
        rep.aot_canonical,
        "tuple:(int:1007,bool:false,int:1024,int:12)"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    // 2. Private `local` prelude helpers (`abs_nonneg`, `gcd_pos`) cannot be called by user code.
    let priv_u = compile_source(
        "priv.zed",
        "main() -> int = gcd_pos(6, 4);\n",
        CompileConfig::default(),
    )?;
    assert!(priv_u.has_errors(), "local prelude helper must not leak");

    // 3. Disabling prelude rejects `clamp`.
    let no_prel = compile_source(
        "no_prel.zed",
        "main() -> int = clamp(5, 0, 3);\n",
        CompileConfig {
            use_prelude: false,
            ..CompileConfig::default()
        },
    )?;
    assert!(no_prel.has_errors());
    assert!(!no_prel.prelude_used);

    // 4. Error line/column in user code using prelude stays exact (prelude appended AFTER source!).
    let err_src = "ok() -> int = clamp(5, 0, 3);\nbad() -> bool = 42;\n";
    let err_u = compile_source("span_exact.zed", err_src, CompileConfig::default())?;
    assert!(err_u.has_errors());
    assert!(err_u.prelude_used);
    let rendered = err_u.render_diagnostics(DiagFormat::Plain);
    assert!(
        rendered.contains("span_exact.zed:2:"),
        "user error line drifted:\n{rendered}"
    );
    Ok(())
}

#[test]
fn workspace_default_prelude_cross_unit_shadowing_and_manifest_override() -> TestRes {
    // 1. Multi-unit workspace with NO `prelude = ...` in `zed.manifest`:
    //    `helper.zed` uses embedded prelude `clamp(x, 0, 10)` and `gcd`,
    //    while `main.zed` defines its own `clamp(x: int) -> int` (cross-unit hygienic shadowing!).
    let pkg = TempPkg::new("ws-default-prelude");
    pkg.write("zed.manifest", "version = \"0.1.0\";\n");
    pkg.write(
        "helper.zed",
        "bounded_gcd(a: int, b: int) -> int = clamp(gcd(a, b), 0, 10);\n",
    );
    let main_file = pkg.write(
        "main.zed",
        "import helper.{bounded_gcd};\nclamp(x: int) -> int = x + 50;\nmain() -> int = clamp(2) + bounded_gcd(48, 18);\n",
    );
    let compiled = compile_workspace_file(&main_file, PackageConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "{}",
        compiled.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(compiled.unit_count(), 2);
    let jit = run_workspace_jit(
        &main_file,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    // clamp(2) = 52; bounded_gcd(48, 18) = clamp(6, 0, 10) = 6 -> 58
    assert_eq!(jit.surface, "58");
    let bin = pkg.0.join("ws_prel_bin");
    let built = build_workspace_aot(
        &main_file,
        PackageConfig::default(),
        &BuildConfig::new(&bin),
    )?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let out = Command::new(&bin).output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "int:58");

    // 2. Multi-unit workspace with EXPLICIT `prelude = "custom.prel";` override:
    //    `main.zed` calls `custom_double` & `CustomTag` directly WITHOUT importing `custom.prel`!
    let ovr = TempPkg::new("ws-manifest-override");
    ovr.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"custom.prel\";\n",
    );
    ovr.write(
        "custom/prel.zed",
        "local hidden = 1;\ntype CustomTag = #yes | #no;\ncustom_double(x: int) -> int = x * 2 + hidden;\n",
    );
    let ovr_main = ovr.write(
        "main.zed",
        "score(t: CustomTag) -> int = match t { #yes -> custom_double(20), #no -> 0 };\nmain() -> int = score(#yes);\n",
    );
    let ovr_jit = run_workspace_jit(
        &ovr_main,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(ovr_jit.surface, "41");

    // Default embedded prelude `clamp` is overridden and therefore unbound under `prelude = "custom.prel"`.
    let ovr_clamp = ovr.write("use_clamp.zed", "main() -> int = clamp(5, 0, 3);\n");
    let ovr_err = compile_workspace_file(&ovr_clamp, PackageConfig::default())?;
    assert!(
        ovr_err.has_errors(),
        "manifest prelude override should replace embedded prelude"
    );

    // 3. Missing manifest prelude unit emits structured `E_RES_UNKNOWN_UNIT`.
    let bad = TempPkg::new("ws-missing-prelude");
    bad.write(
        "zed.manifest",
        "version = \"0.1.0\";\nprelude = \"does.not.exist\";\n",
    );
    let bad_main = bad.write("main.zed", "main() -> int = 1;\n");
    let ws_bad = load_workspace_from_file(&bad_main, &PackageConfig::default())?;
    assert!(ws_bad.has_errors());
    assert!(
        ws_bad
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_RES_UNKNOWN_UNIT")
    );
    Ok(())
}

#[test]
fn fast_path_shadowing_and_transitive_mangling_work_cleanly() {
    assert!(!might_reference_embedded_prelude(
        "// clamp gcd\ntype T = #clamp | #sign;\nmain() -> Utf8String = \"clamp \\\"gcd\\\"\";\n"
    ));
    assert!(might_reference_embedded_prelude(
        "main() -> int = clamp(1, 0, 2);\n"
    ));
    assert!(might_reference_embedded_prelude(
        "main() -> int = __zed_prel_clamp(1, 0, 2);\n"
    ));

    let no_use = prepare_source_with_prelude("main() -> int = 1 + 2;\n", true);
    assert!(!no_use.prelude_used);
    assert_eq!(no_use.included_decls, 0);

    let disabled = prepare_source_with_prelude("main() -> int = clamp(5, 0, 3);\n", false);
    assert!(!disabled.prelude_used);

    // Local param named `sign` does NOT trigger prelude linking!
    let local_shadow = prepare_source_with_prelude("f(sign: int) -> int = sign + 1;\n", true);
    assert!(!local_shadow.prelude_used);

    // User shadows `is_even` while calling `pow_int` -> prelude's `is_even` mangled hygienically!
    let shadow_and_use = prepare_source_with_prelude(
        "is_even(n: int) -> bool = n == 0;\nmain() -> (bool, int) = (is_even(2), pow_int(2, 10));",
        true,
    );
    assert!(shadow_and_use.prelude_used);
    assert!(shadow_and_use.source.contains("__zed_prel_is_even"));
    assert!(shadow_and_use.source.contains("pow_int("));

    // Calling `gcd` transitively pulls & mangles `local abs_nonneg` and `local gcd_pos`.
    let gcd_prep = prepare_source_with_prelude("main() -> int = gcd(48, 18);\n", true);
    assert!(gcd_prep.prelude_used);
    assert!(gcd_prep.source.contains("__zed_prel_abs_nonneg"));
    assert!(gcd_prep.source.contains("__zed_prel_gcd_pos"));

    // Forced mangled cross-unit reference pulls mangled `clamp` + type `Ordering`.
    let forced = prepare_source_with_prelude(
        "main() -> (__zed_prel_Ordering, int) = (__zed_prel_compare(1, 2), __zed_prel_clamp(9, 0, 5));\n",
        true,
    );
    assert!(forced.prelude_used);
    assert!(forced.source.contains("type __zed_prel_Ordering"));
    assert!(forced.source.contains("__zed_prel_clamp"));

    // Annotated decl, named bind, wildcard bind, top expr, overloaded fn, and Pair ctor pattern.
    let rich = prepare_source_with_prelude(
        "@checked\nK = 1;\n_ = 0;\n1 + 2;\novl(x: int) -> int = clamp(x, 0, 5);\novl(x: f64) -> f64 = clamp(x, 0.0, 5.0);\nsum_pair(p: Pair) -> int = match p { Pair(first: a, second: b) -> a + b };\nmain() -> int = ovl(K) + sum_pair(Pair(first: 2, second: 3));\n",
        true,
    );
    assert!(rich.prelude_used);
    assert!(rich.source.contains("struct Pair"));
    assert!(rich.source.contains("clamp("));

    assert_eq!(
        embedded_prelude_hash(),
        zed_resolve::compute_embedded_prelude_hash()
    );
    assert!(!embedded_prelude_exports().is_empty());
}
