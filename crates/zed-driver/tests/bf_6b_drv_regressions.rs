#![forbid(unsafe_code)]
//! Permanent regression and 4-way differential parity tests for standalone AOT
//! compiler-symbol hygiene on real compiled `.o` artifacts, exact `#errs` map vs
//! string-literal canonical oracle comparisons, dual proof-optimization native
//! parity, and block-scoped overloaded `local` functions.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotObject, COMPILER_SYMBOL_DENYLIST, DwarfSummary, OptStats, find_disallowed_symbols,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OptLevel, OracleConfig, RunConfig,
    compile_source, emit_aot_object, link_aot_object, run_jit, verify_differential,
    verify_native_parity,
};

type TestRes = Result<(), Box<dyn Error>>;
static REG_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = REG_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-bf6b-drv-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_c_object(
    dir: &std::path::Path,
    stem: &str,
    c_src: &str,
) -> Result<AotObject, Box<dyn Error>> {
    let c_path = dir.join(format!("{stem}.c"));
    let obj_path = dir.join(format!("{stem}.o"));
    fs::write(&c_path, c_src)?;
    let out = Command::new("cc")
        .args(["-c", "-O2", "-fPIC"])
        .arg(&c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()?;
    assert!(
        out.status.success(),
        "cc failed to compile {stem}.c: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = fs::read(&obj_path)?;
    Ok(AotObject {
        bytes,
        opt_stats: OptStats::default(),
        debug_summary: DwarfSummary::default(),
        share_stats: Default::default(),
    })
}

#[test]
fn real_compiled_object_with_compiler_symbol_is_rejected_and_cleaned_up() -> TestRes {
    let tmp = TempDir::new("real_obj_hyg")?;

    // Positive control: an identical real `.o` with a benign user symbol links cleanly
    // into a standalone `< 1 MB` executable via LLD and runs with exit status `0`.
    let clean_obj = compile_c_object(
        &tmp.0,
        "clean_probe",
        "int zed_user_clean_probe(void) { return 0; }\nint main(void) { return zed_user_clean_probe(); }\n",
    )?;
    for strip in [false, true] {
        let mut ok_cfg = BuildConfig::new(tmp.0.join(format!("clean_bin_{strip}")));
        ok_cfg.strip = strip;
        let built = link_aot_object(&clean_obj, &ok_cfg)?;
        assert!(built.binary.path.exists());
        if strip {
            assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
        }
        let status = Command::new(&built.binary.path).status()?;
        assert!(status.success());
    }

    // Negative controls: real compiled `.o` objects exporting forbidden compiler symbols
    // (`zed_kernel_*`, `zed_codegen_*`) must be rejected by `link_aot_object` under both
    // unstripped and stripped configurations, and the linked binary must be removed.
    for (stem, leaked_sym) in [
        ("leaked_kernel", "zed_kernel_leaked_probe"),
        ("leaked_codegen", "zed_codegen_leaked_probe"),
    ] {
        let bad_c = format!(
            "int {leaked_sym}(void) {{ return 0; }}\nint main(void) {{ return {leaked_sym}(); }}\n"
        );
        let bad_obj = compile_c_object(&tmp.0, stem, &bad_c)?;
        for strip in [false, true] {
            let mut bad_cfg = BuildConfig::new(tmp.0.join(format!("{stem}_bin_{strip}")));
            bad_cfg.strip = strip;
            let err = link_aot_object(&bad_obj, &bad_cfg)
                .expect_err("real compiled .o containing compiler symbol must be rejected");
            let msg = err.to_string();
            assert!(
                msg.contains("disallowed symbols linked into standalone ELF")
                    && msg.contains(leaked_sym),
                "expected hygiene rejection naming `{leaked_sym}`, got: {msg}"
            );
            assert!(
                !bad_cfg.output_path.exists(),
                "failed hygiene check must delete output binary {:?}",
                bad_cfg.output_path
            );
        }
    }
    Ok(())
}

#[test]
fn oracle_preserves_string_literals_exact_errs_maps_and_any_tuples() -> TestRes {
    let probe = compile_source(
        "probe.zed",
        "main() -> int = 0;\n",
        CompileConfig::default(),
    )?;
    let eid = probe.atoms.errs;

    // 1. Ordinary string literals containing canonical `#errs(map:{...})` syntax must never be
    // rewritten by the oracle, both under exact `Utf8String` and under ambiguous `Any` tuples.
    let lit_body = format!("atom:{eid}(map:{{atom:1=>atom:1}})");
    let want_str = format!("str:\"{lit_body}\"");
    let str_exact_src = format!("main() -> Utf8String = \"{lit_body}\";\n");
    let rep_str = verify_differential("errs_lit_exact", &str_exact_src, &OracleConfig::default())?;
    assert_eq!(rep_str.kernel_canonical, want_str);
    assert_eq!(rep_str.jit_pre_pe_canonical, want_str);
    assert_eq!(rep_str.jit_post_pe_canonical, want_str);
    assert_eq!(rep_str.aot_canonical, want_str);

    let str_any_src = format!("main() -> Any = ([1], \"{lit_body}\");\n");
    let rep_str_any = verify_differential("errs_lit_any", &str_any_src, &OracleConfig::default())?;
    let want_any_tup = format!("tuple:(array:[int:1],{want_str})");
    assert_eq!(rep_str_any.kernel_canonical, want_any_tup);
    assert_eq!(rep_str_any.aot_canonical, want_any_tup);

    // 2. Explicit `#errs(Map(#a, #a))` and `Any`-typed `#errs({ #a -> #a })` must preserve
    // `map:{atom:X=>atom:X}` rather than rewriting an actual map into a set.
    for (tag, src) in [
        (
            "errs_exact_identity_map",
            "main() -> #errs(Map(#a, #a)) = #errs({ #a -> #a });\n",
        ),
        (
            "errs_any_identity_map",
            "main() -> Any = #errs({ #a -> #a });\n",
        ),
    ] {
        let rep = verify_differential(tag, src, &OracleConfig::default())?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
        assert!(
            rep.kernel_canonical
                .starts_with(&format!("atom:{eid}(map:{{atom:"))
                && rep.kernel_canonical.contains("=>atom:"),
            "{tag}: expected preserved `#errs` map wire tag, got {}",
            rep.kernel_canonical
        );
    }

    // 3. Sibling string literals containing `"arr:["`, `"array:["`, or `"map:{"` inside an `Any`
    // tuple must never disable `#errs` set normalization on sibling elements.
    for (tag, text) in [
        ("any_errs_plain", "plain"),
        ("any_errs_arr_short", "arr:["),
        ("any_errs_array_tag", "array:["),
        ("any_errs_map_tag", "map:{"),
    ] {
        let src = format!("main() -> Any = (#errs({{ #a }}), \"{text}\");\n");
        let rep = verify_differential(tag, &src, &OracleConfig::default())?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
        assert!(
            rep.kernel_canonical
                .starts_with(&format!("tuple:(atom:{eid}(set:{{atom:"))
                && rep.kernel_canonical.ends_with(&format!(",str:\"{text}\")")),
            "{tag}: unexpected canonical output {}",
            rep.kernel_canonical
        );
    }

    // 4. `verify_native_parity` exercises both `enable_proof_opts = true` and `false`.
    let nat_src = r#"
sum_down(n: int, acc: int) -> int = if n <= 0 { acc } else { sum_down(n - 1, acc + n) };
main() -> int = sum_down(500, 0);
"#;
    for enable_proof_opts in [true, false] {
        let cfg = OracleConfig {
            stack_limit: 32,
            enable_proof_opts,
            ..OracleConfig::default()
        };
        let rep = verify_native_parity(&format!("nat_po_{enable_proof_opts}"), nat_src, &cfg)?;
        assert_eq!(rep.jit_pre_pe_canonical, "int:125250");
        assert_eq!(rep.jit_post_pe_canonical, "int:125250");
        assert_eq!(rep.aot_canonical, "int:125250");
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }
    Ok(())
}

#[test]
fn block_local_overloaded_functions_4way_differential_parity_and_aot_hygiene() -> TestRes {
    let src = r#"
top_ov(x: int) -> int = x + 100;
top_ov(s: Utf8String) -> int = s.len + 200;

apply_int(cb: int -> int, v: int) -> int = cb(v);

main() -> (int, int, int, int, int) = {
    local outer_bias = 7;

    local multi = {
        local f(x: int) -> int = x + outer_bias;
        local f(s: Utf8String) -> int = s.len * 10 + outer_bias;
        local f(flag: bool, step: int = 5) -> int = if flag { step + outer_bias } else { step };
        local pick: int -> int = f;
        f(3) + f("zed") + f(true) + f(false, 9) + 6.f() + apply_int(pick, 11)
    };

    local shadow_a = {
        local top_ov(x: int) -> int = x * 3;
        local top_ov(flag: bool) -> int = if flag { 40 } else { 0 };
        top_ov(8) + top_ov(true)
    };

    local shadow_b = {
        local top_ov(x: int) -> int = x + 50;
        local top_ov(a: int, b: int) -> int = a * b;
        top_ov(4) + top_ov(6, 7)
    };

    local mutual_fwd = {
        local step(n: int) -> int = if n <= 0 { step(false) } else { step(true) + step(n - 1) };
        local step(active: bool) -> int = if active { 8 } else { 2 };
        step(3)
    };

    local top_intact = top_ov(5) + top_ov("abcd");
    (multi, shadow_a, shadow_b, mutual_fwd, top_intact)
};
"#;
    // multi: (3+7)=10 + (30+7)=37 + (5+7)=12 + 9 + (6+7)=13 + (11+7)=18 => 99
    // shadow_a: 24 + 40 => 64
    // shadow_b: 54 + 42 => 96
    // mutual_fwd: 3 * 8 + 2 => 26
    // top_intact: 105 + 204 => 309
    let want = "tuple:(int:99,int:64,int:96,int:26,int:309)";

    for (tag, opt_level, enable_proof_opts) in [
        ("bf6b_local_ov_speed", OptLevel::Speed, true),
        ("bf6b_local_ov_fast", OptLevel::Fast, false),
    ] {
        let cfg = OracleConfig {
            opt_level,
            enable_proof_opts,
            ..OracleConfig::default()
        };
        let rep = verify_differential(tag, src, &cfg)?;
        assert_eq!(rep.max_check_executions, 1);
        assert_eq!(rep.kernel_canonical, want);
        assert_eq!(rep.jit_pre_pe_canonical, want);
        assert_eq!(rep.jit_post_pe_canonical, want);
        assert_eq!(rep.aot_canonical, want);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }

    // Explicitly verify zero live RC objects and zero compiler symbols on stripped AOT ELF.
    let unit = compile_source("bf6b_local_ov.zed", src, CompileConfig::default())?;
    assert!(!unit.has_errors());
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, want);
    assert_eq!(jit_out.live_objects, 0);

    let tmp = TempDir::new("local_ov_aot")?;
    let bcfg = BuildConfig::new(tmp.0.join("local_ov_bin"));
    let obj = emit_aot_object(&unit, &bcfg)?;
    assert!(find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let built = link_aot_object(&obj, &bcfg)?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&built.binary.path)?;
    assert!(find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    Ok(())
}
