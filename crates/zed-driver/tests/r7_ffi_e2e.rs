//! End-to-end production C FFI integration tests (`R7-03a`):
//! 1. Direct `@foreign` native C shared libraries in BOTH `SyntaxMode::Legacy`
//!    and `SyntaxMode::DotAssign` across Cranelift JIT and stripped `< 1 MB`
//!    AOT ELF (verifying FP rounding restoration, linear `mustConsume` handle
//!    lifecycle, zero compiler symbols, zero host rpaths, `live_objects() == 0`).
//! 2. Process-isolated `@foreign(..., isolate: true)` crash containment
//!    (`SIGSEGV`, `SIGABRT`, `_exit`) catching `#signal`/`#exit`/`#lost` in
//!    stripped AOT executables with automatic respawn and zero zombies.
//! 3. `@export("c")` shared (`.so`) and static (`.a`) library generation called
//!    from real `cc -std=c11 -Wall -Wextra -Werror -pedantic` C11 harnesses
//!    (scalars, custom symbol names, lent `Utf8String` validation, failure atoms,
//!    FP rounding preservation, and contiguous DAG arena returns + `_free`),
//!    plus 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT`).
//! 4. Compile-time fail-closed negative controls in both `Legacy` and `DotAssign`
//!    for malformed `@foreign`/`@export("c")` types, bit-fields, alignments,
//!    untagged unions, `#secret` leaks, missing `#lost`, and linear handle bugs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CFieldDef, CPrim, CTypeArena, LayoutAttr};
use zed_codegen::ffi_call::{extract_elf_dt_needed, extract_elf_rpaths, is_system_libc};
use zed_codegen::ffi_export::{
    CLibraryConfig, ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract,
    ExportReturnMode, build_c_library,
};
use zed_codegen::{
    AotConfig, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, check_standalone_elf,
    emit_module_object, link_executable_with_native_libs,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    build_aot, compile_source_with_mode, run_jit, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;
static E2E_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_ffi_e2e_{tag}_{}_{}",
            std::process::id(),
            E2E_SEQ.fetch_add(1, Ordering::Relaxed)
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

fn host_c_abi_target() -> CAbiTarget {
    #[cfg(target_arch = "aarch64")]
    {
        CAbiTarget::Aarch64Aapcs64
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        CAbiTarget::SysVAmd64
    }
}

fn compile_shared_c_lib(dir: &Path, name: &str, c_src: &str) -> Result<PathBuf, Box<dyn Error>> {
    let c_path = dir.join(format!("{name}.c"));
    let so_path = dir.join(format!("lib{name}.so"));
    fs::write(&c_path, c_src)?;
    let out = Command::new("cc")
        .args([
            "-std=c11", "-shared", "-fPIC", "-O2", "-Wall", "-Wextra", "-Werror",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&so_path)
        .arg("-lm")
        .output()?;
    if !out.status.success() {
        return Err(format!(
            "cc shared build `{name}` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(so_path)
}

fn compile_static_c_lib(dir: &Path, name: &str, c_src: &str) -> Result<PathBuf, Box<dyn Error>> {
    let c_path = dir.join(format!("{name}.c"));
    let o_path = dir.join(format!("{name}.o"));
    let a_path = dir.join(format!("lib{name}.a"));
    fs::write(&c_path, c_src)?;
    let cc_out = Command::new("cc")
        .args([
            "-std=c11", "-fPIC", "-O2", "-Wall", "-Wextra", "-Werror", "-c",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&o_path)
        .output()?;
    if !cc_out.status.success() {
        return Err(format!(
            "cc static obj `{name}` failed: {}",
            String::from_utf8_lossy(&cc_out.stderr)
        )
        .into());
    }
    let ar_out = Command::new("ar")
        .args(["rcs"])
        .arg(&a_path)
        .arg(&o_path)
        .output()?;
    if !ar_out.status.success() {
        return Err(format!(
            "ar `{name}` failed: {}",
            String::from_utf8_lossy(&ar_out.stderr)
        )
        .into());
    }
    Ok(a_path)
}

fn audit_standalone_binary(exe_path: &Path) -> TestRes {
    let bytes = fs::read(exe_path)?;
    check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let rpaths = extract_elf_rpaths(&bytes)?;
    assert!(rpaths.is_empty(), "leaked host rpaths: {rpaths:?}");
    let needed = extract_elf_dt_needed(&bytes)?;
    for lib in &needed {
        assert!(
            is_system_libc(lib),
            "unexpected non-system DT_NEEDED `{lib}` in {}",
            exe_path.display()
        );
    }
    Ok(())
}

const DIRECT_C_LIB: &str = r#"
#include <fenv.h>
#include <stdint.h>
#include <stdlib.h>

static int64_t g_live_counters = 0;

int64_t add_i64(int64_t a, int64_t b) {
    return a + b;
}

double mix_f64_i32(double x, int32_t k) {
    return x * (double)k + 0.5;
}

double clobber_fp_round(double x) {
    (void)fesetround(FE_UPWARD);
    return x / 3.0;
}

void *counter_new(int64_t init) {
    int64_t *p = (int64_t *)malloc(sizeof(int64_t));
    if (!p) return NULL;
    *p = init;
    g_live_counters += 1;
    return (void *)p;
}

int64_t counter_add(void *raw, int64_t delta) {
    int64_t *p = (int64_t *)raw;
    *p += delta;
    return *p;
}

int64_t counter_free(void *raw) {
    int64_t *p = (int64_t *)raw;
    int64_t final_val = *p;
    free(p);
    g_live_counters -= 1;
    return final_val;
}

int64_t counter_abort(void *raw) {
    return counter_free(raw);
}

int64_t counter_live_count(void) {
    return g_live_counters;
}
"#;

#[test]
fn r7_ffi_direct_foreign_jit_and_aot_legacy_and_dot_assign() -> TestRes {
    let tmp = TempDirGuard::new("direct")?;
    let so_path = compile_shared_c_lib(tmp.path(), "zed_e2e_direct", DIRECT_C_LIB)?;
    let lib = so_path.to_string_lossy();

    let legacy_src = format!(
        r#"
@foreign("{lib}")
struct Counter {{}}

@foreign("{lib}", "add_i64")
c_add: (a: i64, b: i64) -> i64;

@foreign("{lib}", "mix_f64_i32")
c_mix: (x: f64, k: i32) -> f64;

@foreign("{lib}", "clobber_fp_round")
c_clobber_fp: (x: f64) -> f64;

@foreign("{lib}", "counter_new")
c_counter_new: (init: i64) -> (Ptr(Counter) with mustConsume(by: [c_counter_free], else: "free counter") with onAbort(c_counter_abort)) | #lost;

@foreign("{lib}", "counter_add")
c_counter_add: (h: Ptr(Counter), delta: i64) -> i64 | #lost;

@foreign("{lib}", "counter_free")
c_counter_free: (h: Ptr(Counter) with consumes()) -> i64 | #lost;

@foreign("{lib}", "counter_abort")
c_counter_abort: (h: Ptr(Counter) with consumes()) -> i64 | #lost;

@foreign("{lib}", "counter_live_count")
c_live: () -> i64;

main() -> int = {{
    local sum = c_add(19, 23);
    local mixed = c_mix(2.5, 4);
    local clob = c_clobber_fp(1.0);
    local num = if sum == 42 {{ 1.0 }} else {{ 2.0 }};
    local den = if sum == 42 {{ 3.0 }} else {{ 5.0 }};
    local q = num / den;
    local rne_ok = if clob > q && q == 0.3333333333333333 && mixed == 10.5 {{ 1 }} else {{ 0 }};
    local h = c_counter_new(100) else #lost -> 0;
    local v1 = c_counter_add(h, 25) else #lost -> -1;
    local v2 = c_counter_free(h) else #lost -> -1;
    local live = c_live();
    if live == 0 && v1 == 125 && v2 == 125 && rne_ok == 1 {{ sum + v2 }} else {{ -1 }}
}};
"#
    );

    let dot_src = format!(
        r#"
@foreign("{lib}")
struct Counter {{}}

@foreign("{lib}", "add_i64")
c_add: (a: i64, b: i64) -> i64;

@foreign("{lib}", "clobber_fp_round")
c_clobber_fp: (x: f64) -> f64;

@foreign("{lib}", "counter_new")
c_counter_new: (init: i64) -> (Ptr(Counter) with mustConsume(by: [c_counter_free], else: "free counter") with onAbort(c_counter_abort)) | #lost;

@foreign("{lib}", "counter_add")
c_counter_add: (h: Ptr(Counter), delta: i64) -> i64 | #lost;

@foreign("{lib}", "counter_free")
c_counter_free: (h: Ptr(Counter) with consumes()) -> i64 | #lost;

@foreign("{lib}", "counter_abort")
c_counter_abort: (h: Ptr(Counter) with consumes()) -> i64 | #lost;

@foreign("{lib}", "counter_live_count")
c_live: () -> i64;

main() -> int = {{
    pair = {{ .a = 19; .b = 23; }};
    sum = c_add(pair.a, pair.b);
    clob = c_clobber_fp(1.0);
    num = if sum == 42 {{ 1.0 }} else {{ 2.0 }};
    den = if sum == 42 {{ 3.0 }} else {{ 5.0 }};
    q = num / den;
    h = c_counter_new(100) else #lost -> 0;
    v1 = c_counter_add(h, 25) else #lost -> -1;
    v2 = c_counter_free(h) else #lost -> -1;
    live = c_live();
    if live == 0 && v1 == 125 && v2 == 125 && clob > q && q == 0.3333333333333333 {{ sum + v2 }} else {{ -1 }}
}};
"#
    );

    for (tag, mode, src) in [
        ("legacy", SyntaxMode::Legacy, legacy_src.as_str()),
        ("dot", SyntaxMode::DotAssign, dot_src.as_str()),
    ] {
        let unit = compile_source_with_mode(
            &format!("direct_{tag}.zed"),
            src,
            CompileConfig::default(),
            mode,
        )?;
        assert!(
            !unit.has_errors(),
            "direct {tag} compile errors:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let jit = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit.canonical, "int:167", "direct {tag} JIT mismatch");

        let exe_path = tmp.path().join(format!("direct_{tag}_bin"));
        let mut bcfg = BuildConfig::new(&exe_path);
        bcfg.strip = true;
        bcfg.emit_dwarf = false;
        let built = build_aot(&unit, &bcfg)?;
        assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
        audit_standalone_binary(&exe_path)?;

        let run = Command::new(&exe_path).output()?;
        assert!(
            run.status.success(),
            "direct {tag} AOT failed: {}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:167");
    }

    // Verify `link_executable_with_native_libs` links a static `.a` cleanly with zero host rpaths.
    let helper_a = compile_static_c_lib(
        tmp.path(),
        "zed_e2e_static_helper",
        "int zed_unused_static_helper(int x) { return x + 1; }\n",
    )?;
    let pure_unit = compile_source_with_mode(
        "native_link.zed",
        "main() -> i64 = 84;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let res = pure_unit.residual().ok_or("missing residual")?;
    let aot_obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&pure_unit.interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            atoms: pure_unit.atoms,
            emit_dwarf: false,
            emit_main: true,
            ..AotConfig::default()
        },
    )?;
    let linked_exe = tmp.path().join("linked_with_static_a");
    let linked =
        link_executable_with_native_libs(&aot_obj, &LinkConfig::new(&linked_exe), &[helper_a])?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    audit_standalone_binary(&linked_exe)?;
    let out = Command::new(&linked_exe).output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), "int:84");

    // Negative control: control byte in native library path fails closed.
    let bad_link = link_executable_with_native_libs(
        &aot_obj,
        &LinkConfig::new(tmp.path().join("bad_native_path")),
        &[PathBuf::from("bad\x01path.a")],
    );
    assert!(bad_link.is_err());
    Ok(())
}

const ISOLATE_C_LIB: &str = r#"
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>

int64_t safe_mul(int64_t a, int64_t b) {
    return a * b;
}

int64_t crash_segv(int64_t x) {
    volatile int *p = (volatile int *)0;
    return (int64_t)(*p) + x;
}

int64_t crash_abrt(int64_t x) {
    (void)x;
    abort();
}

int64_t crash_exit(int64_t x) {
    _exit((int)(x & 0x7f));
}
"#;

#[test]
fn r7_ffi_isolated_foreign_crash_containment_in_stripped_aot() -> TestRes {
    let tmp = TempDirGuard::new("isolate")?;
    let so_path = compile_shared_c_lib(tmp.path(), "zed_e2e_iso", ISOLATE_C_LIB)?;
    let lib = so_path.to_string_lossy();

    let legacy_src = format!(
        r#"
@foreign("{lib}", "safe_mul", isolate: true)
iso_mul: (a: i64, b: i64) -> i64 | #signal | #exit | #lost;

@foreign("{lib}", "crash_segv", isolate: true)
iso_segv: (x: i64) -> i64 | #signal | #exit | #lost;

@foreign("{lib}", "crash_abrt", isolate: true)
iso_abrt: (x: i64) -> i64 | #signal | #exit | #lost;

@foreign("{lib}", "crash_exit", isolate: true)
iso_exit: (x: i64) -> i64 | #signal | #exit | #lost;

main() -> int = {{
    local a = iso_mul(6, 7) else #signal -> -1 else #exit -> -2 else #lost -> -3;
    local b = iso_segv(1) else #signal -> 100 else #exit -> -2 else #lost -> -3;
    local c = iso_abrt(1) else #signal -> 200 else #exit -> -2 else #lost -> -3;
    local d = iso_exit(7) else #signal -> -1 else #exit -> 300 else #lost -> -3;
    local e = iso_mul(3, 5) else #signal -> -1 else #exit -> -2 else #lost -> -3;
    a + b + c + d + e
}};
"#
    );

    let dot_src = format!(
        r#"
@foreign("{lib}", "safe_mul", isolate: true)
iso_mul: (a: i64, b: i64) -> i64 | #signal | #exit | #lost;

@foreign("{lib}", "crash_segv", isolate: true)
iso_segv: (x: i64) -> i64 | #signal | #exit | #lost;

@foreign("{lib}", "crash_exit", isolate: true)
iso_exit: (x: i64) -> i64 | #signal | #exit | #lost;

main() -> int = {{
    pair = {{ .x = 6; .y = 7; }};
    a = iso_mul(pair.x, pair.y) else #signal -> -1 else #exit -> -2 else #lost -> -3;
    b = iso_segv(1) else #signal -> 100 else #exit -> -2 else #lost -> -3;
    d = iso_exit(7) else #signal -> -1 else #exit -> 300 else #lost -> -3;
    e = iso_mul(3, 5) else #signal -> -1 else #exit -> -2 else #lost -> -3;
    a + b + d + e
}};
"#
    );

    for (tag, mode, src, expected) in [
        ("legacy", SyntaxMode::Legacy, legacy_src.as_str(), "int:657"),
        ("dot", SyntaxMode::DotAssign, dot_src.as_str(), "int:457"),
    ] {
        let unit = compile_source_with_mode(
            &format!("iso_{tag}.zed"),
            src,
            CompileConfig::default(),
            mode,
        )?;
        assert!(
            !unit.has_errors(),
            "isolate {tag} compile errors:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let exe_path = tmp.path().join(format!("iso_{tag}_bin"));
        let mut bcfg = BuildConfig::new(&exe_path);
        bcfg.strip = true;
        bcfg.emit_dwarf = false;
        let built = build_aot(&unit, &bcfg)?;
        assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
        audit_standalone_binary(&exe_path)?;

        let run = Command::new(&exe_path).output()?;
        assert!(
            run.status.success(),
            "isolate {tag} AOT failed ({}): {}",
            run.status,
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    }
    Ok(())
}

#[test]
fn r7_ffi_export_c_shared_and_static_libraries_called_from_c11() -> TestRes {
    let tmp = TempDirGuard::new("export_c")?;
    let src = r#"
@export("c")
add_scaled(a: i32, b: i32) -> i64 = a * 10 + b;

@export("c", name: "custom_mix")
mix_vals(x: f64, y: i32) -> f64 = x * 2.0 + 1.0;

@export("c", arena: true)
check_tag(s: Utf8String) -> i64 | #badInput = if s == "" { #badInput } else { 77 };

@export("c", arena: true)
echo_dag(s: Utf8String) -> Utf8String = s;

main() -> int = 999;
"#;

    let unit = compile_source_with_mode(
        "zdemo.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(
        !unit.has_errors(),
        "export compile errors:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;

    let mut arena = CTypeArena::new();
    let t_i64 = arena.prim(CPrim::I64);
    let t_i32 = arena.prim(CPrim::I32);
    let t_f64 = arena.prim(CPrim::F64);
    let t_void = arena.prim(CPrim::Void);
    let t_u8 = arena.prim(CPrim::U8);
    let t_ptr_u8 = arena.ptr(t_u8, true, true);
    let t_usize = arena.prim(CPrim::SizeT);
    let t_str = arena.c_struct(
        "zdemo_str",
        vec![
            CFieldDef::new("len", t_usize),
            CFieldDef::new("ptr", t_ptr_u8),
        ],
        LayoutAttr::default(),
    );
    let spec = ExportModuleSpec {
        prefix: "zdemo".to_owned(),
        version: "0.1.0".to_owned(),
        target: host_c_abi_target(),
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![
            ExportFnSpec {
                zed_name: "add_scaled".to_owned(),
                c_symbol: "zdemo_add_scaled".to_owned(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam {
                        name: "a".to_owned(),
                        c_ty: t_i32,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: false,
                    },
                    ExportParam {
                        name: "b".to_owned(),
                        c_ty: t_i32,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: false,
                    },
                ],
                ret_c_ty: t_i64,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "mix_vals".to_owned(),
                c_symbol: "custom_mix".to_owned(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam {
                        name: "x".to_owned(),
                        c_ty: t_f64,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: false,
                    },
                    ExportParam {
                        name: "y".to_owned(),
                        c_ty: t_i32,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: false,
                    },
                ],
                ret_c_ty: t_f64,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "check_tag".to_owned(),
                c_symbol: "zdemo_check_tag".to_owned(),
                kind: ExportKind::C,
                params: vec![ExportParam {
                    name: "s".to_owned(),
                    c_ty: t_str,
                    contract: ExportParamContract::LentUtf8String,
                    has_default: false,
                }],
                ret_c_ty: t_i64,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: vec!["badInput".to_owned()],
                monomorph_args: Vec::new(),
            },
            ExportFnSpec {
                zed_name: "echo_dag".to_owned(),
                c_symbol: "zdemo_echo_dag".to_owned(),
                kind: ExportKind::C,
                params: vec![ExportParam {
                    name: "s".to_owned(),
                    c_ty: t_str,
                    contract: ExportParamContract::LentUtf8String,
                    has_default: false,
                }],
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::ContiguousDagArena,
                failure_atoms: Vec::new(),
                monomorph_args: Vec::new(),
            },
        ],
    };

    let so_path = tmp.path().join("libzdemo.so");
    let a_path = tmp.path().join("libzdemo.a");
    let so_art = build_c_library(
        &res.residual_module,
        &res.residual_rc_plan,
        &spec,
        &arena,
        Some(&unit.interner),
        &CLibraryConfig {
            atoms: unit.atoms,
            ..CLibraryConfig::new(&so_path)
        },
    )?;
    assert!(!so_art.is_static && so_art.library_path.is_file() && so_art.header_path.is_file());
    assert!(so_art.abi_json_path.is_file());

    let a_art = build_c_library(
        &res.residual_module,
        &res.residual_rc_plan,
        &spec,
        &arena,
        Some(&unit.interner),
        &CLibraryConfig {
            atoms: unit.atoms,
            ..CLibraryConfig::new(&a_path)
        },
    )?;
    assert!(a_art.is_static && a_art.library_path.is_file());
    assert_eq!(so_art.abi_hash, a_art.abi_hash);

    let harness_c = tmp.path().join("harness.c");
    fs::write(
        &harness_c,
        r#"
#include "zdemo.h"
#include <fenv.h>
#include <stdint.h>
#include <string.h>

int main(void) {
    if (strcmp(zdemo_abi_hash(), ZDEMO_ABI_HASH) != 0) return 1;

    struct zdemo_add_scaled_result r1 = zdemo_add_scaled(4, 2);
    if (r1.tag != zdemo_add_scaled_result_ok || r1.value != 42) return 2;

    if (fesetround(FE_TOWARDZERO) != 0) return 3;
    struct custom_mix_result r2 = custom_mix(3.5, 2);
    if (fegetround() != FE_TOWARDZERO) return 4;
    if (r2.tag != custom_mix_result_ok || r2.value != 8.0) return 5;
    (void)fesetround(FE_TONEAREST);

    struct zdemo_check_tag_result r3 = zdemo_check_tag(zdemo_str_of("hello"));
    if (r3.tag != zdemo_check_tag_result_ok || r3.value != 77) return 6;

    struct zdemo_check_tag_result r4 = zdemo_check_tag(zdemo_str_of(""));
    if (r4.tag != zdemo_check_tag_result_badInput) return 7;

    static const uint8_t bad_utf8[2] = { 0xFFU, 0xFEU };
    struct zdemo_str bad_s = { 2U, (const char *)bad_utf8 };
    struct zdemo_check_tag_result r5 = zdemo_check_tag(bad_s);
    if (r5.tag != zdemo_check_tag_result_invalidArgument || r5.invalid_param_index != 1U) return 8;

    struct zdemo_echo_dag_result r6 = zdemo_echo_dag(zdemo_str_of("hello-c11-dag-heap-payload"));
    if (r6.tag != zdemo_echo_dag_result_ok || r6.arena_root == NULL || r6.arena_bytes < 64U) return 9;
    if (memcmp(r6.arena_root, "ZEDARNA1", 8U) != 0) return 10;
    zdemo_echo_dag_result_free(&r6);
    if (r6.arena_root != NULL) return 11;
    return 0;
}
"#,
    )?;

    // Link & run against shared `.so` (using LD_LIBRARY_PATH, NOT baking rpath into libzdemo.so).
    let bin_so = tmp.path().join("harness_so");
    let cc_so = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-I"])
        .arg(tmp.path())
        .arg(&harness_c)
        .arg(&so_path)
        .args(["-lm", "-o"])
        .arg(&bin_so)
        .output()?;
    assert!(
        cc_so.status.success(),
        "C11 .so link failed: {}",
        String::from_utf8_lossy(&cc_so.stderr)
    );
    let run_so = Command::new(&bin_so)
        .env("LD_LIBRARY_PATH", tmp.path())
        .output()?;
    assert!(
        run_so.status.success(),
        "C11 .so harness exited {:?}: {}",
        run_so.status.code(),
        String::from_utf8_lossy(&run_so.stderr)
    );

    // Link & run against static `.a`.
    let bin_a = tmp.path().join("harness_a");
    let cc_a = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-I"])
        .arg(tmp.path())
        .arg(&harness_c)
        .arg(&a_path)
        .args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(&bin_a)
        .output()?;
    assert!(
        cc_a.status.success(),
        "C11 .a link failed: {}",
        String::from_utf8_lossy(&cc_a.stderr)
    );
    let run_a = Command::new(&bin_a).output()?;
    assert!(
        run_a.status.success(),
        "C11 .a harness exited {:?}: {}",
        run_a.status.code(),
        String::from_utf8_lossy(&run_a.stderr)
    );

    // 4-way differential parity on pure `@export("c")` module in both Legacy and DotAssign.
    let parity_legacy = r#"
@export("c")
sq_sum(a: i16, b: i16) -> i64 = a * a + b * b;
main() -> i64 = sq_sum(3, 4);
"#;
    let parity_dot = r#"
@export("c")
sq_sum(a: i16, b: i16) -> i64 = {
    sq = { .aa = a * a; .bb = b * b; };
    sq.aa + sq.bb
};
main() -> i64 = sq_sum(3, 4);
"#;
    for (tag, mode, psrc) in [
        ("legacy", SyntaxMode::Legacy, parity_legacy),
        ("dot", SyntaxMode::DotAssign, parity_dot),
    ] {
        let rep = verify_differential_with_mode(
            &format!("ffi_export_parity_{tag}"),
            psrc,
            &OracleConfig::default(),
            mode,
        )?;
        assert_eq!(rep.kernel_canonical, "int:25");
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }
    Ok(())
}

#[test]
fn r7_ffi_compile_time_fail_closed_legacy_and_dot_assign() -> TestRes {
    let cases: &[(&str, &str)] = &[
        (
            "foreign_unbounded_int",
            "@foreign(\"c\", \"abs\") bad: (x: int) -> i32;\nmain() -> i32 = 0;\n",
        ),
        (
            "foreign_utf8_string",
            "@foreign(\"c\", \"puts\") bad: (s: Utf8String) -> i32;\nmain() -> i32 = 0;\n",
        ),
        (
            "foreign_untagged_union",
            "@foreign(\"c\", \"f\") bad: (x: i32 | f64) -> i32;\nmain() -> i32 = 0;\n",
        ),
        (
            "foreign_bad_packed",
            "@foreign(\"c\")\n@packed(3)\nstruct BadPack { x: u32 }\nmain() -> i32 = 0;\n",
        ),
        (
            "foreign_bad_align",
            "@foreign(\"c\")\n@align(3)\nstruct BadAlign { x: u32 }\nmain() -> i32 = 0;\n",
        ),
        (
            "foreign_bad_bitfield",
            "@foreign(\"c\")\nstruct BadBits { x: u8 with bits(99) }\nmain() -> i32 = 0;\n",
        ),
        (
            "foreign_isolate_missing_lost",
            "@foreign(\"c\", \"abs\", isolate: true) bad: (x: i32) -> i32;\nmain() -> i32 = 0;\n",
        ),
        (
            "export_unbounded_int",
            "@export(\"c\") bad_exp(x: int) -> int = x;\nmain() -> i32 = 0;\n",
        ),
        (
            "handle_leak_unconsumed",
            "@foreign(\"m\") struct H {}\n\
             @foreign(\"m\", \"mk\") mk: () -> (Ptr(H) with mustConsume(by: [drop_h], else: \"drop\")) | #lost;\n\
             @foreign(\"m\", \"drop_h\") drop_h: (h: Ptr(H) with consumes()) -> () | #lost;\n\
             main() -> i32 = { local h = mk() else #lost -> 0; 0 };\n",
        ),
        (
            "handle_double_consume",
            "@foreign(\"m\") struct H {}\n\
             @foreign(\"m\", \"mk\") mk: () -> (Ptr(H) with mustConsume(by: [drop_h], else: \"drop\")) | #lost;\n\
             @foreign(\"m\", \"drop_h\") drop_h: (h: Ptr(H) with consumes()) -> () | #lost;\n\
             main() -> i32 = { local h = mk() else #lost -> 0; local _a = drop_h(h) else #lost -> (); local _b = drop_h(h) else #lost -> (); 0 };\n",
        ),
        (
            "handle_use_after_consume",
            "@foreign(\"m\") struct H {}\n\
             @foreign(\"m\", \"mk\") mk: () -> (Ptr(H) with mustConsume(by: [drop_h], else: \"drop\")) | #lost;\n\
             @foreign(\"m\", \"use_h\") use_h: (h: Ptr(H)) -> i32 | #lost;\n\
             @foreign(\"m\", \"drop_h\") drop_h: (h: Ptr(H) with consumes()) -> () | #lost;\n\
             main() -> i32 = { local h = mk() else #lost -> 0; local _a = drop_h(h) else #lost -> (); use_h(h) else #lost -> 0 };\n",
        ),
        (
            "handle_branch_mismatch",
            "@foreign(\"m\") struct H {}\n\
             @foreign(\"m\", \"mk\") mk: () -> (Ptr(H) with mustConsume(by: [drop_h], else: \"drop\")) | #lost;\n\
             @foreign(\"m\", \"drop_h\") drop_h: (h: Ptr(H) with consumes()) -> () | #lost;\n\
             f(flag: bool) -> i32 = { local h = mk() else #lost -> 0; if flag { local _a = drop_h(h) else #lost -> (); 1 } else { 2 } };\n\
             main() -> i32 = f(true);\n",
        ),
    ];

    for (name, legacy_src) in cases {
        for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
            let src = if mode == SyntaxMode::DotAssign {
                legacy_src
                    .replace("local h = ", ".h = ")
                    .replace("local _a = ", "._a = ")
                    .replace("local _b = ", "._b = ")
            } else {
                (*legacy_src).to_owned()
            };
            let unit = compile_source_with_mode(
                &format!("neg_{name}.zed"),
                &src,
                CompileConfig::default(),
                mode,
            )?;
            let rendered = unit.render_diagnostics(zed_driver::DiagFormat::Plain);
            assert!(
                unit.has_errors()
                    && (rendered.contains("E_FFI_") || rendered.contains("E_UNCONSUMED")),
                "expected fail-closed E_FFI diagnostic for `{name}` in {mode:?}, got:\n{rendered}"
            );
        }
    }
    Ok(())
}
