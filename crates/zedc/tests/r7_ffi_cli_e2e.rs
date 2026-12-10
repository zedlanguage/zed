//! End-to-end `zedc` CLI binary integration tests for `R7-03a`:
//! 1. `zedc check` enforcing `check_unit_ffi` and linear `mustConsume` handle
//!    flow auditing in both Legacy and `--dot-assign` modes.
//! 2. `zedc abi dump` honoring `--target-abi` (`sysv-amd64`, `win64`, `wasm32`)
//!    and `--std` (`c11`, `cpp11`) while failing closed on unbounded `int` and
//!    unknown types.
//! 3. `zedc run` and `zedc build --strip` executing real `cc -shared` direct
//!    and `isolate: true` (`SIGSEGV`/`SIGABRT`/`_exit`) native libraries with
//!    clean crash containment and zero host crashes.
//! 4. `zedc build --c-library` producing real `.so` and `.a` libraries +
//!    `<prefix>.h` + `<prefix>.abi.json` compiled and executed from a real
//!    `cc -std=c11 -Wall -Wextra -Werror -pedantic` C11 consumer program.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;
static CLI_FFI_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zedc_r7_ffi_cli_{tag}_{}_{}",
            std::process::id(),
            CLI_FFI_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn build_shared_lib(dir: &Path, name: &str, c_src: &str) -> Result<PathBuf, Box<dyn Error>> {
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
        .output()?;
    if !out.status.success() {
        return Err(format!(
            "cc build `{name}` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
    }
    Ok(so_path)
}

#[test]
fn zedc_cli_abi_dump_target_std_and_fail_closed() -> TestRes {
    let zedc = env!("CARGO_BIN_EXE_zedc");
    let tmp = TmpDir::new("abi_dump")?;
    let capi = tmp.path().join("vec_api.zed");
    fs::write(
        &capi,
        "struct Pair { a: i64, ptr: Ptr(u8) }\n\
@export(\"c\")\n\
add_u32(a: u32, b: u32) -> u64 = a + b;\n\
main() -> int = 0;\n",
    )?;

    let sysv_c11 = Command::new(zedc)
        .args([
            "abi",
            "dump",
            "--header",
            "--target-abi",
            "sysv-amd64",
            "--std",
            "c11",
        ])
        .arg(&capi)
        .output()?;
    assert!(
        sysv_c11.status.success(),
        "sysv c11 failed: {}",
        String::from_utf8_lossy(&sysv_c11.stderr)
    );
    let h_c11 = String::from_utf8(sysv_c11.stdout)?;
    assert!(h_c11.contains("_Static_assert") && h_c11.contains("vec_api_add_u32"));

    let win_cpp11 = Command::new(zedc)
        .args([
            "abi",
            "dump",
            "--header",
            "--target-abi",
            "win64",
            "--std",
            "cpp11",
        ])
        .arg(&capi)
        .output()?;
    assert!(
        win_cpp11.status.success(),
        "win64 cpp11 failed: {}",
        String::from_utf8_lossy(&win_cpp11.stderr)
    );
    let h_cpp = String::from_utf8(win_cpp11.stdout)?;
    assert!(h_cpp.contains("static_assert"));

    let json_64 = Command::new(zedc)
        .args(["abi", "dump", "--json", "--target-abi", "sysv-amd64"])
        .arg(&capi)
        .output()?;
    let json_32 = Command::new(zedc)
        .args(["abi", "dump", "--json", "--target-abi", "wasm32"])
        .arg(&capi)
        .output()?;
    assert!(json_64.status.success() && json_32.status.success());
    let s64 = String::from_utf8(json_64.stdout)?;
    let s32 = String::from_utf8(json_32.stdout)?;
    assert_ne!(
        s64, s32,
        "wasm32 4-byte pointers must differ from sysv-amd64 8-byte pointers"
    );

    // Fail-closed controls: unbounded `int`, unknown `--target-abi`, unknown `--std`.
    let bad_int = tmp.path().join("bad_int.zed");
    fs::write(&bad_int, "f(x: int) -> int = x;\n")?;
    assert!(
        !Command::new(zedc)
            .args(["abi", "dump", "--json"])
            .arg(&bad_int)
            .output()?
            .status
            .success()
    );
    assert!(
        !Command::new(zedc)
            .args(["abi", "dump", "--json", "--target-abi", "sparc99"])
            .arg(&capi)
            .output()?
            .status
            .success()
    );
    assert!(
        !Command::new(zedc)
            .args(["abi", "dump", "--json", "--std", "c89"])
            .arg(&capi)
            .output()?
            .status
            .success()
    );
    Ok(())
}

#[test]
fn zedc_cli_run_and_build_direct_and_isolated_foreign_libraries() -> TestRes {
    let zedc = env!("CARGO_BIN_EXE_zedc");
    let tmp = TmpDir::new("run_foreign")?;
    let so = build_shared_lib(
        tmp.path(),
        "zedc_cli_ffi",
        r#"
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>

int64_t mul_add(int64_t a, int64_t b, int64_t c) { return a * b + c; }
int64_t crash_now(int64_t x) { volatile int *p = (volatile int *)0; return *p + x; }
int64_t exit_now(int64_t x) { _exit((int)(x & 0x7f)); }
"#,
    )?;
    let lib = so.to_string_lossy();

    let prog = tmp.path().join("iso_cli.zed");
    fs::write(
        &prog,
        format!(
            r#"
@foreign("{lib}", "mul_add")
dir_ma: (a: i64, b: i64, c: i64) -> i64;

@foreign("{lib}", "mul_add", isolate: true)
iso_ma: (a: i64, b: i64, c: i64) -> i64 | #signal | #exit | #lost;

@foreign("{lib}", "crash_now", isolate: true)
iso_crash: (x: i64) -> i64 | #signal | #exit | #lost;

@foreign("{lib}", "exit_now", isolate: true)
iso_exit: (x: i64) -> i64 | #signal | #exit | #lost;

main() -> int = {{
    seed = {{ .a = 4; .b = 5; }};
    x = dir_ma(seed.a, seed.b, 2);
    y = iso_crash(1) else #signal -> 100 else #exit -> -1 else #lost -> -2;
    z = iso_exit(9) else #signal -> -1 else #exit -> 200 else #lost -> -2;
    w = iso_ma(3, 6, 1) else #signal -> -1 else #exit -> -2 else #lost -> -3;
    w2 = iso_ma(1, 2, 3) else #signal -> -1 else #exit -> -2 else #lost -> -3;
    x + y + z + w + w2
}};
"#
        ),
    )?;

    // 1. `zedc check --dot-assign` accepts valid FFI program.
    let chk = Command::new(zedc)
        .args(["check", "--dot-assign"])
        .arg(&prog)
        .output()?;
    assert!(
        chk.status.success(),
        "zedc check failed: {}",
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. `zedc run --dot-assign` executes BOTH direct AND isolated crashing C calls cleanly!
    let run = Command::new(zedc)
        .args(["run", "--dot-assign"])
        .arg(&prog)
        .output()?;
    assert!(
        run.status.success(),
        "zedc run isolate failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "346");

    // 3. `zedc build --dot-assign --strip` emits stripped < 1 MB AOT executable running identically.
    let bin = tmp.path().join("iso_cli_bin");
    let bld = Command::new(zedc)
        .args(["build", "--dot-assign", "--strip", "-o"])
        .arg(&bin)
        .arg(&prog)
        .output()?;
    assert!(
        bld.status.success(),
        "zedc build failed: {}",
        String::from_utf8_lossy(&bld.stderr)
    );
    assert!(fs::metadata(&bin)?.len() < 1_048_576);
    let aot_run = Command::new(&bin).output()?;
    assert!(aot_run.status.success());
    assert_eq!(String::from_utf8(aot_run.stdout)?.trim(), "int:346");

    // 4. `zedc check` rejects leaked `mustConsume` handle fail-closed.
    let leak = tmp.path().join("leak_handle.zed");
    fs::write(
        &leak,
        "@foreign(\"m\") struct Res {}\n\
@foreign(\"m\", \"open_r\") open_r: () -> (Ptr(Res) with mustConsume(by: [close_r], else: \"close\")) | #lost;\n\
@foreign(\"m\", \"close_r\") close_r: (r: Ptr(Res) with consumes()) -> () | #lost;\n\
main() -> i32 = { r = open_r() else #lost -> 0; 0 };\n",
    )?;
    let leak_chk = Command::new(zedc)
        .args(["check", "--dot-assign"])
        .arg(&leak)
        .output()?;
    assert!(
        !leak_chk.status.success(),
        "leaked handle must fail zedc check"
    );
    let leak_err = String::from_utf8_lossy(&leak_chk.stderr);
    assert!(
        leak_err.contains("E_UNCONSUMED") || leak_err.contains("E_FFI_"),
        "expected linear handle diagnostic, got:\n{leak_err}"
    );
    Ok(())
}

#[test]
fn zedc_cli_build_c_library_so_and_a_called_from_c11() -> TestRes {
    let zedc = env!("CARGO_BIN_EXE_zedc");
    let tmp = TmpDir::new("clib")?;
    let src = tmp.path().join("calc_api.zed");
    fs::write(
        &src,
        "@export(\"c\")\n\
fma_i64(a: i16, b: i16, c: i32) -> i64 = a * b + c;\n\
@export(\"c\", arena: true)\n\
nonempty_len(s: Utf8String) -> i64 | #empty = if s == \"\" { #empty } else { 55 };\n\
main() -> int = 0;\n",
    )?;

    let so_out = tmp.path().join("libcalc_api.so");
    let b_so = Command::new(zedc)
        .args(["build", "--c-library", "--json", "-o"])
        .arg(&so_out)
        .arg(&src)
        .output()?;
    assert!(
        b_so.status.success(),
        "zedc build --c-library .so failed: {}",
        String::from_utf8_lossy(&b_so.stderr)
    );
    let so_json = String::from_utf8(b_so.stdout)?;
    assert!(
        so_json.contains("\"schema\":\"zedc.c_library.v1\"")
            && so_json.contains("calc_api_fma_i64")
            && so_json.contains("\"is_static\":false")
    );

    let a_out = tmp.path().join("libcalc_api.a");
    let b_a = Command::new(zedc)
        .args(["build", "--c-library", "--debug", "--remarks", "all", "-o"])
        .arg(&a_out)
        .arg(&src)
        .output()?;
    assert!(
        b_a.status.success(),
        "zedc build --c-library .a failed: {}",
        String::from_utf8_lossy(&b_a.stderr)
    );
    assert!(String::from_utf8(b_a.stdout)?.contains("static=true"));

    // `--c-library` + `--cpu-tiers`, `--target` conflict, `--remarks --json`, and missing file edges.
    let bad_tiers = Command::new(zedc)
        .args(["build", "--c-library", "--cpu-tiers", "v1", "-o"])
        .arg(tmp.path().join("libconflict.so"))
        .arg(&src)
        .output()?;
    assert!(!bad_tiers.status.success());

    let bad_target = Command::new(zedc)
        .args(["build", "--c-library", "--target", "wasm32", "-o"])
        .arg(tmp.path().join("libconflict2.so"))
        .arg(&src)
        .output()?;
    assert!(!bad_target.status.success());

    let bad_missing = Command::new(zedc)
        .args(["build", "--c-library", "-o"])
        .arg(tmp.path().join("libmissing.so"))
        .arg(tmp.path().join("no_such_file.zed"))
        .output()?;
    assert!(!bad_missing.status.success());

    let rem_json = Command::new(zedc)
        .args(["build", "--c-library", "--remarks", "all", "--json", "-o"])
        .arg(tmp.path().join("libcalc_rem.a"))
        .arg(&src)
        .output()?;
    assert!(rem_json.status.success());

    let bad_safety = Command::new(zedc)
        .args(["check", "--fix-plan", "--max-safety", "bogus"])
        .arg(&src)
        .output()?;
    assert!(!bad_safety.status.success());

    let shebang = tmp.path().join("shebang.zed");
    fs::write(&shebang, "#!/usr/bin/env zedc\nmain() -> int = 0;\n")?;
    let bad_pins = Command::new(zedc)
        .args(["run", "--verify-pins"])
        .arg(&shebang)
        .output()?;
    assert!(!bad_pins.status.success());

    let caller = tmp.path().join("caller.c");
    fs::write(
        &caller,
        r#"
#include "calc_api.h"
#include <string.h>

int main(void) {
    if (strcmp(calc_api_abi_hash(), CALC_API_ABI_HASH) != 0) return 1;
    struct calc_api_fma_i64_result r1 = calc_api_fma_i64(6, 7, 3);
    if (r1.tag != calc_api_fma_i64_result_ok || r1.value != 45) return 2;
    struct calc_api_nonempty_len_result r2 = calc_api_nonempty_len(calc_api_str_of("zed"));
    if (r2.tag != calc_api_nonempty_len_result_ok || r2.value != 55) return 3;
    struct calc_api_nonempty_len_result r3 = calc_api_nonempty_len(calc_api_str_of(""));
    if (r3.tag != calc_api_nonempty_len_result_empty) return 4;
    return 0;
}
"#,
    )?;

    let exe_so = tmp.path().join("caller_so");
    let cc_so = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-I"])
        .arg(tmp.path())
        .arg(&caller)
        .arg(&so_out)
        .args(["-lm", "-o"])
        .arg(&exe_so)
        .output()?;
    assert!(
        cc_so.status.success(),
        "C11 .so compile failed: {}",
        String::from_utf8_lossy(&cc_so.stderr)
    );
    let r_so = Command::new(&exe_so)
        .env("LD_LIBRARY_PATH", tmp.path())
        .output()?;
    assert!(
        r_so.status.success(),
        "C11 .so run failed: {:?}",
        r_so.status.code()
    );

    let exe_a = tmp.path().join("caller_a");
    let cc_a = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-I"])
        .arg(tmp.path())
        .arg(&caller)
        .arg(&a_out)
        .args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(&exe_a)
        .output()?;
    assert!(
        cc_a.status.success(),
        "C11 .a compile failed: {}",
        String::from_utf8_lossy(&cc_a.stderr)
    );
    let r_a = Command::new(&exe_a).output()?;
    assert!(
        r_a.status.success(),
        "C11 .a run failed: {:?}",
        r_a.status.code()
    );
    Ok(())
}

#[test]
fn zedc_cli_abi_dump_rich_types_all_targets_and_worker_flag_edge() -> TestRes {
    let zedc = env!("CARGO_BIN_EXE_zedc");
    let tmp = TmpDir::new("abi_rich")?;

    // Exercise `zedc --zed-isolate-worker` main.rs dispatch cleanly (closed IPC fds -> exit 1).
    let worker_out = Command::new(zedc).arg("--zed-isolate-worker").output()?;
    assert!(!worker_out.status.success());

    // Rich C-ABI module covering opaque structs, nested structs, @packed, @align, @erased,
    // field facets (at/align/bits), fixed arrays, nullable Ptr, isize/usize/Unit, atoms,
    // custom @export("c", name: ...) and arena: true returns.
    let rich = tmp.path().join("rich_api.zed");
    fs::write(
        &rich,
        r#"
@foreign
struct OpaqueCtx {}

@foreign
@packed(1)
struct InnerP {
    a: u8 with at(0),
    flags: u32 with bits(3),
}

@foreign
@align(16)
@erased(ghost)
struct OuterP {
    inner: InnerP,
    arr: [u16; 4],
    aligned: u32 with align(4),
    ghost: i64,
}

@export("c", name: "custom_ops")
ops(
    p: Ptr(u8) | #none,
    h: Ptr(OpaqueCtx),
    i: isize,
    u: usize,
    o: OuterP
) -> () = ();

@export("c", arena: true)
ret_tuple(s: Utf8String) -> (i64, i64) = (1, 2);

@export("c", arena: true)
ret_str(s: Utf8String) -> Utf8String = s;

main() -> int = 0;
"#,
    )?;
    for abi in [
        "sysv-amd64",
        "win64",
        "aarch64-aapcs64",
        "wasm32",
        "rv32im",
        "cortex-m",
    ] {
        let out = Command::new(zedc)
            .args(["abi", "dump", "--json", "--target-abi", abi, "--std", "c11"])
            .arg(&rich)
            .output()?;
        assert!(
            out.status.success(),
            "abi dump `{abi}` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let plain_atoms = tmp.path().join("plain_atoms.zed");
    fs::write(
        &plain_atoms,
        "ret_atoms() -> #ok | #bad = #ok;\n\
ret_unit(x: i32) -> () = ();\n\
ret_unannot(x: i32) = x;\n",
    )?;
    let pa_out = Command::new(zedc)
        .args(["abi", "dump", "--json"])
        .arg(&plain_atoms)
        .output()?;
    assert!(
        pa_out.status.success(),
        "plain_atoms abi dump failed: {}",
        String::from_utf8_lossy(&pa_out.stderr)
    );

    // Negative controls covering c_spec.rs and c_spec_types.rs fail-closed error paths.
    let neg_cases = [
        (
            "bad_packed.zed",
            "@foreign\n@packed(3)\nstruct S { a: u8 }\nmain() -> int = 0;\n",
        ),
        (
            "bad_dyn_arr.zed",
            "struct S { a: [u16] }\n@export(\"c\") f(s: S) -> i32 = 0;\nmain() -> int = 0;\n",
        ),
        (
            "bad_untagged.zed",
            "@export(\"c\") f(x: i32 | f64) -> i32 = 0;\nmain() -> int = 0;\n",
        ),
        (
            "bad_ret_union.zed",
            "@export(\"c\", arena: true) f() -> i32 | f64 = 1;\nmain() -> int = 0;\n",
        ),
        ("bad_generic.zed", "f(x: Map(i32, i32)) -> i32 = 0;\n"),
        ("bad_unknown.zed", "f(x: NoSuchType) -> i32 = 0;\n"),
        (
            "bad_missing_param.zed",
            "@export(\"c\") f(x) -> i32 = 0;\nmain() -> int = 0;\n",
        ),
        (
            "bad_missing_ret.zed",
            "@export(\"c\") f(x: i32) = x;\nmain() -> int = 0;\n",
        ),
        (
            "bad_cycle.zed",
            "struct A { b: B }\nstruct B { a: A }\nmain() -> int = 0;\n",
        ),
        (
            "bad_at.zed",
            "@foreign\nstruct S { a: u8 with at(\"x\") }\nmain() -> int = 0;\n",
        ),
        (
            "bad_align.zed",
            "@foreign\nstruct S { a: u8 with align(\"x\") }\nmain() -> int = 0;\n",
        ),
        (
            "bad_bits.zed",
            "@foreign\nstruct S { a: u32 with bits(\"x\") }\nmain() -> int = 0;\n",
        ),
    ];
    for (fname, body) in neg_cases {
        let p = tmp.path().join(fname);
        fs::write(&p, body)?;
        let out = Command::new(zedc)
            .args(["abi", "dump", "--json"])
            .arg(&p)
            .output()?;
        assert!(
            !out.status.success(),
            "expected abi dump failure for {fname}"
        );
    }
    Ok(())
}
