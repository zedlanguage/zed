//! Integration coverage for `ffi_runtime_iso` return refinements, `u64` `BigInt`
//! OOM fallback, isolated `must_consume` handles, cross-library rejection, failed
//! `OPCODE_RELEASE` eviction, and short-reply worker fault handling.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::ptr;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::abi::{zed_rt_ffi_call_direct, zed_rt_ffi_call_isolated, zed_rt_ffi_handle_release};
use zed_rt::ffi_isolate::{WorkerDispatchResult, run_child_worker_ipc_fds};
use zed_rt::{RtContext, Word, run_ffi_isolate_child_worker};

type TestRes = Result<(), Box<dyn Error>>;

const MED_CHILD_ENV: &str = "ZED_MED_COV_FFI_CHILD";
const MED_SHORT_ENV: &str = "ZED_MED_COV_SHORT_CHILD";
const MED_PARENT_ENV: &str = "ZED_MED_COV_FFI_PARENT";
const MED_LIB_A_ENV: &str = "ZED_MED_COV_LIB_A";
const MED_LIB_B_ENV: &str = "ZED_MED_COV_LIB_B";
const MED_SHORT_WRAP_ENV: &str = "ZED_MED_COV_SHORT_WRAP";

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_med_cov_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn child_worker_entry() {
    if std::env::var_os(MED_SHORT_ENV).is_some() {
        let _ = run_child_worker_ipc_fds(1024 * 1024, |_, _, _| {
            WorkerDispatchResult::Ok(vec![1, 2, 3])
        });
        std::process::exit(0);
    }
    if std::env::var_os(MED_CHILD_ENV).is_some() {
        std::process::exit(run_ffi_isolate_child_worker());
    }
}

fn encode_zffi(
    (flags, ret_prim): (u8, u8),
    (params, consumes): (&[u8], &[bool]),
    atoms: [u32; 4],
    (lib, sym, rel): (&str, &str, &str),
    refinement: Option<(u8, i64, i64, u32)>,
) -> Vec<u8> {
    let mut out = b"ZFFI".to_vec();
    out.extend_from_slice(&[flags, ret_prim, params.len() as u8, 0]);
    for a in atoms {
        out.extend_from_slice(&a.to_le_bytes());
    }
    out.extend_from_slice(params);
    for &c in consumes {
        out.push(u8::from(c));
    }
    for s in [lib, sym, rel] {
        out.extend_from_slice(&(s.len() as u16).to_le_bytes());
        out.extend_from_slice(s.as_bytes());
    }
    if let Some((rf, lo, hi, fail_atom)) = refinement {
        out.push(rf);
        out.extend_from_slice(&lo.to_le_bytes());
        out.extend_from_slice(&hi.to_le_bytes());
        out.extend_from_slice(&fail_atom.to_le_bytes());
    }
    out
}

fn compile_med_c_lib(dir: &Path, name: &str) -> Result<PathBuf, Box<dyn Error>> {
    let c_file = dir.join(format!("{name}.c"));
    let so_file = dir.join(format!("lib{name}.so"));
    fs::write(
        &c_file,
        r#"
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>
void *fn_alloc(int64_t v) {
    int64_t *p = (int64_t *)malloc(sizeof(int64_t));
    if (p) *p = v;
    return (void *)p;
}
void *fn_null(void) { return NULL; }
int64_t fn_opt_read(void *p) { return p ? *(int64_t *)p : 0; }
void fn_free(void *p) { if (p) free(p); }
void fn_bad_free(void *p) { (void)p; _Exit(1); }
int64_t fn_exit3(void) { _Exit(3); return 0; }
uint64_t fn_u64_hi(void) { return (1ULL << 63) | 9ULL; }
int64_t fn_ret42(void) { return 42; }
"#,
    )?;
    let st = Command::new("cc")
        .args(["-shared", "-fPIC", "-O1"])
        .arg(&c_file)
        .arg("-o")
        .arg(&so_file)
        .status()?;
    assert!(st.success());
    Ok(so_file)
}

#[cfg(unix)]
fn write_wrap(dir: &Path, file: &str, env_key: &str) -> Result<PathBuf, Box<dyn Error>> {
    use std::os::unix::fs::PermissionsExt;
    let exe = std::env::current_exe()?;
    let p = dir.join(file);
    let mut s = format!("#!/bin/sh\nexport {env_key}=1\n");
    if let Ok(prof) = std::env::var("LLVM_PROFILE_FILE") {
        s.push_str(&format!("export LLVM_PROFILE_FILE='{prof}'\n"));
    }
    s.push_str(&format!(
        "exec '{}' --exact med_cov_ffi_child_worker_entry --nocapture\n",
        exe.display()
    ));
    fs::write(&p, s)?;
    fs::set_permissions(&p, fs::Permissions::from_mode(0o755))?;
    Ok(p)
}

#[expect(
    unsafe_code,
    reason = "testing direct and isolated FFI C-ABI error, OOM, and release"
)]
pub(super) fn run_ffi_iso_suite() -> TestRes {
    if std::env::var_os(MED_PARENT_ENV).is_some() {
        let lib_a = std::env::var(MED_LIB_A_ENV)?;
        let lib_b = std::env::var(MED_LIB_B_ENV)?;
        let atoms = [50, 51, 52, 53];
        let d_alloc = encode_zffi(
            (1, 16),
            (&[8], &[false]),
            atoms,
            (&lib_a, "fn_alloc", "fn_free"),
            None,
        );
        let d_mc = encode_zffi(
            (3, 16),
            (&[8], &[false]),
            atoms,
            (&lib_a, "fn_alloc", "fn_free"),
            None,
        );
        let d_free = encode_zffi(
            (1, 0),
            (&[16], &[true]),
            atoms,
            (&lib_a, "fn_free", ""),
            None,
        );
        let d_opt_rd = encode_zffi(
            (1, 8),
            (&[17], &[false]),
            atoms,
            (&lib_a, "fn_opt_read", ""),
            None,
        );
        let d_opt_null = encode_zffi(
            (1, 17),
            (&[], &[]),
            atoms,
            (&lib_a, "fn_null", "fn_free"),
            None,
        );
        let d_b_rd = encode_zffi(
            (1, 8),
            (&[16], &[false]),
            atoms,
            (&lib_b, "fn_opt_read", ""),
            None,
        );
        let d_exit3 = encode_zffi((1, 8), (&[], &[]), atoms, (&lib_a, "fn_exit3", ""), None);
        let d_badrel = encode_zffi(
            (1, 16),
            (&[8], &[false]),
            atoms,
            (&lib_a, "fn_alloc", "fn_bad_free"),
            None,
        );

        let mut rt = RtContext::new(64);
        let v9 = [Word::int(9)];
        let none_w = [Word::atom(53)];
        // SAFETY: Valid `rt`, descriptors, and 1-element arg slices.
        unsafe {
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_opt_rd.as_ptr(),
                    d_opt_rd.len(),
                    none_w.as_ptr(),
                    1
                ),
                Word::int(0)
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_opt_null.as_ptr(),
                    d_opt_null.len(),
                    ptr::null(),
                    0
                ),
                Word::atom(53)
            );

            let h1 = zed_rt_ffi_call_isolated(
                &raw mut rt,
                d_alloc.as_ptr(),
                d_alloc.len(),
                v9.as_ptr(),
                1,
            );
            let h2 = zed_rt_ffi_call_isolated(
                &raw mut rt,
                d_alloc.as_ptr(),
                d_alloc.len(),
                v9.as_ptr(),
                1,
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_b_rd.as_ptr(),
                    d_b_rd.len(),
                    &raw const h1,
                    1
                ),
                Word::atom(50)
            );
            assert_eq!(
                zed_rt_ffi_handle_release(&raw mut rt, h1.tag(), h1.payload()),
                Word::bool(true)
            );
            assert_eq!(
                zed_rt_ffi_handle_release(&raw mut rt, h2.tag(), h2.payload()),
                Word::bool(true)
            );

            let mc1 =
                zed_rt_ffi_call_isolated(&raw mut rt, d_mc.as_ptr(), d_mc.len(), v9.as_ptr(), 1);
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_free.as_ptr(),
                    d_free.len(),
                    &raw const mc1,
                    1
                ),
                Word::unit()
            );
            let _mc2 =
                zed_rt_ffi_call_isolated(&raw mut rt, d_mc.as_ptr(), d_mc.len(), v9.as_ptr(), 1);
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_exit3.as_ptr(),
                    d_exit3.len(),
                    ptr::null(),
                    0
                ),
                Word::atom(52)
            );

            let _hb = zed_rt_ffi_call_isolated(
                &raw mut rt,
                d_badrel.as_ptr(),
                d_badrel.len(),
                v9.as_ptr(),
                1,
            );
            let _hg = zed_rt_ffi_call_isolated(
                &raw mut rt,
                d_alloc.as_ptr(),
                d_alloc.len(),
                v9.as_ptr(),
                1,
            );
        }
        drop(rt);
        return Ok(());
    }
    if std::env::var_os(MED_SHORT_WRAP_ENV).is_some() {
        let lib_a = std::env::var(MED_LIB_A_ENV)?;
        let d = encode_zffi(
            (1, 8),
            (&[], &[]),
            [50, 51, 52, 53],
            (&lib_a, "fn_ret42", ""),
            None,
        );
        let mut rt = RtContext::new(64);
        // SAFETY: Valid `rt` and descriptor; child returns 3-byte reply != 8 -> `#lost` (50).
        let res =
            unsafe { zed_rt_ffi_call_isolated(&raw mut rt, d.as_ptr(), d.len(), ptr::null(), 0) };
        assert_eq!(res, Word::atom(50));
        return Ok(());
    }

    let tmp = TempDir::new("ffi")?;
    let so_a = compile_med_c_lib(&tmp.0, "med_a")?;
    let so_b = compile_med_c_lib(&tmp.0, "med_b")?;
    let lib_a = so_a.to_string_lossy().into_owned();
    let lib_b = so_b.to_string_lossy().into_owned();
    let atoms = [50, 51, 52, 53];

    let d_u64_hi = encode_zffi((0, 9), (&[], &[]), atoms, (&lib_a, "fn_u64_hi", ""), None);
    let mut oom_rt = RtContext::with_limits(64, 8);
    // SAFETY: Valid `oom_rt` and `d_u64_hi`.
    let w_oom = unsafe {
        zed_rt_ffi_call_direct(
            &raw mut oom_rt,
            d_u64_hi.as_ptr(),
            d_u64_hi.len(),
            ptr::null(),
            0,
        )
    };
    assert_eq!(w_oom, Word::atom(50));

    let d_ref = encode_zffi(
        (8, 8),
        (&[], &[]),
        atoms,
        (&lib_a, "fn_ret42", ""),
        Some((1, 100, 0, 777)),
    );
    let mut ref_rt = RtContext::new(64);
    // SAFETY: Valid `ref_rt` and `d_ref`.
    let w_ref = unsafe {
        zed_rt_ffi_call_direct(&raw mut ref_rt, d_ref.as_ptr(), d_ref.len(), ptr::null(), 0)
    };
    assert_eq!(w_ref, Word::atom(777));

    #[cfg(unix)]
    {
        let wrap = write_wrap(&tmp.0, "med_child.sh", MED_CHILD_ENV)?;
        let short_wrap = write_wrap(&tmp.0, "med_short.sh", MED_SHORT_ENV)?;
        let exe = std::env::current_exe()?;
        let test_name = "ffi_runtime_iso_refinement_oom_bigint_must_consume_and_bad_release";
        let st1 = Command::new(&exe)
            .args(["--exact", test_name, "--nocapture"])
            .env(MED_PARENT_ENV, "1")
            .env(MED_LIB_A_ENV, &lib_a)
            .env(MED_LIB_B_ENV, &lib_b)
            .env("ZED_FFI_ISOLATE_WORKER_EXE", &wrap)
            .status()?;
        assert!(st1.success());

        let st2 = Command::new(&exe)
            .args(["--exact", test_name, "--nocapture"])
            .env(MED_SHORT_WRAP_ENV, "1")
            .env(MED_LIB_A_ENV, &lib_a)
            .env("ZED_FFI_ISOLATE_WORKER_EXE", &short_wrap)
            .status()?;
        assert!(st2.success());
    }
    Ok(())
}
