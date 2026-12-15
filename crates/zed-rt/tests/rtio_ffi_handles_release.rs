//! Regression and branch-coverage tests for isolated `@foreign(..., isolate: true)`
//! handle separation/validation (`ffi_runtime_iso`) and prompt direct/isolated
//! foreign handle release (`zed_rt_ffi_handle_release`).

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::ptr;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::abi::{zed_rt_ffi_call_direct, zed_rt_ffi_call_isolated, zed_rt_ffi_handle_release};
use zed_rt::ffi_isolate::WorkerDispatchResult;
use zed_rt::ffi_runtime::dispatch_ffi_isolate_release_payload;
use zed_rt::{FfiRuntimeState, RtContext, Word, builtin_atom, run_ffi_isolate_child_worker, tag};

const CHILD_ENV: &str = "ZED_RTIO_FFI_CHILD";
const PARENT_ENV: &str = "ZED_RTIO_FFI_PARENT";
const LIB_ENV: &str = "ZED_RTIO_FFI_LIB";

static TMP_ID: AtomicU64 = AtomicU64::new(0);

type TestRes = Result<(), Box<dyn Error>>;

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_rtio_ffi_{label}_{}_{}",
            std::process::id(),
            TMP_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "ZFFI descriptor builder takes explicit flags, prims, atoms, and symbol strings"
)]
fn encode_desc(
    flags: u8,
    ret_prim: u8,
    params: &[u8],
    consumes: &[bool],
    atoms: [u32; 4],
    lib: &str,
    sym: &str,
    rel: &str,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"ZFFI");
    out.push(flags);
    out.push(ret_prim);
    out.push(params.len() as u8);
    out.push(0);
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
    out
}

fn build_handle_lib(dir: &Path) -> Result<PathBuf, Box<dyn Error>> {
    let c_path = dir.join("rtio_ffi.c");
    let so_path = dir.join("librtio_ffi.so");
    fs::write(
        &c_path,
        r#"
#include <stdint.h>
#include <stdlib.h>

static int64_t g_rel_cnt = 0;

void *fn_alloc(int64_t v) {
    int64_t *p = (int64_t *)malloc(sizeof(int64_t));
    if (p) *p = v;
    return (void *)p;
}
int64_t fn_read(void *p) { return p ? *(int64_t *)p : -1; }
void fn_free(void *p) {
    if (p) {
        g_rel_cnt += 1;
        free(p);
    }
}
int64_t fn_rel_count(void) { return g_rel_cnt; }
int64_t fn_abort(void) { abort(); return 0; }
"#,
    )?;
    let st = Command::new("cc")
        .args(["-shared", "-fPIC", "-O1"])
        .arg(&c_path)
        .arg("-o")
        .arg(&so_path)
        .status()?;
    assert!(st.success(), "cc failed building librtio_ffi.so");
    Ok(so_path)
}

#[cfg(unix)]
fn write_child_wrapper(dir: &Path) -> Result<PathBuf, Box<dyn Error>> {
    use std::os::unix::fs::PermissionsExt;

    let exe = std::env::current_exe()?;
    let script = dir.join("rtio_child_wrap.sh");
    let mut body = format!("#!/bin/sh\nexport {CHILD_ENV}=1\n");
    if let Ok(prof) = std::env::var("LLVM_PROFILE_FILE") {
        body.push_str(&format!("export LLVM_PROFILE_FILE='{prof}'\n"));
    }
    body.push_str(&format!(
        "exec '{}' --exact rtio_ffi_child_worker_entry --nocapture\n",
        exe.display()
    ));
    fs::write(&script, body)?;
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755))?;
    Ok(script)
}

#[test]
fn rtio_ffi_child_worker_entry() {
    if std::env::var_os(CHILD_ENV).is_some() {
        std::process::exit(run_ffi_isolate_child_worker());
    }
}

fn encode_rel_req(lib: &[u8], sym: &[u8], ptr_val: u64) -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(&(lib.len() as u32).to_le_bytes());
    b.extend_from_slice(lib);
    b.extend_from_slice(&(sym.len() as u32).to_le_bytes());
    b.extend_from_slice(sym);
    b.extend_from_slice(&ptr_val.to_le_bytes());
    b
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing direct and isolated C-ABI FFI handle validation and prompt release"
)]
fn ffi_isolated_handle_separation_and_prompt_release_end_to_end() -> TestRes {
    if std::env::var_os(PARENT_ENV).is_some() {
        let lib = std::env::var(LIB_ENV)?;
        let atoms = [50, 51, 52, 53];
        let d_iso_alloc = encode_desc(1, 16, &[8], &[false], atoms, &lib, "fn_alloc", "fn_free");
        let d_iso_read = encode_desc(1, 8, &[16], &[false], atoms, &lib, "fn_read", "");
        let d_iso_free = encode_desc(1, 0, &[16], &[true], atoms, &lib, "fn_free", "");
        let d_iso_wrong = encode_desc(1, 8, &[16], &[true], atoms, &lib, "fn_read", "");
        let d_iso_cnt = encode_desc(1, 8, &[], &[], atoms, &lib, "fn_rel_count", "");
        let d_iso_abrt = encode_desc(1, 8, &[], &[], atoms, &lib, "fn_abort", "");
        let d_dir_alloc = encode_desc(0, 16, &[8], &[false], atoms, &lib, "fn_alloc", "fn_free");
        let d_dir_read = encode_desc(0, 8, &[16], &[false], atoms, &lib, "fn_read", "");

        let mut rt = RtContext::new(64);
        let arg77 = [Word::int(77)];
        // SAFETY: Valid `rt`, descriptors, and argument arrays.
        unsafe {
            let h_iso = zed_rt_ffi_call_isolated(
                &raw mut rt,
                d_iso_alloc.as_ptr(),
                d_iso_alloc.len(),
                arg77.as_ptr(),
                1,
            );
            assert_eq!(h_iso.tag(), tag::INT);
            assert_ne!(h_iso.payload() & (1u64 << 62), 0);

            // Cross-domain rejection: isolated token rejected by direct call; parent pointer
            // rejected by isolated call!
            assert_eq!(
                zed_rt_ffi_call_direct(
                    &raw mut rt,
                    d_dir_read.as_ptr(),
                    d_dir_read.len(),
                    &raw const h_iso,
                    1
                ),
                Word::atom(50)
            );
            let h_dir = zed_rt_ffi_call_direct(
                &raw mut rt,
                d_dir_alloc.as_ptr(),
                d_dir_alloc.len(),
                arg77.as_ptr(),
                1,
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_read.as_ptr(),
                    d_iso_read.len(),
                    &raw const h_dir,
                    1
                ),
                Word::atom(50)
            );

            // Isolated borrow & wrong-consumer check work cleanly in child address space.
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_read.as_ptr(),
                    d_iso_read.len(),
                    &raw const h_iso,
                    1
                ),
                Word::int(77)
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_wrong.as_ptr(),
                    d_iso_wrong.len(),
                    &raw const h_iso,
                    1
                ),
                Word::atom(50)
            );

            // Prompt release of `h_iso` sends OPCODE_RELEASE to child BEFORE `rt` drops!
            assert_eq!(
                zed_rt_ffi_handle_release(&raw mut rt, h_iso.tag(), h_iso.payload()),
                Word::bool(true)
            );
            assert_eq!(
                zed_rt_ffi_handle_release(&raw mut rt, h_iso.tag(), h_iso.payload()),
                Word::bool(false)
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_cnt.as_ptr(),
                    d_iso_cnt.len(),
                    ptr::null(),
                    0
                ),
                Word::int(1)
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_read.as_ptr(),
                    d_iso_read.len(),
                    &raw const h_iso,
                    1
                ),
                Word::atom(50)
            );

            //Promptly release `h_dir` in parent too.
            assert_eq!(
                zed_rt_ffi_handle_release(&raw mut rt, h_dir.tag(), h_dir.payload()),
                Word::bool(true)
            );

            // Explicit consuming isolated call + post-consume rejection.
            let h_cons = zed_rt_ffi_call_isolated(
                &raw mut rt,
                d_iso_alloc.as_ptr(),
                d_iso_alloc.len(),
                arg77.as_ptr(),
                1,
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_free.as_ptr(),
                    d_iso_free.len(),
                    &raw const h_cons,
                    1
                ),
                Word::unit()
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_read.as_ptr(),
                    d_iso_read.len(),
                    &raw const h_cons,
                    1
                ),
                Word::atom(50)
            );

            // Worker crash invalidates handles from the dead worker epoch so respawned worker rejects them!
            let h_pre_crash = zed_rt_ffi_call_isolated(
                &raw mut rt,
                d_iso_alloc.as_ptr(),
                d_iso_alloc.len(),
                arg77.as_ptr(),
                1,
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_abrt.as_ptr(),
                    d_iso_abrt.len(),
                    ptr::null(),
                    0
                ),
                Word::atom(51)
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_iso_read.as_ptr(),
                    d_iso_read.len(),
                    &raw const h_pre_crash,
                    1
                ),
                Word::atom(50)
            );

            // Leave one live isolated handle for `Drop for FfiRuntimeState` OPCODE_RELEASE teardown.
            let h_drop = zed_rt_ffi_call_isolated(
                &raw mut rt,
                d_iso_alloc.as_ptr(),
                d_iso_alloc.len(),
                arg77.as_ptr(),
                1,
            );
            assert_eq!(h_drop.tag(), tag::INT);
        }
        drop(rt);
        return Ok(());
    }

    let tmp = ScopedDir::new("iso")?;
    let so = build_handle_lib(tmp.path())?;
    let lib = so.to_string_lossy().into_owned();
    let atoms = [50, 51, 52, 53];

    // 1. Direct prompt release happens immediately before `RtContext` teardown.
    {
        let mut keeper = RtContext::new(64);
        let d_cnt = encode_desc(0, 8, &[], &[], atoms, &lib, "fn_rel_count", "");
        let d_alloc = encode_desc(0, 16, &[8], &[false], atoms, &lib, "fn_alloc", "fn_free");
        let d_alloc_mc = encode_desc(2, 16, &[8], &[false], atoms, &lib, "fn_alloc", "fn_free");
        let mut rt = RtContext::new(64);
        // Null ctx, non-int word, zero word, uninitialized ffi all fail closed safely.
        // SAFETY: Testing null and valid `rt` pointer contracts.
        unsafe {
            assert_eq!(
                zed_rt_ffi_handle_release(ptr::null_mut(), tag::INT, 1),
                Word::atom(builtin_atom::TYPE_MISMATCH)
            );
        }
        assert!(!rt.release_ffi_handle(Word::unit()));
        assert!(!rt.release_ffi_handle(Word::int(0)));
        assert!(!rt.release_ffi_handle(Word::int(0x9999)));

        let v1 = [Word::int(55)];
        // SAFETY: Valid `rt`, `keeper`, and descriptors.
        unsafe {
            let before = zed_rt_ffi_call_direct(
                &raw mut keeper,
                d_cnt.as_ptr(),
                d_cnt.len(),
                ptr::null(),
                0,
            )
            .as_int()
            .unwrap_or(0);
            let h1 = zed_rt_ffi_call_direct(
                &raw mut rt,
                d_alloc.as_ptr(),
                d_alloc.len(),
                v1.as_ptr(),
                1,
            );
            let h2 = zed_rt_ffi_call_direct(
                &raw mut rt,
                d_alloc_mc.as_ptr(),
                d_alloc_mc.len(),
                v1.as_ptr(),
                1,
            );
            assert_eq!(rt.ffi().map(FfiRuntimeState::live_handle_count), Some(2));

            assert!(rt.release_ffi_handle(h1));
            assert!(!rt.release_ffi_handle(h1));
            assert!(rt.release_ffi_handle(h2));
            assert_eq!(rt.ffi().map(FfiRuntimeState::live_handle_count), Some(0));

            let after = zed_rt_ffi_call_direct(
                &raw mut keeper,
                d_cnt.as_ptr(),
                d_cnt.len(),
                ptr::null(),
                0,
            )
            .as_int()
            .unwrap_or(0);
            assert_eq!(after - before, 2);
        }
    }

    // 2. Unit validation of child `OPCODE_RELEASE` decoder error & success branches.
    assert!(matches!(
        dispatch_ffi_isolate_release_payload(&[1, 2, 3]),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        dispatch_ffi_isolate_release_payload(&[99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        dispatch_ffi_isolate_release_payload(&encode_rel_req(&[0xFF], b"fn_free", 0)),
        WorkerDispatchResult::Fault(_)
    ));
    let mut bad_sym_len = encode_rel_req(lib.as_bytes(), b"fn_free", 0);
    bad_sym_len.push(0);
    assert!(matches!(
        dispatch_ffi_isolate_release_payload(&bad_sym_len),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        dispatch_ffi_isolate_release_payload(&encode_rel_req(lib.as_bytes(), &[0xFF], 0)),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        dispatch_ffi_isolate_release_payload(&encode_rel_req(b"/no/such/lib.so", b"fn_free", 0)),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        dispatch_ffi_isolate_release_payload(&encode_rel_req(lib.as_bytes(), b"no_such_sym", 0)),
        WorkerDispatchResult::Fault(_)
    ));
    assert_eq!(
        dispatch_ffi_isolate_release_payload(&encode_rel_req(lib.as_bytes(), b"fn_free", 0)),
        WorkerDispatchResult::Ok(0u64.to_le_bytes().to_vec())
    );

    // 3. End-to-end isolated subprocess handle separation & prompt OPCODE_RELEASE roundtrip.
    #[cfg(unix)]
    {
        let wrapper = write_child_wrapper(tmp.path())?;
        let exe = std::env::current_exe()?;
        let st = Command::new(&exe)
            .args([
                "--exact",
                "ffi_isolated_handle_separation_and_prompt_release_end_to_end",
                "--nocapture",
            ])
            .env(PARENT_ENV, "1")
            .env(LIB_ENV, &lib)
            .env("ZED_FFI_ISOLATE_WORKER_EXE", &wrapper)
            .status()?;
        assert!(st.success(), "isolated handle test failed: {st}");
    }
    Ok(())
}
