//! Coverage integration tests for `ffi_runtime.rs` and `pmu_port.rs` exercising
//! direct `mustConsume` & post-consume handle checks, live isolated child worker
//! IPC round-trips, worker reuse, `SIGABRT`/`_exit` fault containment, bad-length
//! reply handling, and native/scripted PMU paths.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::ptr;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::abi::{zed_rt_ffi_call_direct, zed_rt_ffi_call_isolated};
use zed_rt::ffi_isolate::{
    IsolateConfig, IsolatedWorker, LauncherMode, SandboxEnforcement, WorkerDispatchResult,
    run_child_worker_ipc_fds,
};
use zed_rt::{
    PmuError, PmuRegistry, RtContext, ScriptedPmuPlan, ScriptedPmuStep, Word,
    run_ffi_isolate_child_worker,
};

const CHILD_WORKER_ENV: &str = "ZED_RT_WAVE1B_FFI_CHILD";
const CHILD_BAD_LEN_ENV: &str = "ZED_RT_WAVE1B_FFI_BAD_LEN";
const PARENT_RUNNER_ENV: &str = "ZED_RT_WAVE1B_FFI_PARENT";
const LIB_PATH_ENV: &str = "ZED_RT_WAVE1B_FFI_LIB";

static SEQ: AtomicU64 = AtomicU64::new(0);

type TestRes = Result<(), Box<dyn Error>>;

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_rt_cov_ffi_{tag}_{}_{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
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

#[expect(
    clippy::too_many_arguments,
    reason = "binary ZFFI descriptor helper takes explicit flags, prims, atoms, and names"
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

fn build_c_lib(dir: &Path) -> Result<PathBuf, Box<dyn Error>> {
    let c_path = dir.join("cov_ffi.c");
    let so_path = dir.join("libcov_ffi.so");
    fs::write(
        &c_path,
        r#"
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>

int64_t fn_inc(int64_t x) { return x + 1; }
void *fn_alloc(int64_t v) {
    int64_t *p = (int64_t *)malloc(sizeof(int64_t));
    if (p) *p = v;
    return (void *)p;
}
int64_t fn_read(void *p) { return p ? *(int64_t *)p : -1; }
void fn_free(void *p) { free(p); }
int64_t fn_abort(void) { abort(); return 0; }
int64_t fn_exit7(void) { _exit(7); return 0; }
"#,
    )?;
    let status = Command::new("cc")
        .args(["-shared", "-fPIC", "-O1"])
        .arg(&c_path)
        .arg("-o")
        .arg(&so_path)
        .status()?;
    assert!(status.success(), "cc failed building libcov_ffi.so");
    Ok(so_path)
}

#[cfg(unix)]
fn write_exec_wrapper(
    dir: &Path,
    name: &str,
    test_fn: &str,
    env_key: &str,
) -> Result<PathBuf, Box<dyn Error>> {
    use std::os::unix::fs::PermissionsExt;

    let exe = std::env::current_exe()?;
    let script = dir.join(name);
    let mut body = format!("#!/bin/sh\nexport {env_key}=1\n");
    if let Ok(prof) = std::env::var("LLVM_PROFILE_FILE") {
        body.push_str(&format!("export LLVM_PROFILE_FILE='{prof}'\n"));
    }
    body.push_str(&format!(
        "exec '{}' --exact {test_fn} --nocapture\n",
        exe.display()
    ));
    fs::write(&script, body)?;
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755))?;
    Ok(script)
}

#[test]
fn ffi_child_worker_real_ipc_entry() {
    if std::env::var_os(CHILD_WORKER_ENV).is_some() {
        std::process::exit(run_ffi_isolate_child_worker());
    }
    if std::env::var_os(CHILD_BAD_LEN_ENV).is_some() {
        let _ =
            run_child_worker_ipc_fds(4096, |_op, _h, _p| WorkerDispatchResult::Ok(vec![1, 2, 3]));
        std::process::exit(0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising zed_rt_ffi_call_direct and zed_rt_ffi_call_isolated"
)]
fn ffi_runtime_direct_must_consume_and_isolated_worker_roundtrips() -> TestRes {
    // Subprocess parent runner mode: `ZED_FFI_ISOLATE_WORKER_EXE` points to our wrapper script.
    if std::env::var_os(PARENT_RUNNER_ENV).is_some() {
        let lib = std::env::var(LIB_PATH_ENV)?;
        let atoms = [50, 51, 52, 53];
        let d_inc = encode_desc(1, 8, &[8], &[false], atoms, &lib, "fn_inc", "");
        let d_abrt = encode_desc(1, 8, &[], &[], atoms, &lib, "fn_abort", "");
        let d_ex7 = encode_desc(1, 8, &[], &[], atoms, &lib, "fn_exit7", "");

        let mut rt = RtContext::new(64);
        let a1 = [Word::int(41)];
        let a2 = [Word::int(99)];
        // SAFETY: `rt`, descriptors, and args are live for each call.
        unsafe {
            // 1st call spawns cached worker (Entry::Vacant), 2nd reuses worker (Entry::Occupied).
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_inc.as_ptr(),
                    d_inc.len(),
                    a1.as_ptr(),
                    a1.len()
                ),
                Word::int(42)
            );
            assert_eq!(
                zed_rt_ffi_call_isolated(
                    &raw mut rt,
                    d_inc.as_ptr(),
                    d_inc.len(),
                    a2.as_ptr(),
                    a2.len()
                ),
                Word::int(100)
            );
        }
        // Drop shuts down the live cached worker cleanly (line 120).
        drop(rt);

        // Signal containment (`abort()` -> `signal_atom` 51) + dead worker cleanup.
        let mut rt_sig = RtContext::new(64);
        // SAFETY: `rt_sig` and `d_abrt` are valid live pointers.
        let r_sig = unsafe {
            zed_rt_ffi_call_isolated(
                &raw mut rt_sig,
                d_abrt.as_ptr(),
                d_abrt.len(),
                ptr::null(),
                0,
            )
        };
        assert_eq!(r_sig, Word::atom(51));

        // Exit containment (`_exit(7)` -> `exit_atom` 52).
        let mut rt_ex = RtContext::new(64);
        // SAFETY: `rt_ex` and `d_ex7` are valid live pointers.
        let r_ex = unsafe {
            zed_rt_ffi_call_isolated(&raw mut rt_ex, d_ex7.as_ptr(), d_ex7.len(), ptr::null(), 0)
        };
        assert_eq!(r_ex, Word::atom(52));
        return Ok(());
    }

    let tmp = TmpDir::new("main")?;
    let so = build_c_lib(tmp.path())?;
    let lib = so.to_string_lossy().into_owned();
    let atoms = [50, 51, 52, 53];

    // 1. Direct FFI: mustConsume handle (flags=2 -> line 363 "*"), post-consume use-after-free
    //    rejection (line 386), and Drop on live handle with no release_symbol (line 115).
    {
        let mut rt = RtContext::new(64);
        let d_alloc_mc = encode_desc(2, 16, &[8], &[false], atoms, &lib, "fn_alloc", "fn_free");
        let d_read = encode_desc(0, 8, &[16], &[false], atoms, &lib, "fn_read", "");
        let d_free = encode_desc(0, 0, &[16], &[true], atoms, &lib, "fn_free", "");
        let d_alloc_norel = encode_desc(2, 16, &[8], &[false], atoms, &lib, "fn_alloc", "");
        let v = [Word::int(77)];
        // SAFETY: Valid pointers and live library handle on `rt`.
        unsafe {
            let h = zed_rt_ffi_call_direct(
                &raw mut rt,
                d_alloc_mc.as_ptr(),
                d_alloc_mc.len(),
                v.as_ptr(),
                v.len(),
            );
            assert!(h.as_int().is_some_and(|p| p != 0));
            assert_eq!(
                zed_rt_ffi_call_direct(&raw mut rt, d_read.as_ptr(), d_read.len(), &raw const h, 1),
                Word::int(77)
            );
            assert_eq!(
                zed_rt_ffi_call_direct(&raw mut rt, d_free.as_ptr(), d_free.len(), &raw const h, 1),
                Word::unit()
            );
            // Post-consume non-consuming call fails closed with lost_atom (line 386)!
            assert_eq!(
                zed_rt_ffi_call_direct(&raw mut rt, d_read.as_ptr(), d_read.len(), &raw const h, 1),
                Word::atom(50)
            );

            // Handle with NO release_symbol left live on Drop hits line 115 (false branch).
            let h2 = zed_rt_ffi_call_direct(
                &raw mut rt,
                d_alloc_norel.as_ptr(),
                d_alloc_norel.len(),
                v.as_ptr(),
                v.len(),
            );
            assert!(h2.as_int().is_some_and(|p| p != 0));
            // Free raw malloc block after rt drop? No, call C fn_free via a separate non-registered call
            // or just free via d_free with non-consuming? Better: let rt drop, then free via a fresh rt!
            let raw_addr = h2.as_int().expect("ptr");
            drop(rt);
            let mut cleanup = RtContext::new(64);
            let d_raw_free = encode_desc(0, 0, &[8], &[false], atoms, &lib, "fn_free", "");
            let arg = [Word::int(raw_addr)];
            let _ = zed_rt_ffi_call_direct(
                &raw mut cleanup,
                d_raw_free.as_ptr(),
                d_raw_free.len(),
                arg.as_ptr(),
                1,
            );
        }
    }

    // 2. Direct IsolatedWorker::spawn calling `run_ffi_isolate_child_worker()` with profraw write grant
    //    so lines 241-246 flush `.profraw` cleanly even under Landlock!
    {
        let mut cfg = IsolateConfig::new("cov_child_ipc");
        cfg.launcher = LauncherMode::SelfExeFallback;
        cfg.restrict.enforcement = SandboxEnforcement::BestEffort;
        cfg.restrict.read_paths = vec![
            "/lib".to_owned(),
            "/lib64".to_owned(),
            "/usr/lib".to_owned(),
            "/usr/lib64".to_owned(),
            "/etc/ld.so.cache".to_owned(),
            tmp.path().to_string_lossy().into_owned(),
            lib.clone(),
        ];
        cfg.restrict.read_paths.retain(|p| Path::new(p).exists());
        let mut env = BTreeMap::new();
        env.insert(CHILD_WORKER_ENV.to_owned(), "1".to_owned());
        if let Ok(prof) = std::env::var("LLVM_PROFILE_FILE") {
            if let Some(parent) = Path::new(&prof).parent().and_then(Path::to_str)
                && parent.starts_with('/')
            {
                cfg.restrict.write_paths.push(parent.to_owned());
            }
            env.insert("LLVM_PROFILE_FILE".to_owned(), prof);
        }
        let child_args = vec![
            "--exact".to_owned(),
            "ffi_child_worker_real_ipc_entry".to_owned(),
            "--nocapture".to_owned(),
        ];
        let mut worker = IsolatedWorker::spawn(cfg, None, &child_args, &env)?;
        let d_inc = encode_desc(1, 8, &[8], &[false], atoms, &lib, "fn_inc", "");
        let mut req = Vec::new();
        req.extend_from_slice(&(d_inc.len() as u32).to_le_bytes());
        req.extend_from_slice(&d_inc);
        req.extend_from_slice(&41i64.to_le_bytes());
        let reply = worker.call_raw(1, &[], &req, None, None)?;
        assert_eq!(reply, 42i64.to_le_bytes().to_vec());
        worker.shutdown()?;
    }

    // 3. Spawn parent runner subprocess with `ZED_FFI_ISOLATE_WORKER_EXE` set via Command::env (no set_var!).
    #[cfg(unix)]
    {
        let wrapper = write_exec_wrapper(
            tmp.path(),
            "worker_wrap.sh",
            "ffi_child_worker_real_ipc_entry",
            CHILD_WORKER_ENV,
        )?;
        let exe = std::env::current_exe()?;
        let st = Command::new(&exe)
            .args([
                "--exact",
                "ffi_runtime_direct_must_consume_and_isolated_worker_roundtrips",
                "--nocapture",
            ])
            .env(PARENT_RUNNER_ENV, "1")
            .env(LIB_PATH_ENV, &lib)
            .env("ZED_FFI_ISOLATE_WORKER_EXE", &wrapper)
            .status()?;
        assert!(st.success(), "isolated parent runner failed: {st}");

        // Bad-length reply worker (`reply.len() == 3 != 8`) exercises lines 222-223!
        let bad_wrap = write_exec_wrapper(
            tmp.path(),
            "badlen_wrap.sh",
            "ffi_child_worker_real_ipc_entry",
            CHILD_BAD_LEN_ENV,
        )?;
        let st_bad = Command::new(&exe)
            .args(["--exact", "ffi_isolated_bad_reply_len_child", "--nocapture"])
            .env(PARENT_RUNNER_ENV, "1")
            .env(LIB_PATH_ENV, &lib)
            .env("ZED_FFI_ISOLATE_WORKER_EXE", &bad_wrap)
            .status()?;
        assert!(st_bad.success(), "bad-length reply runner failed: {st_bad}");
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing isolated FFI reply length != 8 fail-closed branch"
)]
fn ffi_isolated_bad_reply_len_child() {
    if std::env::var_os(PARENT_RUNNER_ENV).is_none() {
        return;
    }
    let lib = std::env::var(LIB_PATH_ENV).expect("lib");
    let d_inc = encode_desc(1, 8, &[8], &[false], [50, 51, 52, 53], &lib, "fn_inc", "");
    let mut rt = RtContext::new(64);
    let arg = [Word::int(5)];
    // SAFETY: `rt`, `d_inc`, and `arg` are valid live pointers.
    let res = unsafe {
        zed_rt_ffi_call_isolated(
            &raw mut rt,
            d_inc.as_ptr(),
            d_inc.len(),
            arg.as_ptr(),
            arg.len(),
        )
    };
    assert_eq!(res, Word::atom(50));
}

#[test]
fn pmu_port_scripted_and_native_fallback_coverage() {
    let mut reg = PmuRegistry::new();
    // Native attempt works on hardware-PMU hosts and returns Unavailable in restricted containers.
    match reg.open() {
        Ok(h) => {
            let _ = reg.start(h);
            let _ = reg.stop_read(h);
            assert_eq!(reg.close(h), Ok(()));
        }
        Err(err) => assert_eq!(err, PmuError::Unavailable),
    }
    reg.set_scripted(ScriptedPmuPlan::with_steps([ScriptedPmuStep::ReadFailed]));
    let h = reg.open().expect("scripted open");
    assert_eq!(reg.stop_read(h), Err(PmuError::Unavailable));
    assert_eq!(reg.close(h), Ok(()));
    assert_eq!(reg.open_count(), 0);
}
