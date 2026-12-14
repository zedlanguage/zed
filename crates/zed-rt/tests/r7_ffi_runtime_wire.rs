//! Direct runtime FFI boundary coverage tests for `ffi_runtime_desc`,
//! `ffi_runtime_dl`, and `ffi_runtime` (`R7-03a`).

use std::error::Error;
use std::ffi::c_void;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::ptr;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::abi::{
    ExportInvokeArg, zed_rt_export_invoke, zed_rt_ffi_call_direct, zed_rt_ffi_call_isolated,
};
use zed_rt::ffi_isolate::WorkerDispatchResult;
use zed_rt::ffi_runtime::dispatch_ffi_isolate_batch;
use zed_rt::ffi_runtime_desc::candidate_library_paths_with;
use zed_rt::{
    DEFAULT_STACK_LIMIT, FfiRuntimeState, OwnedWord, RtContext, Word, builtin_atom,
    candidate_library_paths, decode_ffi_desc, dispatch_ffi_isolate_payload,
    run_ffi_isolate_child_worker, tag,
};

#[expect(unsafe_code, reason = "freeing malloc-allocated FFI DAG arena in test")]
unsafe extern "C" {
    fn free(ptr: *mut c_void);
}

static RT_FFI_SEQ: AtomicU64 = AtomicU64::new(0);

type TestRes = Result<(), Box<dyn Error>>;

struct TmpDir(PathBuf);

impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_rt_ffi_wire_{tag}_{}_{}",
            std::process::id(),
            RT_FFI_SEQ.fetch_add(1, Ordering::Relaxed)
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
    reason = "test wire descriptor encoder accepts explicit flags, prims, atoms, and symbol strings"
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

fn build_rt_c_lib(dir: &Path) -> Result<PathBuf, Box<dyn Error>> {
    let c_path = dir.join("rt_ffi.c");
    let so_path = dir.join("librt_ffi.so");
    fs::write(
        &c_path,
        r#"
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

static int64_t g_released = 0;

void fn_void(void) {}
bool fn_bool(bool b) { return !b; }
int8_t fn_i8(int8_t x) { return (int8_t)(x + 1); }
uint8_t fn_u8(uint8_t x) { return (uint8_t)(x + 1); }
int16_t fn_i16(int16_t x) { return (int16_t)(x + 1); }
uint16_t fn_u16(uint16_t x) { return (uint16_t)(x + 1); }
int32_t fn_i32(int32_t x) { return x + 1; }
uint32_t fn_u32(uint32_t x) { return x + 1U; }
int64_t fn_i64(int64_t x) { return x + 1; }
float fn_f32(float x) { return x * 2.0f; }
double fn_f64(double x) { return x * 2.0; }
void *fn_null_ptr(void) { return NULL; }
void *fn_id_ptr(void *p) { return p; }
void *fn_alloc_h(int64_t v) {
    int64_t *p = (int64_t *)malloc(sizeof(int64_t));
    if (p) *p = v;
    return (void *)p;
}
int64_t fn_free_h(void *p) {
    if (!p) return -1;
    int64_t v = *(int64_t *)p;
    free(p);
    g_released += 1;
    return v;
}
int64_t fn_release_count(void) { return g_released; }
"#,
    )?;
    let out = Command::new("cc")
        .args([
            "-std=c11", "-shared", "-fPIC", "-O2", "-Wall", "-Wextra", "-Werror",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&so_path)
        .output()?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(so_path)
}

#[test]
fn ffi_runtime_desc_decode_errors_and_library_candidates() {
    assert!(decode_ffi_desc(b"short").is_none());
    let mut bad_magic = vec![0u8; 32];
    bad_magic[0..4].copy_from_slice(b"NOPE");
    assert!(decode_ffi_desc(&bad_magic).is_none());
    let mut short_body = encode_desc(0, 8, &[8, 8], &[false, false], [1, 2, 3, 4], "m", "f", "");
    short_body.truncate(25);
    assert!(decode_ffi_desc(&short_body).is_none());
    let mut bad_str = encode_desc(0, 8, &[], &[], [1, 2, 3, 4], "m", "f", "");
    bad_str.pop();
    assert!(decode_ffi_desc(&bad_str).is_none());
    let mut bad_utf8 = encode_desc(0, 8, &[], &[], [1, 2, 3, 4], "ab", "f", "");
    let pos = 24 + 2;
    bad_utf8[pos] = 0xFF;
    bad_utf8[pos + 1] = 0xFE;
    assert!(decode_ffi_desc(&bad_utf8).is_none());

    let mut trunc_rel = encode_desc(0, 8, &[], &[], [1, 2, 3, 4], "m", "f", "rel_fn");
    trunc_rel.pop();
    assert!(decode_ffi_desc(&trunc_rel).is_none());

    assert_eq!(
        candidate_library_paths("/abs/libx.so"),
        vec!["/abs/libx.so"]
    );
    assert_eq!(candidate_library_paths("c"), vec!["libc.so.6"]);
    assert_eq!(candidate_library_paths("m"), vec!["libm.so.6"]);
    let named = candidate_library_paths("foo");
    assert!(named.iter().any(|s| s == "libfoo.so") && named.iter().any(|s| s == "foo.so"));
    let with_extra = candidate_library_paths_with("demo", Some("/opt/a::/opt/b"));
    assert!(with_extra.iter().any(|s| s == "/opt/a/libdemo.so"));
    assert!(with_extra.iter().any(|s| s == "/opt/b/demo.so"));
    let versioned = candidate_library_paths("libfoo.so.1");
    assert_eq!(versioned, vec!["libfoo.so.1"]);

    let st = FfiRuntimeState::default();
    assert_eq!(st.live_handle_count(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising direct/isolated FFI C-ABI entrypoints in zed-rt"
)]
fn ffi_runtime_direct_all_prims_handles_drop_and_child_dispatch() -> TestRes {
    let tmp = TmpDir::new("direct")?;
    let so = build_rt_c_lib(tmp.path())?;
    let lib = so.to_str().ok_or("utf8 path")?;
    let atoms = [50, 51, 52, 53];

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let call_dir = |ctx: &mut RtContext, desc: &[u8], args: &[Word]| {
        // SAFETY: `ctx`, `desc`, and `args` point to valid live Rust values for the call duration.
        unsafe {
            zed_rt_ffi_call_direct(
                ctx,
                desc.as_ptr(),
                desc.len(),
                if args.is_empty() {
                    ptr::null()
                } else {
                    args.as_ptr()
                },
                args.len(),
            )
        }
    };

    // Null / malformed descriptor & arity / overflow checks.
    assert_eq!(
        // SAFETY: Testing explicit null-context fail-closed boundary contract.
        unsafe { zed_rt_ffi_call_direct(ptr::null_mut(), ptr::null(), 0, ptr::null(), 0) },
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        // SAFETY: Testing explicit null-descriptor fail-closed boundary contract.
        unsafe { zed_rt_ffi_call_direct(&raw mut ctx, ptr::null(), 0, ptr::null(), 0) },
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        call_dir(&mut ctx, b"bad", &[]),
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        // SAFETY: Testing explicit null-context isolated fail-closed boundary contract.
        unsafe { zed_rt_ffi_call_isolated(ptr::null_mut(), ptr::null(), 0, ptr::null(), 0) },
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        // SAFETY: Testing explicit null-descriptor isolated fail-closed boundary contract.
        unsafe { zed_rt_ffi_call_isolated(&raw mut ctx, ptr::null(), 0, ptr::null(), 0) },
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(
        // SAFETY: `b"bad"` is 3 readable bytes and `ctx` is live.
        unsafe { zed_rt_ffi_call_isolated(&raw mut ctx, b"bad".as_ptr(), 3, ptr::null(), 0) },
        Word::atom(builtin_atom::TYPE_MISMATCH)
    );

    // Scalar round-trips across all prim tags (0..=15).
    let d_void = encode_desc(0, 0, &[], &[], atoms, lib, "fn_void", "");
    assert_eq!(call_dir(&mut ctx, &d_void, &[]), Word::unit());
    let d_bool = encode_desc(0, 1, &[1], &[false], atoms, lib, "fn_bool", "");
    assert_eq!(
        call_dir(&mut ctx, &d_bool, &[Word::bool(true)]),
        Word::bool(false)
    );
    for (prim, sym) in [
        (2, "fn_i8"),
        (3, "fn_u8"),
        (4, "fn_i16"),
        (5, "fn_u16"),
        (6, "fn_i32"),
        (7, "fn_u32"),
        (8, "fn_i64"),
    ] {
        let d = encode_desc(0, prim, &[prim], &[false], atoms, lib, sym, "");
        assert_eq!(call_dir(&mut ctx, &d, &[Word::int(41)]), Word::int(42));
    }
    let d_f32 = encode_desc(0, 12, &[12], &[false], atoms, lib, "fn_f32", "");
    assert_eq!(
        call_dir(&mut ctx, &d_f32, &[Word::f64(3.5)]),
        Word::f64(7.0)
    );
    let d_f64 = encode_desc(0, 13, &[13], &[false], atoms, lib, "fn_f64", "");
    assert_eq!(
        call_dir(&mut ctx, &d_f64, &[Word::f64(4.5)]),
        Word::f64(9.0)
    );

    // Nullable / non-null pointer & handle returns + error atoms.
    let d_nptr = encode_desc(0, 15, &[], &[], atoms, lib, "fn_null_ptr", "");
    assert_eq!(call_dir(&mut ctx, &d_nptr, &[]), Word::atom(53));
    let d_rptr = encode_desc(0, 14, &[], &[], atoms, lib, "fn_null_ptr", "");
    assert_eq!(call_dir(&mut ctx, &d_rptr, &[]), Word::atom(50));
    let d_id_nptr = encode_desc(0, 15, &[15], &[false], atoms, lib, "fn_id_ptr", "");
    assert_eq!(
        call_dir(&mut ctx, &d_id_nptr, &[Word::atom(53)]),
        Word::atom(53)
    );
    assert_eq!(
        call_dir(&mut ctx, &d_id_nptr, &[Word::int(1234)]),
        Word::int(1234)
    );
    let d_id_rptr = encode_desc(0, 14, &[14], &[false], atoms, lib, "fn_id_ptr", "");
    assert_eq!(
        call_dir(&mut ctx, &d_id_rptr, &[Word::int(5678)]),
        Word::int(5678)
    );

    let d_nh = encode_desc(0, 17, &[], &[], atoms, lib, "fn_null_ptr", "");
    assert_eq!(call_dir(&mut ctx, &d_nh, &[]), Word::atom(53));
    let d_h_null = encode_desc(0, 16, &[], &[], [u32::MAX; 4], lib, "fn_null_ptr", "");
    assert_eq!(
        call_dir(&mut ctx, &d_h_null, &[]),
        Word::atom(builtin_atom::IO_ERROR)
    );

    // Missing library, missing symbol, arity mismatch, GPR/FPR overflow (>6 int / >4 float).
    let d_nolib = encode_desc(0, 8, &[], &[], atoms, "/no/such/lib.so", "x", "");
    assert_eq!(call_dir(&mut ctx, &d_nolib, &[]), Word::atom(50));
    let d_nosym = encode_desc(0, 8, &[], &[], atoms, lib, "no_such_sym", "");
    assert_eq!(call_dir(&mut ctx, &d_nosym, &[]), Word::atom(50));
    assert_eq!(call_dir(&mut ctx, &d_f64, &[]), Word::atom(50));
    let d_7i = encode_desc(0, 8, &[8; 7], &[false; 7], atoms, lib, "fn_i64", "");
    assert_eq!(
        call_dir(&mut ctx, &d_7i, &[Word::int(0); 7]),
        Word::atom(50)
    );
    let d_5f = encode_desc(0, 13, &[13; 5], &[false; 5], atoms, lib, "fn_f64", "");
    assert_eq!(
        call_dir(&mut ctx, &d_5f, &[Word::f64(0.0); 5]),
        Word::atom(50)
    );
    let d_5f32 = encode_desc(0, 12, &[12; 5], &[false; 5], atoms, lib, "fn_f32", "");
    assert_eq!(
        call_dir(&mut ctx, &d_5f32, &[Word::f64(0.0); 5]),
        Word::atom(50)
    );

    // AutoRelease handle + wrong consumer rejection + Drop auto-finalizer execution.
    let d_auto = encode_desc(0, 16, &[8], &[false], atoms, lib, "fn_alloc_h", "fn_free_h");
    let h1 = call_dir(&mut ctx, &d_auto, &[Word::int(77)]);
    assert_eq!(h1.tag(), tag::INT);
    let d_wrong_free = encode_desc(0, 8, &[16], &[true], atoms, lib, "fn_i64", "");
    assert_eq!(call_dir(&mut ctx, &d_wrong_free, &[h1]), Word::atom(50));
    let h2 = call_dir(&mut ctx, &d_auto, &[Word::int(88)]);
    let d_free = encode_desc(0, 8, &[16], &[true], atoms, lib, "fn_free_h", "");
    assert_eq!(call_dir(&mut ctx, &d_free, &[h2]), Word::int(88));
    // Borrowing an already-consumed handle fails closed with `#lost`.
    let d_borrow_h = encode_desc(0, 15, &[16], &[false], atoms, lib, "fn_id_ptr", "");
    assert_eq!(call_dir(&mut ctx, &d_borrow_h, &[h2]), Word::atom(50));
    // Consuming an unregistered handle passes through cleanly (covering None branch).
    let d_cons_id = encode_desc(0, 15, &[16], &[true], atoms, lib, "fn_id_ptr", "");
    assert_eq!(
        call_dir(&mut ctx, &d_cons_id, &[Word::int(0x1234)]),
        Word::int(0x1234)
    );
    // Leave a `mustConsume` handle WITHOUT a release_symbol live at Drop (covers None branch in Drop).
    let d_mc_norel = encode_desc(2, 16, &[8], &[false], atoms, lib, "fn_alloc_h", "");
    let h_mc = call_dir(&mut ctx, &d_mc_norel, &[Word::int(11)]);
    assert_eq!(h_mc.tag(), tag::INT);
    // NUL byte in library name and unknown ret_prim fail closed cleanly.
    let d_nul_lib = encode_desc(0, 8, &[], &[], atoms, "bad\0lib", "fn_i64", "");
    assert_eq!(call_dir(&mut ctx, &d_nul_lib, &[]), Word::atom(50));
    let d_bad_ret = encode_desc(0, 99, &[], &[], atoms, lib, "fn_i64", "");
    assert_eq!(call_dir(&mut ctx, &d_bad_ret, &[]).tag(), tag::INT);
    // Nullable null handle parameter skipped cleanly.
    let d_nh_param = encode_desc(0, 15, &[17], &[false], atoms, lib, "fn_id_ptr", "");
    assert_eq!(
        call_dir(&mut ctx, &d_nh_param, &[Word::atom(53)]),
        Word::atom(53)
    );
    // Leave h3 live so `Drop for FfiRuntimeState` invokes `invoke_c_release_ptr`!
    // Keep `ctx2` holding a live `dlopen` handle on `librt_ffi.so` across
    // `drop(ctx)` so the shared object stays mapped and retains `g_released`.
    let h3 = call_dir(&mut ctx, &d_auto, &[Word::int(99)]);
    assert_eq!(h3.tag(), tag::INT);
    let mut ctx2 = RtContext::new(DEFAULT_STACK_LIMIT);
    let d_cnt = encode_desc(0, 8, &[], &[], atoms, lib, "fn_release_count", "");
    let pre_drop_cnt = call_dir(&mut ctx2, &d_cnt, &[]);
    assert_eq!(pre_drop_cnt.tag(), tag::INT);
    drop(ctx);

    let rel_cnt = call_dir(&mut ctx2, &d_cnt, &[]);
    assert_eq!(rel_cnt.tag(), tag::INT);
    assert!(rel_cnt.payload() as i64 >= 2);

    // Direct child-payload dispatch tests (ok + all fault branches).
    assert!(matches!(
        dispatch_ffi_isolate_payload(&[1, 2]),
        WorkerDispatchResult::Fault(_)
    ));
    let mut bad_len = 500u32.to_le_bytes().to_vec();
    bad_len.extend_from_slice(&[0; 4]);
    assert!(matches!(
        dispatch_ffi_isolate_payload(&bad_len),
        WorkerDispatchResult::Fault(_)
    ));
    let mut bad_desc = 4u32.to_le_bytes().to_vec();
    bad_desc.extend_from_slice(b"NOPE");
    assert!(matches!(
        dispatch_ffi_isolate_payload(&bad_desc),
        WorkerDispatchResult::Fault(_)
    ));
    let make_req = |desc: &[u8], raw_args: &[u64]| {
        let mut req = (desc.len() as u32).to_le_bytes().to_vec();
        req.extend_from_slice(desc);
        for &a in raw_args {
            req.extend_from_slice(&a.to_le_bytes());
        }
        req
    };
    let d_ok = encode_desc(1, 8, &[8], &[false], atoms, lib, "fn_i64", "");
    let req1 = make_req(&d_ok, &[41]);
    let req2 = make_req(&d_ok, &[99]);
    let batch = dispatch_ffi_isolate_batch(&[&req1, &req2]);
    assert_eq!(
        batch,
        vec![
            WorkerDispatchResult::Ok(42u64.to_le_bytes().to_vec()),
            WorkerDispatchResult::Ok(100u64.to_le_bytes().to_vec()),
        ]
    );
    assert_eq!(
        dispatch_ffi_isolate_payload(&req1),
        WorkerDispatchResult::Ok(42u64.to_le_bytes().to_vec())
    );
    assert!(matches!(
        dispatch_ffi_isolate_payload(&make_req(&d_ok, &[])),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        dispatch_ffi_isolate_payload(&make_req(&d_nolib, &[])),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        dispatch_ffi_isolate_payload(&make_req(&d_nosym, &[])),
        WorkerDispatchResult::Fault(_)
    ));
    assert!(matches!(
        dispatch_ffi_isolate_payload(&make_req(&d_7i, &[0; 7])),
        WorkerDispatchResult::Fault(_)
    ));

    // Isolated call with odd/non-ident library tokens, non-empty args, and u32::MAX exit atom.
    let d_iso_bad_tok = encode_desc(1, 8, &[], &[], atoms, "..", "x", "");
    // SAFETY: `ctx2` and `d_iso_bad_tok` are live valid pointers for the call.
    let r_iso = unsafe {
        zed_rt_ffi_call_isolated(
            &raw mut ctx2,
            d_iso_bad_tok.as_ptr(),
            d_iso_bad_tok.len(),
            ptr::null(),
            0,
        )
    };
    assert!(r_iso == Word::atom(50) || r_iso == Word::atom(52));
    let d_iso_at = encode_desc(
        1,
        8,
        &[8],
        &[false],
        [50, 51, u32::MAX, 53],
        "bad@lib",
        "x",
        "",
    );
    let one_arg = [Word::int(7)];
    // SAFETY: `ctx2`, `d_iso_at`, and `one_arg` are valid live slices for the call.
    let r_iso2 = unsafe {
        zed_rt_ffi_call_isolated(
            &raw mut ctx2,
            d_iso_at.as_ptr(),
            d_iso_at.len(),
            one_arg.as_ptr(),
            one_arg.len(),
        )
    };
    assert_eq!(r_iso2, Word::atom(50));
    // SAFETY: `ctx2` and `d_ok` are valid live pointers for the arity-mismatch check.
    let r_iso_arity = unsafe {
        zed_rt_ffi_call_isolated(&raw mut ctx2, d_ok.as_ptr(), d_ok.len(), ptr::null(), 0)
    };
    assert_eq!(r_iso_arity, Word::atom(50));

    // `run_ffi_isolate_child_worker` with no IPC pipes on fd 3/4 fails closed with exit 1.
    assert_eq!(run_ffi_isolate_child_worker(), 1);
    Ok(())
}

#[expect(unsafe_code, reason = "test entry stub matching zed_entry_* C ABI")]
unsafe extern "C" fn stub_echo_first(ctx: *mut RtContext, args: *const Word, len: usize) -> Word {
    if len == 0 || args.is_null() {
        return Word::int(123);
    }
    // SAFETY: `len > 0` and `args` is non-null; `ctx` is a valid live `RtContext`.
    let w = unsafe { *args };
    // SAFETY: `w` is a live `Word` owned by `ctx.heap`.
    let _ = unsafe { (*ctx).heap.inc_rc(w) };
    w
}

#[expect(unsafe_code, reason = "test entry stub returning atom payload")]
unsafe extern "C" fn stub_atom_payload(
    ctx: *mut RtContext,
    _args: *const Word,
    _len: usize,
) -> Word {
    let payload = OwnedWord::int(1);
    // SAFETY: `ctx` is a valid live `RtContext` provided by `zed_rt_export_invoke`.
    match unsafe { (*ctx).heap.alloc_atom_payload_owned(77, &payload) } {
        Ok(w) => w.into_raw_word(),
        Err(_) => Word::unit(),
    }
}

#[expect(
    unsafe_code,
    reason = "test entry stub intentionally leaking one heap object"
)]
unsafe extern "C" fn stub_leak(ctx: *mut RtContext, _args: *const Word, _len: usize) -> Word {
    // SAFETY: `ctx` is a valid live `RtContext` provided by `zed_rt_export_invoke`.
    let _ = unsafe { (*ctx).heap.alloc_rope_str("leaked-heap-rope-payload") };
    Word::int(0)
}

#[test]
#[expect(unsafe_code, reason = "exercising zed_rt_export_invoke C-ABI bridge")]
fn ffi_runtime_export_invoke_covers_all_marshaling_and_arena_paths() {
    let mut out_w = Word::unit();
    let mut arena_ptr: *mut c_void = ptr::null_mut();
    let mut arena_len: usize = 0;

    // 1. Null out_word -> 1.
    assert_eq!(
        // SAFETY: Testing fail-closed rejection on null `out_word`.
        unsafe {
            zed_rt_export_invoke(
                stub_echo_first,
                ptr::null(),
                0,
                0,
                0,
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        1
    );

    // 2. 0 args scalar return -> 0.
    assert_eq!(
        // SAFETY: `out_w` is writable and `stub_echo_first` accepts 0 args.
        unsafe {
            zed_rt_export_invoke(
                stub_echo_first,
                ptr::null(),
                0,
                0,
                0,
                &raw mut out_w,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        0
    );
    assert_eq!(out_w, Word::int(123));

    // 3. Raw scalar Word arg (kind 0) + invalid arg kind (99) + invalid UTF-8 (kind 1).
    let raw_arg = ExportInvokeArg {
        kind: 0,
        a: tag::INT,
        b: 55,
    };
    assert_eq!(
        // SAFETY: `raw_arg` and `out_w` are valid live stack objects.
        unsafe {
            zed_rt_export_invoke(
                stub_echo_first,
                &raw const raw_arg,
                1,
                0,
                0,
                &raw mut out_w,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        0
    );
    assert_eq!(out_w, Word::int(55));

    let bad_kind = ExportInvokeArg {
        kind: 99,
        a: 0,
        b: 0,
    };
    assert_eq!(
        // SAFETY: `bad_kind` and `out_w` are valid live stack objects.
        unsafe {
            zed_rt_export_invoke(
                stub_echo_first,
                &raw const bad_kind,
                1,
                0,
                0,
                &raw mut out_w,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        1
    );

    let bad_utf8: [u8; 2] = [0xFF, 0xFE];
    let ok_prefix = b"ok";
    let two_args = [
        ExportInvokeArg {
            kind: 1,
            a: ok_prefix.as_ptr() as usize as u64,
            b: ok_prefix.len() as u64,
        },
        ExportInvokeArg {
            kind: 1,
            a: bad_utf8.as_ptr() as usize as u64,
            b: bad_utf8.len() as u64,
        },
    ];
    assert_eq!(
        // SAFETY: `two_args`, `ok_prefix`, `bad_utf8`, and `out_w` are valid for the call.
        unsafe {
            zed_rt_export_invoke(
                stub_echo_first,
                two_args.as_ptr(),
                two_args.len(),
                0,
                0,
                &raw mut out_w,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        1
    );

    // 4. Empty lent UTF-8 string (a=0, b=0) with arena_mode=0.
    let empty_str = ExportInvokeArg {
        kind: 1,
        a: 0,
        b: 0,
    };
    assert_eq!(
        // SAFETY: `empty_str` and `out_w` are valid live stack objects.
        unsafe {
            zed_rt_export_invoke(
                stub_echo_first,
                &raw const empty_str,
                1,
                0,
                0,
                &raw mut out_w,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        0
    );

    // 5. Valid lent UTF-8 string with arena_mode=1 -> returns malloc'd ZEDARNA1 buffer!
    let msg = b"hello-rt-arena-heap-payload";
    let str_arg = ExportInvokeArg {
        kind: 1,
        a: msg.as_ptr() as usize as u64,
        b: msg.len() as u64,
    };
    assert_eq!(
        // SAFETY: `str_arg`, `msg`, `out_w`, `arena_ptr`, and `arena_len` are valid live objects.
        unsafe {
            zed_rt_export_invoke(
                stub_echo_first,
                &raw const str_arg,
                1,
                0,
                1,
                &raw mut out_w,
                &raw mut arena_ptr,
                &raw mut arena_len,
            )
        },
        0
    );
    assert!(!arena_ptr.is_null() && arena_len >= 64);
    // SAFETY: `arena_ptr` points to `arena_len >= 64` initialized bytes allocated by `malloc`.
    let hdr = unsafe { std::slice::from_raw_parts(arena_ptr.cast::<u8>(), 8) };
    assert_eq!(hdr, b"ZEDARNA1");
    // SAFETY: `arena_ptr` was returned by `malloc` inside `zed_rt_export_invoke`.
    unsafe { free(arena_ptr) };

    // 6. Atom payload return unwraps cleanly to Word::atom(77).
    assert_eq!(
        // SAFETY: `out_w`, `arena_ptr`, and `arena_len` are valid writable stack slots.
        unsafe {
            zed_rt_export_invoke(
                stub_atom_payload,
                ptr::null(),
                0,
                0,
                1,
                &raw mut out_w,
                &raw mut arena_ptr,
                &raw mut arena_len,
            )
        },
        0
    );
    assert_eq!(out_w, Word::atom(77));

    // 7. Leaked heap object triggers fail-closed rc == 1.
    assert_eq!(
        // SAFETY: `out_w` is writable and `stub_leak` obeys `zed_entry_*` ABI.
        unsafe {
            zed_rt_export_invoke(
                stub_leak,
                ptr::null(),
                0,
                0,
                0,
                &raw mut out_w,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        1
    );
}
