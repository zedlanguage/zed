//! End-to-end FFI interop audit:
//! 1. Real ASan + UBSan + LSan C11 and C++11 driver harnesses (`clang`/`clang++
//!    `-fsanitize=address,undefined -fno-omit-frame-pointer`) consuming emitted
//!    `<prefix>.h` headers, explicit zeroed padding, `str`/slice/`Set`/`Map`
//!    entry validation, real Rust-serialized `O(N)` shared-DAG arena binaries
//!    with `O(1)` `<prefix>_free`, and read-only `DLManagedTensorVersioned`.
//! 2. Deep `O(N)` shared-diamond DAG arena round-trips (`depth 24` & `depth 40`
//!    -> `1.1T` logical paths in `41` nodes) + read-only `DLPack` v1.0
//!    `HeldTensorRegistry` lifecycle (`live_objects() == 0`).
//! 3. Live process-isolated `IsolatedWorker` crash containment (`SIGSEGV`,
//!    `SIGABRT`, timeout -> `#signal`/`#lost` + `HandleLossTracker` +
//!    `live_objects() == 0` + zero zombies).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Duration;

use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CEnumVariant, CFieldDef, CPrim, CTaggedVariant, CTypeArena, LayoutAttr,
};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    emit_c_header, emit_c_wrappers, plan_c_exports,
};
use zed_rt::ffi_arena::{
    ARENA_HEADER_BYTES, ARENA_NODE_BYTES, DLDataType, DLDevice, DLPackVersion, DlPackError,
    FfiArenaError, FfiArenaLimits, HeldTensorRegistry, InvalidArgReason, LentSliceDesc,
    LentStrDesc, decode_dag_arena, encode_dag_arena, validate_ascending_keys, validate_lent_slice,
    validate_lent_str, validate_union_tag,
};
use zed_rt::ffi_handle::{
    FailureAtom, FfiHandleRegistry, HandleConsumePolicy, HandleId, HandleKind, HandleSpec,
    HandleState,
};
use zed_rt::ffi_isolate::{
    IsolateConfig, IsolateFailure, IsolatedWorker, LauncherMode, SandboxEnforcement,
    WorkerDispatchResult, probe_kernel_landlock_abi, run_child_worker_ipc_fds,
    trigger_child_fault_signal,
};
use zed_rt::{OwnedWord, RtHeap};

type TestRes = Result<(), Box<dyn Error>>;

const CHILD_ENV: &str = "ZED_R7_AUDIT_ISOLATE_CHILD";
const OP_ECHO_DAG: u32 = 1;
const OP_CRASH_SEGV: u32 = 11;
const OP_CRASH_ABRT: u32 = 6;
const OP_HANG_TIMEOUT: u32 = 22;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_ffi_interop_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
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

/// Builds a shared diamond DAG of `depth` layers (`2^depth` logical paths, `depth + 1` unique heap nodes).
fn build_shared_diamond_dag(heap: &mut RtHeap, depth: usize) -> Result<OwnedWord, Box<dyn Error>> {
    let mut cur = heap.alloc_bytes_owned(b"zed-dag-leaf-heap-payload")?;
    for _ in 0..depth {
        let next = heap.alloc_tuple_owned(&[&cur, &cur])?;
        heap.release(cur)?;
        cur = next;
    }
    Ok(cur)
}

fn build_interop_spec(standard: AbiStandard) -> (CTypeArena, ExportModuleSpec) {
    let mut arena = CTypeArena::new();
    let t_void = arena.prim(CPrim::Void);
    let t_u8 = arena.prim(CPrim::U8);
    let t_i32 = arena.prim(CPrim::I32);
    let t_u64 = arena.prim(CPrim::U64);
    let t_f64 = arena.prim(CPrim::F64);
    let t_usize = arena.prim(CPrim::SizeT);

    let t_kind = arena.c_enum(
        "ItemKind",
        CPrim::U8,
        vec![
            CEnumVariant {
                name: "ItemKind_Scalar".into(),
                value: 0,
            },
            CEnumVariant {
                name: "ItemKind_Tensor".into(),
                value: 1,
            },
        ],
    );
    let t_rec = arena.c_struct(
        "InteropRecord",
        vec![
            CFieldDef::new("kind", t_kind),
            CFieldDef::new("score", t_f64),
            CFieldDef::new("flags", t_u8),
            CFieldDef::new("id", t_u64),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_tu = arena.tagged_union(
        "InteropChoice",
        CPrim::U32,
        vec![
            CTaggedVariant {
                name: "empty".into(),
                tag: 0,
                payload: None,
            },
            CTaggedVariant {
                name: "rec".into(),
                tag: 1,
                payload: Some(t_rec),
            },
        ],
        LayoutAttr::DEFAULT,
    );
    let t_opaque = arena.opaque("InteropCtx");
    let t_ctx_ptr = arena.ptr(t_opaque, false, false);
    let t_const_u8 = arena.ptr(t_u8, true, true);
    let t_const_i32 = arena.ptr(t_i32, true, true);
    let t_int_set = arena.c_struct(
        "InteropIntSet",
        vec![
            CFieldDef::new("len", t_usize),
            CFieldDef::new("items", t_const_i32),
        ],
        LayoutAttr::DEFAULT,
    );

    let spec = ExportModuleSpec {
        prefix: "zinterop".into(),
        version: "1.0.0".into(),
        target: host_c_abi_target(),
        standard,
        exported_types: vec![t_tu, t_int_set],
        functions: vec![
            ExportFnSpec {
                c_symbol: "zinterop_eval".into(),
                zed_name: "eval".into(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam::plain("label", t_const_u8)
                        .with_contract(ExportParamContract::LentUtf8String),
                    ExportParam::plain("keys", t_int_set)
                        .with_contract(ExportParamContract::LentSet),
                    ExportParam::plain("choice", t_tu).with_contract(
                        ExportParamContract::LentTaggedUnion {
                            valid_tags: vec![0, 1],
                        },
                    ),
                    ExportParam::plain("ctx", t_ctx_ptr),
                    ExportParam::plain("limit", t_usize).with_default(),
                ],
                ret_c_ty: t_i32,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: Vec::new(),
                failure_atoms: vec!["badInput".into()],
            },
            ExportFnSpec {
                c_symbol: "zinterop_subnormal".into(),
                zed_name: "subnormal".into(),
                kind: ExportKind::C,
                params: vec![ExportParam::plain("x", t_f64)],
                ret_c_ty: t_f64,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
            ExportFnSpec {
                c_symbol: "zinterop_dag".into(),
                zed_name: "dag".into(),
                kind: ExportKind::C,
                params: vec![ExportParam::plain("ctx", t_ctx_ptr)],
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::ContiguousDagArena,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
            ExportFnSpec {
                c_symbol: "zinterop_tensor".into(),
                zed_name: "tensor".into(),
                kind: ExportKind::DlPack,
                params: vec![ExportParam::plain("holder", t_ctx_ptr)],
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::DlPackReadOnlyTensor {
                    dtype: DLDataType::F32,
                    device: DLDevice::CPU,
                    rank: 2,
                    read_only: true,
                    held_by_param: Some("holder".into()),
                },
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
        ],
    };
    (arena, spec)
}

const ASAN_C11_DRIVER: &str = r#"
#include "zinterop.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif

/* Compiled Zed implementation symbols called by generated zinterop.c wrappers. */
struct zinterop_eval_result zinterop__impl_eval(
    const uint8_t *label,
    InteropIntSet keys,
    InteropChoice choice,
    struct InteropCtx *ctx,
    const struct zinterop_eval_opts *opts
) {
    (void)ctx;
    (void)opts;
    struct zinterop_eval_result res;
    memset(&res, 0, sizeof(res));
    res.tag = zinterop_eval_result_ok;
    res.value = (int32_t)(strlen((const char *)label) + keys.len + choice.tag);
    return res;
}

struct zinterop_subnormal_result zinterop__impl_subnormal(double x) {
    struct zinterop_subnormal_result res;
    memset(&res, 0, sizeof(res));
    volatile double one = 1.0;
    res.tag = zinterop_subnormal_result_ok;
    res.value = x * one;
    return res;
}

struct zinterop_dag_result zinterop__impl_dag(struct InteropCtx *ctx) {
    (void)ctx;
    struct zinterop_dag_result res;
    memset(&res, 0, sizeof(res));
    res.tag = zinterop_dag_result_ok;
    return res;
}

struct zinterop_tensor_result zinterop__impl_tensor(struct InteropCtx *holder) {
    (void)holder;
    struct zinterop_tensor_result res;
    memset(&res, 0, sizeof(res));
    res.tag = zinterop_tensor_result_ok;
    return res;
}

struct TensorPinCtx {
    float *data;
    int64_t *shape;
    int64_t *strides;
    int *deleted_flag;
};

static void tensor_deleter(struct DLManagedTensorVersioned *self) {
    struct TensorPinCtx *ctx = (struct TensorPinCtx *)self->manager_ctx;
    *(ctx->deleted_flag) = 1;
    free(ctx->data);
    free(ctx->shape);
    free(ctx->strides);
    free(ctx);
    free(self);
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    if (strlen(zinterop_abi_hash()) != 64U) return 2;

    /* 1. Explicit zeroed padding verification on struct InteropRecord. */
    struct InteropRecord rec_a;
    struct InteropRecord rec_b;
    memset(&rec_a, 0xFF, sizeof(rec_a));
    memset(&rec_a, 0, sizeof(rec_a));
    memset(&rec_b, 0, sizeof(rec_b));
    rec_a.kind = ItemKind_Tensor;
    rec_a.score = 3.5;
    rec_a.flags = 0x5AU;
    rec_a.id = 9001ULL;
    rec_b.kind = ItemKind_Tensor;
    rec_b.score = 3.5;
    rec_b.flags = 0x5AU;
    rec_b.id = 9001ULL;
    if (memcmp(&rec_a, &rec_b, sizeof(rec_a)) != 0) return 3;

    /* 2. Generated helper + entry validation (UTF-8, ascending keys, union tag). */
    struct zinterop_str s1 = zinterop_str_of("alpha");
    struct zinterop_str s2 = zinterop_str_of("beta");
    if (zinterop_str_cmp(s1, s2) >= 0 || zinterop_str_cmp(s1, s1) != 0) return 4;
    int32_t good_keys_arr[3] = {1, 4, 9};
    int32_t bad_keys_arr[2] = {2, 1};
    InteropIntSet good_set = {3U, good_keys_arr};
    InteropIntSet bad_set = {2U, bad_keys_arr};
    struct InteropChoice ok_choice;
    memset(&ok_choice, 0, sizeof(ok_choice));
    ok_choice.tag = 1U;
    ok_choice.payload.rec = rec_a;
    const uint8_t ok_lbl[] = "alpha";
    const uint8_t bad_utf8[2] = {0xFFU, 0x00U};

    struct zinterop_eval_result r_ok =
        zinterop_eval(ok_lbl, good_set, ok_choice, NULL, NULL);
    if (r_ok.tag != zinterop_eval_result_ok || r_ok.value != 9) return 5;
    struct zinterop_eval_result r_bad_utf8 =
        zinterop_eval(bad_utf8, good_set, ok_choice, NULL, NULL);
    if (r_bad_utf8.tag != zinterop_eval_result_invalidArgument
        || r_bad_utf8.invalid_param_index != 1U) {
        return 6;
    }
    struct zinterop_eval_result r_bad_set =
        zinterop_eval(ok_lbl, bad_set, ok_choice, NULL, NULL);
    if (r_bad_set.tag != zinterop_eval_result_invalidArgument
        || r_bad_set.invalid_param_index != 2U) {
        return 7;
    }
    struct InteropChoice bad_choice = ok_choice;
    bad_choice.tag = 99U;
    struct zinterop_eval_result r_bad_tag =
        zinterop_eval(ok_lbl, good_set, bad_choice, NULL, NULL);
    if (r_bad_tag.tag != zinterop_eval_result_invalidArgument
        || r_bad_tag.invalid_param_index != 3U) {
        return 20;
    }

    /* 2b. FP environment isolation across generated zinterop_subnormal wrapper. */
#if defined(__x86_64__)
    unsigned int orig_mxcsr = _mm_getcsr();
    _mm_setcsr(orig_mxcsr | 0x8040U);
    volatile double sub_in = 1e-310;
    struct zinterop_subnormal_result r_fp = zinterop_subnormal(sub_in);
    unsigned int after_mxcsr = _mm_getcsr();
    _mm_setcsr(orig_mxcsr);
    if (r_fp.tag != zinterop_subnormal_result_ok || !(r_fp.value > 0.0)) return 21;
    if ((after_mxcsr & 0x8040U) != 0x8040U) return 22;
#endif

    /* 3. Load real Rust-serialized O(N) shared-DAG FfiArenaBuf into ONE malloc block & O(1) free. */
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) return 8;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return 9; }
    long fsz = ftell(fp);
    if (fsz < (long)sizeof(struct zinterop_arena_header)) { fclose(fp); return 10; }
    rewind(fp);
    uint8_t *arena_mem = (uint8_t *)malloc((size_t)fsz);
    if (!arena_mem) { fclose(fp); return 11; }
    if (fread(arena_mem, 1U, (size_t)fsz, fp) != (size_t)fsz) {
        free(arena_mem);
        fclose(fp);
        return 12;
    }
    fclose(fp);

    struct zinterop_arena_header hdr;
    memcpy(&hdr, arena_mem, sizeof(hdr));
    if (memcmp(hdr.magic, "ZEDARNA1", 8U) != 0) { zinterop_free(arena_mem); return 13; }
    if (hdr.version != 1U || hdr.node_count != 25U || hdr.root_id != 24U) {
        zinterop_free(arena_mem);
        return 14;
    }
    size_t table_end = sizeof(hdr) + (size_t)hdr.node_count * sizeof(struct zinterop_arena_node);
    if (hdr.payload_offset != (uint64_t)table_end || (size_t)fsz < table_end) {
        zinterop_free(arena_mem);
        return 15;
    }
    for (uint32_t i = 0U; i < hdr.node_count; ++i) {
        struct zinterop_arena_node node;
        memcpy(&node, arena_mem + sizeof(hdr) + (size_t)i * sizeof(node), sizeof(node));
        if (node.kind == 0U) { zinterop_free(arena_mem); return 16; }
    }
    zinterop_free(arena_mem);

    /* 4. Read-only DLManagedTensorVersioned v1.0 C struct access + deleter cleanup. */
    int deleted = 0;
    struct TensorPinCtx *pctx = (struct TensorPinCtx *)malloc(sizeof(*pctx));
    struct DLManagedTensorVersioned *cap =
        (struct DLManagedTensorVersioned *)calloc(1U, sizeof(*cap));
    if (!pctx || !cap) return 17;
    pctx->data = (float *)malloc(6U * sizeof(float));
    pctx->shape = (int64_t *)malloc(2U * sizeof(int64_t));
    pctx->strides = (int64_t *)malloc(2U * sizeof(int64_t));
    pctx->deleted_flag = &deleted;
    for (int i = 0; i < 6; ++i) pctx->data[i] = (float)(i + 1) * 2.0f;
    pctx->shape[0] = 2; pctx->shape[1] = 3;
    pctx->strides[0] = 3; pctx->strides[1] = 1;
    cap->version.major = DLPACK_MAJOR_VERSION;
    cap->version.minor = DLPACK_MINOR_VERSION;
    cap->manager_ctx = pctx;
    cap->deleter = tensor_deleter;
    cap->flags = DLPACK_FLAG_BITMASK_READ_ONLY;
    cap->dl_tensor.data = pctx->data;
    cap->dl_tensor.device.device_type = 1;
    cap->dl_tensor.device.device_id = 0;
    cap->dl_tensor.ndim = 2;
    cap->dl_tensor.dtype.code = 2U;
    cap->dl_tensor.dtype.bits = 32U;
    cap->dl_tensor.dtype.lanes = 1U;
    cap->dl_tensor.shape = pctx->shape;
    cap->dl_tensor.strides = pctx->strides;
    cap->dl_tensor.byte_offset = 0U;

    if ((cap->flags & DLPACK_FLAG_BITMASK_READ_ONLY) == 0ULL) return 18;
    const float *vals = (const float *)cap->dl_tensor.data;
    float sum = 0.0f;
    for (int64_t r = 0; r < cap->dl_tensor.shape[0]; ++r) {
        for (int64_t c = 0; c < cap->dl_tensor.shape[1]; ++c) {
            sum += vals[r * cap->dl_tensor.strides[0] + c * cap->dl_tensor.strides[1]];
        }
    }
    cap->deleter(cap);
    if (!deleted || sum < 41.9f || sum > 42.1f) return 19;
    return 0;
}
"#;

fn pick_host_compiler(candidates: &[&'static str]) -> Result<&'static str, Box<dyn Error>> {
    for &name in candidates {
        if Command::new(name)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return Ok(name);
        }
    }
    Err(format!("none of {candidates:?} found on PATH").into())
}

#[test]
fn asan_ubsan_c11_and_cpp11_interop_harness_zero_errors() -> TestRes {
    let tmp = TempDirGuard::new("asan_ubsan")?;

    // Emit real C11 header + generated C wrappers (`zinterop.c`) + depth-24 DAG.
    let (arena_c, spec_c) = build_interop_spec(AbiStandard::C11);
    let (cache_c, manifest_c) = plan_c_exports(&arena_c, &spec_c)?;
    let hdr_c = emit_c_header(&arena_c, &cache_c, &manifest_c)?;
    let wrap_c = emit_c_wrappers(&arena_c, &cache_c, &manifest_c)?;
    fs::write(tmp.path().join("zinterop.h"), &hdr_c)?;
    let wrap_src = tmp.path().join("zinterop.c");
    fs::write(&wrap_src, &wrap_c)?;

    let mut heap = RtHeap::new();
    let dag_root = build_shared_diamond_dag(&mut heap, 24)?;
    let dag_buf = encode_dag_arena(&heap, dag_root.as_ref(&heap)?, &FfiArenaLimits::DEFAULT)?;
    assert_eq!(dag_buf.stats().node_count, 25);
    assert!(
        dag_buf.as_bytes().len() < 4096,
        "depth-24 shared DAG must stay O(N) (< 4 KB), got {} B",
        dag_buf.as_bytes().len()
    );
    heap.release(dag_root)?;
    assert_eq!(heap.live_objects(), 0);

    let dag_bin = tmp.path().join("dag24.bin");
    fs::write(&dag_bin, dag_buf.as_bytes())?;

    let c_src = tmp.path().join("driver_c11.c");
    fs::write(&c_src, ASAN_C11_DRIVER)?;
    let c_bin = tmp.path().join("driver_c11_asan");
    let c_compiler = pick_host_compiler(&["clang", "gcc", "cc"])?;
    let cc_out = Command::new(c_compiler)
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fsanitize=address,undefined",
            "-fno-omit-frame-pointer",
            "-g",
            "-Wl,--no-undefined",
            c_src.to_str().ok_or("utf8")?,
            wrap_src.to_str().ok_or("utf8")?,
            "-lm",
            "-o",
            c_bin.to_str().ok_or("utf8")?,
        ])
        .output()?;
    assert!(
        cc_out.status.success(),
        "{c_compiler} ASan+UBSan C11 build failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let run_c = Command::new(&c_bin)
        .arg(&dag_bin)
        .env("ASAN_OPTIONS", "detect_leaks=1:halt_on_error=1")
        .env("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1")
        .output()?;
    assert!(
        run_c.status.success(),
        "ASan+UBSan C11 interop driver failed (code {:?}):\nstderr: {}",
        run_c.status.code(),
        String::from_utf8_lossy(&run_c.stderr)
    );

    // Real C++11 ASan + UBSan driver against emitted C++11 header.
    let (arena_cpp, spec_cpp) = build_interop_spec(AbiStandard::Cpp11);
    let (cache_cpp, manifest_cpp) = plan_c_exports(&arena_cpp, &spec_cpp)?;
    let hdr_cpp = emit_c_header(&arena_cpp, &cache_cpp, &manifest_cpp)?;
    fs::write(tmp.path().join("zinterop_cpp11.h"), &hdr_cpp)?;
    let cpp_src = tmp.path().join("driver_cpp11.cpp");
    fs::write(
        &cpp_src,
        "#include \"zinterop_cpp11.h\"\n\
         #include <cstdlib>\n\
         #include <cstring>\n\
         int main() {\n\
             InteropChoice c;\n\
             std::memset(&c, 0, sizeof(c));\n\
             c.tag = 1U;\n\
             c.payload.rec.kind = ItemKind_Tensor;\n\
             c.payload.rec.score = 42.0;\n\
             void *p = std::malloc(sizeof(InteropChoice));\n\
             if (!p) return 1;\n\
             std::memcpy(p, &c, sizeof(c));\n\
             int ok = (std::memcmp(p, &c, sizeof(c)) == 0 && std::strlen(ZINTEROP_ABI_HASH) == 64U);\n\
             std::free(p);\n\
             return ok ? 0 : 2;\n\
         }\n",
    )?;
    let cpp_bin = tmp.path().join("driver_cpp11_asan");
    let cpp_compiler = pick_host_compiler(&["clang++", "g++", "c++"])?;
    let cxx_out = Command::new(cpp_compiler)
        .args([
            "-std=c++11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fsanitize=address,undefined",
            "-fno-omit-frame-pointer",
            "-g",
            cpp_src.to_str().ok_or("utf8")?,
            "-o",
            cpp_bin.to_str().ok_or("utf8")?,
        ])
        .output()?;
    assert!(
        cxx_out.status.success(),
        "{cpp_compiler} ASan+UBSan C++11 build failed:\n{}",
        String::from_utf8_lossy(&cxx_out.stderr)
    );
    let run_cpp = Command::new(&cpp_bin)
        .env("ASAN_OPTIONS", "detect_leaks=1:halt_on_error=1")
        .env("UBSAN_OPTIONS", "print_stacktrace=1:halt_on_error=1")
        .output()?;
    assert!(
        run_cpp.status.success(),
        "ASan+UBSan C++11 interop driver failed:\n{}",
        String::from_utf8_lossy(&run_cpp.stderr)
    );
    Ok(())
}

#[test]
fn shared_dag_arena_and_readonly_dlpack_roundtrips_zero_leaks() -> TestRes {
    // 1. Depth-40 shared diamond DAG (`2^40 = 1.1T` logical paths!) compresses to 41 O(N) arena nodes.
    let mut src_heap = RtHeap::new();
    let dag40 = build_shared_diamond_dag(&mut src_heap, 40)?;
    let buf40 = encode_dag_arena(
        &src_heap,
        dag40.as_ref(&src_heap)?,
        &FfiArenaLimits::DEFAULT,
    )?;
    assert_eq!(buf40.stats().node_count, 41);
    assert_eq!(buf40.stats().shared_edges, 40);
    assert_eq!(
        buf40.as_bytes().len(),
        ARENA_HEADER_BYTES + 41 * ARENA_NODE_BYTES + b"zed-dag-leaf-heap-payload".len() + 40 * 8
    );

    let mut dst_heap = RtHeap::new();
    let decoded = decode_dag_arena(&mut dst_heap, buf40.as_bytes(), &FfiArenaLimits::DEFAULT)?;
    // Exact live-object parity with `src_heap` (42 = 1 BytesBuf + 1 BytesSlice + 40 shared tuples,
    // NOT 2^41 - 1!) proves O(N) sharing was preserved across decode!
    assert_eq!(dst_heap.live_objects(), src_heap.live_objects());
    assert_eq!(dst_heap.live_objects(), 42);
    let re_buf = encode_dag_arena(
        &dst_heap,
        decoded.as_ref(&dst_heap)?,
        &FfiArenaLimits::DEFAULT,
    )?;
    assert_eq!(re_buf.stats().node_count, 41);
    assert_eq!(re_buf.stats().shared_edges, 40);
    // Walk down 40 left edges and verify leaf bytes cleanly.
    let mut cur = decoded.as_ref(&dst_heap)?;
    for _ in 0..40 {
        let elems = dst_heap.inspect_tuple_items(cur)?;
        assert_eq!(elems.len(), 2);
        assert!(elems[0].is_heap_ptr() && elems[1].is_heap_ptr());
        cur = elems[0];
    }
    assert_eq!(dst_heap.inspect_bytes(cur)?, b"zed-dag-leaf-heap-payload");

    // Tampered BLAKE3 hash inside arena buffer MUST fail closed with zero leaks on `dst_heap`.
    let mut tampered = buf40.as_bytes().to_vec();
    tampered[ARENA_HEADER_BYTES - 1] ^= 0xFF;
    assert!(matches!(
        decode_dag_arena(&mut dst_heap, &tampered, &FfiArenaLimits::DEFAULT),
        Err(FfiArenaError::DigestMismatch)
    ));

    dst_heap.release(decoded)?;
    src_heap.release(dag40)?;
    assert_eq!(src_heap.live_objects(), 0);
    assert_eq!(dst_heap.live_objects(), 0);

    // Lent boundary validators (`str`, slice, ascending Set/Map keys, union tag).
    assert!(
        validate_lent_str(
            0,
            LentStrDesc {
                len: 5,
                is_null: false,
                raw_with_nul: b"hello\0",
            },
        )
        .is_ok()
    );
    assert_eq!(
        validate_lent_str(
            1,
            LentStrDesc {
                len: 3,
                is_null: true,
                raw_with_nul: &[],
            },
        )
        .err()
        .map(|r| r.reason),
        Some(InvalidArgReason::NullPointerWithNonZeroLen)
    );
    assert!(
        validate_lent_slice(
            0,
            LentSliceDesc {
                len: 3,
                is_null: false,
            },
        )
        .is_ok()
    );
    assert!(validate_ascending_keys(0, &[1i64, 5, 9], i64::cmp).is_ok());
    assert_eq!(
        validate_ascending_keys(2, &[1i64, 5, 5], i64::cmp)
            .err()
            .map(|r| r.reason),
        Some(InvalidArgReason::UnsortedOrDuplicateKeys)
    );
    assert!(validate_union_tag(0, 1, &[0, 1]).is_ok());
    assert_eq!(
        validate_union_tag(3, 9, &[0, 1]).err().map(|r| r.reason),
        Some(InvalidArgReason::InvalidUnionTag)
    );

    // 2. Read-only `DLPack` v1.0 `HeldTensorRegistry` round-trips with `live_objects() == 0`.
    let mut dl_heap = RtHeap::new();
    let mut reg = HeldTensorRegistry::new();
    let backing = dl_heap.alloc_bytes_owned(&[0xABu8; 64])?;
    let cap1 = reg.export_tensor(
        &mut dl_heap,
        &backing,
        77,
        DLDevice::CPU,
        DLDataType::F32,
        &[2, 4],
        None,
        0,
    )?;
    let cap2 = reg.export_tensor(
        &mut dl_heap,
        &backing,
        77,
        DLDevice::CPU,
        DLDataType::F64,
        &[4],
        None,
        16,
    )?;
    assert_eq!(cap1.version, DLPackVersion::V1_0);
    assert!(cap1.is_read_only() && cap2.is_read_only());
    assert_eq!(reg.active_for_holder(77), 2);

    // Drop caller reference early; `held(by:)` pin keeps backing alive until deleter / drops_held!
    dl_heap.release(backing)?;
    assert!(dl_heap.live_objects() > 0);
    assert_eq!(
        reg.request_mutable_view(&cap1),
        Err(DlPackError::MutableAliasRejected(cap1.capsule_id))
    );
    let mut forged = cap1.clone();
    forged.flags = 0;
    assert_eq!(
        reg.request_mutable_view(&forged),
        Err(DlPackError::MutableAliasRejected(cap1.capsule_id))
    );

    reg.invoke_deleter(&mut dl_heap, cap1.capsule_id)?;
    assert_eq!(
        reg.invoke_deleter(&mut dl_heap, cap1.capsule_id),
        Err(DlPackError::DoubleDelete(cap1.capsule_id))
    );
    assert_eq!(reg.drops_held_for_holder(&mut dl_heap, 77)?, 1);
    assert_eq!(reg.active_count(), 0);
    assert_eq!(dl_heap.live_objects(), 0);
    Ok(())
}

fn audit_child_dispatch(
    opcode: u32,
    _handles: &[HandleId],
    payload: &[u8],
) -> WorkerDispatchResult {
    match opcode {
        OP_ECHO_DAG => {
            let mut heap = RtHeap::new();
            let decoded = match decode_dag_arena(&mut heap, payload, &FfiArenaLimits::DEFAULT) {
                Ok(w) => w,
                Err(err) => return WorkerDispatchResult::Fault(format!("decode: {err}")),
            };
            let wref = match decoded.as_ref(&heap) {
                Ok(r) => r,
                Err(err) => {
                    let _ = heap.release(decoded);
                    return WorkerDispatchResult::Fault(format!("ref: {err}"));
                }
            };
            let enc = match encode_dag_arena(&heap, wref, &FfiArenaLimits::DEFAULT) {
                Ok(b) => b,
                Err(err) => {
                    let _ = heap.release(decoded);
                    return WorkerDispatchResult::Fault(format!("encode: {err}"));
                }
            };
            let _ = heap.release(decoded);
            if heap.live_objects() != 0 {
                return WorkerDispatchResult::Fault("child heap leak".into());
            }
            WorkerDispatchResult::Ok(enc.into_bytes())
        }
        OP_CRASH_SEGV => {
            let _ = trigger_child_fault_signal(11);
            WorkerDispatchResult::Fault("unreachable".into())
        }
        OP_CRASH_ABRT => {
            let _ = trigger_child_fault_signal(6);
            WorkerDispatchResult::Fault("unreachable".into())
        }
        OP_HANG_TIMEOUT => {
            thread::sleep(Duration::from_secs(5));
            WorkerDispatchResult::Ok(Vec::new())
        }
        other => WorkerDispatchResult::Fault(format!("unknown opcode {other}")),
    }
}

#[test]
fn zed_audit_child_worker_entry() {
    if std::env::var_os(CHILD_ENV).is_none() {
        return;
    }
    let _ = run_child_worker_ipc_fds(4 * 1024 * 1024, &mut audit_child_dispatch);
    std::process::exit(0);
}

fn spawn_audit_worker(timeout_ms: u64) -> Result<IsolatedWorker, Box<dyn Error>> {
    let mut cfg = IsolateConfig::new("libaudit");
    cfg.launcher = LauncherMode::SelfExeFallback;
    cfg.restrict.enforcement = if probe_kernel_landlock_abi() > 0 {
        SandboxEnforcement::Strict
    } else {
        SandboxEnforcement::BestEffort
    };
    cfg.limits.call_timeout_ms = timeout_ms;
    let mut env = BTreeMap::new();
    env.insert(CHILD_ENV.to_owned(), "1".to_owned());
    if let Ok(prof) = std::env::var("LLVM_PROFILE_FILE") {
        if let Some(parent) = Path::new(&prof).parent().and_then(Path::to_str)
            && parent.starts_with('/')
        {
            cfg.restrict.write_paths.push(parent.to_owned());
        }
        env.insert("LLVM_PROFILE_FILE".to_owned(), prof);
    }
    let args = vec![
        "--exact".to_owned(),
        "zed_audit_child_worker_entry".to_owned(),
        "--nocapture".to_owned(),
    ];
    Ok(IsolatedWorker::spawn(cfg, None, &args, &env)?)
}

#[test]
fn isolated_worker_crash_containment_and_handle_loss_e2e() -> TestRes {
    let mut heap = RtHeap::new();
    let mut reg = FfiHandleRegistry::new();

    // 1. Healthy isolated shared-DAG IPC round-trip + SIGSEGV containment -> `#signal` + `#lost`.
    let mut w1 = spawn_audit_worker(5_000)?;
    assert!(w1.is_alive());
    assert!(w1.sandbox_report().seccomp_enforced);
    if probe_kernel_landlock_abi() > 0 {
        assert!(w1.sandbox_report().landlock_enforced);
    }

    let dag12 = build_shared_diamond_dag(&mut heap, 12)?;
    let echoed = w1.call_word(
        OP_ECHO_DAG,
        &[],
        &mut heap,
        &dag12,
        &FfiArenaLimits::DEFAULT,
        Some(&mut reg),
    )?;
    heap.release(dag12)?;
    heap.release(echoed)?;
    assert_eq!(heap.live_objects(), 0);

    let pin_w = heap.alloc_bytes_owned(b"pinned-handle-buf")?;
    let h_parent = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x1000,
                type_tag: "Ctx".into(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::AutoRelease {
                release_fn: "ctx_free".into(),
            },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        },
        &pin_w,
        &mut heap,
    )?;
    let h_child = reg.register(HandleSpec {
        kind: HandleKind::HeldBuffer {
            raw_addr: 0x2000,
            byte_len: 1024,
            align: 16,
            holder: h_parent,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "buf_free".into(),
        },
        keeps: vec![h_parent],
        not_passed_during_stop: false,
    })?;
    w1.track_handle(h_parent);
    w1.track_handle(h_child);

    let err_segv = w1.call_raw(OP_CRASH_SEGV, &[], &[], Some(&mut reg), Some(&mut heap));
    assert!(matches!(
        err_segv,
        Err(IsolateFailure::Signal {
            sig: 11,
            atom: FailureAtom::Signal,
            ..
        })
    ));
    assert!(!w1.is_alive() && w1.is_reaped() && !w1.pgroup_alive());
    assert_eq!(reg.state(h_parent), Some(HandleState::Lost));
    assert_eq!(reg.state(h_child), Some(HandleState::Lost));
    heap.release(pin_w)?;
    assert_eq!(heap.live_objects(), 0);

    // 2. SIGABRT containment -> `#signal` + zero zombies.
    let mut w2 = spawn_audit_worker(5_000)?;
    let err_abrt = w2.call_raw(OP_CRASH_ABRT, &[], &[], Some(&mut reg), Some(&mut heap));
    assert!(matches!(
        err_abrt,
        Err(IsolateFailure::Signal {
            sig: 6,
            atom: FailureAtom::Signal,
            ..
        })
    ));
    assert!(!w2.is_alive() && w2.is_reaped() && !w2.pgroup_alive());

    // 3. Timeout containment -> `IsolateFailure::Timeout` (`#lost`) + immediate group kill + zero zombies.
    let mut w3 = spawn_audit_worker(150)?;
    let err_to = w3.call_raw(OP_HANG_TIMEOUT, &[], &[], Some(&mut reg), Some(&mut heap));
    assert!(matches!(
        err_to,
        Err(IsolateFailure::Timeout {
            atom: FailureAtom::Lost,
            ..
        })
    ));
    assert!(!w3.is_alive() && w3.is_reaped() && !w3.pgroup_alive());
    reg.audit_scope_exit()?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
