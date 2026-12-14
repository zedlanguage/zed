//! Per-execution [`RtContext`] FFI runtime state, cached direct/isolated libraries,
//! and `--zed-isolate-worker` child RPC server (`R7-03a`, `design/05-06 §§3-7`).

#![forbid(unsafe_code)]

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use crate::ffi_handle::{
    ConsumeMode, FfiHandleRegistry, FinalizerReturnMapping, HandleConsumePolicy, HandleId,
    HandleKind, HandleSpec,
};
use crate::ffi_isolate::{
    IsolateFailure, IsolatedWorker, MAX_ISOLATE_PAYLOAD_BYTES, WorkerDispatchResult,
    run_child_worker_ipc_fds,
};
use crate::ffi_runtime_audit::build_worker_isolate_config;
use crate::ffi_runtime_desc::{
    DecodedFfiDesc, check_ffi_ret_refinement, decode_ffi_desc, logical_library_token,
};
use crate::ffi_runtime_dl::{DynLibHandle, invoke_c_release_ptr, invoke_c_symbol_isolated_fp};
use crate::port_types::ResourceConsumeContract;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom, tag};

/// CLI sentinel argument for spawning an isolated `@foreign` worker process.
pub const ZED_ISOLATE_WORKER_ARG: &str = "--zed-isolate-worker";

struct TrackedHandleMeta {
    id: HandleId,
    library: String,
    release_symbol: Option<String>,
    must_consume: bool,
}

/// Per-[`RtContext`] FFI state owning handles, direct libs, and isolated workers.
pub struct FfiRuntimeState {
    /// Generational FFI handle registry (`design/05-06 §§3-5`).
    pub handles: FfiHandleRegistry,
    ptr_handles: BTreeMap<u64, TrackedHandleMeta>,
    dl_libs: BTreeMap<String, DynLibHandle>,
    workers: BTreeMap<String, IsolatedWorker>,
    allowed_libs: Option<BTreeSet<String>>,
}

impl Default for FfiRuntimeState {
    fn default() -> Self {
        Self::new()
    }
}

impl FfiRuntimeState {
    /// Creates empty FFI runtime state with zero allocations until first FFI call.
    #[must_use]
    pub fn new() -> Self {
        Self {
            handles: FfiHandleRegistry::new(),
            ptr_handles: BTreeMap::new(),
            dl_libs: BTreeMap::new(),
            workers: BTreeMap::new(),
            allowed_libs: None,
        }
    }

    /// Restricts runtime `@foreign` loading to the specified libraries/tokens.
    pub fn set_allowed_libs(&mut self, libs: impl IntoIterator<Item = String>) {
        self.allowed_libs = Some(libs.into_iter().collect());
    }

    /// Denies all runtime `@foreign` library loads in this [`RtContext`].
    pub fn deny_all_ffi(&mut self) {
        self.allowed_libs = Some(BTreeSet::new());
    }

    /// Returns `true` when `library` is permitted by this runtime's FFI grant policy.
    #[must_use]
    pub fn is_library_allowed(&self, library: &str) -> bool {
        let Some(ref allowed) = self.allowed_libs else {
            return true;
        };
        allowed.contains(library) || allowed.contains(&logical_library_token(library))
    }

    /// Count of live registered foreign handles.
    #[must_use]
    pub const fn live_handle_count(&self) -> usize {
        self.handles.live_count()
    }

    fn ensure_lib(&mut self, library: &str) -> Option<&DynLibHandle> {
        if !self.is_library_allowed(library) {
            return None;
        }
        if !self.dl_libs.contains_key(library) {
            let loaded = DynLibHandle::open_checked(library, true)?;
            self.dl_libs.insert(library.to_owned(), loaded);
        }
        self.dl_libs.get(library)
    }

    fn ensure_worker(&mut self, library: &str) -> Result<&mut IsolatedWorker, IsolateFailure> {
        if !self.is_library_allowed(library) {
            let atom = crate::ffi_handle::FailureAtom::Lost;
            return Err(IsolateFailure::Lost {
                reason: "FFI library denied".to_owned(),
                atom,
            });
        }
        match self.workers.entry(library.to_owned()) {
            Entry::Occupied(entry) => Ok(entry.into_mut()),
            Entry::Vacant(vacant) => {
                let cfg = build_worker_isolate_config(library, ZED_ISOLATE_WORKER_ARG);
                let child_env = BTreeMap::new();
                let worker = IsolatedWorker::spawn(cfg, None, &[], &child_env)?;
                Ok(vacant.insert(worker))
            }
        }
    }
}

impl Drop for FfiRuntimeState {
    fn drop(&mut self) {
        let remaining = std::mem::take(&mut self.ptr_handles);
        let mut by_id: BTreeMap<HandleId, (u64, String, Option<String>)> = BTreeMap::new();
        for (raw_ptr, meta) in remaining {
            by_id.insert(meta.id, (raw_ptr, meta.library, meta.release_symbol));
        }
        if self.handles.live_count() > 0 {
            let dl_libs = &mut self.dl_libs;
            let _ = self.handles.stop_release_all(None, |hid, _kind, _policy| {
                if let Some((raw_ptr, lib, Some(rel_sym))) = by_id.get(&hid)
                    && let Some(handle) = dl_libs.get(lib)
                    && let Some(sym_ptr) = handle.symbol(rel_sym)
                {
                    invoke_c_release_ptr(sym_ptr, *raw_ptr);
                }
                0
            });
        }
        for (_, mut worker) in std::mem::take(&mut self.workers) {
            let _ = worker.shutdown();
        }
        self.dl_libs.clear();
    }
}

/// Executes a direct `@foreign("lib", "sym")` call inside `rt` with handle
/// validation/registration and IEEE 754 FP isolation.
pub(crate) fn execute_ffi_call_direct(
    rt: &mut RtContext,
    desc_bytes: &[u8],
    args: &[Word],
) -> Word {
    let Some(desc) = decode_ffi_desc(desc_bytes) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let lost = lost_word(&desc);
    let Some(raw_args) = marshal_words_to_raw(rt, &desc, args) else {
        return lost;
    };
    let sym_ptr = {
        let ffi = rt.ffi_mut();
        if !validate_and_consume_handle_params(ffi, &desc, &raw_args) {
            return lost;
        }
        match ffi
            .ensure_lib(&desc.library)
            .and_then(|h| h.symbol(&desc.symbol))
        {
            Some(p) => p,
            None => return lost,
        }
    };
    let Some(ret_bits) =
        invoke_c_symbol_isolated_fp(sym_ptr, &desc.param_prims, &raw_args, desc.ret_prim)
    else {
        return lost;
    };
    marshal_raw_to_word(rt, &desc, ret_bits)
}

/// Executes an `@foreign("lib", "sym", isolate: true)` call inside a sandboxed
/// child process, mapping `SIGSEGV`/`SIGABRT`/`_exit`/hangs to `#signal`,
/// `#exit`, or `#lost` without crashing the host and with zero zombies.
pub(crate) fn execute_ffi_call_isolated(
    rt: &mut RtContext,
    desc_bytes: &[u8],
    args: &[Word],
) -> Word {
    let Some(desc) = decode_ffi_desc(desc_bytes) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let lost = lost_word(&desc);
    let Some(raw_args) = marshal_words_to_raw(rt, &desc, args) else {
        return lost;
    };
    let mut req = Vec::with_capacity(4 + desc_bytes.len() + raw_args.len() * 8);
    let Ok(dlen) = u32::try_from(desc_bytes.len()) else {
        return lost;
    };
    req.extend_from_slice(&dlen.to_le_bytes());
    req.extend_from_slice(desc_bytes);
    for &a in &raw_args {
        req.extend_from_slice(&a.to_le_bytes());
    }

    let call_res = {
        let ffi = rt.ffi_mut();
        match ffi.ensure_worker(&desc.library) {
            Ok(worker) => worker.call_raw(1, &[], &req, None, None),
            Err(err) => Err(err),
        }
    };
    match call_res {
        Ok(reply) if reply.len() == 8 => {
            let Ok(arr) = reply[..8].try_into() else {
                return lost;
            };
            marshal_raw_to_word(rt, &desc, u64::from_le_bytes(arr))
        }
        Ok(_) => {
            rt.ffi_mut().workers.remove(&desc.library);
            lost
        }
        Err(err) => {
            if let Some(mut dead) = rt.ffi_mut().workers.remove(&desc.library) {
                let _ = dead.shutdown();
            }
            map_isolate_failure_to_word(&desc, &err)
        }
    }
}

/// Entrypoint invoked by an AOT executable or `zedc` when `argv[1] == "--zed-isolate-worker"`.
/// Enforces the parent sandbox and serves framed `@foreign` C calls until `Shutdown` or EOF.
pub fn run_ffi_isolate_child_worker() -> i32 {
    use std::os::unix::fs::FileTypeExt as _;
    let is_ipc_fd = |p: &str| {
        std::fs::metadata(p).is_ok_and(|m| m.file_type().is_fifo() || m.file_type().is_socket())
    };
    if std::fs::symlink_metadata("/proc/self/fd").is_ok()
        && !(is_ipc_fd("/proc/self/fd/3") && is_ipc_fd("/proc/self/fd/4"))
    {
        return 1;
    }
    let mut libs: BTreeMap<String, DynLibHandle> = BTreeMap::new();
    let res = run_child_worker_ipc_fds(MAX_ISOLATE_PAYLOAD_BYTES, |_opcode, _handles, payload| {
        dispatch_child_ffi_request(&mut libs, payload)
    });
    i32::from(res.is_err())
}

/// Dispatches framed child-worker FFI payloads over a shared library cache.
#[doc(hidden)]
pub fn dispatch_ffi_isolate_payload(payload: &[u8]) -> WorkerDispatchResult {
    let mut libs = BTreeMap::new();
    dispatch_child_ffi_request(&mut libs, payload)
}

/// Dispatches multiple child-worker FFI payloads reusing one `dlopen` cache.
#[doc(hidden)]
pub fn dispatch_ffi_isolate_batch(payloads: &[&[u8]]) -> Vec<WorkerDispatchResult> {
    let mut libs = BTreeMap::new();
    payloads
        .iter()
        .map(|p| dispatch_child_ffi_request(&mut libs, p))
        .collect()
}

fn dispatch_child_ffi_request(
    libs: &mut BTreeMap<String, DynLibHandle>,
    payload: &[u8],
) -> WorkerDispatchResult {
    if payload.len() < 4 {
        return WorkerDispatchResult::Fault("truncated FFI isolate request".to_owned());
    }
    let dlen = u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize;
    if payload.len() < 4 + dlen {
        return WorkerDispatchResult::Fault("invalid FFI descriptor length".to_owned());
    }
    let desc_bytes = &payload[4..4 + dlen];
    let Some(desc) = decode_ffi_desc(desc_bytes) else {
        return WorkerDispatchResult::Fault("malformed ZFFI descriptor".to_owned());
    };
    let arg_bytes = &payload[4 + dlen..];
    if arg_bytes.len() != desc.param_prims.len() * 8 {
        return WorkerDispatchResult::Fault("FFI argument count mismatch".to_owned());
    }
    let mut raw_args = Vec::with_capacity(desc.param_prims.len());
    for chunk in arg_bytes.as_chunks::<8>().0 {
        raw_args.push(u64::from_le_bytes(*chunk));
    }
    let lib_handle = match libs.entry(desc.library.clone()) {
        Entry::Occupied(e) => e.into_mut(),
        Entry::Vacant(v) => {
            let Some(h) = DynLibHandle::open_checked(&desc.library, false) else {
                return WorkerDispatchResult::Fault(format!(
                    "dlopen failed for `{}`",
                    desc.library
                ));
            };
            v.insert(h)
        }
    };
    let Some(sym_ptr) = lib_handle.symbol(&desc.symbol) else {
        return WorkerDispatchResult::Fault(format!(
            "dlsym failed for `{}` in `{}`",
            desc.symbol, desc.library
        ));
    };
    let Some(ret_bits) =
        invoke_c_symbol_isolated_fp(sym_ptr, &desc.param_prims, &raw_args, desc.ret_prim)
    else {
        return WorkerDispatchResult::Fault("FFI arity/register overflow".to_owned());
    };
    WorkerDispatchResult::Ok(ret_bits.to_le_bytes().to_vec())
}

fn marshal_u64_word(rt: &RtContext, w: Word) -> Option<u64> {
    if w.tag == tag::INT {
        u64::try_from(w.as_int()?).ok()
    } else if w.tag == tag::HEAP_PTR {
        let (sign, limbs) = rt.heap.bigint_parts_inner(w).ok()?;
        match (sign, limbs) {
            (0, _) => Some(0),
            (1, [lo]) => Some(*lo),
            _ => None,
        }
    } else {
        None
    }
}

fn marshal_words_to_raw(rt: &RtContext, desc: &DecodedFfiDesc, args: &[Word]) -> Option<Vec<u64>> {
    if desc.param_prims.len() != args.len() {
        return None;
    }
    let mut out = Vec::with_capacity(args.len());
    for (&prim, &w) in desc.param_prims.iter().zip(args.iter()) {
        let raw = match prim {
            1 => u64::from(w.payload != 0),
            2 => i64::from(w.payload as i8) as u64,
            3 => u64::from(w.payload as u8),
            4 => i64::from(w.payload as i16) as u64,
            5 => u64::from(w.payload as u16),
            6 => i64::from(w.payload as i32) as u64,
            7 => u64::from(w.payload as u32),
            9 | 11 => marshal_u64_word(rt, w)?,
            15 | 17
                if w.tag == tag::ATOM
                    && desc.none_atom != u32::MAX
                    && w.payload == u64::from(desc.none_atom) =>
            {
                0u64
            }
            _ => w.payload,
        };
        out.push(raw);
    }
    Some(out)
}

fn validate_and_consume_handle_params(
    ffi: &mut FfiRuntimeState,
    desc: &DecodedFfiDesc,
    raw_args: &[u64],
) -> bool {
    for (idx, (&prim, &raw)) in desc.param_prims.iter().zip(raw_args.iter()).enumerate() {
        let is_handle = matches!(prim, 16 | 17);
        let consumes = desc.param_consumes.get(idx).copied().unwrap_or(false);
        if !is_handle && !consumes {
            continue;
        }
        if raw == 0 && prim == 17 {
            continue;
        }
        if consumes {
            if let Some(meta) = ffi.ptr_handles.get(&raw) {
                let consumer = if meta.must_consume {
                    "*"
                } else {
                    desc.symbol.as_str()
                };
                if ffi
                    .handles
                    .consume_with_finalizer(
                        meta.id,
                        consumer,
                        ConsumeMode::Unconditional,
                        &FinalizerReturnMapping::zero_is_ok_close_failed(),
                        None,
                        |_| 0,
                    )
                    .is_err()
                {
                    return false;
                }
            }
        } else if let Some(meta) = ffi.ptr_handles.get(&raw)
            && !ffi.handles.is_live(meta.id)
        {
            return false;
        }
    }
    true
}

fn marshal_raw_to_word(rt: &mut RtContext, desc: &DecodedFfiDesc, bits: u64) -> Word {
    if let Some(fail_atom) = check_ffi_ret_refinement(desc, bits) {
        return Word::atom(fail_atom);
    }
    match desc.ret_prim {
        0 => Word::unit(),
        1 => Word::bool((bits & 0xFF) != 0),
        2 => Word::int(i64::from(bits as i8)),
        3 => Word::int(i64::from(bits as u8)),
        4 => Word::int(i64::from(bits as i16)),
        5 => Word::int(i64::from(bits as u16)),
        6 => Word::int(i64::from(bits as i32)),
        7 => Word::int(i64::from(bits as u32)),
        8 | 10 => Word::int(bits as i64),
        9 | 11 => i64::try_from(bits).map(Word::int).unwrap_or_else(|_| {
            rt.heap
                .alloc_bigint(1, &[bits])
                .unwrap_or_else(|_| lost_word(desc))
        }),
        12 | 13 => Word::f64(f64::from_bits(bits)),
        15 if bits == 0 && desc.none_atom != u32::MAX => Word::atom(desc.none_atom),
        14 if bits == 0 && desc.lost_atom != u32::MAX => Word::atom(desc.lost_atom),
        16 | 17 => {
            if bits == 0 {
                if desc.ret_prim == 17 && desc.none_atom != u32::MAX {
                    return Word::atom(desc.none_atom);
                }
                return lost_word(desc);
            }
            register_returned_handle(rt.ffi_mut(), desc, bits);
            Word::int(bits as i64)
        }
        _ => Word::int(bits as i64),
    }
}

fn register_returned_handle(ffi: &mut FfiRuntimeState, desc: &DecodedFfiDesc, raw_ptr: u64) {
    let (policy, must_consume) = match (desc.ret_must_consume, &desc.release_symbol) {
        (false, Some(rel)) => (
            HandleConsumePolicy::AutoRelease {
                release_fn: rel.clone(),
            },
            false,
        ),
        (_, rel) => {
            let Ok(contract) = ResourceConsumeContract::new(
                desc.symbol.clone(),
                vec!["*".to_owned()],
                "foreign handle must be consumed",
                rel.clone(),
            ) else {
                return;
            };
            (HandleConsumePolicy::MustConsume { contract }, true)
        }
    };
    let spec = HandleSpec {
        kind: HandleKind::OpaquePtr {
            raw_addr: raw_ptr,
            type_tag: desc.symbol.clone(),
            required_align: 1,
        },
        policy,
        keeps: Vec::new(),
        not_passed_during_stop: false,
    };
    if let Ok(id) = ffi.handles.register(spec) {
        ffi.ptr_handles.insert(
            raw_ptr,
            TrackedHandleMeta {
                id,
                library: desc.library.clone(),
                release_symbol: desc.release_symbol.clone(),
                must_consume,
            },
        );
    }
}

fn lost_word(desc: &DecodedFfiDesc) -> Word {
    if desc.lost_atom != u32::MAX {
        Word::atom(desc.lost_atom)
    } else {
        Word::atom(builtin_atom::IO_ERROR)
    }
}

fn map_isolate_failure_to_word(desc: &DecodedFfiDesc, err: &IsolateFailure) -> Word {
    match err {
        IsolateFailure::Signal { .. } if desc.signal_atom != u32::MAX => {
            Word::atom(desc.signal_atom)
        }
        IsolateFailure::Exit { .. } if desc.exit_atom != u32::MAX => Word::atom(desc.exit_atom),
        _ => lost_word(desc),
    }
}
