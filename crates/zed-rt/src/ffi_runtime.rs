//! Per-execution [`RtContext`] FFI runtime state, cached direct/isolated libraries,
//! and `--zed-isolate-worker` child RPC server (`R7-03a`, `design/05-06 §§3-7`).

#![forbid(unsafe_code)]

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use crate::ffi_handle::{ConsumeMode, FfiHandleRegistry, FinalizerReturnMapping, HandleId};
use crate::ffi_isolate::{
    IsolateFailure, IsolatedWorker, MAX_ISOLATE_PAYLOAD_BYTES, WorkerDispatchResult,
    run_child_worker_ipc_fds,
};
use crate::ffi_runtime_audit::build_worker_isolate_config;
use crate::ffi_runtime_desc::{DecodedFfiDesc, decode_ffi_desc, logical_library_token};
use crate::ffi_runtime_dl::{DynLibHandle, invoke_c_release_ptr, invoke_c_symbol_isolated_fp};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom, tag};

#[path = "ffi_runtime_iso.rs"]
mod iso;

#[doc(hidden)]
pub use self::iso::dispatch_ffi_isolate_release_payload;
pub(crate) use self::iso::execute_ffi_call_isolated;
use self::iso::{
    IsolatedHandleMeta, build_handle_spec, dispatch_child_ffi_op, is_iso_handle_token, lost_word,
    marshal_raw_to_word_inner, marshal_words_to_raw,
};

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
    iso_handles: BTreeMap<u64, IsolatedHandleMeta>,
    next_iso_seq: u64,
    next_worker_epoch: u64,
    worker_epochs: BTreeMap<String, u64>,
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
            iso_handles: BTreeMap::new(),
            next_iso_seq: 1,
            next_worker_epoch: 1,
            worker_epochs: BTreeMap::new(),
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

    /// Promptly releases a live direct or isolated foreign handle (`raw_token`)
    /// without waiting for [`FfiRuntimeState`] teardown.
    ///
    /// Returns `true` if `raw_token` was live and released; returns `false`
    /// idempotently if unknown or already consumed/released.
    pub fn release_handle(&mut self, raw_token: u64) -> bool {
        if let Some(meta) = self.ptr_handles.get(&raw_token) {
            if !self.handles.is_live(meta.id) {
                return false;
            }
            let (hid, lib, rel_sym, mc) = (
                meta.id,
                meta.library.clone(),
                meta.release_symbol.clone(),
                meta.must_consume,
            );
            if !self.consume_tracked(hid, mc, rel_sym.as_deref()) {
                return false;
            }
            if let Some(sym) = rel_sym
                && let Some(sym_ptr) = self.ensure_lib(&lib).and_then(|h| h.symbol(&sym))
            {
                invoke_c_release_ptr(sym_ptr, raw_token);
            }
            return true;
        }
        if let Some(meta) = self.iso_handles.get(&raw_token) {
            if !self.handles.is_live(meta.id) {
                return false;
            }
            let (hid, lib, ep, cptr, rel_sym, mc) = (
                meta.id,
                meta.library.clone(),
                meta.worker_epoch,
                meta.child_ptr,
                meta.release_symbol.clone(),
                meta.must_consume,
            );
            if !self.consume_tracked(hid, mc, rel_sym.as_deref()) {
                return false;
            }
            if let Some(sym) = rel_sym {
                self.send_isolated_release(&lib, ep, &sym, cptr);
            }
            return true;
        }
        false
    }

    fn consume_tracked(&mut self, hid: HandleId, must_consume: bool, rel: Option<&str>) -> bool {
        let consumer = if must_consume {
            "*"
        } else {
            rel.unwrap_or("*")
        };
        self.handles
            .consume_with_finalizer(
                hid,
                consumer,
                ConsumeMode::Unconditional,
                &FinalizerReturnMapping::zero_is_ok_close_failed(),
                None,
                |_| 0,
            )
            .is_ok()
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

    fn ensure_worker_epoch(&mut self, library: &str) -> Result<u64, IsolateFailure> {
        if !self.is_library_allowed(library) {
            let atom = crate::ffi_handle::FailureAtom::Lost;
            return Err(IsolateFailure::Lost {
                reason: "FFI library denied".to_owned(),
                atom,
            });
        }
        if !self.workers.contains_key(library) {
            let cfg = build_worker_isolate_config(library, ZED_ISOLATE_WORKER_ARG);
            let child_env = BTreeMap::new();
            let worker = IsolatedWorker::spawn(cfg, None, &[], &child_env)?;
            let ep = self.next_worker_epoch;
            self.next_worker_epoch = self.next_worker_epoch.saturating_add(1);
            self.workers.insert(library.to_owned(), worker);
            self.worker_epochs.insert(library.to_owned(), ep);
        }
        Ok(self.worker_epochs.get(library).copied().unwrap_or(0))
    }
}

impl RtContext {
    /// Promptly releases a foreign handle [`Word`] owned by this execution context.
    pub fn release_ffi_handle(&mut self, handle_word: Word) -> bool {
        if handle_word.tag != tag::INT || handle_word.payload == 0 {
            return false;
        }
        if self.ffi().is_none() {
            return false;
        }
        self.ffi_mut().release_handle(handle_word.payload)
    }
}

impl Drop for FfiRuntimeState {
    fn drop(&mut self) {
        let remaining_direct = std::mem::take(&mut self.ptr_handles);
        let remaining_iso = std::mem::take(&mut self.iso_handles);
        let mut direct_by_id: BTreeMap<HandleId, (u64, String, Option<String>)> = BTreeMap::new();
        for (raw_ptr, meta) in remaining_direct {
            direct_by_id.insert(meta.id, (raw_ptr, meta.library, meta.release_symbol));
        }
        let mut iso_by_id: BTreeMap<HandleId, (u64, String, u64, Option<String>)> = BTreeMap::new();
        for (_tok, meta) in remaining_iso {
            iso_by_id.insert(
                meta.id,
                (
                    meta.child_ptr,
                    meta.library,
                    meta.worker_epoch,
                    meta.release_symbol,
                ),
            );
        }
        let mut pending_iso_releases: Vec<(String, u64, String, u64)> = Vec::new();
        if self.handles.live_count() > 0 {
            let dl_libs = &mut self.dl_libs;
            let _ = self.handles.stop_release_all(None, |hid, _kind, _policy| {
                if let Some((raw_ptr, lib, Some(rel_sym))) = direct_by_id.get(&hid)
                    && let Some(handle) = dl_libs.get(lib)
                    && let Some(sym_ptr) = handle.symbol(rel_sym)
                {
                    invoke_c_release_ptr(sym_ptr, *raw_ptr);
                } else if let Some((child_ptr, lib, ep, Some(rel_sym))) = iso_by_id.get(&hid) {
                    pending_iso_releases.push((lib.clone(), *ep, rel_sym.clone(), *child_ptr));
                }
                0
            });
        }
        for (lib, ep, sym, child_ptr) in pending_iso_releases {
            self.send_isolated_release(&lib, ep, &sym, child_ptr);
        }
        for (_, mut worker) in std::mem::take(&mut self.workers) {
            let _ = worker.shutdown();
        }
        self.worker_epochs.clear();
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
    let ret_bits = {
        let ffi = rt.ffi_mut();
        if !validate_and_consume_handle_params(ffi, &desc, &raw_args) {
            return lost;
        }
        let Some(sym) = ffi
            .ensure_lib(&desc.library)
            .and_then(|h| h.symbol(&desc.symbol))
        else {
            return lost;
        };
        let Some(bits) =
            invoke_c_symbol_isolated_fp(sym, &desc.param_prims, &raw_args, desc.ret_prim)
        else {
            return lost;
        };
        bits
    };
    marshal_raw_to_word_inner(rt, &desc, ret_bits, None)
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
    let res = run_child_worker_ipc_fds(MAX_ISOLATE_PAYLOAD_BYTES, |opcode, _handles, payload| {
        dispatch_child_ffi_op(opcode, &mut libs, payload)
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

pub(super) fn dispatch_child_ffi_request(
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
        if is_iso_handle_token(raw) || ffi.iso_handles.contains_key(&raw) {
            return false;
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

pub(super) fn register_returned_handle(
    ffi: &mut FfiRuntimeState,
    desc: &DecodedFfiDesc,
    raw_ptr: u64,
) {
    let Some((spec, must_consume)) = build_handle_spec(desc, raw_ptr) else {
        return;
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

#[cfg(test)]
mod iso_cov_tests {
    use super::DecodedFfiDesc;
    use super::iso::{dispatch_child_ffi_op, marshal_raw_to_word_inner};
    use crate::ffi_isolate::WorkerDispatchResult;
    use crate::{RtContext, RtHeap};

    #[test]
    fn iso_unknown_op_and_oom_u64_return_fail_closed() {
        assert!(matches!(
            dispatch_child_ffi_op(999, &mut std::collections::BTreeMap::new(), &[]),
            WorkerDispatchResult::Fault(_)
        ));
        let mut rt = RtContext::new(0);
        rt.heap = RtHeap::with_memory_limit(1);
        let desc = DecodedFfiDesc {
            isolated: true,
            ret_must_consume: false,
            ret_prim: 9, // U64
            lost_atom: 77,
            signal_atom: 78,
            exit_atom: 79,
            none_atom: 80,
            param_prims: Vec::new(),
            param_consumes: Vec::new(),
            ret_refinement: None,
            library: String::new(),
            symbol: String::new(),
            release_symbol: None,
        };
        assert_eq!(
            marshal_raw_to_word_inner(&mut rt, &desc, u64::MAX, None).as_atom(),
            Some(77)
        );
    }
}
