//! Isolated `@foreign(..., isolate: true)` handle table, child pointer translation,
//! worker epoch tracking, and prompt child-process `OPCODE_RELEASE` IPC
//! (`design/05-06 §§5-7`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use crate::ffi_handle::{
    ConsumeMode, FinalizerReturnMapping, HandleConsumePolicy, HandleId, HandleKind, HandleSpec,
};
use crate::ffi_isolate::{IsolateFailure, WorkerDispatchResult};
use crate::ffi_runtime_desc::{DecodedFfiDesc, check_ffi_ret_refinement};
use crate::ffi_runtime_dl::{DynLibHandle, invoke_c_release_ptr};
use crate::port_types::ResourceConsumeContract;
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom, tag};

use super::{FfiRuntimeState, dispatch_child_ffi_request, register_returned_handle};

/// High-bit domain tag distinguishing isolated child handle tokens from parent
/// virtual addresses (`48-bit` canonical user-space pointers have bit 62 == 0).
pub(super) const ISO_HANDLE_TAG_BIT: u64 = 1u64 << 62;

/// Child IPC opcode for `@foreign` function invocation.
pub(super) const OPCODE_CALL: u16 = 1;

/// Child IPC opcode for prompt or teardown foreign handle release (`void rel(void *)`).
pub(super) const OPCODE_RELEASE: u16 = 2;

pub(super) struct IsolatedHandleMeta {
    pub(super) id: HandleId,
    pub(super) child_ptr: u64,
    pub(super) library: String,
    pub(super) worker_epoch: u64,
    pub(super) release_symbol: Option<String>,
    pub(super) must_consume: bool,
}

#[inline]
pub(super) const fn is_iso_handle_token(raw: u64) -> bool {
    (raw & ISO_HANDLE_TAG_BIT) != 0
}

/// Executes an `@foreign("lib", "sym", isolate: true)` call inside a sandboxed
/// child process with isolated handle validation, token-to-child-pointer translation,
/// and crash-epoch invalidation.
pub(crate) fn execute_ffi_call_isolated(
    rt: &mut RtContext,
    desc_bytes: &[u8],
    args: &[Word],
) -> Word {
    let Some(desc) = crate::ffi_runtime_desc::decode_ffi_desc(desc_bytes) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let lost = lost_word(&desc);
    let Some(mut raw_args) = marshal_words_to_raw(rt, &desc, args) else {
        return lost;
    };
    let Ok(dlen) = u32::try_from(desc_bytes.len()) else {
        return lost;
    };

    let (worker_epoch, call_res) = {
        let ffi = rt.ffi_mut();
        let worker_epoch = match ffi.ensure_worker_epoch(&desc.library) {
            Ok(ep) => ep,
            Err(err) => return map_isolate_failure_to_word(&desc, &err),
        };
        if !validate_and_translate_isolated_params(ffi, &desc, worker_epoch, &mut raw_args) {
            return lost;
        }

        let mut req = Vec::with_capacity(4 + desc_bytes.len() + raw_args.len() * 8);
        req.extend_from_slice(&dlen.to_le_bytes());
        req.extend_from_slice(desc_bytes);
        for &a in &raw_args {
            req.extend_from_slice(&a.to_le_bytes());
        }

        let call_res = match ffi.workers.get_mut(&desc.library) {
            Some(worker) => worker.call_raw(OPCODE_CALL, &[], &req, None, None),
            None => return lost,
        };
        (worker_epoch, call_res)
    };
    match call_res {
        Ok(reply) if reply.len() == 8 => {
            let Ok(arr) = reply[..8].try_into() else {
                return lost;
            };
            let ret_bits = u64::from_le_bytes(arr);
            marshal_raw_to_word_inner(rt, &desc, ret_bits, Some(worker_epoch))
        }
        Ok(_) => {
            rt.ffi_mut().evict_dead_worker(&desc.library);
            lost
        }
        Err(err) => {
            rt.ffi_mut().evict_dead_worker(&desc.library);
            map_isolate_failure_to_word(&desc, &err)
        }
    }
}

fn validate_and_translate_isolated_params(
    ffi: &mut FfiRuntimeState,
    desc: &DecodedFfiDesc,
    worker_epoch: u64,
    raw_args: &mut [u64],
) -> bool {
    // First pass: verify every handle parameter belongs to this isolated worker epoch
    // and is currently live (rejecting parent pointers, cross-library tokens, and
    // handles from crashed earlier worker epochs atomically before mutating state).
    for (idx, (&prim, &raw)) in desc.param_prims.iter().zip(raw_args.iter()).enumerate() {
        let is_handle = matches!(prim, 16 | 17);
        let consumes = desc.param_consumes.get(idx).copied().unwrap_or(false);
        if !is_handle && !consumes {
            continue;
        }
        if raw == 0 && prim == 17 {
            continue;
        }
        if ffi.ptr_handles.contains_key(&raw) {
            return false;
        }
        let Some(meta) = ffi.iso_handles.get(&raw) else {
            return false;
        };
        if meta.library != desc.library
            || meta.worker_epoch != worker_epoch
            || !ffi.handles.is_live(meta.id)
        {
            return false;
        }
        if consumes && !meta.must_consume && meta.release_symbol.as_deref() != Some(&desc.symbol) {
            return false;
        }
    }
    // Second pass: consume any consuming parameters and rewrite tokens to child pointers.
    for (idx, (&prim, slot)) in desc.param_prims.iter().zip(raw_args.iter_mut()).enumerate() {
        let raw = *slot;
        let is_handle = matches!(prim, 16 | 17);
        let consumes = desc.param_consumes.get(idx).copied().unwrap_or(false);
        if (!is_handle && !consumes) || (raw == 0 && prim == 17) {
            continue;
        }
        let Some(meta) = ffi.iso_handles.get(&raw) else {
            return false;
        };
        let child_ptr = meta.child_ptr;
        if consumes {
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
        *slot = child_ptr;
    }
    true
}

pub(super) fn register_returned_handle_isolated(
    ffi: &mut FfiRuntimeState,
    desc: &DecodedFfiDesc,
    worker_epoch: u64,
    child_ptr: u64,
) -> u64 {
    let seq = ffi.next_iso_seq;
    ffi.next_iso_seq = ffi.next_iso_seq.saturating_add(1);
    let token = ISO_HANDLE_TAG_BIT | seq;
    let Some((spec, must_consume)) = build_handle_spec(desc, token) else {
        return token;
    };
    if let Ok(id) = ffi.handles.register(spec) {
        ffi.iso_handles.insert(
            token,
            IsolatedHandleMeta {
                id,
                child_ptr,
                library: desc.library.clone(),
                worker_epoch,
                release_symbol: desc.release_symbol.clone(),
                must_consume,
            },
        );
    }
    token
}

pub(super) fn encode_release_payload(
    library: &str,
    release_symbol: &str,
    child_ptr: u64,
) -> Vec<u8> {
    let lb = library.as_bytes();
    let sb = release_symbol.as_bytes();
    let mut buf = Vec::with_capacity(16 + lb.len() + sb.len());
    buf.extend_from_slice(&(lb.len() as u32).to_le_bytes());
    buf.extend_from_slice(lb);
    buf.extend_from_slice(&(sb.len() as u32).to_le_bytes());
    buf.extend_from_slice(sb);
    buf.extend_from_slice(&child_ptr.to_le_bytes());
    buf
}

pub(super) fn dispatch_child_ffi_op(
    opcode: u16,
    libs: &mut BTreeMap<String, DynLibHandle>,
    payload: &[u8],
) -> WorkerDispatchResult {
    match opcode {
        OPCODE_CALL => dispatch_child_ffi_request(libs, payload),
        OPCODE_RELEASE => dispatch_child_ffi_release(libs, payload),
        _ => WorkerDispatchResult::Fault(format!("unknown FFI isolate opcode {opcode}")),
    }
}

#[doc(hidden)]
pub fn dispatch_ffi_isolate_release_payload(payload: &[u8]) -> WorkerDispatchResult {
    let mut libs = BTreeMap::new();
    dispatch_child_ffi_release(&mut libs, payload)
}

pub(crate) fn dispatch_child_ffi_release(
    libs: &mut BTreeMap<String, DynLibHandle>,
    payload: &[u8],
) -> WorkerDispatchResult {
    if payload.len() < 16 {
        return WorkerDispatchResult::Fault("truncated FFI release payload".to_owned());
    }
    let lib_len = u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize;
    if payload.len() < 4 + lib_len + 12 {
        return WorkerDispatchResult::Fault("invalid FFI release library length".to_owned());
    }
    let Ok(library) = std::str::from_utf8(&payload[4..4 + lib_len]) else {
        return WorkerDispatchResult::Fault("invalid UTF-8 library in FFI release".to_owned());
    };
    let s_off = 4 + lib_len;
    let sym_len = u32::from_le_bytes([
        payload[s_off],
        payload[s_off + 1],
        payload[s_off + 2],
        payload[s_off + 3],
    ]) as usize;
    if payload.len() != s_off + 4 + sym_len + 8 {
        return WorkerDispatchResult::Fault("invalid FFI release symbol length".to_owned());
    }
    let Ok(sym) = std::str::from_utf8(&payload[s_off + 4..s_off + 4 + sym_len]) else {
        return WorkerDispatchResult::Fault("invalid UTF-8 symbol in FFI release".to_owned());
    };
    let p_off = s_off + 4 + sym_len;
    let Ok(ptr_arr) = payload[p_off..p_off + 8].try_into() else {
        return WorkerDispatchResult::Fault("invalid FFI release pointer".to_owned());
    };
    let child_ptr = u64::from_le_bytes(ptr_arr);
    let lib_handle = match libs.entry(library.to_owned()) {
        Entry::Occupied(e) => e.into_mut(),
        Entry::Vacant(v) => {
            let Some(h) = DynLibHandle::open_checked(library, false) else {
                return WorkerDispatchResult::Fault(format!("dlopen failed for `{library}`"));
            };
            v.insert(h)
        }
    };
    let Some(sym_ptr) = lib_handle.symbol(sym) else {
        return WorkerDispatchResult::Fault(format!("dlsym failed for `{sym}` in `{library}`"));
    };
    invoke_c_release_ptr(sym_ptr, child_ptr);
    WorkerDispatchResult::Ok(0u64.to_le_bytes().to_vec())
}

impl FfiRuntimeState {
    pub(super) fn evict_dead_worker(&mut self, library: &str) {
        if let Some(mut dead) = self.workers.remove(library) {
            let _ = dead.shutdown();
        }
        let dead_ep = self.worker_epochs.remove(library);
        for meta in self.iso_handles.values() {
            if meta.library == library
                && (dead_ep.is_none() || Some(meta.worker_epoch) == dead_ep)
                && self.handles.is_live(meta.id)
            {
                let consumer = if meta.must_consume {
                    "*"
                } else {
                    meta.release_symbol.as_deref().unwrap_or("*")
                };
                let _ = self.handles.consume_with_finalizer(
                    meta.id,
                    consumer,
                    ConsumeMode::Unconditional,
                    &FinalizerReturnMapping::zero_is_ok_close_failed(),
                    None,
                    |_| 0,
                );
            }
        }
    }

    pub(super) fn send_isolated_release(
        &mut self,
        library: &str,
        worker_epoch: u64,
        release_symbol: &str,
        child_ptr: u64,
    ) {
        if self.worker_epochs.get(library).copied() != Some(worker_epoch) {
            return;
        }
        let payload = encode_release_payload(library, release_symbol, child_ptr);
        let failed = match self.workers.get_mut(library) {
            Some(w) => w
                .call_raw(OPCODE_RELEASE, &[], &payload, None, None)
                .is_err(),
            None => false,
        };
        if failed {
            self.evict_dead_worker(library);
        }
    }
}

fn marshal_u64_word(rt: &RtContext, w: Word) -> Option<u64> {
    if w.tag == tag::INT {
        u64::try_from(w.as_int()?).ok()
    } else if w.tag == tag::HEAP_PTR {
        match rt.heap.bigint_parts_inner(w).ok()? {
            (0, _) => Some(0),
            (1, [lo]) => Some(*lo),
            _ => None,
        }
    } else {
        None
    }
}

pub(super) fn marshal_words_to_raw(
    rt: &RtContext,
    desc: &DecodedFfiDesc,
    args: &[Word],
) -> Option<Vec<u64>> {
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

pub(super) fn marshal_raw_to_word_inner(
    rt: &mut RtContext,
    desc: &DecodedFfiDesc,
    bits: u64,
    iso_worker_epoch: Option<u64>,
) -> Word {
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
            let ffi = rt.ffi_mut();
            let out_bits = match iso_worker_epoch {
                Some(ep) => register_returned_handle_isolated(ffi, desc, ep, bits),
                None => {
                    register_returned_handle(ffi, desc, bits);
                    bits
                }
            };
            Word::int(out_bits as i64)
        }
        _ => Word::int(bits as i64),
    }
}

pub(super) fn build_handle_spec(
    desc: &DecodedFfiDesc,
    addr_or_token: u64,
) -> Option<(HandleSpec, bool)> {
    let (policy, must_consume) = match (desc.ret_must_consume, &desc.release_symbol) {
        (false, Some(rel)) => (
            HandleConsumePolicy::AutoRelease {
                release_fn: rel.clone(),
            },
            false,
        ),
        (_, rel) => {
            let contract = ResourceConsumeContract::new(
                desc.symbol.clone(),
                vec!["*".to_owned()],
                "foreign handle must be consumed",
                rel.clone(),
            )
            .ok()?;
            (HandleConsumePolicy::MustConsume { contract }, true)
        }
    };
    Some((
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: addr_or_token,
                type_tag: desc.symbol.clone(),
                required_align: 1,
            },
            policy,
            keeps: Vec::new(),
            not_passed_during_stop: false,
        },
        must_consume,
    ))
}

pub(super) fn lost_word(desc: &DecodedFfiDesc) -> Word {
    if desc.lost_atom != u32::MAX {
        Word::atom(desc.lost_atom)
    } else {
        Word::atom(builtin_atom::IO_ERROR)
    }
}

pub(super) fn map_isolate_failure_to_word(desc: &DecodedFfiDesc, err: &IsolateFailure) -> Word {
    match err {
        IsolateFailure::Signal { .. } if desc.signal_atom != u32::MAX => {
            Word::atom(desc.signal_atom)
        }
        IsolateFailure::Exit { .. } if desc.exit_atom != u32::MAX => Word::atom(desc.exit_atom),
        _ => lost_word(desc),
    }
}
