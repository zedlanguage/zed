//! Safe-delegating C-ABI (`extern "C"`) runtime entrypoints for generation
//! [`FrameRing`] and [`FrameBank`] (`R4-01b/frame-ring`), plus re-exports for
//! `O(|Delta| log n)` `patch`/`splice` ([`crate::abi_gen_patch`]) and wavefront
//! execution ([`crate::abi_gen_wave`]).

use std::ptr;

use crate::abi::{ctx_mut, error_atom, slice_from_raw};
use crate::frame_ring::{FrameBank, FrameRetention, FrameRing, FrameRingError};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

pub use crate::abi_gen_patch::{zed_rt_pmap_patch, zed_rt_pvec_patch, zed_rt_pvec_splice};
pub use crate::abi_gen_wave::{
    WF_FAM_A_IS_U8, WF_FAM_B_IS_U8, WF_FAM_HAS_A, WF_FAM_HAS_A_DEFAULT, WF_FAM_HAS_B,
    WF_FAM_HAS_B_DEFAULT, WF_FAM_NEEDS_LAST_COL, WF_FAM_UNBOXED_PROVEN, WavefrontCellCb,
    WavefrontCol0Cb, WavefrontFamily2DCallArgs, WavefrontFamilyEnv, WavefrontTile2DCb,
    WavefrontTiledDispCb, zed_rt_wavefront_edit_distance, zed_rt_wavefront_grid_2d_run,
    zed_rt_wavefront_hyperplane_run, zed_rt_wavefront_stencil_1d_run,
    zed_rt_wavefront_tiled_2d_family_run, zed_rt_wavefront_tiled_2d_run,
    zed_rt_wavefront_tiled_edit_distance, zed_rt_wf_affine_nd_run,
};

fn decode_retention(tag: u8, cap: u32) -> Option<FrameRetention> {
    match tag {
        0 => Some(FrameRetention::InPlaceZero),
        1 => Some(FrameRetention::FixedRing(cap)),
        2 => Some(FrameRetention::BoundedHistory(cap)),
        3 => Some(FrameRetention::FullHistory),
        _ => None,
    }
}

fn frame_err_atom(err: &FrameRingError) -> Word {
    match err {
        FrameRingError::OutOfBounds { .. } => Word::atom(builtin_atom::OUT_OF_BOUNDS),
        FrameRingError::InvalidCapacity { .. } | FrameRingError::CapacityOverflow => {
            Word::atom(builtin_atom::INVALID_LIMIT)
        }
        FrameRingError::Rt(rt) => error_atom(rt),
        FrameRingError::SlotCountMismatch { .. }
        | FrameRingError::HeapWordRequiresOwned
        | FrameRingError::CrossHeapMismatch => Word::atom(builtin_atom::TYPE_MISMATCH),
    }
}

const fn eff_oob_atom(oob_atom: u32) -> u32 {
    if oob_atom == 0 {
        builtin_atom::OUT_OF_BOUNDS
    } else {
        oob_atom
    }
}

fn retain_or_return_word(ctx: *mut RtContext, word: Word) -> Word {
    if !word.is_heap_ptr() {
        return word;
    }
    #[expect(
        unsafe_code,
        reason = "retaining heap Word returned from FrameRing/FrameBank lookup"
    )]
    // SAFETY: Caller passes valid exclusive `ctx` owning `word` when heap-allocated.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match c.heap.inc_rc_inner(word) {
        Ok(()) => word,
        Err(ref err) => error_atom(err),
    }
}

/// Allocates a [`FrameRing`] for `retention_tag` (`0=InPlaceZero`, `1=FixedRing`,
/// `2=BoundedHistory`, `3=FullHistory`), `cap`, and `slot_count` words per frame.
/// Returns null on invalid parameters or capacity overflow.
#[expect(unsafe_code, reason = "C-ABI FrameRing constructor")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_frame_ring_new(
    retention_tag: u8,
    cap: u32,
    slot_count: usize,
) -> *mut FrameRing {
    let Some(ret) = decode_retention(retention_tag, cap) else {
        return ptr::null_mut();
    };
    match FrameRing::new(ret, slot_count) {
        Ok(ring) => Box::into_raw(Box::new(ring)),
        Err(_) => ptr::null_mut(),
    }
}

/// Pushes one committed frame of `slot_count` borrowed [`Word`]s into `ring`,
/// retaining heap words on `ctx.heap` and evicting the oldest frame on wrap.
///
/// # Safety
/// `ctx` and `ring` must be null or exclusively borrowed live pointers; when
/// `slot_count > 0`, `slots_ptr` must point to `slot_count` live [`Word`]s in `ctx`.
#[expect(unsafe_code, reason = "C-ABI FrameRing bounded push entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_ring_push(
    ctx: *mut RtContext,
    ring: *mut FrameRing,
    slots_ptr: *const Word,
    slot_count: usize,
) -> Word {
    // SAFETY: Caller passes valid exclusive `ctx`, `ring`, and initialized `slots_ptr`.
    let (Some(c), Some(r), Some(words)) =
        (unsafe { ctx_mut(ctx) }, unsafe { ring.as_mut() }, unsafe {
            slice_from_raw(slots_ptr, slot_count)
        })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match r.push_raw_words(&mut c.heap, words) {
        Ok(()) => Word::unit(),
        Err(ref err) => frame_err_atom(err),
    }
}

/// Preloads one negative boundary sentinel frame (`frames[-d]`) into `ring`.
///
/// # Safety
/// `ctx` and `ring` must be null or exclusively borrowed live pointers; when
/// `slot_count > 0`, `slots_ptr` must point to `slot_count` live [`Word`]s in `ctx`.
#[expect(unsafe_code, reason = "C-ABI FrameRing sentinel preload entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_ring_push_sentinel(
    ctx: *mut RtContext,
    ring: *mut FrameRing,
    slots_ptr: *const Word,
    slot_count: usize,
) -> Word {
    // SAFETY: Caller passes valid exclusive `ctx`, `ring`, and initialized `slots_ptr`.
    let (Some(c), Some(r), Some(words)) =
        (unsafe { ctx_mut(ctx) }, unsafe { ring.as_mut() }, unsafe {
            slice_from_raw(slots_ptr, slot_count)
        })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match r.push_raw_sentinel(&mut c.heap, words) {
        Ok(()) => Word::unit(),
        Err(ref err) => frame_err_atom(err),
    }
}

/// Uniform `O(1)` `frames[-k]` lookup (including preloaded negative boundary
/// sentinels), returning an owned retained [`Word`] or `Word::atom(oob_atom)`.
///
/// # Safety
/// `ring` must be null or a live [`FrameRing`] pointer; if the looked-up slot
/// holds a heap pointer, `ctx` must be an exclusively borrowed owning [`RtContext`].
#[expect(
    unsafe_code,
    reason = "C-ABI O(1) FrameRing relative lookup entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_ring_get_rel(
    ctx: *mut RtContext,
    ring: *const FrameRing,
    k: u64,
    slot: usize,
    oob_atom: u32,
) -> Word {
    let oob = eff_oob_atom(oob_atom);
    // SAFETY: Caller guarantees `ring` is null or a valid live `FrameRing`.
    let Some(r) = (unsafe { ring.as_ref() }) else {
        return Word::atom(oob);
    };
    let Ok(frame) = r.get_lookback_with_sentinels(k) else {
        return Word::atom(oob);
    };
    let Some(&word) = frame.get(slot) else {
        return Word::atom(oob);
    };
    retain_or_return_word(ctx, word)
}

/// Uniform `O(1)` absolute generation `frames[gen_idx]` lookup, returning an
/// owned retained [`Word`] or `Word::atom(oob_atom)`.
///
/// # Safety
/// `ring` must be null or a live [`FrameRing`] pointer; if the looked-up slot
/// holds a heap pointer, `ctx` must be an exclusively borrowed owning [`RtContext`].
#[expect(
    unsafe_code,
    reason = "C-ABI O(1) FrameRing absolute lookup entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_ring_get_abs(
    ctx: *mut RtContext,
    ring: *const FrameRing,
    gen_idx: u64,
    slot: usize,
    oob_atom: u32,
) -> Word {
    let oob = eff_oob_atom(oob_atom);
    // SAFETY: Caller guarantees `ring` is null or a valid live `FrameRing`.
    let Some(r) = (unsafe { ring.as_ref() }) else {
        return Word::atom(oob);
    };
    let Ok(word) = r.get_abs_slot(gen_idx, slot) else {
        return Word::atom(oob);
    };
    retain_or_return_word(ctx, word)
}

/// Returns total committed steps (`sim::len`) of `ring` (`0` if null).
///
/// # Safety
/// `ring` must be null or a valid live [`FrameRing`] pointer.
#[expect(unsafe_code, reason = "C-ABI FrameRing committed length query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_ring_len(ring: *const FrameRing) -> u64 {
    // SAFETY: Caller guarantees `ring` is null or live.
    unsafe { ring.as_ref() }.map_or(0, FrameRing::total_committed)
}

/// Returns currently retained frame count of `ring` (`0` if null).
///
/// # Safety
/// `ring` must be null or a valid live [`FrameRing`] pointer.
#[expect(unsafe_code, reason = "C-ABI FrameRing retained frame count query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_ring_retained(ring: *const FrameRing) -> u64 {
    // SAFETY: Caller guarantees `ring` is null or live.
    unsafe { ring.as_ref() }.map_or(0, |r| r.retained_len() as u64)
}

/// Materializes all currently retained frames as an `ObjTag::Array` of `ObjTag::Tuple`s.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `ring` must be null or live.
#[expect(unsafe_code, reason = "C-ABI FrameRing snapshot materializer")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_ring_snapshot(
    ctx: *mut RtContext,
    ring: *const FrameRing,
) -> Word {
    // SAFETY: Caller guarantees valid exclusive `ctx` and live `ring`.
    let (Some(c), Some(r)) = (unsafe { ctx_mut(ctx) }, unsafe { ring.as_ref() }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match r.snapshot_array(&mut c.heap) {
        Ok(owned) => owned.into_raw_word(),
        Err(ref err) => frame_err_atom(err),
    }
}

/// Releases all heap objects held by `ring` into `ctx.heap` and frees `ring`.
///
/// # Safety
/// `ring` must be null or returned by [`zed_rt_frame_ring_new`] and freed at most once;
/// `ctx` must be null (only valid for scalar-only rings) or the owning [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI FrameRing leak-free teardown")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_ring_free(ctx: *mut RtContext, ring: *mut FrameRing) {
    if ring.is_null() {
        return;
    }
    // SAFETY: `ring` was allocated via `Box::into_raw` in `zed_rt_frame_ring_new`.
    let mut boxed = unsafe { Box::from_raw(ring) };
    // SAFETY: Caller passes null or valid exclusive owning `ctx`.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        let _ = boxed.clear(&mut c.heap);
    }
}

/// Allocates a multi-variable [`FrameBank`] with independent per-variable retention.
///
/// # Safety
/// When `count > 0`, `tags_ptr` and `caps_ptr` must point to `count` initialized entries.
#[expect(unsafe_code, reason = "C-ABI FrameBank constructor")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_bank_new(
    tags_ptr: *const u8,
    caps_ptr: *const u32,
    count: usize,
) -> *mut FrameBank {
    // SAFETY: Caller passes valid aligned `(tags_ptr, caps_ptr, count)`.
    let (Some(tags), Some(caps)) = (unsafe { slice_from_raw(tags_ptr, count) }, unsafe {
        slice_from_raw(caps_ptr, count)
    }) else {
        return ptr::null_mut();
    };
    let mut rets = Vec::with_capacity(count);
    for (&t, &cap) in tags.iter().zip(caps.iter()) {
        let Some(r) = decode_retention(t, cap) else {
            return ptr::null_mut();
        };
        rets.push(r);
    }
    match FrameBank::new(&rets) {
        Ok(bank) => Box::into_raw(Box::new(bank)),
        Err(_) => ptr::null_mut(),
    }
}

/// Commits one step atomically across all variables in `bank`.
///
/// # Safety
/// `ctx` and `bank` must be null or exclusively borrowed live pointers; when
/// `count > 0`, `vals_ptr` must point to `count` live [`Word`]s in `ctx`.
#[expect(
    unsafe_code,
    reason = "C-ABI FrameBank atomic multi-variable step commit"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_bank_push(
    ctx: *mut RtContext,
    bank: *mut FrameBank,
    vals_ptr: *const Word,
    count: usize,
) -> Word {
    // SAFETY: Caller passes valid exclusive `ctx`, `bank`, and `vals_ptr`.
    let (Some(c), Some(b), Some(vals)) =
        (unsafe { ctx_mut(ctx) }, unsafe { bank.as_mut() }, unsafe {
            slice_from_raw(vals_ptr, count)
        })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    match b.push_step_raw_words(&mut c.heap, vals) {
        Ok(()) => Word::unit(),
        Err(ref err) => frame_err_atom(err),
    }
}

/// `O(1)` relative lookback `frames[-k]` for variable `var_idx` in `bank`.
///
/// # Safety
/// `bank` must be null or a valid live [`FrameBank`]; if the returned slot holds
/// a heap pointer, `ctx` must be the owning exclusive [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI FrameBank relative lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_bank_get_rel(
    ctx: *mut RtContext,
    bank: *const FrameBank,
    var_idx: usize,
    k: u64,
    oob_atom: u32,
) -> Word {
    let oob = eff_oob_atom(oob_atom);
    // SAFETY: Caller guarantees `bank` is null or live.
    let Some(b) = (unsafe { bank.as_ref() }) else {
        return Word::atom(oob);
    };
    let Ok(w) = b.get_var_relative(var_idx, k) else {
        return Word::atom(oob);
    };
    retain_or_return_word(ctx, w)
}

/// `O(1)` absolute generation lookup `frames[gen_idx]` for variable `var_idx` in `bank`.
///
/// # Safety
/// `bank` must be null or a valid live [`FrameBank`]; if the returned slot holds
/// a heap pointer, `ctx` must be the owning exclusive [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI FrameBank absolute lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_bank_get_abs(
    ctx: *mut RtContext,
    bank: *const FrameBank,
    var_idx: usize,
    gen_idx: u64,
    oob_atom: u32,
) -> Word {
    let oob = eff_oob_atom(oob_atom);
    // SAFETY: Caller guarantees `bank` is null or live.
    let Some(b) = (unsafe { bank.as_ref() }) else {
        return Word::atom(oob);
    };
    let Ok(w) = b.get_var_abs(var_idx, gen_idx) else {
        return Word::atom(oob);
    };
    retain_or_return_word(ctx, w)
}

/// Releases all heap objects held by `bank` into `ctx.heap` and frees `bank`.
///
/// # Safety
/// `bank` must be null or returned by [`zed_rt_frame_bank_new`] and freed at most once.
#[expect(unsafe_code, reason = "C-ABI FrameBank leak-free teardown")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_frame_bank_free(ctx: *mut RtContext, bank: *mut FrameBank) {
    if bank.is_null() {
        return;
    }
    // SAFETY: `bank` was allocated via `Box::into_raw` in `zed_rt_frame_bank_new`.
    let mut boxed = unsafe { Box::from_raw(bank) };
    // SAFETY: Caller passes null or valid exclusive owning `ctx`.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        let _ = boxed.clear(&mut c.heap);
    }
}
