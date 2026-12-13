#![expect(
    unsafe_code,
    reason = "testing C-ABI entrypoints across abi_gen, abi_gen_patch, abi_gen_wave, abi_keypath, and stack"
)]

use zed_rt::abi_gen::{
    zed_rt_frame_bank_free, zed_rt_frame_bank_get_abs, zed_rt_frame_bank_get_rel,
    zed_rt_frame_bank_new, zed_rt_frame_bank_push, zed_rt_frame_ring_free,
    zed_rt_frame_ring_get_abs, zed_rt_frame_ring_get_rel, zed_rt_frame_ring_len,
    zed_rt_frame_ring_new, zed_rt_frame_ring_push, zed_rt_frame_ring_push_sentinel,
    zed_rt_frame_ring_retained, zed_rt_frame_ring_snapshot,
};
use zed_rt::abi_gen_patch::{zed_rt_pmap_patch, zed_rt_pvec_patch, zed_rt_pvec_splice};
use zed_rt::abi_gen_wave::{
    zed_rt_wavefront_edit_distance, zed_rt_wavefront_grid_2d_run, zed_rt_wavefront_hyperplane_run,
    zed_rt_wavefront_stencil_1d_run,
};
use zed_rt::abi_keypath::{
    zed_rt_keypath_entries, zed_rt_keypath_origin, zed_rt_keypath_origin_show,
    zed_rt_keypath_shard, zed_rt_keypath_show,
};
use zed_rt::{
    FrameBank, FrameRetention, FrameRing, MemoryPortHost, OwnedWord, PmuError, PortCaps,
    RC_COUNT_MASK, RcHeader, RtContext, RtHeap, Word, builtin_atom, tag,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;
type UpdTrampFn = unsafe extern "C" fn(*mut RtContext, u64, u64, *const Word, usize) -> Word;

const ATOMS: [u32; 7] = [0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007];
const FLAG_RANKED: u32 = 1 << 1;
const FLAG_ARRAY_EDITS: u32 = 1 << 2;
const FLAG_CHECK_OOB: u32 = 1 << 3;

#[repr(C, align(8))]
struct UpdDesc {
    tail_fn: usize,
    c_fn: Option<UpdTrampFn>,
}

unsafe extern "C" fn add_one_upd(
    _ctx: *mut RtContext,
    _tag: u64,
    _payload: u64,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    // SAFETY: Caller passes 1 owned Word.
    let args = unsafe { std::slice::from_raw_parts(args_ptr, args_len) };
    Word::int(args[0].as_int().unwrap_or(0) + 1)
}

unsafe extern "C" fn return_missing_upd(
    _ctx: *mut RtContext,
    _tag: u64,
    _payload: u64,
    _args_ptr: *const Word,
    _args_len: usize,
) -> Word {
    Word::atom(ATOMS[5])
}

static TAGGED_ADD_ONE: UpdDesc = UpdDesc {
    tail_fn: 0,
    c_fn: Some(add_one_upd),
};

static ZERO_UPD_DESC: UpdDesc = UpdDesc {
    tail_fn: 0,
    c_fn: None,
};

fn null_heap_word() -> Word {
    // SAFETY: `RtHeap::ptr_of` checks `NonNull::new` and returns `Err(NotHeapPtr)` without dereferencing.
    unsafe { Word::from_raw_parts(tag::HEAP_PTR, 0) }
}

fn release_if_heap(heap: &mut RtHeap, w: Word) {
    if w.is_heap_ptr() {
        // SAFETY: `w` is an owned heap word returned by a C-ABI entrypoint on `heap`.
        let _ = unsafe { heap.dec_rc(w) };
    }
}

fn swap_rc(w: Word, new_rc: u64) -> Result<u64, Box<dyn std::error::Error>> {
    if !w.is_heap_ptr() {
        return Err("not heap word".into());
    }
    let addr = w.payload_bits() as usize;
    // SAFETY: Test holds exclusive `&mut ctx`; `RcHeader.refcount` is `AtomicU64`.
    let hdr = unsafe { &*(std::ptr::with_exposed_provenance::<RcHeader>(addr)) };
    Ok(hdr
        .refcount
        .swap(new_rc, std::sync::atomic::Ordering::Relaxed))
}

fn alloc_pam_owned(
    heap: &mut RtHeap,
    items: &[&OwnedWord],
) -> Result<OwnedWord, Box<dyn std::error::Error>> {
    let raw: Vec<Word> = items.iter().map(|o| o.as_raw_word()).collect();
    // SAFETY: All items in `raw` are live owned words on `heap`.
    let w = unsafe { heap.alloc_pam_seq(&raw)? };
    // SAFETY: `w` is freshly allocated on `heap` with RC=1.
    Ok(unsafe { OwnedWord::from_raw_word(heap, w)? })
}

#[test]
fn abi_gen_patch_and_map_splice_full_paths() -> TestRes {
    let mut ctx = RtContext::new(256);
    let ctx_ptr = std::ptr::from_mut(&mut ctx);

    let set_99 = ctx
        .heap
        .alloc_atom_payload_owned(ATOMS[0], &OwnedWord::int(99))?;
    let set_77 = ctx
        .heap
        .alloc_atom_payload_owned(ATOMS[0], &OwnedWord::int(77))?;
    let ins_55 = ctx
        .heap
        .alloc_atom_payload_owned(ATOMS[1], &OwnedWord::int(55))?;
    let del_a = OwnedWord::atom(ATOMS[2]);
    let ign_a = OwnedWord::atom(0x9999);
    let clo_even = ctx
        .heap
        .alloc_closure_owned(add_one_upd as *const () as usize, 1, &[])?;
    let clo_tagged =
        ctx.heap
            .alloc_closure_owned((&raw const TAGGED_ADD_ONE as usize) | 1, 1, &[])?;
    let clo_zero = ctx.heap.alloc_closure_owned(0, 1, &[])?;
    let clo_zero_desc =
        ctx.heap
            .alloc_closure_owned((&raw const ZERO_UPD_DESC as usize) | 1, 1, &[])?;
    let clo_miss =
        ctx.heap
            .alloc_closure_owned(return_missing_upd as *const () as usize, 1, &[])?;
    let upd_even = ctx.heap.alloc_atom_payload_owned(ATOMS[3], &clo_even)?;
    let upd_tagged = ctx.heap.alloc_atom_payload_owned(ATOMS[3], &clo_tagged)?;
    let upd_zero = ctx.heap.alloc_atom_payload_owned(ATOMS[3], &clo_zero)?;
    let upd_zero_desc = ctx
        .heap
        .alloc_atom_payload_owned(ATOMS[3], &clo_zero_desc)?;
    let upd_bad_clo = ctx
        .heap
        .alloc_atom_payload_owned(ATOMS[3], &OwnedWord::int(5))?;
    let upd_miss = ctx.heap.alloc_atom_payload_owned(ATOMS[3], &clo_miss)?;

    let i0 = OwnedWord::int(0);
    let i1 = OwnedWord::int(1);
    let i2 = OwnedWord::int(2);
    let i10 = OwnedWord::int(10);
    let im1 = OwnedWord::int(-1);
    let arr = ctx.heap.alloc_array_owned(&[&i10, &i2])?;
    let pv = ctx.heap.alloc_pvec_owned(&[&i10, &i2])?;
    let pam = alloc_pam_owned(&mut ctx.heap, &[&i10, &i2])?;
    let empty_map = ctx.heap.alloc_pmap_owned(&[])?;
    let rope = ctx.heap.alloc_rope_str_owned("k-heap-saturated-rope")?;

    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            pv.as_raw_word(),
            Word::atom(0x3333),
            0,
            std::ptr::null(),
        )
    };
    assert_eq!(r.as_atom(), Some(0x3333));
    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            rope.as_raw_word(),
            empty_map.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    assert_eq!(r.as_atom(), Some(builtin_atom::TYPE_MISMATCH));
    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            arr.as_raw_word(),
            rope.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    assert_eq!(r.as_atom(), Some(builtin_atom::TYPE_MISMATCH));
    // SAFETY: Valid `ctx_ptr` and live words.
    let r_arr = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            arr.as_raw_word(),
            empty_map.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r_arr);
    // SAFETY: Valid `ctx_ptr` and live words.
    let r_pam = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            pam.as_raw_word(),
            empty_map.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r_pam);

    let bad_key_d = ctx.heap.alloc_pmap_owned(&[(&rope, &set_99)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_patch(
                ctx_ptr,
                pv.as_raw_word(),
                bad_key_d.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(ATOMS[6])
    );
    ctx.heap.release(bad_key_d)?;

    let bad_list_d = ctx.heap.alloc_pmap_owned(&[(&i0, &rope)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_patch(
                ctx_ptr,
                pv.as_raw_word(),
                bad_list_d.as_raw_word(),
                FLAG_ARRAY_EDITS,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    ctx.heap.release(bad_list_d)?;

    let ranked_ops = ctx
        .heap
        .alloc_pmap_owned(&[(&i0, &set_99), (&i1, &ign_a)])?;
    let pvec_ops = ctx
        .heap
        .alloc_pvec_owned(&[&set_77, &upd_tagged, &ins_55, &del_a, &ign_a])?;
    let pam_ops = alloc_pam_owned(&mut ctx.heap, &[&upd_zero, &upd_zero_desc, &upd_bad_clo])?;
    let d_ranked = ctx
        .heap
        .alloc_pmap_owned(&[(&i0, &ranked_ops), (&i10, &ranked_ops)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            pv.as_raw_word(),
            d_ranked.as_raw_word(),
            FLAG_RANKED,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r);

    let d_pvec_ops = ctx
        .heap
        .alloc_pmap_owned(&[(&i0, &pvec_ops), (&i1, &pam_ops)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            pv.as_raw_word(),
            d_pvec_ops.as_raw_word(),
            FLAG_ARRAY_EDITS,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r);

    let ign_only = ctx.heap.alloc_pmap_owned(&[(&i0, &ign_a)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            pv.as_raw_word(),
            ign_only.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r);
    ctx.heap.release(ign_only)?;
    ctx.heap.release(d_pvec_ops)?;
    ctx.heap.release(d_ranked)?;
    ctx.heap.release(pam_ops)?;
    ctx.heap.release(pvec_ops)?;
    ctx.heap.release(ranked_ops)?;

    let ex_a = OwnedWord::atom(ATOMS[4]);
    let m_base = ctx
        .heap
        .alloc_pmap_owned(&[(&i0, &i10), (&i1, &ex_a), (&i2, &i10)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pmap_patch(
                ctx_ptr,
                m_base.as_raw_word(),
                Word::atom(0x4444),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(0x4444)
    );
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pmap_patch(
                ctx_ptr,
                rope.as_raw_word(),
                empty_map.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pmap_patch(
                ctx_ptr,
                m_base.as_raw_word(),
                rope.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pmap_patch(
            ctx_ptr,
            m_base.as_raw_word(),
            empty_map.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r);
    let m_bad_el = ctx.heap.alloc_pmap_owned(&[(&i0, &rope)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pmap_patch(
                ctx_ptr,
                m_base.as_raw_word(),
                m_bad_el.as_raw_word(),
                FLAG_ARRAY_EDITS,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    ctx.heap.release(m_bad_el)?;

    let no_upd_ops = ctx.heap.alloc_array_owned(&[&set_99, &ign_a])?;
    let u_del = ctx.heap.alloc_array_owned(&[&set_77, &upd_even, &del_a])?;
    let u_fail = ctx
        .heap
        .alloc_array_owned(&[&upd_even, &set_99, &ins_55, &ign_a])?;
    let u_miss = ctx.heap.alloc_array_owned(&[&upd_miss])?;
    let u_abs_stay = ctx.heap.alloc_array_owned(&[&ins_55, &upd_even, &del_a])?;
    let u_abs_fail = ctx.heap.alloc_array_owned(&[&upd_even])?;
    let m_delta = ctx.heap.alloc_pmap_owned(&[
        (&i0, &u_del),
        (&i1, &u_fail),
        (&i2, &u_miss),
        (&i10, &u_abs_stay),
        (&im1, &u_abs_fail),
        (&rope, &no_upd_ops),
    ])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    let m_out = unsafe {
        zed_rt_pmap_patch(
            ctx_ptr,
            m_base.as_raw_word(),
            m_delta.as_raw_word(),
            FLAG_ARRAY_EDITS,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, m_out);
    ctx.heap.release(m_delta)?;
    ctx.heap.release(u_abs_fail)?;
    ctx.heap.release(u_abs_stay)?;
    ctx.heap.release(u_miss)?;
    ctx.heap.release(u_fail)?;
    ctx.heap.release(u_del)?;
    ctx.heap.release(no_upd_ops)?;
    ctx.heap.release(m_base)?;

    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                pv.as_raw_word(),
                Word::atom(0x5555),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(0x5555)
    );
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                rope.as_raw_word(),
                empty_map.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                pv.as_raw_word(),
                rope.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pvec_splice(
            ctx_ptr,
            pv.as_raw_word(),
            empty_map.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r);

    let s_bad_key = ctx.heap.alloc_pmap_owned(&[(&rope, &del_a)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                pv.as_raw_word(),
                s_bad_key.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(ATOMS[6])
    );
    ctx.heap.release(s_bad_key)?;

    let s_bad_el = ctx.heap.alloc_pmap_owned(&[(&i0, &rope)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                pv.as_raw_word(),
                s_bad_el.as_raw_word(),
                FLAG_ARRAY_EDITS,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    ctx.heap.release(s_bad_el)?;

    let s_neg = ctx.heap.alloc_pmap_owned(&[(&im1, &del_a)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                pv.as_raw_word(),
                s_neg.as_raw_word(),
                FLAG_CHECK_OOB,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(ATOMS[6])
    );
    ctx.heap.release(s_neg)?;

    let sp_del = ctx.heap.alloc_array_owned(&[&ign_a, &del_a])?;
    let sp_ins = ctx.heap.alloc_array_owned(&[&ins_55])?;
    let s_mix = ctx
        .heap
        .alloc_pmap_owned(&[(&i0, &sp_del), (&i2, &sp_ins)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    let r = unsafe {
        zed_rt_pvec_splice(
            ctx_ptr,
            pv.as_raw_word(),
            s_mix.as_raw_word(),
            FLAG_ARRAY_EDITS,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r);
    let s_oob = ctx.heap.alloc_pmap_owned(&[(&i10, &sp_ins)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                pv.as_raw_word(),
                s_oob.as_raw_word(),
                FLAG_ARRAY_EDITS,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(ATOMS[6])
    );
    ctx.heap.release(s_oob)?;
    ctx.heap.release(s_mix)?;
    ctx.heap.release(sp_ins)?;
    ctx.heap.release(sp_del)?;

    // Extra coverage for abi_gen_patch & abi_gen_patch_map:
    // 1. AtomPayload propagation (L101) & refcount-overflow propagation (L114)
    let user_ap = ctx.heap.alloc_atom_payload_owned(0x4001, &i1)?;
    // SAFETY: Valid `ctx_ptr` and live words.
    let r_ap = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            user_ap.as_raw_word(),
            empty_map.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r_ap);
    let old_rc = swap_rc(user_ap.as_raw_word(), RC_COUNT_MASK)?;
    // SAFETY: Valid `ctx_ptr`; saturated RC fails `inc_rc_inner` cleanly.
    let r_ap_err = unsafe {
        zed_rt_pvec_patch(
            ctx_ptr,
            user_ap.as_raw_word(),
            empty_map.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        )
    };
    assert!(r_ap_err.as_atom().is_some());
    let _ = swap_rc(user_ap.as_raw_word(), old_rc)?;
    ctx.heap.release(user_ap)?;

    // 2. Scalar base, FLAG_RANKED non-pmap edit, FLAG_ARRAY_EDITS scalar edit
    // SAFETY: Valid `ctx_ptr` and scalar base.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_patch(
                ctx_ptr,
                Word::int(5),
                empty_map.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    let bad_rk = ctx.heap.alloc_pmap_owned(&[(&i0, &rope)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_patch(
                ctx_ptr,
                pv.as_raw_word(),
                bad_rk.as_raw_word(),
                FLAG_RANKED,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    ctx.heap.release(bad_rk)?;
    let bad_sc = ctx.heap.alloc_pmap_owned(&[(&i0, &i1)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_patch(
                ctx_ptr,
                pv.as_raw_word(),
                bad_sc.as_raw_word(),
                FLAG_ARRAY_EDITS,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    ctx.heap.release(bad_sc)?;

    // 3. Saturated RC_COUNT_MASK - 1 on empty-delta fast path hits |e| error_atom(&e) in pvec_patch, pmap_patch, pvec_splice!
    let prev = swap_rc(pv.as_raw_word(), RC_COUNT_MASK - 1)?;
    // SAFETY: Valid `ctx_ptr`; `retain_owned_pvec` reaches RC_COUNT_MASK, empty-delta `retain_owned` fails cleanly!
    assert!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_patch(
                ctx_ptr,
                pv.as_raw_word(),
                empty_map.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom()
        .is_some()
    );
    // SAFETY: Valid `ctx_ptr`; empty-delta `retain_owned` in `run_pvec_splice_inner` fails cleanly!
    assert!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                pv.as_raw_word(),
                empty_map.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom()
        .is_some()
    );
    let _ = swap_rc(pv.as_raw_word(), prev)?;

    let m_sat = ctx.heap.alloc_pmap_owned(&[(&i0, &rope)])?;
    let m_prev = swap_rc(m_sat.as_raw_word(), RC_COUNT_MASK)?;
    // SAFETY: Valid `ctx_ptr`; saturated `m_sat` hits L66 ALLOC_FAILED in `zed_rt_pmap_patch`.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pmap_patch(
                ctx_ptr,
                m_sat.as_raw_word(),
                empty_map.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(builtin_atom::ALLOC_FAILED)
    );
    let _ = swap_rc(m_sat.as_raw_word(), RC_COUNT_MASK - 1)?;
    // SAFETY: Valid `ctx_ptr`; empty-delta `retain_owned` hits L87 closure in `run_pmap_patch_inner`.
    assert!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pmap_patch(
                ctx_ptr,
                m_sat.as_raw_word(),
                empty_map.as_raw_word(),
                0,
                ATOMS.as_ptr(),
            )
        }
        .as_atom()
        .is_some()
    );
    let _ = swap_rc(m_sat.as_raw_word(), m_prev)?;

    // 4. Saturated element in pvec/pmap/splice hits retain_owned_word & invoke_update_closure error paths!
    let pv_r = ctx.heap.alloc_pvec_owned(&[&rope])?;
    let set_r = ctx.heap.alloc_atom_payload_owned(ATOMS[0], &rope)?;
    let ins_r = ctx.heap.alloc_atom_payload_owned(ATOMS[1], &rope)?;
    let d_pv_r = ctx.heap.alloc_pmap_owned(&[(&i0, &set_r)])?;
    let d_pv_u = ctx.heap.alloc_pmap_owned(&[(&i0, &upd_even)])?;
    let ops_sr = ctx.heap.alloc_array_owned(&[&set_r, &upd_even])?;
    let ops_ir = ctx.heap.alloc_array_owned(&[&ins_r, &upd_even])?;
    let d_m_sr = ctx.heap.alloc_pmap_owned(&[(&i0, &ops_sr)])?;
    let d_m_ir = ctx.heap.alloc_pmap_owned(&[(&i1, &ops_ir)])?;
    let d_m_no_s = ctx.heap.alloc_pmap_owned(&[(&i1, &set_r)])?;
    let d_m_no_i = ctx.heap.alloc_pmap_owned(&[(&i1, &ins_r)])?;
    let d_m_k = ctx.heap.alloc_pmap_owned(&[(&rope, &set_99)])?;
    let r_prev = swap_rc(rope.as_raw_word(), RC_COUNT_MASK)?;
    // SAFETY: Valid `ctx_ptr`; saturated `rope` cleanly fails `inc_rc_inner` on every staging path!
    unsafe {
        let _ = zed_rt_pvec_patch(
            ctx_ptr,
            pv_r.as_raw_word(),
            d_pv_r.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        let _ = zed_rt_pvec_patch(
            ctx_ptr,
            pv_r.as_raw_word(),
            d_pv_u.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        let _ = zed_rt_pmap_patch(
            ctx_ptr,
            m_sat.as_raw_word(),
            d_m_k.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        let _ = zed_rt_pmap_patch(
            ctx_ptr,
            m_sat.as_raw_word(),
            d_m_no_s.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        let _ = zed_rt_pmap_patch(
            ctx_ptr,
            m_sat.as_raw_word(),
            d_m_no_i.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        let _ = zed_rt_pmap_patch(
            ctx_ptr,
            m_sat.as_raw_word(),
            d_m_sr.as_raw_word(),
            FLAG_ARRAY_EDITS,
            ATOMS.as_ptr(),
        );
        let _ = zed_rt_pmap_patch(
            ctx_ptr,
            m_sat.as_raw_word(),
            d_m_ir.as_raw_word(),
            FLAG_ARRAY_EDITS,
            ATOMS.as_ptr(),
        );
        let _ = zed_rt_pvec_splice(
            ctx_ptr,
            pv_r.as_raw_word(),
            d_pv_r.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        let _ = zed_rt_pvec_splice(
            ctx_ptr,
            pv_r.as_raw_word(),
            d_m_no_i.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
    }
    // Also hit abi_gen_patch L225 (`invoke_update_closure` inc_rc_inner fail via RC_COUNT_MASK - 1),
    // L399 (`resolve_array_entry` Set(sat) after Update), L131 (unknown AtomPayload tag), L175 (saturated pv base)!
    let _ = swap_rc(rope.as_raw_word(), RC_COUNT_MASK - 1)?;
    // SAFETY: `retain_owned_word` bumps `rope` to RC_COUNT_MASK, then `invoke_update_closure` hits L225!
    unsafe {
        let r_225 = zed_rt_pvec_patch(
            ctx_ptr,
            pv_r.as_raw_word(),
            d_pv_u.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        release_if_heap(&mut ctx.heap, r_225);
    }
    let _ = swap_rc(rope.as_raw_word(), RC_COUNT_MASK)?;
    // SAFETY: `pv` has int(10), so `ops_sr = [Set(sat_rope), Update]` fails on L399!
    unsafe {
        let _ = zed_rt_pvec_patch(
            ctx_ptr,
            pv.as_raw_word(),
            d_m_sr.as_raw_word(),
            FLAG_ARRAY_EDITS,
            ATOMS.as_ptr(),
        );
    }
    let _ = swap_rc(rope.as_raw_word(), r_prev)?;
    let unk_ap = ctx.heap.alloc_atom_payload_owned(0x8888, &i1)?;
    let d_unk_ap = ctx.heap.alloc_pmap_owned(&[(&i0, &unk_ap)])?;
    let pv_prev = swap_rc(pv_r.as_raw_word(), RC_COUNT_MASK)?;
    // SAFETY: Valid `ctx_ptr`; saturated `pv_r` hits L175, unknown AtomPayload hits L131!
    unsafe {
        let _ = zed_rt_pvec_patch(
            ctx_ptr,
            pv_r.as_raw_word(),
            empty_map.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        let r_unk = zed_rt_pvec_patch(
            ctx_ptr,
            pv.as_raw_word(),
            d_unk_ap.as_raw_word(),
            0,
            ATOMS.as_ptr(),
        );
        release_if_heap(&mut ctx.heap, r_unk);
    }
    let _ = swap_rc(pv_r.as_raw_word(), pv_prev)?;
    ctx.heap.release(d_unk_ap)?;
    ctx.heap.release(unk_ap)?;
    for w in [
        d_m_k, d_m_no_i, d_m_no_s, d_m_ir, d_m_sr, ops_ir, ops_sr, d_pv_u, d_pv_r, ins_r, set_r,
        pv_r, m_sat,
    ] {
        ctx.heap.release(w)?;
    }

    // 5. FLAG_CHECK_OOB with idx == len (Insert allowed vs Set rejected) -> hits splice_ops_in_bounds closure (L370)!
    let app_ins = ctx.heap.alloc_pmap_owned(&[(&i2, &ins_55)])?;
    let app_set = ctx.heap.alloc_pmap_owned(&[(&i2, &set_99)])?;
    // SAFETY: Valid `ctx_ptr` and live words.
    let r_app_ok = unsafe {
        zed_rt_pvec_splice(
            ctx_ptr,
            pv.as_raw_word(),
            app_ins.as_raw_word(),
            FLAG_CHECK_OOB,
            ATOMS.as_ptr(),
        )
    };
    release_if_heap(&mut ctx.heap, r_app_ok);
    // SAFETY: Valid `ctx_ptr` and live words.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_pvec_splice(
                ctx_ptr,
                pv.as_raw_word(),
                app_set.as_raw_word(),
                FLAG_CHECK_OOB,
                ATOMS.as_ptr(),
            )
        }
        .as_atom(),
        Some(ATOMS[6])
    );
    ctx.heap.release(app_set)?;
    ctx.heap.release(app_ins)?;

    // 6. Tight-heap OOM during patch_pvec_owned / patch_pmap_owned / splice_pvec_owned -> hits patch_err_atom!
    let mut octx = RtContext::with_limits(64, 4096);
    let op = std::ptr::from_mut(&mut octx);
    let opv = octx.heap.alloc_pvec_owned(&[&i0, &i1])?;
    let oarr = octx.heap.alloc_array_owned(&[&i0, &i1])?;
    let opam = alloc_pam_owned(&mut octx.heap, &[&i0, &i1])?;
    let omap = octx.heap.alloc_pmap_owned(&[(&i0, &i1)])?;
    let oset = octx.heap.alloc_atom_payload_owned(ATOMS[0], &i10)?;
    let odel = octx.heap.alloc_pmap_owned(&[(&i0, &oset)])?;
    let mut fillers = Vec::new();
    while let Ok(f) = octx.heap.alloc_bytes_owned(&[0u8; 32]) {
        fillers.push(f);
    }
    // SAFETY: Valid `octx`; heap is full so patch/splice return PatchError::Rt(OutOfMemory) -> patch_err_atom!
    unsafe {
        assert_eq!(
            zed_rt_pvec_patch(op, opv.as_raw_word(), odel.as_raw_word(), 0, ATOMS.as_ptr())
                .as_atom(),
            Some(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(
            zed_rt_pvec_patch(
                op,
                oarr.as_raw_word(),
                odel.as_raw_word(),
                0,
                ATOMS.as_ptr()
            )
            .as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_pvec_patch(
                op,
                opam.as_raw_word(),
                odel.as_raw_word(),
                0,
                ATOMS.as_ptr()
            )
            .as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_pmap_patch(
                op,
                omap.as_raw_word(),
                odel.as_raw_word(),
                0,
                ATOMS.as_ptr()
            )
            .as_atom(),
            Some(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(
            zed_rt_pvec_splice(op, opv.as_raw_word(), odel.as_raw_word(), 0, ATOMS.as_ptr())
                .as_atom(),
            Some(builtin_atom::ALLOC_FAILED)
        );
    }
    for f in fillers {
        octx.heap.release(f)?;
    }
    for w in [odel, oset, omap, opam, oarr, opv] {
        octx.heap.release(w)?;
    }
    assert_eq!(octx.heap.live_objects(), 0);

    for w in [
        rope,
        empty_map,
        pam,
        pv,
        arr,
        upd_miss,
        upd_bad_clo,
        upd_zero_desc,
        upd_zero,
        upd_tagged,
        upd_even,
        clo_miss,
        clo_zero_desc,
        clo_zero,
        clo_tagged,
        clo_even,
        ins_55,
        set_77,
        set_99,
    ] {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

unsafe extern "C" fn wave_fail_cb(
    coords_ptr: *const usize,
    _dims: usize,
    _flat_idx: usize,
    _grid_ptr: *const i64,
    _env_ptr: *const u8,
    fail_atom_out: *mut i64,
) -> i64 {
    // SAFETY: Valid coords and local fail_atom_out provided by runtime.
    let c0 = unsafe { *coords_ptr };
    if c0 == 1 {
        // SAFETY: Valid out-pointer.
        unsafe { *fail_atom_out = 42 };
    }
    c0 as i64
}

unsafe extern "C" fn wave_ok_cb(
    _coords_ptr: *const usize,
    _dims: usize,
    flat_idx: usize,
    _grid_ptr: *const i64,
    _env_ptr: *const u8,
    _fail_atom_out: *mut i64,
) -> i64 {
    flat_idx as i64
}

#[test]
fn abi_gen_wave_and_abi_gen_error_paths() -> TestRes {
    let dims = [2usize, 2usize];
    let normal = [1i64, 1i64];
    let deps = [1i32, 0i32];
    let mut grid = [0i64; 4];
    let mut fw = 99usize;
    let mut fc = 99usize;

    // SAFETY: Valid slices and out-pointers.
    let rc_fail = unsafe {
        zed_rt_wavefront_hyperplane_run(
            dims.as_ptr(),
            2,
            normal.as_ptr(),
            deps.as_ptr(),
            1,
            grid.as_mut_ptr(),
            4,
            1,
            wave_fail_cb,
            std::ptr::null(),
            &raw mut fw,
            &raw mut fc,
        )
    };
    assert_eq!(rc_fail, 42);
    assert_ne!(fw, 99);
    assert_ne!(fc, 99);

    // SAFETY: Fail-closed invalid inputs.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                2,
                normal.as_ptr(),
                deps.as_ptr(),
                usize::MAX,
                grid.as_mut_ptr(),
                4,
                1,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );
    // SAFETY: Null dims checked fail-closed.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_hyperplane_run(
                std::ptr::null(),
                2,
                normal.as_ptr(),
                deps.as_ptr(),
                1,
                grid.as_mut_ptr(),
                4,
                1,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );
    // SAFETY: Zero grid_len checked fail-closed.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                2,
                normal.as_ptr(),
                deps.as_ptr(),
                1,
                grid.as_mut_ptr(),
                0,
                1,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );
    let zero_dims = [0usize, 2usize];
    // SAFETY: Zero dim causes HyperplanePlan::build error.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_hyperplane_run(
                zero_dims.as_ptr(),
                2,
                normal.as_ptr(),
                deps.as_ptr(),
                1,
                grid.as_mut_ptr(),
                4,
                1,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );
    // SAFETY: Valid shorter grid triggers GridLenMismatch error.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                2,
                normal.as_ptr(),
                deps.as_ptr(),
                1,
                grid.as_mut_ptr(),
                2,
                2,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );

    // SAFETY: Overflow dep_count.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_grid_2d_run(
                2,
                2,
                deps.as_ptr(),
                usize::MAX,
                1,
                1,
                grid.as_mut_ptr(),
                4,
                1,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );
    // SAFETY: Null deps.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_grid_2d_run(
                2,
                2,
                std::ptr::null(),
                1,
                1,
                1,
                grid.as_mut_ptr(),
                4,
                1,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );
    // SAFETY: Zero grid_len.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_grid_2d_run(
                2,
                2,
                deps.as_ptr(),
                1,
                1,
                1,
                grid.as_mut_ptr(),
                0,
                1,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );
    // SAFETY: Invalid tile size fails plan_wavefront_skew_2d.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_grid_2d_run(
                2,
                2,
                deps.as_ptr(),
                1,
                0,
                1,
                grid.as_mut_ptr(),
                4,
                1,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        -2
    );
    // SAFETY: Valid 2x2 grid with workers = 2.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_grid_2d_run(
                2,
                2,
                deps.as_ptr(),
                1,
                1,
                1,
                grid.as_mut_ptr(),
                4,
                2,
                wave_fail_cb,
                std::ptr::null(),
                &raw mut fw,
                &raw mut fc,
            )
        },
        42
    );

    let weights = [1i64, 2i64, 1i64];
    let mut sbuf = [1i64, 2, 3, 4];
    // SAFETY: Null weights.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_stencil_1d_run(4, 1, std::ptr::null(), 4, 1, 1, sbuf.as_mut_ptr(), 1)
        },
        -2
    );
    // SAFETY: Zero divisor.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_stencil_1d_run(4, 1, weights.as_ptr(), 0, 1, 1, sbuf.as_mut_ptr(), 1)
        },
        -2
    );
    // SAFETY: Valid 1D stencil with workers = 1.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_stencil_1d_run(4, 2, weights.as_ptr(), 4, 1, 1, sbuf.as_mut_ptr(), 1)
        },
        0
    );
    // SAFETY: Edit distance null pointer & valid workers = 1.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe { zed_rt_wavefront_edit_distance(std::ptr::null(), 3, b"abc".as_ptr(), 3, 1) },
        -2
    );
    // SAFETY: Valid edit distance.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe { zed_rt_wavefront_edit_distance(b"kitten".as_ptr(), 6, b"sitting".as_ptr(), 7, 1) },
        3
    );

    // Extra abi_gen_wave.rs paths: null fail out-ptrs, workers > MAX_HEARTBEAT_WORKERS, halo >= width!
    // SAFETY: Valid slices with null fail out-ptrs.
    assert_eq!(
        // SAFETY: All FFI pointers passed to `zed-rt` ABI entrypoints are valid test allocations (or deliberately null to verify fail-closed checks).
        unsafe {
            zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                2,
                normal.as_ptr(),
                deps.as_ptr(),
                1,
                grid.as_mut_ptr(),
                4,
                1,
                wave_fail_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        },
        42
    );
    // SAFETY: Invalid huge worker count hits `HeartbeatScheduler::new` error across all 4 entrypoints.
    unsafe {
        assert_eq!(
            zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                2,
                normal.as_ptr(),
                deps.as_ptr(),
                1,
                grid.as_mut_ptr(),
                4,
                10_000,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            ),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_grid_2d_run(
                2,
                2,
                deps.as_ptr(),
                1,
                1,
                1,
                grid.as_mut_ptr(),
                4,
                10_000,
                wave_ok_cb,
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            ),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(
                4,
                1,
                weights.as_ptr(),
                4,
                1,
                1,
                sbuf.as_mut_ptr(),
                10_000
            ),
            -2
        );
        let _ =
            zed_rt_wavefront_stencil_1d_run(1, 1, weights.as_ptr(), 4, 5, 1, sbuf.as_mut_ptr(), 1);
        assert_eq!(
            zed_rt_wavefront_edit_distance(b"a".as_ptr(), 1, b"b".as_ptr(), 1, 10_000),
            -2
        );
    }

    // abi_gen.rs error paths
    let mut ctx = RtContext::new(256);
    let ctx_ptr = std::ptr::from_mut(&mut ctx);
    let mut ctx2 = RtContext::new(256);
    let other_rope = ctx2.heap.alloc_rope_str_owned("other")?;
    let local_rope = ctx.heap.alloc_rope_str_owned("local")?;

    let ring = zed_rt_frame_ring_new(1, 2, 2);
    assert!(!ring.is_null());
    let one_w = [Word::int(1)];
    // SAFETY: Valid ctx and ring.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_ring_push(ctx_ptr, ring, one_w.as_ptr(), 1) }.as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    let bad_w = [null_heap_word(), Word::int(2)];
    // SAFETY: Valid ctx and ring; null_heap_word safely returns NotHeapPtr.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_ring_push(ctx_ptr, ring, bad_w.as_ptr(), 2) }.as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid ctx and ring.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_ring_push_sentinel(ctx_ptr, ring, one_w.as_ptr(), 1) }.as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid ctx and ring.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_ring_push_sentinel(ctx_ptr, ring, bad_w.as_ptr(), 2) }.as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    let ok_w = [local_rope.as_raw_word(), Word::int(5)];
    // SAFETY: Valid ctx and ring.
    assert!(unsafe { zed_rt_frame_ring_push_sentinel(ctx_ptr, ring, ok_w.as_ptr(), 2) }.is_unit());
    // SAFETY: Valid ctx and ring.
    assert!(unsafe { zed_rt_frame_ring_push(ctx_ptr, ring, ok_w.as_ptr(), 2) }.is_unit());
    // SAFETY: Valid ctx and ring.
    assert!(unsafe { zed_rt_frame_ring_push_sentinel(ctx_ptr, ring, ok_w.as_ptr(), 2) }.is_unit());
    // SAFETY: Valid ctx and ring.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_ring_get_rel(ctx_ptr, ring, 99, 0, 0x7001) }.as_atom(),
        Some(0x7001)
    );
    // SAFETY: Valid ctx and ring.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_ring_get_abs(ctx_ptr, ring, 99, 0, 0x7002) }.as_atom(),
        Some(0x7002)
    );
    // SAFETY: Null pointers handled fail-closed.
    assert_eq!(unsafe { zed_rt_frame_ring_len(std::ptr::null()) }, 0);
    // SAFETY: Null pointer handled fail-closed.
    assert_eq!(unsafe { zed_rt_frame_ring_retained(std::ptr::null()) }, 0);
    // SAFETY: Null ring handled fail-closed.
    unsafe { zed_rt_frame_ring_free(ctx_ptr, std::ptr::null_mut()) };
    // SAFETY: Valid ctx2 and ring belonging to ctx -> CrossHeapMismatch.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_ring_snapshot(std::ptr::from_mut(&mut ctx2), ring) }.as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid ctx and ring.
    let snap = unsafe { zed_rt_frame_ring_snapshot(ctx_ptr, ring) };
    release_if_heap(&mut ctx.heap, snap);
    // SAFETY: Free ring into owning ctx.
    unsafe { zed_rt_frame_ring_free(ctx_ptr, ring) };

    // SAFETY: Null pointers handled fail-closed.
    assert!(unsafe { zed_rt_frame_bank_new(std::ptr::null(), std::ptr::null(), 1) }.is_null());
    let bad_tags = [1u8];
    let bad_caps = [0u32];
    // SAFETY: Valid slices.
    assert!(unsafe { zed_rt_frame_bank_new(bad_tags.as_ptr(), bad_caps.as_ptr(), 1) }.is_null());

    let tags = [0u8, 3u8];
    let caps = [0u32, 0u32];
    // SAFETY: Valid slices.
    let bank = unsafe { zed_rt_frame_bank_new(tags.as_ptr(), caps.as_ptr(), 2) };
    assert!(!bank.is_null());
    // SAFETY: Null bank handled fail-closed.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_bank_push(ctx_ptr, std::ptr::null_mut(), ok_w.as_ptr(), 2) }
            .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid ctx and bank.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_bank_push(ctx_ptr, bank, one_w.as_ptr(), 1) }.as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid ctx and bank.
    assert!(unsafe { zed_rt_frame_bank_push(ctx_ptr, bank, ok_w.as_ptr(), 2) }.is_unit());
    // SAFETY: Valid ctx2 (wrong heap) and bank.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_bank_push(std::ptr::from_mut(&mut ctx2), bank, ok_w.as_ptr(), 2) }
            .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    // SAFETY: Valid ctx and bank.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_bank_get_rel(ctx_ptr, bank, 9, 1, 0x7003) }.as_atom(),
        Some(0x7003)
    );
    // SAFETY: Valid ctx and bank.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all ABI input pointers are valid test allocations (or deliberately null/invalid handles to test fail-closed ABI error paths).
        unsafe { zed_rt_frame_bank_get_abs(ctx_ptr, bank, 9, 0, 0x7004) }.as_atom(),
        Some(0x7004)
    );
    // SAFETY: Null bank handled fail-closed.
    unsafe { zed_rt_frame_bank_free(ctx_ptr, std::ptr::null_mut()) };
    // SAFETY: Free bank into owning ctx.
    unsafe { zed_rt_frame_bank_free(ctx_ptr, bank) };

    ctx2.heap.release(other_rope)?;
    ctx.heap.release(local_rope)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx2.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn keypath_fmt_shard_abi_frame_ring_and_stack_gaps() -> TestRes {
    let mut ctx = RtContext::new(256);
    let ctx_ptr = std::ptr::from_mut(&mut ctx);

    // 1. keypath_fmt.rs + abi_keypath.rs error paths (including DAG rope OOM for rope_to_string_inner!)
    let bad_field = [Word::unit(), Word::int(2), Word::int(99)];
    // SAFETY: Valid ctx and stack slice.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all descriptor/slice pointers are valid for the duration of this FFI call (or deliberately null to test fail-closed ABI guards).
        unsafe { zed_rt_keypath_show(ctx_ptr, bad_field.as_ptr(), bad_field.len()) }.as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    let bad_key = [Word::unit(), Word::int(0), null_heap_word()];
    // SAFETY: Valid ctx and stack slice; null_heap_word safely fails in header_inner.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all descriptor/slice pointers are valid for the duration of this FFI call (or deliberately null to test fail-closed ABI guards).
        unsafe { zed_rt_keypath_show(ctx_ptr, bad_key.as_ptr(), bad_key.len()) }.as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );

    // Build a 58-node DAG rope of logical length 64 * 2^57 = 2^63 bytes (> isize::MAX)
    // so `rope_to_string_inner` safely returns `Err(OutOfMemory)` inside `push_word_diag`!
    let mut big_rope = ctx.heap.alloc_rope_str(&"a".repeat(64))?;
    for _ in 0..57 {
        // SAFETY: `big_rope` is a live rope on `ctx.heap`.
        let next = unsafe { ctx.heap.rope_concat(big_rope, big_rope)? };
        // SAFETY: Release old handle after concat retains it internally.
        unsafe { ctx.heap.dec_rc(big_rope)? };
        big_rope = next;
    }
    let big_rope_args = [Word::unit(), Word::int(0), big_rope];
    // SAFETY: Valid ctx and live DAG rope.
    let big_res =
        unsafe { zed_rt_keypath_show(ctx_ptr, big_rope_args.as_ptr(), big_rope_args.len()) };
    assert_eq!(big_res.as_atom(), Some(builtin_atom::ALLOC_FAILED));

    // Also use `big_rope` & `null_heap_word()` to hit keypath_shard.rs error regions!
    let nh = null_heap_word();
    let plen_w = Word::int(8);
    let sc_w = Word::int(16);
    // SAFETY: Allocate tuples/sets/maps containing `big_rope` or `nh` and clean up!
    unsafe {
        let tup_big = ctx.heap.alloc_tuple(&[big_rope])?;
        let r2 = zed_rt_keypath_shard(
            ctx_ptr,
            tup_big.tag(),
            tup_big.payload_bits(),
            plen_w.tag(),
            plen_w.payload_bits(),
            sc_w.tag(),
            sc_w.payload_bits(),
        );
        assert_eq!(r2.as_atom(), Some(builtin_atom::ALLOC_FAILED));
        ctx.heap.dec_rc(tup_big)?;

        // collect_keypath_entries: null_heap_word (L292), empty top-level PMap (L347),
        // PSet with big_rope (L299+L368), PMap with big_rope -> int (L340), PMap with big_rope -> empty PMap (L346)
        assert_eq!(
            zed_rt_keypath_entries(ctx_ptr, 0, nh.tag(), nh.payload_bits()).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        let emp_top = ctx.heap.alloc_pmap(&[])?;
        let emp_out = zed_rt_keypath_entries(ctx_ptr, 0, emp_top.tag(), emp_top.payload_bits());
        release_if_heap(&mut ctx.heap, emp_out);

        let ps_big = ctx.heap.alloc_pset(&[big_rope])?;
        assert_eq!(
            zed_rt_keypath_entries(ctx_ptr, 0, ps_big.tag(), ps_big.payload_bits()).as_atom(),
            Some(builtin_atom::ALLOC_FAILED)
        );
        ctx.heap.dec_rc(ps_big)?;

        let pm_leaf_big = ctx.heap.alloc_pmap(&[(big_rope, Word::int(1))])?;
        assert_eq!(
            zed_rt_keypath_entries(ctx_ptr, 0, pm_leaf_big.tag(), pm_leaf_big.payload_bits())
                .as_atom(),
            Some(builtin_atom::ALLOC_FAILED)
        );
        ctx.heap.dec_rc(pm_leaf_big)?;

        let pm_emp_big = ctx.heap.alloc_pmap(&[(big_rope, emp_top)])?;
        assert_eq!(
            zed_rt_keypath_entries(ctx_ptr, 0, pm_emp_big.tag(), pm_emp_big.payload_bits())
                .as_atom(),
            Some(builtin_atom::ALLOC_FAILED)
        );
        ctx.heap.dec_rc(pm_emp_big)?;
        ctx.heap.dec_rc(emp_top)?;
        ctx.heap.dec_rc(big_rope)?;
    }

    // Exact tight-heap OOM for abi_keypath.rs closures (L41, L87, L92-93, L99, L226, L233)!
    {
        let mut s_oom = RtContext::with_limits(64, 16);
        let sa = [
            Word::unit(),
            Word::int(0),
            Word::int(123456),
            Word::int(789012),
            Word::int(345678),
        ];
        // SAFETY: Valid `s_oom`; 16-byte limit forces `alloc_rope_str` OOM on L41!
        assert_eq!(
            // SAFETY: `ctx_ptr` and all descriptor/slice pointers are valid for the duration of this FFI call (or deliberately null to test fail-closed ABI guards).
            unsafe { zed_rt_keypath_show(std::ptr::from_mut(&mut s_oom), sa.as_ptr(), sa.len()) }
                .as_atom(),
            Some(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(s_oom.heap.live_objects(), 0);
    }
    let mut base_kp = RtContext::new(64);
    let ba = base_kp
        .heap
        .alloc_rope_str_owned("anchor_text_long_enough")?;
    let bk = base_kp.heap.alloc_rope_str_owned("value_kind_label")?;
    let orig_live = base_kp.heap.stats().live_bytes;
    base_kp.heap.release(bk)?;
    base_kp.heap.release(ba)?;
    for delta in [0u64, 48, 80, 112, 144, 176] {
        let mut octx = RtContext::with_limits(64, orig_live + delta);
        let op = std::ptr::from_mut(&mut octx);
        let a = octx.heap.alloc_rope_str_owned("anchor_text_long_enough")?;
        let k = octx.heap.alloc_rope_str_owned("value_kind_label")?;
        let oargs = [
            Word::int(1),
            a.as_raw_word(),
            k.as_raw_word(),
            Word::int(0),
            Word::int(7),
        ];
        // SAFETY: Valid `octx` and live words.
        let or = unsafe { zed_rt_keypath_origin(op, oargs.as_ptr(), oargs.len()) };
        release_if_heap(&mut octx.heap, or);
        octx.heap.release(k)?;
        octx.heap.release(a)?;
        assert_eq!(octx.heap.live_objects(), 0);
    }
    // OOM on zed_rt_keypath_entries (L226 + L233)
    {
        let mut ectx = RtContext::with_limits(64, 2048);
        let ep = std::ptr::from_mut(&mut ectx);
        let elems: Vec<OwnedWord> = (0..6).map(OwnedWord::int).collect();
        let erefs: Vec<&OwnedWord> = elems.iter().collect();
        let epv = ectx.heap.alloc_pvec_owned(&erefs)?;
        let mut fillers = Vec::new();
        while let Ok(f) = ectx.heap.alloc_bytes_owned(&[0u8; 32]) {
            fillers.push(f);
        }
        // SAFETY: Valid `ectx`; full heap causes OOM inside `zed_rt_keypath_entries`.
        assert_eq!(
            // SAFETY: `ctx_ptr` and all descriptor/slice pointers are valid for the duration of this FFI call (or deliberately null to test fail-closed ABI guards).
            unsafe {
                zed_rt_keypath_entries(
                    ep,
                    0,
                    epv.as_raw_word().tag(),
                    epv.as_raw_word().payload_bits(),
                )
            }
            .as_atom(),
            Some(builtin_atom::ALLOC_FAILED)
        );
        for f in fillers {
            ectx.heap.release(f)?;
        }
        ectx.heap.release(epv)?;
        assert_eq!(ectx.heap.live_objects(), 0);
    }
    // Saturated RC on AtomPayload & Origin slot 0 -> hits abi_keypath L122, L131, L168, L208!
    {
        let sat_ap = ctx
            .heap
            .alloc_atom_payload_owned(0x5001, &OwnedWord::int(1))?;
        let sat_s = ctx
            .heap
            .alloc_rope_str_owned("orig_show_heap_rope_payload")?;
        let sat_tup = ctx.heap.alloc_tuple_owned(&[&sat_s, &sat_s])?;
        let prev_ap = swap_rc(sat_ap.as_raw_word(), RC_COUNT_MASK)?;
        let prev_s = swap_rc(sat_s.as_raw_word(), RC_COUNT_MASK)?;
        // SAFETY: Valid `ctx_ptr`; saturated RC fails `inc_rc_inner` cleanly.
        unsafe {
            let apw = sat_ap.as_raw_word();
            let tw = sat_tup.as_raw_word();
            assert!(
                zed_rt_keypath_origin_show(ctx_ptr, apw.tag(), apw.payload_bits())
                    .as_atom()
                    .is_some()
            );
            assert!(
                zed_rt_keypath_origin_show(ctx_ptr, tw.tag(), tw.payload_bits())
                    .as_atom()
                    .is_some()
            );
            assert!(
                zed_rt_keypath_shard(
                    ctx_ptr,
                    apw.tag(),
                    apw.payload_bits(),
                    plen_w.tag(),
                    plen_w.payload_bits(),
                    sc_w.tag(),
                    sc_w.payload_bits(),
                )
                .as_atom()
                .is_some()
            );
            assert!(
                zed_rt_keypath_entries(ctx_ptr, 0, apw.tag(), apw.payload_bits())
                    .as_atom()
                    .is_some()
            );
        }
        let _ = swap_rc(sat_s.as_raw_word(), prev_s)?;
        let _ = swap_rc(sat_ap.as_raw_word(), prev_ap)?;
        ctx.heap.release(sat_tup)?;
        ctx.heap.release(sat_s)?;
        ctx.heap.release(sat_ap)?;
    }

    let anch = ctx.heap.alloc_rope_str_owned("a")?;
    let kind = ctx.heap.alloc_rope_str_owned("val")?;
    let odd_orig = [
        Word::int(1),
        anch.as_raw_word(),
        kind.as_raw_word(),
        Word::int(0),
    ];
    // SAFETY: Valid ctx and live words.
    assert_eq!(
        // SAFETY: `ctx_ptr` and all descriptor/slice pointers are valid for the duration of this FFI call (or deliberately null to test fail-closed ABI guards).
        unsafe { zed_rt_keypath_origin(ctx_ptr, odd_orig.as_ptr(), odd_orig.len()) }.as_atom(),
        Some(builtin_atom::OUT_OF_BOUNDS)
    );
    ctx.heap.release(kind)?;
    ctx.heap.release(anch)?;

    for limit in [256u64, 320, 384, 448, 512, 640] {
        let mut octx = RtContext::with_limits(64, limit);
        let op = std::ptr::from_mut(&mut octx);
        if let (Ok(a), Ok(k)) = (
            octx.heap.alloc_rope_str_owned("anchor_text_long_enough"),
            octx.heap.alloc_rope_str_owned("value_kind_label"),
        ) {
            let sargs = [Word::unit(), Word::int(0), Word::int(123456)];
            // SAFETY: Valid octx and stack slice.
            let sr = unsafe { zed_rt_keypath_show(op, sargs.as_ptr(), sargs.len()) };
            release_if_heap(&mut octx.heap, sr);
            let oargs = [
                Word::int(1),
                a.as_raw_word(),
                k.as_raw_word(),
                Word::int(0),
                Word::int(7),
            ];
            // SAFETY: Valid octx and live words.
            let or = unsafe { zed_rt_keypath_origin(op, oargs.as_ptr(), oargs.len()) };
            release_if_heap(&mut octx.heap, or);
            let _ = octx.heap.release(k);
            let _ = octx.heap.release(a);
        }
        assert_eq!(octx.heap.live_objects(), 0);
    }

    // 2. keypath_shard.rs gaps
    let i1 = OwnedWord::int(1);
    let inner_tup = ctx.heap.alloc_tuple_owned(&[&i1])?;
    let bi_p1 = ctx.heap.alloc_bigint_owned(1, &[0x01])?;
    let bi_p80 = ctx.heap.alloc_bigint_owned(1, &[0x80])?;
    let bi_m1 = ctx.heap.alloc_bigint_owned(-1, &[0x01])?;
    let bi_m256 = ctx.heap.alloc_bigint_owned(-1, &[0x0100])?;
    let bi_mhi = ctx.heap.alloc_bigint_owned(-1, &[0x8000_0000_0000_0001])?;
    let kp_arr = ctx.heap.alloc_array_owned(&[&inner_tup, &bi_p1, &bi_p80])?;
    let kp_pv = ctx.heap.alloc_pvec_owned(&[&bi_m1, &bi_m256, &bi_mhi])?;
    let kp_pam = alloc_pam_owned(&mut ctx.heap, &[&i1])?;
    let kp_rope = ctx.heap.alloc_rope_str_owned("solo")?;

    let plen = Word::int(8);
    let sc = Word::int(16);
    for kw in [
        Word::int(42),
        kp_arr.as_raw_word(),
        kp_pv.as_raw_word(),
        kp_pam.as_raw_word(),
        kp_rope.as_raw_word(),
    ] {
        // SAFETY: Valid ctx and live words.
        let idx = unsafe {
            zed_rt_keypath_shard(
                ctx_ptr,
                kw.tag(),
                kw.payload_bits(),
                plen.tag(),
                plen.payload_bits(),
                sc.tag(),
                sc.payload_bits(),
            )
        };
        assert!(idx.as_int().is_some_and(|v| (0..16).contains(&v)));
    }
    let nh = null_heap_word();
    // SAFETY: Valid ctx; null_heap_word returns NotHeapPtr safely.
    let bad_sh = unsafe {
        zed_rt_keypath_shard(
            ctx_ptr,
            nh.tag(),
            nh.payload_bits(),
            plen.tag(),
            plen.payload_bits(),
            sc.tag(),
            sc.payload_bits(),
        )
    };
    assert_eq!(bad_sh.as_atom(), Some(builtin_atom::TYPE_MISMATCH));

    // SAFETY: Valid ctx and scalar word.
    let bad_os = unsafe {
        zed_rt_keypath_origin_show(ctx_ptr, Word::int(5).tag(), Word::int(5).payload_bits())
    };
    assert_eq!(bad_os.as_atom(), Some(builtin_atom::TYPE_MISMATCH));

    let empty_inner = ctx.heap.alloc_pmap_owned(&[])?;
    let outer_map = ctx.heap.alloc_pmap_owned(&[(&kp_rope, &empty_inner)])?;
    // SAFETY: Valid ctx and live PMap.
    let entries_w = unsafe {
        zed_rt_keypath_entries(
            ctx_ptr,
            0,
            outer_map.as_raw_word().tag(),
            outer_map.as_raw_word().payload_bits(),
        )
    };
    release_if_heap(&mut ctx.heap, entries_w);

    for w in [
        outer_map,
        empty_inner,
        kp_rope,
        kp_pam,
        kp_pv,
        kp_arr,
        bi_mhi,
        bi_m256,
        bi_m1,
        bi_p80,
        bi_p1,
        inner_tup,
    ] {
        ctx.heap.release(w)?;
    }

    // 3. frame_ring.rs (>8 slots scratch path) & frame_ring_ops.rs (InPlaceZero slice_var_last_k)
    let mut wide = FrameRing::new(FrameRetention::FixedRing(2), 10)?;
    let vals: Vec<OwnedWord> = (0..10).map(OwnedWord::int).collect();
    wide.push_frame(&mut ctx.heap, &vals)?;
    let refs: Vec<&OwnedWord> = vals.iter().collect();
    wide.push_owned_refs(&mut ctx.heap, &refs)?;
    let mut other_h = RtHeap::new();
    let foreign = other_h.alloc_rope_str_owned("foreign-frame-ring-rope")?;
    let mut bad_refs = refs;
    bad_refs[0] = &foreign;
    assert!(wide.push_owned_refs(&mut ctx.heap, &bad_refs).is_err());
    other_h.release(foreign)?;
    wide.release_into(&mut ctx.heap)
        .map_err(|e| format!("{:?}", e.error))?;

    let mut bank = FrameBank::new(&[FrameRetention::InPlaceZero])?;
    bank.push_step_scalars(&mut ctx.heap, &[Word::int(77)])?;
    let sliced = bank.slice_var_last_k(&mut ctx.heap, 0, 1)?;
    ctx.heap.release(sliced)?;
    bank.release_into(&mut ctx.heap)
        .map_err(|e| format!("{:?}", e.error))?;

    // 4. stack.rs gaps
    let mut sctx = RtContext::with_limits(1, 1024 * 1024);
    assert!(sctx.ffi().is_none());
    assert!(sctx.take_rpc_client().is_none());
    assert_eq!(sctx.heap_alloc_bytes(), Err(PmuError::Unavailable));
    assert_eq!(sctx.heap_live_objects(), Err(PmuError::Unavailable));
    let mut pmu_caps = PortCaps::deny_all();
    pmu_caps.pmu = true;
    sctx.set_ports(Box::new(MemoryPortHost::new(pmu_caps.clone())));
    sctx.set_ports(Box::new(MemoryPortHost::new(pmu_caps)));
    assert!(sctx.heap_alloc_bytes().is_ok());
    assert!(sctx.heap_live_objects().is_ok());
    let ok_f = sctx.stack.with_frame(|inner| {
        let ovf = inner.with_frame(|_| 1u32);
        assert_eq!(ovf, Err(Word::atom(builtin_atom::STACK_OVERFLOW)));
        42u32
    });
    assert_eq!(ok_f, Ok(42));

    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
