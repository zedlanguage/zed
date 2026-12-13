//! Direct C-ABI integration & corner-case coverage suite for `zed_rt::abi_gen`,
//! `abi_gen_wave`, `abi_gen_patch`, and `abi_gen_patch_map` (`live_objects() == 0`).

use std::ptr;

use zed_rt::{RtContext, Word, abi, builtin_atom};

const ATOMS_7: [u32; 7] = [0x2001, 0x2002, 0x2003, 0x2004, 0x1001, 0x1002, 0x1003];

#[expect(
    unsafe_code,
    reason = "C-ABI test closure trampoline matching ClosureTrampoline"
)]
unsafe extern "C" fn add_ten_trampoline(
    _ctx: *mut RtContext,
    _clo_tag: u64,
    _clo_pay: u64,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    if args_len == 0 || args_ptr.is_null() {
        return Word::atom(builtin_atom::ARITY_MISMATCH);
    }
    // SAFETY: Caller passes at least one initialized Word at `args_ptr`.
    let arg = unsafe { *args_ptr };
    match arg.as_int() {
        Some(v) => Word::int(v + 10),
        None => Word::atom(builtin_atom::TYPE_MISMATCH),
    }
}

#[expect(
    unsafe_code,
    reason = "C-ABI test WavefrontCellCb for 2D/d-D hyperplane tests"
)]
unsafe extern "C" fn dp_cell_cb(
    coords_ptr: *const usize,
    dims: usize,
    _flat_idx: usize,
    _grid_ptr: *const i64,
    _env_ptr: *const u8,
    fail_atom_out: *mut i64,
) -> i64 {
    // SAFETY: `zed_rt_wavefront_*` passes valid `coords_ptr[0..dims]` and local `fail_atom_out`.
    let coords = unsafe { std::slice::from_raw_parts(coords_ptr, dims) };
    if coords.first() == Some(&99) {
        // SAFETY: `fail_atom_out` is a valid aligned local `i64`.
        unsafe { *fail_atom_out = 42 };
        return 0;
    }
    coords.iter().map(|&c| c as i64).sum()
}

#[expect(
    unsafe_code,
    reason = "testing exported zed_rt_frame_ring_* and zed_rt_frame_bank_* C-ABI"
)]
#[test]
fn frame_ring_and_frame_bank_cabi_all_modes_and_errors() {
    let ctx = abi::zed_rt_ctx_new(64);
    assert!(abi::zed_rt_frame_ring_new(99, 1, 1).is_null());
    assert!(abi::zed_rt_frame_ring_new(1, 0, 1).is_null());
    assert!(abi::zed_rt_frame_ring_new(2, 0, 1).is_null());

    // SAFETY: `ctx` is a valid live `RtContext` from `zed_rt_ctx_new`; null ring pointers are handled fail-closed.
    unsafe {
        assert_eq!(
            abi::zed_rt_frame_ring_get_rel(ctx, ptr::null(), 1, 0, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            abi::zed_rt_frame_ring_get_abs(ctx, ptr::null(), 0, 0, 555),
            Word::atom(555)
        );
        assert_eq!(abi::zed_rt_frame_ring_len(ptr::null()), 0);
        assert_eq!(abi::zed_rt_frame_ring_retained(ptr::null()), 0);
        assert_eq!(
            abi::zed_rt_frame_ring_push(ctx, ptr::null_mut(), ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            abi::zed_rt_frame_ring_push_sentinel(ctx, ptr::null_mut(), ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            abi::zed_rt_frame_ring_snapshot(ctx, ptr::null()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        abi::zed_rt_frame_ring_free(ctx, ptr::null_mut());

        // FixedRing(2) with heap strings, sentinels, wrap-around, snapshot, and zero leaks.
        let ring = abi::zed_rt_frame_ring_new(1, 2, 2);
        assert!(!ring.is_null());
        let s0_bytes = b"sentinel-heap-frame-row";
        let s0 = abi::zed_rt_str_new(ctx, s0_bytes.as_ptr(), s0_bytes.len());
        let sent = [s0, Word::int(-1)];
        assert!(abi::zed_rt_frame_ring_push_sentinel(ctx, ring, sent.as_ptr(), 2).is_unit());
        abi::zed_rt_dec_rc(ctx, s0);

        let got_sent = abi::zed_rt_frame_ring_get_rel(ctx, ring, 1, 0, 0);
        assert!(got_sent.is_heap_ptr());
        abi::zed_rt_dec_rc(ctx, got_sent);
        assert_eq!(
            abi::zed_rt_frame_ring_get_rel(ctx, ring, 1, 9, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        // Heap word lookup with null ctx fails cleanly with TYPE_MISMATCH.
        assert_eq!(
            abi::zed_rt_frame_ring_get_rel(ptr::null_mut(), ring, 1, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        for step in 0..4i64 {
            let st = abi::zed_rt_str_new(ctx, b"row".as_ptr(), 3);
            let row = [st, Word::int(step * 10)];
            assert!(abi::zed_rt_frame_ring_push(ctx, ring, row.as_ptr(), 2).is_unit());
            abi::zed_rt_dec_rc(ctx, st);
        }
        assert_eq!(abi::zed_rt_frame_ring_len(ring), 4);
        assert_eq!(abi::zed_rt_frame_ring_retained(ring), 2);
        assert_eq!(
            abi::zed_rt_frame_ring_get_rel(ctx, ring, 1, 1, 0),
            Word::int(30)
        );
        assert_eq!(
            abi::zed_rt_frame_ring_get_rel(ctx, ring, 2, 1, 0),
            Word::int(20)
        );
        assert_eq!(
            abi::zed_rt_frame_ring_get_abs(ctx, ring, 2, 1, 0),
            Word::int(20)
        );
        let snap = abi::zed_rt_frame_ring_snapshot(ctx, ring);
        assert!(snap.is_heap_ptr());
        abi::zed_rt_dec_rc(ctx, snap);
        abi::zed_rt_frame_ring_free(ctx, ring);

        // FullHistory & InPlaceZero via FrameBank.
        let bad_tags = [9u8];
        let bad_caps = [1u32];
        assert!(abi::zed_rt_frame_bank_new(bad_tags.as_ptr(), bad_caps.as_ptr(), 1).is_null());
        assert_eq!(
            abi::zed_rt_frame_bank_get_rel(ctx, ptr::null(), 0, 1, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            abi::zed_rt_frame_bank_get_abs(ctx, ptr::null(), 0, 0, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        abi::zed_rt_frame_bank_free(ctx, ptr::null_mut());

        let tags = [0u8, 2u8, 3u8];
        let caps = [0u32, 2u32, 0u32];
        let bank = abi::zed_rt_frame_bank_new(tags.as_ptr(), caps.as_ptr(), 3);
        assert!(!bank.is_null());
        for step in 1..=3i64 {
            let vals = [Word::int(step), Word::int(step * 10), Word::int(step * 100)];
            assert!(abi::zed_rt_frame_bank_push(ctx, bank, vals.as_ptr(), 3).is_unit());
        }
        assert_eq!(
            abi::zed_rt_frame_bank_get_rel(ctx, bank, 0, 1, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            abi::zed_rt_frame_bank_get_rel(ctx, bank, 1, 2, 0),
            Word::int(20)
        );
        assert_eq!(
            abi::zed_rt_frame_bank_get_abs(ctx, bank, 2, 0, 0),
            Word::int(100)
        );
        abi::zed_rt_frame_bank_free(ctx, bank);
        assert_eq!(abi::zed_rt_ctx_free_checked(ctx), 0);
    }
}

#[expect(
    unsafe_code,
    reason = "testing exported zed_rt_pvec_patch/splice and zed_rt_pmap_patch C-ABI"
)]
#[test]
fn pvec_patch_splice_and_pmap_patch_cabi_all_paths_zero_leaks() {
    let ctx = abi::zed_rt_ctx_new(64);
    // SAFETY: `ctx` is an exclusively owned `RtContext` freed before test return; all slices are valid.
    unsafe {
        // Null ctx returns TYPE_MISMATCH.
        assert_eq!(
            abi::zed_rt_pvec_patch(ptr::null_mut(), Word::unit(), Word::unit(), 0, ptr::null()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            abi::zed_rt_pvec_splice(ptr::null_mut(), Word::unit(), Word::unit(), 0, ptr::null()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            abi::zed_rt_pmap_patch(ptr::null_mut(), Word::unit(), Word::unit(), 0, ptr::null()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        let items = [Word::int(1), Word::int(2), Word::int(3)];
        let pv = abi::zed_rt_pvec_new(ctx, items.as_ptr(), 3);
        let clo = abi::zed_rt_closure_new(
            ctx,
            add_ten_trampoline as *const () as usize,
            1,
            ptr::null(),
            0,
        );

        // 1. PVec splice with array_edits: `{ 1 -> [#set(5), #insert(7)], 2 -> [#update(+10)] }`
        //    on `[1, 2, 3]` -> `[1, 7, 5, 13]`!
        let set5 = abi::zed_rt_atom_payload_new(ctx, ATOMS_7[0], Word::int(5));
        let ins7 = abi::zed_rt_atom_payload_new(ctx, ATOMS_7[1], Word::int(7));
        let upd = abi::zed_rt_atom_payload_new(ctx, ATOMS_7[3], clo);
        let e1_arr = abi::zed_rt_array_new(ctx, [set5, ins7].as_ptr(), 2);
        let e2_arr = abi::zed_rt_array_new(ctx, [upd].as_ptr(), 1);
        let mut d_sp = abi::zed_rt_pmap_empty(ctx);
        d_sp = abi::zed_rt_pmap_insert(ctx, d_sp, Word::int(1), e1_arr);
        d_sp = abi::zed_rt_pmap_insert(ctx, d_sp, Word::int(2), e2_arr);
        let flags_sp = (1u32 << 0) | (1u32 << 2) | (1u32 << 3);
        let spliced = abi::zed_rt_pvec_splice(ctx, pv, d_sp, flags_sp, ATOMS_7.as_ptr());
        assert_eq!(abi::zed_rt_pvec_len(ctx, spliced), 4);
        assert_eq!(abi::zed_rt_pvec_get(ctx, spliced, 0), Word::int(1));
        assert_eq!(abi::zed_rt_pvec_get(ctx, spliced, 1), Word::int(7));
        assert_eq!(abi::zed_rt_pvec_get(ctx, spliced, 2), Word::int(5));
        assert_eq!(abi::zed_rt_pvec_get(ctx, spliced, 3), Word::int(13));
        // Persistent immutability: original `pv` untouched!
        assert_eq!(abi::zed_rt_pvec_len(ctx, pv), 3);
        assert_eq!(abi::zed_rt_pvec_get(ctx, pv, 1), Word::int(2));

        // 2. PVec patch with `#update` closure & OOB failure atom.
        let mut d_pa = abi::zed_rt_pmap_empty(ctx);
        d_pa = abi::zed_rt_pmap_insert(ctx, d_pa, Word::int(0), upd);
        let patched = abi::zed_rt_pvec_patch(ctx, pv, d_pa, 1u32 << 3, ATOMS_7.as_ptr());
        assert_eq!(abi::zed_rt_pvec_get(ctx, patched, 0), Word::int(11));
        let mut d_oob = abi::zed_rt_pmap_empty(ctx);
        d_oob = abi::zed_rt_pmap_insert(ctx, d_oob, Word::int(9), set5);
        assert_eq!(
            abi::zed_rt_pvec_patch(ctx, pv, d_oob, 1u32 << 3, ATOMS_7.as_ptr()),
            Word::atom(ATOMS_7[6])
        );

        // 3. PMap patch: `#set`, `#insert`, `#delete`, `#update`, sticky `#exists`/`#missing`!
        let mut m0 = abi::zed_rt_pmap_empty(ctx);
        m0 = abi::zed_rt_pmap_insert(ctx, m0, Word::int(1), Word::int(10));
        m0 = abi::zed_rt_pmap_insert(ctx, m0, Word::int(2), Word::int(20));
        let mut dm = abi::zed_rt_pmap_empty(ctx);
        dm = abi::zed_rt_pmap_insert(ctx, dm, Word::int(1), upd);
        dm = abi::zed_rt_pmap_insert(ctx, dm, Word::int(2), Word::atom(ATOMS_7[2]));
        dm = abi::zed_rt_pmap_insert(ctx, dm, Word::int(3), ins7);
        let m1 = abi::zed_rt_pmap_patch(ctx, m0, dm, 1u32 << 4, ATOMS_7.as_ptr());
        assert_eq!(abi::zed_rt_pmap_get(ctx, m1, Word::int(1)), Word::int(20));
        assert_eq!(abi::zed_rt_pmap_contains(ctx, m1, Word::int(2)), 0);
        assert_eq!(abi::zed_rt_pmap_get(ctx, m1, Word::int(3)), Word::int(7));

        // 4. Atom propagation on failing operand.
        assert_eq!(
            abi::zed_rt_pvec_patch(ctx, Word::atom(99), d_pa, 0, ATOMS_7.as_ptr()),
            Word::atom(99)
        );

        for w in [
            pv, clo, set5, ins7, upd, e1_arr, e2_arr, d_sp, spliced, d_pa, patched, d_oob, m0, dm,
            m1,
        ] {
            abi::zed_rt_dec_rc(ctx, w);
        }
        assert_eq!(abi::zed_rt_ctx_free_checked(ctx), 0);
    }
}

#[expect(
    unsafe_code,
    reason = "testing exported zed_rt_wavefront_* C-ABI entrypoints"
)]
#[test]
fn wavefront_cabi_hyperplane_grid2d_stencil1d_and_errors() {
    // SAFETY: All input/output buffers and valid callback pointers outlive each wavefront C-ABI invocation.
    unsafe {
        // 1. 2D grid run across 1 vs 2 workers.
        let deps2 = [1i32, 0, 0, 1];
        let mut g1 = vec![0i64; 16];
        let mut g2 = vec![0i64; 16];
        let (mut fw, mut fc) = (0usize, 0usize);
        assert_eq!(
            abi::zed_rt_wavefront_grid_2d_run(
                4,
                4,
                deps2.as_ptr(),
                2,
                2,
                2,
                g1.as_mut_ptr(),
                16,
                1,
                dp_cell_cb,
                ptr::null(),
                &raw mut fw,
                &raw mut fc
            ),
            -1
        );
        assert_eq!(
            abi::zed_rt_wavefront_grid_2d_run(
                4,
                4,
                deps2.as_ptr(),
                2,
                2,
                2,
                g2.as_mut_ptr(),
                16,
                2,
                dp_cell_cb,
                ptr::null(),
                &raw mut fw,
                &raw mut fc
            ),
            -1
        );
        assert_eq!(g1, g2);

        // 2. General d-D hyperplane run + cyclic rejection (`-2`).
        let dims = [4usize, 4];
        let normal = [1i64, 1];
        let mut gh = vec![0i64; 16];
        assert_eq!(
            abi::zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                2,
                normal.as_ptr(),
                deps2.as_ptr(),
                2,
                gh.as_mut_ptr(),
                16,
                2,
                dp_cell_cb,
                ptr::null(),
                &raw mut fw,
                &raw mut fc
            ),
            -1
        );
        assert_eq!(gh, g1);
        let bad_deps = [0i32, 0];
        assert_eq!(
            abi::zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                2,
                normal.as_ptr(),
                bad_deps.as_ptr(),
                1,
                gh.as_mut_ptr(),
                16,
                1,
                dp_cell_cb,
                ptr::null(),
                &raw mut fw,
                &raw mut fc
            ),
            -2
        );

        // 3. 1D stencil run + invalid divisor rejection (`-2`).
        let w = [1i64, 2, 1];
        let mut rod = [0i64, 0, 1000, 0, 0, 400];
        assert_eq!(
            abi::zed_rt_wavefront_stencil_1d_run(
                rod.len(),
                2,
                w.as_ptr(),
                4,
                1,
                1,
                rod.as_mut_ptr(),
                1
            ),
            0
        );
        assert_eq!(
            abi::zed_rt_wavefront_stencil_1d_run(
                rod.len(),
                1,
                w.as_ptr(),
                0,
                1,
                1,
                rod.as_mut_ptr(),
                1
            ),
            -2
        );
        assert_eq!(
            abi::zed_rt_wavefront_edit_distance(b"kitten".as_ptr(), 6, b"sitting".as_ptr(), 7, 2),
            3
        );
    }
}
