//! Direct C-ABI (`extern "C" fn zed_rt_*`) round-trip, null-safety, error-atom,
//! empty-slice, and OOM tests for `zed-rt`.

use std::ptr;

use zed_rt::abi::{
    zed_rt_array_get, zed_rt_array_new, zed_rt_array_set_reuse, zed_rt_atom_payload_get,
    zed_rt_atom_payload_new, zed_rt_atom_payload_tag, zed_rt_closure_arity, zed_rt_closure_capture,
    zed_rt_closure_fn_ptr, zed_rt_closure_new, zed_rt_ctx_free, zed_rt_ctx_new, zed_rt_dec_rc,
    zed_rt_inc_rc, zed_rt_is_unique, zed_rt_live_objects, zed_rt_stack_enter, zed_rt_stack_leave,
    zed_rt_str_byte_at, zed_rt_str_byte_len, zed_rt_str_char_len, zed_rt_str_concat,
    zed_rt_str_new, zed_rt_str_split, zed_rt_total_reuses, zed_rt_tuple_get, zed_rt_tuple_len,
    zed_rt_tuple_new, zed_rt_tuple_set_reuse,
};
use zed_rt::{RtContext, Word, builtin_atom};

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_* runtime ABI null-safety contracts"
)]
fn c_abi_null_context_and_invalid_slice_guards() {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    // SAFETY: Testing documented null-context handling on every exported symbol.
    unsafe {
        assert_eq!(zed_rt_live_objects(ptr::null()), 0);
        assert_eq!(zed_rt_total_reuses(ptr::null()), 0);
        assert_eq!(zed_rt_is_unique(ptr::null(), Word::unit()), 0);
        zed_rt_inc_rc(ptr::null_mut(), Word::unit());
        zed_rt_dec_rc(ptr::null_mut(), Word::unit());
        zed_rt_stack_leave(ptr::null_mut());
        assert_eq!(zed_rt_stack_enter(ptr::null_mut()), tm);

        assert_eq!(zed_rt_str_new(ptr::null_mut(), ptr::null(), 0), tm);
        assert_eq!(
            zed_rt_str_concat(ptr::null_mut(), Word::unit(), Word::unit()),
            tm
        );
        assert_eq!(zed_rt_str_byte_len(ptr::null(), Word::unit()), -1);
        assert_eq!(zed_rt_str_char_len(ptr::null(), Word::unit()), -1);
        assert_eq!(zed_rt_str_byte_at(ptr::null(), Word::unit(), 0), -1);
        assert_eq!(zed_rt_str_split(ptr::null_mut(), Word::unit(), 0), tm);

        assert_eq!(zed_rt_tuple_new(ptr::null_mut(), ptr::null(), 0), tm);
        assert_eq!(zed_rt_tuple_len(ptr::null(), Word::unit()), -1);
        assert_eq!(zed_rt_tuple_get(ptr::null(), Word::unit(), 0), tm);
        assert_eq!(
            zed_rt_tuple_set_reuse(ptr::null_mut(), Word::unit(), 0, Word::int(1)),
            tm
        );

        assert_eq!(zed_rt_array_new(ptr::null_mut(), ptr::null(), 0), tm);
        assert_eq!(zed_rt_array_get(ptr::null(), Word::unit(), 0), tm);
        assert_eq!(
            zed_rt_array_set_reuse(ptr::null_mut(), Word::unit(), 0, Word::int(1)),
            tm
        );

        assert_eq!(
            zed_rt_atom_payload_new(ptr::null_mut(), 7, Word::int(1)),
            tm
        );
        assert_eq!(zed_rt_atom_payload_tag(ptr::null(), Word::unit()), 0);
        assert_eq!(zed_rt_atom_payload_get(ptr::null(), Word::unit()), tm);

        assert_eq!(
            zed_rt_closure_new(ptr::null_mut(), 1, 1, ptr::null(), 0),
            tm
        );
        assert_eq!(zed_rt_closure_fn_ptr(ptr::null(), Word::unit()), 0);
        assert_eq!(zed_rt_closure_arity(ptr::null(), Word::unit()), u16::MAX);
        assert_eq!(zed_rt_closure_capture(ptr::null(), Word::unit(), 0), tm);
        zed_rt_ctx_free(ptr::null_mut());
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_* runtime ABI round-trips and error atoms"
)]
fn c_abi_round_trip_empty_slices_wrong_tags_and_oom() {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let oob = Word::atom(builtin_atom::OUT_OF_BOUNDS);
    let alloc_err = Word::atom(builtin_atom::ALLOC_FAILED);
    // SAFETY: `ctx` is created by `zed_rt_ctx_new` and freed once at end of test;
    // all slice pointers point to valid local Rust arrays or are paired with len 0.
    unsafe {
        let ctx = zed_rt_ctx_new(2);
        assert_eq!(zed_rt_stack_enter(ctx), Word::unit());
        assert_eq!(zed_rt_stack_enter(ctx), Word::unit());
        assert_eq!(
            zed_rt_stack_enter(ctx),
            Word::atom(builtin_atom::STACK_OVERFLOW)
        );
        zed_rt_stack_leave(ctx);
        zed_rt_stack_leave(ctx);

        // Empty slices with null pointer succeed cleanly via `slice_from_raw(null, 0)`.
        let empty_s = zed_rt_str_new(ctx, ptr::null(), 0);
        assert_eq!(zed_rt_str_byte_len(ctx, empty_s), 0);
        let empty_t = zed_rt_tuple_new(ctx, ptr::null(), 0);
        assert_eq!(zed_rt_tuple_len(ctx, empty_t), 0);
        let empty_a = zed_rt_array_new(ctx, ptr::null(), 0);
        let empty_c = zed_rt_closure_new(ctx, 0x99, 0, ptr::null(), 0);
        assert_eq!(zed_rt_closure_fn_ptr(ctx, empty_c), 0x99);
        assert_eq!(zed_rt_closure_arity(ctx, empty_c), 0);
        for w in [empty_s, empty_t, empty_a, empty_c] {
            zed_rt_dec_rc(ctx, w);
        }

        // Strings via C-ABI.
        let a_bytes = "hello ".as_bytes();
        let b_bytes = "🦀!".as_bytes();
        let sa = zed_rt_str_new(ctx, a_bytes.as_ptr(), a_bytes.len());
        let sb = zed_rt_str_new(ctx, b_bytes.as_ptr(), b_bytes.len());
        let sab = zed_rt_str_concat(ctx, sa, sb);
        assert_eq!(zed_rt_str_byte_len(ctx, sab), 11);
        assert_eq!(zed_rt_str_char_len(ctx, sab), 8);
        assert_eq!(zed_rt_str_byte_at(ctx, sab, 0), i32::from(b'h'));
        assert_eq!(zed_rt_str_byte_at(ctx, sab, 99), -1);
        assert_eq!(
            zed_rt_str_split(ctx, sab, 7),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        let split_pair = zed_rt_str_split(ctx, sab, 6);
        assert_eq!(zed_rt_tuple_len(ctx, split_pair), 2);
        let left = zed_rt_tuple_get(ctx, split_pair, 0);
        let right = zed_rt_tuple_get(ctx, split_pair, 1);
        assert_eq!(zed_rt_str_byte_len(ctx, left), 6);
        assert_eq!(zed_rt_str_byte_len(ctx, right), 5);
        for w in [split_pair, sab, sa, sb] {
            zed_rt_dec_rc(ctx, w);
        }

        // Tuples & Perceus reuse via C-ABI.
        let items = [Word::int(1), Word::int(2)];
        let tup = zed_rt_tuple_new(ctx, items.as_ptr(), items.len());
        assert_eq!(zed_rt_is_unique(ctx, tup), 1);
        let tup2 = zed_rt_tuple_set_reuse(ctx, tup, 1, Word::int(99));
        assert_eq!(tup2, tup);
        assert_eq!(zed_rt_total_reuses(ctx), 1);
        assert_eq!(zed_rt_tuple_get(ctx, tup2, 1), Word::int(99));
        assert_eq!(zed_rt_tuple_get(ctx, tup2, 5), oob);
        assert_eq!(zed_rt_tuple_set_reuse(ctx, tup2, 5, Word::int(0)), oob);
        zed_rt_dec_rc(ctx, tup2);

        // Arrays via C-ABI.
        let arr = zed_rt_array_new(ctx, items.as_ptr(), items.len());
        let arr2 = zed_rt_array_set_reuse(ctx, arr, 0, Word::int(55));
        assert_eq!(zed_rt_array_get(ctx, arr2, 0), Word::int(55));
        assert_eq!(zed_rt_array_get(ctx, arr2, 5), oob);
        assert_eq!(zed_rt_array_set_reuse(ctx, arr2, 5, Word::int(0)), oob);
        zed_rt_dec_rc(ctx, arr2);

        // Atom payload + bare atom via C-ABI.
        assert_eq!(zed_rt_atom_payload_tag(ctx, Word::atom(77)), 77);
        let ap = zed_rt_atom_payload_new(ctx, 88, Word::int(123));
        assert_eq!(zed_rt_atom_payload_tag(ctx, ap), 88);
        assert_eq!(zed_rt_atom_payload_get(ctx, ap), Word::int(123));
        zed_rt_inc_rc(ctx, ap);
        assert_eq!(zed_rt_is_unique(ctx, ap), 0);
        zed_rt_dec_rc(ctx, ap);
        zed_rt_dec_rc(ctx, ap);

        // Closures via C-ABI.
        let caps = [Word::int(7), Word::bool(true)];
        let cl = zed_rt_closure_new(ctx, 0x1234, 3, caps.as_ptr(), caps.len());
        assert_eq!(zed_rt_closure_fn_ptr(ctx, cl), 0x1234);
        assert_eq!(zed_rt_closure_arity(ctx, cl), 3);
        assert_eq!(zed_rt_closure_capture(ctx, cl, 0), Word::int(7));
        assert_eq!(zed_rt_closure_capture(ctx, cl, 9), oob);
        zed_rt_dec_rc(ctx, cl);

        // Wrong-tag, invalid-UTF-8, and null-slice error paths.
        let bad_utf8 = [0xffu8, 0xfe];
        assert_eq!(
            zed_rt_str_new(ctx, bad_utf8.as_ptr(), bad_utf8.len()),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        assert_eq!(zed_rt_str_new(ctx, ptr::null(), 3), tm);
        assert_eq!(zed_rt_str_concat(ctx, Word::int(1), Word::int(2)), tm);
        assert_eq!(zed_rt_str_byte_len(ctx, Word::int(1)), -1);
        assert_eq!(zed_rt_str_char_len(ctx, Word::int(1)), -1);
        assert_eq!(zed_rt_str_byte_at(ctx, Word::int(1), 0), -1);
        assert_eq!(zed_rt_tuple_new(ctx, ptr::null(), 2), tm);
        assert_eq!(
            zed_rt_tuple_new(ctx, std::ptr::without_provenance::<Word>(1), 2),
            tm
        );
        assert_eq!(
            zed_rt_tuple_new(
                ctx,
                items.as_ptr(),
                (isize::MAX as usize) / std::mem::size_of::<Word>() + 1,
            ),
            tm
        );
        assert_eq!(zed_rt_tuple_new(ctx, items.as_ptr(), usize::MAX), tm);
        assert_eq!(zed_rt_tuple_len(ctx, Word::int(1)), -1);
        assert_eq!(
            zed_rt_tuple_set_reuse(ctx, Word::int(1), 0, Word::unit()),
            tm
        );
        assert_eq!(zed_rt_array_new(ctx, ptr::null(), 2), tm);
        assert_eq!(zed_rt_array_get(ctx, Word::int(1), 0), tm);
        assert_eq!(
            zed_rt_array_set_reuse(ctx, Word::int(1), 0, Word::unit()),
            tm
        );
        assert_eq!(zed_rt_atom_payload_tag(ctx, Word::int(1)), 0);
        assert_eq!(zed_rt_atom_payload_get(ctx, Word::int(1)), tm);
        assert_eq!(zed_rt_closure_new(ctx, 1, 1, ptr::null(), 2), tm);
        assert_eq!(zed_rt_closure_fn_ptr(ctx, Word::int(1)), 0);
        assert_eq!(zed_rt_closure_arity(ctx, Word::int(1)), u16::MAX);
        assert_eq!(zed_rt_closure_capture(ctx, Word::int(1), 0), tm);
        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);

        // OOM (`#allocFailed`) via memory-capped RtContext across constructors & split.
        let mut limited = RtContext::with_limits(4, 16);
        let lctx: *mut RtContext = &mut limited;
        assert_eq!(
            zed_rt_str_new(lctx, a_bytes.as_ptr(), a_bytes.len()),
            alloc_err
        );
        assert_eq!(
            zed_rt_tuple_new(lctx, items.as_ptr(), items.len()),
            alloc_err
        );
        assert_eq!(
            zed_rt_array_new(lctx, items.as_ptr(), items.len()),
            alloc_err
        );
        assert_eq!(zed_rt_atom_payload_new(lctx, 9, Word::int(1)), alloc_err);
        assert_eq!(
            zed_rt_closure_new(lctx, 0x10, 1, caps.as_ptr(), caps.len()),
            alloc_err
        );

        // Split succeeds on the two leaves (30B each) but fails when allocating the 2-tuple (56B).
        let mut split_cap = RtContext::with_limits(4, 96);
        let sctx: *mut RtContext = &mut split_cap;
        let small = zed_rt_str_new(sctx, a_bytes.as_ptr(), a_bytes.len());
        assert_eq!(zed_rt_str_split(sctx, small, 3), alloc_err);
        zed_rt_dec_rc(sctx, small);
        assert_eq!(zed_rt_live_objects(sctx), 0);
    }
}
