//! Direct C-ABI (`extern "C" fn zed_rt_*`) round-trip, null-safety, error-atom,
//! empty-slice, and OOM tests for `zed-rt`.

use std::ptr;

use zed_rt::abi::{
    zed_rt_array_get, zed_rt_array_new, zed_rt_array_set_reuse, zed_rt_atom_payload_get,
    zed_rt_atom_payload_new, zed_rt_atom_payload_tag, zed_rt_check_limits, zed_rt_closure_arity,
    zed_rt_closure_capture, zed_rt_closure_fn_ptr, zed_rt_closure_new, zed_rt_ctx_free,
    zed_rt_ctx_new, zed_rt_ctx_new_with_limits, zed_rt_dec_rc, zed_rt_inc_rc, zed_rt_is_unique,
    zed_rt_live_objects, zed_rt_port_clock_monotonic_ns, zed_rt_port_clock_now,
    zed_rt_port_clock_wall_ns, zed_rt_port_file_read, zed_rt_port_file_write,
    zed_rt_port_stderr_write, zed_rt_port_stdin_read_line, zed_rt_port_stdout_write,
    zed_rt_stack_enter, zed_rt_stack_leave, zed_rt_str_byte_at, zed_rt_str_byte_len,
    zed_rt_str_char_at, zed_rt_str_char_len, zed_rt_str_concat, zed_rt_str_from_bytes,
    zed_rt_str_from_codepoint, zed_rt_str_new, zed_rt_str_slice, zed_rt_str_split,
    zed_rt_str_to_bytes, zed_rt_total_reuses, zed_rt_tuple_get, zed_rt_tuple_len, zed_rt_tuple_new,
    zed_rt_tuple_set_reuse,
};
use zed_rt::{MemoryPortHost, PortCaps, RtContext, Word, builtin_atom};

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
        let long_oom = b"0123456789abcdef_oom";
        assert_eq!(
            zed_rt_str_new(lctx, long_oom.as_ptr(), long_oom.len()),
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

        // Split succeeds on the two heap leaves (40B each) but fails when allocating the 2-tuple (56B).
        let mut split_cap = RtContext::with_limits(4, 150);
        let sctx: *mut RtContext = &mut split_cap;
        let big_s = b"0123456789abcdef0123456789abcdef";
        let big_w = zed_rt_str_new(sctx, big_s.as_ptr(), big_s.len());
        assert_eq!(zed_rt_str_split(sctx, big_w, 16), alloc_err);
        zed_rt_dec_rc(sctx, big_w);
        assert_eq!(zed_rt_live_objects(sctx), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_port_* and zed_rt_check_limits ABI symbols"
)]
fn c_abi_ports_and_limits_round_trip() {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let denied = Word::atom(builtin_atom::PERMISSION_DENIED);
    // SAFETY: Null pointers test documented null safety; non-null `ctx` pointers are
    // created by `zed_rt_ctx_new_with_limits` or live stack locals and freed once.
    unsafe {
        assert_eq!(zed_rt_check_limits(ptr::null_mut(), 1), tm);
        assert_eq!(zed_rt_port_stdin_read_line(ptr::null_mut()), tm);
        assert_eq!(zed_rt_port_stdout_write(ptr::null_mut(), Word::unit()), tm);
        assert_eq!(zed_rt_port_stderr_write(ptr::null_mut(), Word::unit()), tm);
        assert_eq!(zed_rt_port_file_read(ptr::null_mut(), Word::unit()), tm);
        assert_eq!(
            zed_rt_port_file_write(ptr::null_mut(), Word::unit(), Word::unit()),
            tm
        );
        assert_eq!(zed_rt_port_clock_now(ptr::null_mut()), tm);
        assert_eq!(zed_rt_port_clock_wall_ns(ptr::null_mut()), tm);
        assert_eq!(zed_rt_port_clock_monotonic_ns(ptr::null_mut()), tm);

        // Context with no port host attached denies every port call deterministically.
        let bare = zed_rt_ctx_new_with_limits(0, 5, 0, 0);
        assert_eq!(zed_rt_check_limits(bare, 5), Word::unit());
        assert_eq!(
            zed_rt_check_limits(bare, 1),
            Word::atom(builtin_atom::TIMEOUT)
        );
        let s = zed_rt_str_new(bare, b"hi".as_ptr(), 2);
        assert_eq!(zed_rt_port_stdin_read_line(bare), denied);
        assert_eq!(zed_rt_port_stdout_write(bare, s), denied);
        assert_eq!(zed_rt_port_stderr_write(bare, s), denied);
        assert_eq!(zed_rt_port_file_read(bare, s), denied);
        assert_eq!(zed_rt_port_file_write(bare, s, s), denied);
        assert_eq!(zed_rt_port_clock_now(bare), denied);
        assert_eq!(zed_rt_port_clock_wall_ns(bare), denied);
        assert_eq!(zed_rt_port_clock_monotonic_ns(bare), denied);
        assert_eq!(zed_rt_port_stdout_write(bare, Word::int(1)), tm);
        assert_eq!(zed_rt_port_stderr_write(bare, Word::int(1)), tm);
        assert_eq!(zed_rt_port_file_read(bare, Word::int(1)), tm);
        assert_eq!(zed_rt_port_file_write(bare, Word::int(1), s), tm);
        assert_eq!(zed_rt_port_file_write(bare, s, Word::int(1)), tm);
        // Deny-all host attached returns #permissionDenied from host error paths.
        (*bare).set_ports(Box::new(MemoryPortHost::new(PortCaps::deny_all())));
        assert_eq!(zed_rt_port_stdin_read_line(bare), denied);
        assert_eq!(zed_rt_port_stdout_write(bare, s), denied);
        assert_eq!(zed_rt_port_stderr_write(bare, s), denied);
        assert_eq!(zed_rt_port_file_write(bare, s, s), denied);
        assert_eq!(zed_rt_port_clock_now(bare), denied);
        assert_eq!(zed_rt_port_clock_wall_ns(bare), denied);
        assert_eq!(zed_rt_port_clock_monotonic_ns(bare), denied);
        zed_rt_dec_rc(bare, s);
        assert_eq!(zed_rt_live_objects(bare), 0);
        zed_rt_ctx_free(bare);

        // Full round-trip with MemoryPortHost attached and non-zero limits.
        let ctx_ptr = zed_rt_ctx_new_with_limits(10_000, 100, 4096, 16);
        let caps = PortCaps::stdio()
            .with_clock(true)
            .allow_read("d")
            .unwrap()
            .allow_write("d")
            .unwrap();
        let mem = MemoryPortHost::new(caps)
            .with_stdin("abc\n")
            .with_file("d/in.txt", b"hello")
            .unwrap()
            .with_file("d/bad.bin", vec![0xff, 0xfe])
            .unwrap()
            .with_clock(1_000, 200, 50);
        (*ctx_ptr).set_ports(Box::new(mem));

        let line = zed_rt_port_stdin_read_line(ctx_ptr);
        assert_eq!(zed_rt_str_byte_len(ctx_ptr, line), 3);
        assert_eq!(zed_rt_port_stdin_read_line(ctx_ptr), Word::unit());
        assert_eq!(zed_rt_port_stdout_write(ctx_ptr, line), Word::unit());
        assert_eq!(zed_rt_port_stderr_write(ctx_ptr, line), Word::unit());
        let p_in = zed_rt_str_new(ctx_ptr, b"d/in.txt".as_ptr(), 8);
        let p_bad = zed_rt_str_new(ctx_ptr, b"d/bad.bin".as_ptr(), 9);
        let p_miss = zed_rt_str_new(ctx_ptr, b"d/no.txt".as_ptr(), 8);
        let p_out = zed_rt_str_new(ctx_ptr, b"d/out.txt".as_ptr(), 9);
        let read_w = zed_rt_port_file_read(ctx_ptr, p_in);
        assert_eq!(zed_rt_str_byte_len(ctx_ptr, read_w), 5);
        assert_eq!(
            zed_rt_port_file_read(ctx_ptr, p_bad),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        assert_eq!(
            zed_rt_port_file_read(ctx_ptr, p_miss),
            Word::atom(builtin_atom::NOT_FOUND)
        );
        assert_eq!(zed_rt_port_file_write(ctx_ptr, p_out, read_w), Word::unit());
        assert_eq!(zed_rt_port_file_read(ctx_ptr, Word::unit()), tm);
        assert_eq!(zed_rt_port_file_write(ctx_ptr, p_out, Word::unit()), tm);
        let outside = zed_rt_str_new(ctx_ptr, b"outside".as_ptr(), 7);
        assert_eq!(zed_rt_port_file_write(ctx_ptr, outside, read_w), denied);
        zed_rt_dec_rc(ctx_ptr, outside);
        let clk_pair = zed_rt_port_clock_now(ctx_ptr);
        assert_eq!(zed_rt_tuple_len(ctx_ptr, clk_pair), 2);
        assert_eq!(zed_rt_tuple_get(ctx_ptr, clk_pair, 0), Word::int(1_000));
        assert_eq!(zed_rt_tuple_get(ctx_ptr, clk_pair, 1), Word::int(200));
        assert_eq!(zed_rt_port_clock_wall_ns(ctx_ptr), Word::int(1_050));
        assert_eq!(zed_rt_port_clock_monotonic_ns(ctx_ptr), Word::int(300));
        for w in [line, p_in, p_bad, p_miss, p_out, read_w, clk_pair] {
            zed_rt_dec_rc(ctx_ptr, w);
        }
        assert_eq!(zed_rt_live_objects(ctx_ptr), 0);
        zed_rt_ctx_free(ctx_ptr);

        // Overflowing clock timestamp & OOM error-atom paths on C-ABI ports.
        let mut oom_ctx = RtContext::with_limits(8, 16);
        oom_ctx.set_ports(Box::new(
            MemoryPortHost::new(PortCaps::stdio().with_clock(true))
                .with_stdin("toolong-heap-line-exceeding-14-bytes\n")
                .with_clock(u64::MAX, u64::MAX, 0),
        ));
        let optr: *mut RtContext = &mut oom_ctx;
        assert_eq!(
            zed_rt_port_stdin_read_line(optr),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        assert_eq!(
            zed_rt_port_clock_now(optr),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        assert_eq!(
            zed_rt_port_clock_wall_ns(optr),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        assert_eq!(
            zed_rt_port_clock_monotonic_ns(optr),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        oom_ctx.set_ports(Box::new(
            MemoryPortHost::new(PortCaps::deny_all().with_clock(true)).with_clock(10, 20, 0),
        ));
        assert_eq!(
            zed_rt_port_clock_now(optr),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        // OOM when allocating rope for file_read result returns #allocFailed cleanly.
        let mut fr_oom = RtContext::with_limits(8, 34);
        fr_oom.set_ports(Box::new(
            MemoryPortHost::new(PortCaps::deny_all().allow_read("f").unwrap())
                .with_file("f", b"too-big-for-budget")
                .unwrap(),
        ));
        let fptr: *mut RtContext = &mut fr_oom;
        let p_f = zed_rt_str_new(fptr, b"f".as_ptr(), 1);
        assert_eq!(
            zed_rt_port_file_read(fptr, p_f),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        zed_rt_dec_rc(fptr, p_f);
        assert_eq!(zed_rt_live_objects(fptr), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_str_* string primitives"
)]
fn c_abi_str_extended_primitives_cover_ok_and_error_paths() {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let oob = Word::atom(builtin_atom::OUT_OF_BOUNDS);
    let bad_u8 = Word::atom(builtin_atom::INVALID_UTF8);
    // SAFETY: Exercising null-context and valid-context C-ABI entrypoints cleanly.
    unsafe {
        assert_eq!(zed_rt_str_from_codepoint(ptr::null_mut(), 65), tm);
        assert_eq!(zed_rt_str_char_at(ptr::null_mut(), Word::unit(), 0), tm);
        assert_eq!(zed_rt_str_slice(ptr::null_mut(), Word::unit(), 0, 1), tm);
        assert_eq!(zed_rt_str_to_bytes(ptr::null_mut(), Word::unit()), tm);
        assert_eq!(zed_rt_str_from_bytes(ptr::null_mut(), Word::unit()), tm);

        let ctx = zed_rt_ctx_new(64);
        assert_eq!(zed_rt_str_from_codepoint(ctx, -1), bad_u8);
        assert_eq!(zed_rt_str_from_codepoint(ctx, 0xD800), bad_u8);
        let rocket = zed_rt_str_from_codepoint(ctx, 0x1F680);
        assert_eq!(zed_rt_str_byte_len(ctx, rocket), 4);

        let raw = "aé中🚀".as_bytes();
        let s = zed_rt_str_new(ctx, raw.as_ptr(), raw.len());
        assert_eq!(zed_rt_str_char_at(ctx, Word::int(1), 0), tm);
        assert_eq!(zed_rt_str_char_at(ctx, s, -1), oob);
        assert_eq!(zed_rt_str_char_at(ctx, s, 9), oob);
        let ch = zed_rt_str_char_at(ctx, s, 2);
        assert_eq!(zed_rt_str_byte_len(ctx, ch), 3);

        assert_eq!(zed_rt_str_slice(ctx, Word::int(0), 0, 1), tm);
        let sl = zed_rt_str_slice(ctx, s, -5, 2);
        assert_eq!(zed_rt_str_char_len(ctx, sl), 2);
        let sl_e = zed_rt_str_slice(ctx, s, 3, 1);
        assert_eq!(zed_rt_str_char_len(ctx, sl_e), 0);

        assert_eq!(zed_rt_str_to_bytes(ctx, Word::int(0)), tm);
        let bs = zed_rt_str_to_bytes(ctx, s);
        let rt = zed_rt_str_from_bytes(ctx, bs);
        assert_eq!(zed_rt_str_byte_len(ctx, rt), 10);
        assert_eq!(zed_rt_str_from_bytes(ctx, Word::int(0)), tm);

        for w in [rocket, s, ch, sl, sl_e, bs, rt] {
            zed_rt_dec_rc(ctx, w);
        }
        // Balanced multi-leaf AVL rope (`RopeNode::Concat` left + right descents).
        let big = "aé中🚀".repeat(1024);
        let big_s = zed_rt_str_new(ctx, big.as_ptr(), big.len());
        let big_sl = zed_rt_str_slice(ctx, big_s, 50, 3009);
        assert_eq!(zed_rt_str_char_len(ctx, big_sl), 2959);
        let big_full = zed_rt_str_slice(ctx, big_s, 0, 9999);
        assert_eq!(zed_rt_str_char_len(ctx, big_full), 4096);
        for w in [big_s, big_sl, big_full] {
            zed_rt_dec_rc(ctx, w);
        }
        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_str_* OOM and UTF-8 error paths"
)]
fn c_abi_str_extended_oom_and_invalid_utf8_paths() {
    let bad_u8 = Word::atom(builtin_atom::INVALID_UTF8);
    let alloc_err = Word::atom(builtin_atom::ALLOC_FAILED);
    // SAFETY: Exercising valid stack-owned RtContext C-ABI entrypoints cleanly.
    unsafe {
        let mut ctx = RtContext::new(64);
        let cptr: *mut RtContext = &mut ctx;
        for (cp, want_bytes) in [
            (0x0000, 1),
            (0x0041, 1),
            (0x00E9, 2),
            (0x4E2D, 3),
            (0x1F680, 4),
        ] {
            let ch = zed_rt_str_from_codepoint(cptr, cp);
            assert_eq!(zed_rt_str_byte_len(cptr, ch), want_bytes);
            assert_eq!(zed_rt_str_char_len(cptr, ch), 1);
            zed_rt_dec_rc(cptr, ch);
        }
        assert_eq!(zed_rt_str_from_codepoint(cptr, 0x11_0000), bad_u8);
        if let Ok(bad_bs) = ctx.heap.alloc_bytes(&[0x61, 0xFF, 0xFE]) {
            assert_eq!(zed_rt_str_from_bytes(cptr, bad_bs), bad_u8);
            zed_rt_dec_rc(cptr, bad_bs);
        }
        assert_eq!(zed_rt_live_objects(cptr), 0);

        // Tiny heap budget exercises OOM `error_atom` arms in `abi_str.rs` for > 14B strings,
        // while single-codepoint inline `SmallString` succeeds with 0 B heap allocation!
        let mut oom_ctx = RtContext::with_limits(8, 60);
        let optr: *mut RtContext = &mut oom_ctx;
        let long_s = zed_rt_str_new(optr, b"0123456789abcdefghij".as_ptr(), 20);
        assert!(long_s.is_heap_ptr());
        let cp_ok = zed_rt_str_from_codepoint(optr, 65);
        assert!(cp_ok.is_small_str());
        let ch_ok = zed_rt_str_char_at(optr, long_s, 0);
        assert!(ch_ok.is_small_str());
        assert_eq!(zed_rt_str_slice(optr, long_s, 0, 18), alloc_err);
        assert_eq!(zed_rt_str_to_bytes(optr, long_s), alloc_err);
        zed_rt_dec_rc(optr, long_s);
        assert_eq!(zed_rt_live_objects(optr), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising exported extern \"C\" zed_rt_str_{codepoints,split_sep,lower,upper,trim}"
)]
fn c_abi_str_a4_views_and_methods_cover_ok_and_error_paths() {
    use zed_rt::abi::{
        zed_rt_str_codepoints, zed_rt_str_lower, zed_rt_str_split_sep, zed_rt_str_trim,
        zed_rt_str_upper,
    };
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let unit = Word::unit();
    // SAFETY: Exercising null-context and valid stack-owned RtContext C-ABI entrypoints cleanly.
    unsafe {
        assert_eq!(zed_rt_str_codepoints(ptr::null_mut(), unit), tm);
        assert_eq!(zed_rt_str_split_sep(ptr::null_mut(), unit, unit), tm);
        assert_eq!(zed_rt_str_lower(ptr::null_mut(), unit), tm);
        assert_eq!(zed_rt_str_upper(ptr::null_mut(), unit), tm);
        assert_eq!(zed_rt_str_trim(ptr::null_mut(), unit), tm);

        let mut ctx = RtContext::new(64);
        let cptr: *mut RtContext = &mut ctx;
        assert_eq!(zed_rt_str_codepoints(cptr, unit), tm);
        assert_eq!(zed_rt_str_split_sep(cptr, unit, unit), tm);
        assert_eq!(zed_rt_str_lower(cptr, unit), tm);
        assert_eq!(zed_rt_str_upper(cptr, unit), tm);
        assert_eq!(zed_rt_str_trim(cptr, unit), tm);

        let s = zed_rt_str_new(cptr, b" Ab,Cd ".as_ptr(), 7);
        let sep = zed_rt_str_new(cptr, b",".as_ptr(), 1);
        for w in [
            zed_rt_str_codepoints(cptr, s),
            zed_rt_str_split_sep(cptr, s, sep),
            zed_rt_str_lower(cptr, s),
            zed_rt_str_upper(cptr, s),
            zed_rt_str_trim(cptr, s),
            s,
            sep,
        ] {
            zed_rt_dec_rc(cptr, w);
        }
        assert_eq!(zed_rt_live_objects(cptr), 0);
    }
}
