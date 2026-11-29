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
    zed_rt_str_char_len, zed_rt_str_concat, zed_rt_str_new, zed_rt_str_split, zed_rt_total_reuses,
    zed_rt_tuple_get, zed_rt_tuple_len, zed_rt_tuple_new, zed_rt_tuple_set_reuse,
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
                .with_stdin("toolong\n")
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
