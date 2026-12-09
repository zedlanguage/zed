//! Direct C-ABI boundary tests for `zed_rt_codec_apply`: null context, atom
//! propagation, internal tag isolation, BigInt/Array/PamSeq/Tuple/PVec parity,
//! depth limits, and OOM zero-leak guarantees (`live_objects() == 0`).

use zed_rt::abi_codecs::zed_rt_codec_apply;
use zed_rt::{RtContext, RtError, Word, builtin_atom};

const BAD: u32 = 32;
const ALLOC: u32 = 33;
const INVALID: u32 = 34;

#[expect(
    unsafe_code,
    reason = "test exercises C-ABI zed_rt_codec_apply boundary"
)]
fn call(ctx: *mut RtContext, op: Word, param: Word, input: Word) -> Word {
    // SAFETY: Test passes either null or an exclusively borrowed RtContext with live words.
    unsafe { zed_rt_codec_apply(ctx, BAD, ALLOC, INVALID, op, param, input) }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test allocates and releases raw Word fixtures on RtHeap"
)]
fn abi_boundary_handles_null_atoms_internal_tags_and_bad_operands() -> Result<(), RtError> {
    assert_eq!(
        call(
            std::ptr::null_mut(),
            Word::int(1),
            Word::int(0),
            Word::int(0),
        )
        .as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    let mut ctx = RtContext::default();
    let bare = Word::atom(BAD);
    assert_eq!(
        call(&mut ctx, Word::int(1), Word::int(0), bare).as_atom(),
        Some(BAD)
    );
    // SAFETY: All raw words belong exclusively to `ctx.heap` and are released below.
    unsafe {
        let payload = ctx.heap.alloc_atom_payload(BAD, Word::int(7))?;
        let out = call(&mut ctx, Word::int(1), Word::int(0), payload);
        assert_eq!(out, payload);
        ctx.heap.dec_rc(out)?;
        ctx.heap.dec_rc(payload)?;

        // Internal AtomPayload tags (`Rat` = u32::MAX - 1) must NOT propagate as user atoms.
        let rat_like = ctx.heap.alloc_atom_payload(u32::MAX - 1, Word::int(3))?;
        assert_eq!(
            call(&mut ctx, Word::int(1), Word::int(0), rat_like).as_atom(),
            Some(INVALID)
        );
        ctx.heap.dec_rc(rat_like)?;

        // Non-int op/param, invalid param, unsupported operand, and nesting depth > 3.
        assert_eq!(
            call(&mut ctx, Word::bool(true), Word::int(0), Word::int(1)).as_atom(),
            Some(INVALID)
        );
        assert_eq!(
            call(&mut ctx, Word::int(15), Word::int(256), Word::int(1)).as_atom(),
            Some(INVALID)
        );
        assert_eq!(
            call(&mut ctx, Word::int(1), Word::int(0), Word::bool(false)).as_atom(),
            Some(INVALID)
        );
        let mut nested = Word::int(1);
        for _ in 0..4 {
            let next = ctx.heap.alloc_tuple(&[nested])?;
            ctx.heap.dec_rc(nested)?;
            nested = next;
        }
        assert_eq!(
            call(&mut ctx, Word::int(38), Word::int(14), nested).as_atom(),
            Some(INVALID)
        );
        ctx.heap.dec_rc(nested)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test allocates and releases raw Word fixtures on RtHeap"
)]
fn abi_reads_bigint_sequences_and_rejects_bad_nested_elements() -> Result<(), RtError> {
    let mut ctx = RtContext::default();
    // SAFETY: All raw words belong exclusively to `ctx.heap` and are released below.
    unsafe {
        let zero_bi = ctx.heap.alloc_bigint(0, &[])?;
        let zero_out = call(&mut ctx, Word::int(1), Word::int(0), zero_bi);
        assert_eq!(ctx.heap.bytes_as_slice(zero_out)?, &[0]);
        ctx.heap.dec_rc(zero_out)?;
        ctx.heap.dec_rc(zero_bi)?;

        let u64_max = ctx.heap.alloc_bigint(1, &[u64::MAX])?;
        let u64_out = call(&mut ctx, Word::int(7), Word::int(1), u64_max);
        assert_eq!(ctx.heap.bytes_as_slice(u64_out)?, &[0xFF; 8]);
        ctx.heap.dec_rc(u64_out)?;
        ctx.heap.dec_rc(u64_max)?;

        let wide_bi = ctx.heap.alloc_bigint(1, &[0, 1])?;
        assert_eq!(
            call(&mut ctx, Word::int(7), Word::int(1), wide_bi).as_atom(),
            Some(INVALID)
        );
        ctx.heap.dec_rc(wide_bi)?;

        let s_a = ctx.heap.alloc_rope_str("a")?;
        let arr = ctx.heap.alloc_array(&[s_a])?;
        let pvec = ctx.heap.alloc_pvec(&[s_a])?;
        let seq = ctx.heap.alloc_pam_seq(&[s_a])?;
        for input in [arr, pvec, seq] {
            let out = call(&mut ctx, Word::int(22), Word::int(0), input);
            assert_eq!(ctx.heap.rope_to_string(out)?, "a\n");
            ctx.heap.dec_rc(out)?;
        }
        ctx.heap.dec_rc(arr)?;
        ctx.heap.dec_rc(pvec)?;
        ctx.heap.dec_rc(seq)?;
        ctx.heap.dec_rc(s_a)?;

        // Invalid nested element inside each container variant fails closed as `#invalid`.
        let bad_tup = ctx.heap.alloc_tuple(&[Word::bool(false)])?;
        let bad_arr = ctx.heap.alloc_array(&[Word::bool(false)])?;
        let bad_pvec = ctx.heap.alloc_pvec(&[Word::bool(false)])?;
        let bad_seq = ctx.heap.alloc_pam_seq(&[Word::bool(false)])?;
        for bad in [bad_tup, bad_arr, bad_pvec, bad_seq] {
            assert_eq!(
                call(&mut ctx, Word::int(22), Word::int(0), bad).as_atom(),
                Some(INVALID)
            );
            ctx.heap.dec_rc(bad)?;
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test sweeps OOM limits across raw Word C-ABI calls"
)]
fn abi_oom_sweep_enforces_zero_leaks_on_list_and_error_paths() -> Result<(), RtError> {
    let mut saw_alloc_failed = false;
    for limit in (64u64..=640).step_by(16) {
        let mut tight = RtContext::with_limits(1024, limit);
        let Ok(wire) = tight.heap.alloc_rope_str("a\nb\nc\n") else {
            assert_eq!(tight.heap.live_objects(), 0);
            continue;
        };
        // SAFETY: `wire` and any returned heap word belong exclusively to `tight.heap`.
        unsafe {
            let res = call(&mut tight, Word::int(-22), Word::int(0), wire);
            if res.as_atom() == Some(ALLOC) {
                saw_alloc_failed = true;
            } else {
                tight.heap.dec_rc(res)?;
            }
            let err_res = call(&mut tight, Word::int(-16), Word::int(0), wire);
            if err_res.as_atom() == Some(ALLOC) {
                saw_alloc_failed = true;
            } else {
                tight.heap.dec_rc(err_res)?;
            }
            tight.heap.dec_rc(wire)?;
        }
        assert_eq!(tight.heap.live_objects(), 0);
    }
    assert!(saw_alloc_failed, "expected OOM sweep to hit #allocFailed");
    Ok(())
}
