//! Unit tests exercising malformed/truncated wire byte slices and stack overflow
//! guards in [`super`] (`rt_type_test_ops.rs`).

use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, Word};

use super::{
    Task, TaskStack, eval_comb_node, index_node_offsets, matches_int_bound, matches_int_mod,
    matches_int_set, read_i64_at, read_u32_at, read_u64_at,
};

#[test]
fn truncated_and_overflow_wire_slices_fail_closed() {
    let empty: &[u8] = &[];
    let short: &[u8] = &[1, 2, 3];

    // `read_*_at` on both out-of-bounds `pos` and truncated remaining slice.
    assert_eq!(read_u32_at(empty, 0), None);
    assert_eq!(read_u32_at(short, 0), None);
    assert_eq!(read_u32_at(short, usize::MAX), None);
    assert_eq!(read_i64_at(empty, 0), None);
    assert_eq!(read_i64_at(short, 0), None);
    assert_eq!(read_i64_at(short, usize::MAX), None);
    assert_eq!(read_u64_at(empty, 0), None);
    assert_eq!(read_u64_at(short, 0), None);
    assert_eq!(read_u64_at(short, usize::MAX), None);

    // `eval_comb_node` truncated length and truncated first child.
    let mut stack = TaskStack::new();
    assert_eq!(
        eval_comb_node(&[12, 1], &[0], 0, 12, 0, Word::int(1), &mut stack),
        None
    );
    let mut len_only = vec![12u8];
    len_only.extend_from_slice(&1u32.to_le_bytes());
    assert_eq!(
        eval_comb_node(&len_only, &[0], 0, 12, 0, Word::int(1), &mut stack),
        None
    );

    // `index_node_offsets` / `skip_node` overflow checks for opcodes 4, 9, 10 and truncated header.
    let mut offs = [0usize; 2];
    for &(op, extra) in &[(4u8, 0usize), (9u8, 0usize), (10u8, 1usize)] {
        let mut buf = vec![0u8; 17];
        buf.push(op);
        buf.extend(std::iter::repeat_n(0u8, extra));
        buf.extend_from_slice(&u32::MAX.to_le_bytes());
        assert!(!index_node_offsets(&buf, 1, &mut offs));
    }

    // Scalar/leaf matchers on truncated slices fail closed with `false` (zero panics).
    let ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w = Word::int(42);
    #[expect(
        unsafe_code,
        reason = "testing scalar Word leaf matchers on truncated wire buffers"
    )]
    // SAFETY: `w` is an inline integer Word (no heap pointer).
    unsafe {
        // `matches_int_bound`: truncated `lo` and truncated `hi`.
        assert!(!matches_int_bound(&ctx, &[2, 3, 0, 0], 0, w));
        let mut only_lo = vec![2u8, 3u8];
        only_lo.extend_from_slice(&0i64.to_le_bytes());
        assert!(!matches_int_bound(&ctx, &only_lo, 0, w));

        // `matches_int_mod`: truncated `modulus` and truncated `rem`.
        assert!(!matches_int_mod(&ctx, &[3, 0, 0], 0, w));
        let mut only_mod = vec![3u8];
        only_mod.extend_from_slice(&2i64.to_le_bytes());
        assert!(!matches_int_mod(&ctx, &only_mod, 0, w));

        // `matches_int_set`: truncated `len` and truncated interval entry.
        assert!(!matches_int_set(&ctx, &[4, 0], 0, w));
        let mut trunc_iv = vec![4u8];
        trunc_iv.extend_from_slice(&1u32.to_le_bytes());
        trunc_iv.extend_from_slice(&0i64.to_le_bytes()); // missing hi
        assert!(!matches_int_set(&ctx, &trunc_iv, 0, w));
    }

    // Exercise `TaskStack` overflow path beyond `INLINE_CAP`.
    let mut ts = TaskStack::new();
    for _ in 0..40 {
        ts.push(Task::Not);
    }
    let mut popped = 0usize;
    while ts.pop().is_some() {
        popped += 1;
    }
    assert_eq!(popped, 40);
}
