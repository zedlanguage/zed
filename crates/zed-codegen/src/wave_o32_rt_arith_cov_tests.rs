//! Wave O32 coverage tests for `rt_arith` BigInt bitwise/shift and f32 fallback paths.

use zed_num::Int;
use zed_rt::{RtContext, Word};

use crate::abi_map::{AtomTable, F32_OP_FLAG};
use crate::rt_arith::{int_to_word_with_atom, zed_jit_prim_binary, zed_jit_prim_unary};

const OP_ADD: u32 = 1;
const OP_NEG: u32 = 6;
const OP_ABS: u32 = 7;
const OP_BIT_AND: u32 = 19;
const OP_BIT_OR: u32 = 20;
const OP_BIT_XOR: u32 = 21;
const OP_SHL: u32 = 23;

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI BigInt bitwise/shift/f32 fallbacks"
)]
fn wave_o32_rt_arith_bigint_and_f32_fallbacks() {
    let mut ctx = RtContext::new(64);
    let at = AtomTable::default();
    let big = int_to_word_with_atom(
        &mut ctx,
        &Int::from(i128::from(i64::MAX) + 7),
        at.alloc_failed,
    );
    let mask = Word::int(0xFF);
    let zero = Word::int(0);
    let flt = Word::f64(2.5);
    // SAFETY: `ctx`, `at`, `big`, `mask`, `zero`, and `flt` are valid live values in `ctx.heap`.
    unsafe {
        for op in [OP_BIT_AND, OP_BIT_OR, OP_BIT_XOR] {
            let res = zed_jit_prim_binary(
                &mut ctx,
                op,
                &at,
                big.tag(),
                big.payload(),
                mask.tag(),
                mask.payload(),
            );
            ctx.heap.dec_rc(res).ok();
        }
        let sh0 = zed_jit_prim_binary(
            &mut ctx,
            OP_SHL,
            &at,
            zero.tag(),
            zero.payload(),
            big.tag(),
            big.payload(),
        );
        assert_eq!(sh0, zero);
        let sho = zed_jit_prim_binary(
            &mut ctx,
            OP_SHL,
            &at,
            mask.tag(),
            mask.payload(),
            big.tag(),
            big.payload(),
        );
        assert_eq!(sho, Word::atom(at.int_overflow));
        let u = zed_jit_prim_unary(
            &mut ctx,
            OP_NEG | F32_OP_FLAG,
            &at,
            flt.tag(),
            flt.payload(),
        );
        let a = zed_jit_prim_unary(&mut ctx, OP_ABS | F32_OP_FLAG, &at, u.tag(), u.payload());
        assert_eq!(a, flt);
        let b32 = zed_jit_prim_binary(
            &mut ctx,
            OP_ADD | F32_OP_FLAG,
            &at,
            flt.tag(),
            flt.payload(),
            flt.tag(),
            flt.payload(),
        );
        assert_eq!(b32, Word::f64(5.0));
        ctx.heap.dec_rc(big).ok();
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn wave3_i128_fast_path_pure_helpers_cov() {
    use crate::rt_arith_fast::{
        FastI128Res, bigint_parts_to_i128, try_eval_i128_binary, try_eval_i128_unary,
    };
    let at = AtomTable::default();
    assert_eq!(bigint_parts_to_i128(0, &[]), Some(0));
    assert_eq!(bigint_parts_to_i128(1, &[]), Some(0));
    assert_eq!(bigint_parts_to_i128(1, &[1, 2, 3]), None);
    assert_eq!(bigint_parts_to_i128(1, &[42]), Some(42));
    assert_eq!(bigint_parts_to_i128(-1, &[42]), Some(-42));
    assert_eq!(bigint_parts_to_i128(-1, &[0, 1u64 << 63]), Some(i128::MIN));
    assert_eq!(
        bigint_parts_to_i128(1, &[u64::MAX, i64::MAX as u64]),
        Some(i128::MAX)
    );
    assert_eq!(bigint_parts_to_i128(1, &[0, 1u64 << 63]), None);
    assert_eq!(bigint_parts_to_i128(-1, &[1, 1u64 << 63]), None);

    assert!(matches!(
        try_eval_i128_binary(1, &at, 10, 20),
        Some(FastI128Res::Int(30))
    ));
    assert!(matches!(
        try_eval_i128_binary(2, &at, 10, 20),
        Some(FastI128Res::Int(-10))
    ));
    assert!(matches!(
        try_eval_i128_binary(3, &at, 6, 7),
        Some(FastI128Res::Int(42))
    ));
    assert!(matches!(
        try_eval_i128_binary(4, &at, -7, 3),
        Some(FastI128Res::Int(-3))
    ));
    assert!(
        matches!(try_eval_i128_binary(4, &at, 7, 0), Some(FastI128Res::Word(w)) if w == Word::atom(at.div_by_zero))
    );
    assert!(try_eval_i128_binary(4, &at, i128::MIN, -1).is_none());
    assert!(matches!(
        try_eval_i128_binary(5, &at, -7, 3),
        Some(FastI128Res::Int(2))
    ));
    assert!(
        matches!(try_eval_i128_binary(5, &at, 7, 0), Some(FastI128Res::Word(w)) if w == Word::atom(at.div_by_zero))
    );
    assert!(
        matches!(try_eval_i128_binary(5, &at, 7, -3), Some(FastI128Res::Word(w)) if w == Word::atom(at.div_by_zero))
    );
    for (op, expect) in [
        (9, false),
        (10, true),
        (11, true),
        (12, true),
        (13, false),
        (14, false),
    ] {
        assert!(
            matches!(try_eval_i128_binary(op, &at, 1, 2), Some(FastI128Res::Word(w)) if w == Word::bool(expect))
        );
    }
    assert!(matches!(
        try_eval_i128_binary(19, &at, 0xFF, 0x0F),
        Some(FastI128Res::Int(0x0F))
    ));
    assert!(matches!(
        try_eval_i128_binary(20, &at, 0xF0, 0x0F),
        Some(FastI128Res::Int(0xFF))
    ));
    assert!(matches!(
        try_eval_i128_binary(21, &at, 0xFF, 0x0F),
        Some(FastI128Res::Int(0xF0))
    ));
    assert!(
        matches!(try_eval_i128_binary(23, &at, 1, -1), Some(FastI128Res::Word(w)) if w == Word::atom(at.invalid))
    );
    assert!(
        matches!(try_eval_i128_binary(23, &at, 0, 500), Some(FastI128Res::Word(w)) if w == Word::int(0))
    );
    assert!(
        matches!(try_eval_i128_binary(23, &at, 1, 80), Some(FastI128Res::Int(v)) if v == (1i128 << 80))
    );
    assert!(try_eval_i128_binary(23, &at, 1, 127).is_none());
    assert!(try_eval_i128_binary(23, &at, i128::MAX, 1).is_none());
    assert!(
        matches!(try_eval_i128_binary(24, &at, 16, -1), Some(FastI128Res::Word(w)) if w == Word::atom(at.invalid))
    );
    assert!(matches!(
        try_eval_i128_binary(24, &at, 1i128 << 80, 80),
        Some(FastI128Res::Int(1))
    ));
    assert!(
        matches!(try_eval_i128_binary(24, &at, 16, 200), Some(FastI128Res::Word(w)) if w == Word::int(0))
    );
    assert!(
        matches!(try_eval_i128_binary(24, &at, -16, 200), Some(FastI128Res::Word(w)) if w == Word::int(-1))
    );
    assert!(try_eval_i128_binary(99, &at, 1, 2).is_none());

    assert_eq!(try_eval_i128_unary(6, 5), Some(-5));
    assert_eq!(try_eval_i128_unary(6, i128::MIN), None);
    assert_eq!(try_eval_i128_unary(7, -5), Some(5));
    assert_eq!(try_eval_i128_unary(22, 5), Some(!5));
    assert_eq!(try_eval_i128_unary(99, 5), None);
}

#[test]
#[expect(unsafe_code, reason = "testing C-ABI i128 slim/bytes/cmp fast paths")]
fn wave3_i128_slim_arith_cmp_and_bytes_inline_cov() {
    use crate::rt_arith::{i128_to_word_with_atom, zed_jit_const_bigint};
    use crate::rt_arith_slim::{
        zed_jit_prim_int_addsub, zed_jit_prim_int_divmod, zed_jit_prim_int_mul,
        zed_jit_prim_int_ord,
    };
    use crate::rt_cmp::{word_ieee_order, word_surface_eq};
    use crate::rt_coll_seq::zed_jit_bytes_make_owned;
    let mut ctx = RtContext::new(256);
    let at = AtomTable::default();
    let big_a = i128_to_word_with_atom(&mut ctx, 1i128 << 64, at.alloc_failed);
    let big_b = i128_to_word_with_atom(&mut ctx, -(1i128 << 70), at.alloc_failed);
    let three = Word::int(3);
    let zero = Word::int(0);
    // SAFETY: All words belong to `ctx.heap` and are properly released before exit.
    unsafe {
        let sum = zed_jit_prim_int_addsub(
            &mut ctx,
            1,
            &at,
            big_a.tag(),
            big_a.payload(),
            three.tag(),
            three.payload(),
        );
        let prod = zed_jit_prim_int_mul(
            &mut ctx,
            3,
            &at,
            big_a.tag(),
            big_a.payload(),
            three.tag(),
            three.payload(),
        );
        let q = zed_jit_prim_int_divmod(
            &mut ctx,
            4,
            &at,
            big_a.tag(),
            big_a.payload(),
            three.tag(),
            three.payload(),
        );
        let dz = zed_jit_prim_int_divmod(
            &mut ctx,
            4,
            &at,
            big_a.tag(),
            big_a.payload(),
            zero.tag(),
            zero.payload(),
        );
        assert_eq!(dz, Word::atom(at.div_by_zero));
        assert_eq!(
            zed_jit_prim_int_ord(
                &mut ctx,
                11,
                &at,
                big_b.tag(),
                big_b.payload(),
                big_a.tag(),
                big_a.payload()
            ),
            Word::bool(true)
        );
        assert_eq!(
            zed_jit_prim_int_ord(
                &mut ctx,
                12,
                &at,
                big_a.tag(),
                big_a.payload(),
                big_a.tag(),
                big_a.payload()
            ),
            Word::bool(true)
        );
        assert_eq!(
            zed_jit_prim_int_ord(
                &mut ctx,
                13,
                &at,
                big_a.tag(),
                big_a.payload(),
                big_b.tag(),
                big_b.payload()
            ),
            Word::bool(true)
        );
        assert_eq!(
            zed_jit_prim_int_ord(
                &mut ctx,
                14,
                &at,
                big_a.tag(),
                big_a.payload(),
                big_a.tag(),
                big_a.payload()
            ),
            Word::bool(true)
        );
        assert!(word_surface_eq(&ctx, big_a, big_a));
        assert!(!word_surface_eq(&ctx, big_a, big_b));
        assert_eq!(
            word_ieee_order(&ctx, big_b, big_a),
            Some(Some(std::cmp::Ordering::Less))
        );
        let neg_a = zed_jit_prim_unary(&mut ctx, 6, &at, big_a.tag(), big_a.payload());
        let abs_b = zed_jit_prim_unary(&mut ctx, 7, &at, big_b.tag(), big_b.payload());
        let limbs_small = [1u64.to_le_bytes(), 2u64.to_le_bytes()].concat();
        let cb_small =
            zed_jit_const_bigint(&mut ctx, &at, 1, limbs_small.as_ptr(), limbs_small.len());
        let limbs_big = [1u64; 10]
            .iter()
            .flat_map(|v| v.to_le_bytes())
            .collect::<Vec<_>>();
        let cb_big = zed_jit_const_bigint(&mut ctx, &at, -1, limbs_big.as_ptr(), limbs_big.len());
        let small_ws = [Word::int(1), Word::int(255)];
        let bs_small = zed_jit_bytes_make_owned(&mut ctx, &at, small_ws.as_ptr(), small_ws.len());
        let bad_ws = [Word::int(300)];
        assert_eq!(
            zed_jit_bytes_make_owned(&mut ctx, &at, bad_ws.as_ptr(), 1),
            Word::atom(at.invalid)
        );
        let large_ws = [Word::int(7); 70];
        let bs_large = zed_jit_bytes_make_owned(&mut ctx, &at, large_ws.as_ptr(), large_ws.len());
        let mut bad_large = [Word::int(7); 70];
        bad_large[69] = Word::int(-1);
        assert_eq!(
            zed_jit_bytes_make_owned(&mut ctx, &at, bad_large.as_ptr(), bad_large.len()),
            Word::atom(at.invalid)
        );
        for w in [
            big_a, big_b, sum, prod, q, neg_a, abs_b, cb_small, cb_big, bs_small, bs_large,
        ] {
            ctx.heap.dec_rc(w).ok();
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn wave3_tree_shake_cg_rest_leaf_matches_none_and_some_reg_calls() {
    use zed_ds::Id;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, RestitutedCallSite, ZirType,
        plan_module_rc,
    };
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let ps = ParamSpec {
        name: None,
        fact: int_f.clone(),
    };
    let mut b = ModuleBuilder::new();
    let (callee, r_callee, p_callee) = b
        .begin_function(
            interner.intern("callee"),
            std::slice::from_ref(&ps),
            true,
            sp,
        )
        .expect("ok");
    b.set_region_results(r_callee, &[p_callee[0]]).expect("ok");
    let (caller, r_caller, p_caller) = b
        .begin_function(interner.intern("caller"), &[ps], true, sp)
        .expect("ok");
    let (apply_nid, res) = b
        .emit_apply(
            r_caller,
            ApplyTarget::Direct(callee),
            &[p_caller[0]],
            &[int_f],
            sp,
        )
        .expect("ok");
    b.set_region_results(r_caller, &[res[0]]).expect("ok");
    b.set_entry(caller);
    let zir = b.finish();
    let mut rc = plan_module_rc(&zir).expect("ok");
    rc.restituted_calls.insert(
        apply_nid,
        RestitutedCallSite {
            slot_mask: 1,
            tags: Vec::new(),
            unhandled_drops: Vec::new(),
        },
    );
    let tb = crate::tail_call::tail_borrow::TailBorrowPlan::build(&zir, &rc);
    let mut reg_calls = vec![false; zir.regions.len()];
    reg_calls[r_caller.index()] = true;
    let (g_some, lf_some) = crate::tail_call::tree_shake_cg::compute_func_stack_guards_and_leaves(
        &zir,
        &rc,
        &tb,
        Some(&reg_calls),
    );
    let (g_none, lf_none) =
        crate::tail_call::tree_shake_cg::compute_func_stack_guards_and_leaves(&zir, &rc, &tb, None);
    assert_eq!(g_some, g_none);
    assert_eq!(lf_some, lf_none);
    assert!(g_some[callee.index()]);
    assert!(g_some[caller.index()]);
}

#[test]
#[expect(
    unsafe_code,
    reason = "covering >128-bit BigInt & Rat pow fallbacks in rt_arith/rt_arith_slim"
)]
fn wave3_bigint_over_i128_fallbacks_cov() {
    use crate::rt_arith::rat_to_word;
    use crate::rt_arith_slim::zed_jit_prim_int_divmod;
    let mut ctx = RtContext::new(64);
    let at = AtomTable::default();
    let big_v = Int::from(i128::MAX).add(&Int::from(17_i64));
    let big = int_to_word_with_atom(&mut ctx, &big_v, at.alloc_failed);
    let nbig = int_to_word_with_atom(&mut ctx, &big_v.neg(), at.alloc_failed);
    let r23 = rat_to_word(
        &mut ctx,
        &zed_num::Rat::new(Int::from(2), Int::from(3)).expect("r"),
    );
    let r01 = rat_to_word(
        &mut ctx,
        &zed_num::Rat::new(Int::from(0), Int::from(1)).expect("r"),
    );
    let (w3, w0) = (Word::int(3), Word::int(0));
    // SAFETY: all Words are live in `ctx.heap` and released before returning.
    unsafe {
        let mfail = zed_jit_prim_binary(
            &mut ctx,
            1,
            &at,
            Word::atom(900).tag(),
            900,
            Word::atom(901).tag(),
            901,
        );
        assert!(ctx.heap.dec_rc(mfail).is_ok());
        for op in [OP_NEG, OP_ABS, 22] {
            let r = zed_jit_prim_unary(&mut ctx, op, &at, nbig.tag(), nbig.payload_bits());
            assert!(ctx.heap.dec_rc(r).is_ok());
        }
        for (op, a, b) in [
            (OP_BIT_AND, big, w3),
            (OP_BIT_OR, big, w3),
            (OP_BIT_XOR, big, w3),
            (24, big, w3),
            (4, big, w0),
            (5, big, w0),
            (8, r23, Word::int(2)),
            (8, r01, Word::int(-1)),
            (8, r23, Word::int(1_000_000)),
        ] {
            let r = zed_jit_prim_binary(
                &mut ctx,
                op,
                &at,
                a.tag(),
                a.payload_bits(),
                b.tag(),
                b.payload_bits(),
            );
            assert!(ctx.heap.dec_rc(r).is_ok());
        }
        for op in [4_u32, 5_u32] {
            let r = zed_jit_prim_int_divmod(
                &mut ctx,
                op,
                &at,
                big.tag(),
                big.payload_bits(),
                w3.tag(),
                w3.payload_bits(),
            );
            assert!(ctx.heap.dec_rc(r).is_ok());
        }
        for w in [r23, r01, big, nbig] {
            assert!(ctx.heap.dec_rc(w).is_ok());
        }
    }
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
}
