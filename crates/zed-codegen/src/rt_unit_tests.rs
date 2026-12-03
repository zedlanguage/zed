//! Unit tests for internal `zed_jit_*` runtime shims, comparison/equality edge
//! cases, null-context guards, and failure-atom propagation (`R1-08a`).

use std::cmp::Ordering;

use zed_num::{Int, Rat};
use zed_rt::{RtContext, Word, builtin_atom};
use zed_zir::PrimOp;

use crate::abi_map::{AtomTable, SsaVal, ValRepr};
use crate::rt_arith::{
    encode_rat_blob, int_to_word, rat_to_word, word_to_int, word_to_rat, zed_jit_const_bigint,
    zed_jit_const_rat, zed_jit_i64_div_euclid, zed_jit_i64_rem_pos, zed_jit_prim_binary,
    zed_jit_prim_unary,
};
use crate::rt_atoms::{
    zed_jit_atom_is, zed_jit_atom_payload_owned, zed_jit_atom_tag, zed_jit_atom_wrap_owned,
    zed_jit_atom_wrap_reuse_owned, zed_jit_closure_new_owned, zed_jit_closure_reuse_owned,
    zed_jit_const_bytes, zed_jit_const_str, zed_jit_drop_words, zed_jit_user_atom_id,
};
use crate::rt_cmp::{format_word_canonical, word_ieee_order, word_surface_eq};
use crate::rt_shims::{
    zed_jit_array_get_owned, zed_jit_array_new_owned, zed_jit_array_reuse_owned,
    zed_jit_array_slice_owned, zed_jit_len, zed_jit_tuple_get_owned, zed_jit_tuple_new_owned,
    zed_jit_tuple_reuse_owned,
};
use crate::ssa_prim::prim_opcode;

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn rt_cmp_covers_all_equality_and_ordering_cases() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut rt = RtContext::default();
        let big_a = int_to_word(&mut rt, &Int::from(i128::from(i64::MAX) * 2));
        let big_b = int_to_word(&mut rt, &Int::from(i128::from(i64::MAX) * 3));
        assert!(word_surface_eq(&rt, big_a, big_a));
        assert!(!word_surface_eq(&rt, big_a, big_b));
        assert_eq!(
            word_ieee_order(&rt, big_a, big_b),
            Some(Some(Ordering::Less))
        );
        assert_eq!(
            word_ieee_order(&rt, big_b, big_a),
            Some(Some(Ordering::Greater))
        );

        let r1 = rat_to_word(&mut rt, &Rat::new(Int::from(1), Int::from(3)).unwrap());
        let r2 = rat_to_word(&mut rt, &Rat::new(Int::from(2), Int::from(3)).unwrap());
        assert!(word_surface_eq(&rt, r1, r1));
        assert!(!word_surface_eq(&rt, r1, r2));
        assert_eq!(word_ieee_order(&rt, r1, r2), Some(Some(Ordering::Less)));
        assert_eq!(word_ieee_order(&rt, r1, r1), Some(Some(Ordering::Equal)));

        let s1 = rt.heap.alloc_rope_str("aa").unwrap();
        let s2 = rt.heap.alloc_rope_str("ab").unwrap();
        assert!(word_surface_eq(&rt, s1, s1));
        assert!(!word_surface_eq(&rt, s1, s2));
        assert_eq!(word_ieee_order(&rt, s1, s2), Some(Some(Ordering::Less)));
        assert_eq!(word_ieee_order(&rt, s1, s1), Some(Some(Ordering::Equal)));

        let a1 = rt.heap.alloc_array(&[Word::int(1), Word::int(2)]).unwrap();
        let a2 = rt.heap.alloc_array(&[Word::int(1)]).unwrap();
        assert!(word_surface_eq(&rt, a1, a1));
        assert!(!word_surface_eq(&rt, a1, a2));

        let t1 = rt.heap.alloc_tuple(&[Word::int(1), Word::int(2)]).unwrap();
        let t2 = rt.heap.alloc_tuple(&[Word::int(1), Word::int(3)]).unwrap();
        let t3 = rt.heap.alloc_tuple(&[Word::int(1)]).unwrap();
        assert!(word_surface_eq(&rt, t1, t1));
        assert!(!word_surface_eq(&rt, t1, t2));
        assert_eq!(word_ieee_order(&rt, t1, t2), Some(Some(Ordering::Less)));
        assert_eq!(word_ieee_order(&rt, t1, t1), Some(Some(Ordering::Equal)));
        assert_eq!(word_ieee_order(&rt, t1, t3), None);

        let p1 = rt.heap.alloc_atom_payload(10, Word::int(1)).unwrap();
        let p2 = rt.heap.alloc_atom_payload(11, Word::int(1)).unwrap();
        assert!(word_surface_eq(&rt, p1, p1));
        assert!(!word_surface_eq(&rt, p1, p2));
        assert!(!word_surface_eq(&rt, p1, s1));

        assert_eq!(
            word_ieee_order(&rt, Word::f64(f64::NAN), Word::f64(1.0)),
            Some(None)
        );
        assert_eq!(
            word_ieee_order(&rt, Word::f64(1.0), Word::f64(2.0)),
            Some(Some(Ordering::Less))
        );
        assert_eq!(
            word_ieee_order(&rt, Word::f64(1.0), Word::f64(1.0)),
            Some(Some(Ordering::Equal))
        );
        assert_eq!(
            word_ieee_order(&rt, Word::bool(false), Word::bool(true)),
            Some(Some(Ordering::Less))
        );
        assert_eq!(
            word_ieee_order(&rt, Word::bool(true), Word::bool(true)),
            Some(Some(Ordering::Equal))
        );
        assert_eq!(word_ieee_order(&rt, Word::int(1), Word::bool(true)), None);
        assert!(!word_surface_eq(
            &rt,
            Word::f64(f64::NAN),
            Word::f64(f64::NAN)
        ));
        assert!(!word_surface_eq(&rt, Word::int(1), Word::int(2)));

        for w in [big_a, big_b, r1, r2, s1, s2, a1, a2, t1, t2, t3, p1, p2] {
            rt.heap.dec_rc(w).unwrap();
        }
        assert_eq!(rt.heap.live_objects(), 0);
    }
}

#[expect(
    unsafe_code,
    reason = "unit testing internal C-ABI runtime shims directly"
)]
#[test]
fn rt_shims_and_atoms_cover_null_oom_propagation_and_reuse_fallbacks() {
    let mut rt = RtContext::default();
    let at = AtomTable::default();
    let ctx: *mut RtContext = &raw mut rt;
    let cctx: *const RtContext = &raw const rt;
    let atoms: *const AtomTable = &raw const at;
    let null_m: *mut RtContext = std::ptr::null_mut();
    let null_c: *const RtContext = std::ptr::null();

    // SAFETY: Testing explicit null-context error paths and valid `rt` pointers.
    unsafe {
        assert_eq!(
            zed_jit_tuple_new_owned(null_m, atoms, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_tuple_reuse_owned(null_m, atoms, 0, 0, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_tuple_get_owned(null_m, atoms, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        // Null and unaligned AtomTable pointers safely fall back to DEFAULT_ATOMS
        let unaligned_atoms = std::ptr::without_provenance::<AtomTable>(1);
        assert_eq!(
            zed_jit_tuple_get_owned(ctx, std::ptr::null(), 0, 0, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            zed_jit_tuple_get_owned(ctx, unaligned_atoms, 0, 0, 0),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            zed_jit_array_new_owned(null_m, atoms, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_array_reuse_owned(null_m, atoms, 0, 0, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_array_get_owned(null_m, atoms, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_array_slice_owned(null_m, atoms, 0, 0, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_len(null_m, atoms, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_atom_wrap_owned(null_m, atoms, 1, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_atom_wrap_reuse_owned(null_m, atoms, 0, 0, 1, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_atom_tag(null_c, atoms, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_atom_payload_owned(null_m, atoms, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_jit_atom_is(null_c, 0, 0, 1), 0);
        assert_eq!(zed_jit_user_atom_id(null_c, 0, 0), -1);
        assert_eq!(
            zed_jit_closure_new_owned(null_m, atoms, 0, 0, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_closure_reuse_owned(null_m, atoms, 0, 0, 0, 0, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_const_str(null_m, atoms, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_const_str(ctx, atoms, [0xffu8].as_ptr(), 1),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        let ok_str = zed_jit_const_str(ctx, atoms, b"hi".as_ptr(), 2);
        assert_eq!(
            zed_jit_len(ctx, atoms, ok_str.tag(), ok_str.payload_bits()),
            Word::int(2)
        );
        (*ctx).heap.dec_rc(ok_str).unwrap();
        assert_eq!(
            zed_jit_const_bytes(null_m, atoms, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_const_bigint(null_m, atoms, 1, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_const_rat(null_m, atoms, std::ptr::null(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_prim_unary(null_m, 6, atoms, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_prim_binary(null_m, 1, atoms, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        zed_jit_drop_words(null_m, std::ptr::null(), 0);

        // Atom propagation, bad indices, reuse fallbacks on shared objects
        let err_a = Word::atom(99);
        assert_eq!(
            zed_jit_tuple_get_owned(ctx, atoms, err_a.tag(), err_a.payload_bits(), 0),
            err_a
        );
        assert_eq!(
            zed_jit_tuple_get_owned(
                ctx,
                atoms,
                Word::int(1).tag(),
                Word::int(1).payload_bits(),
                0
            ),
            Word::atom(at.out_of_bounds)
        );
        assert_eq!(
            zed_jit_array_get_owned(
                ctx,
                atoms,
                err_a.tag(),
                err_a.payload_bits(),
                Word::int(0).tag(),
                0
            ),
            err_a
        );
        assert_eq!(
            zed_jit_array_get_owned(
                ctx,
                atoms,
                Word::int(0).tag(),
                0,
                err_a.tag(),
                err_a.payload_bits()
            ),
            err_a
        );
        assert_eq!(
            zed_jit_array_slice_owned(ctx, atoms, err_a.tag(), err_a.payload_bits(), 0, 0, 0, 0),
            err_a
        );
        assert_eq!(
            zed_jit_array_slice_owned(
                ctx,
                atoms,
                Word::int(0).tag(),
                0,
                Word::bool(false).tag(),
                0,
                0,
                0
            ),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_len(ctx, atoms, err_a.tag(), err_a.payload_bits()),
            err_a
        );
        assert_eq!(
            zed_jit_len(ctx, atoms, Word::int(5).tag(), 5),
            Word::atom(at.type_mismatch)
        );

        // Shared tuple/array reuse fallback
        let items = [Word::int(1), Word::int(2)];
        let t = zed_jit_tuple_new_owned(ctx, atoms, items.as_ptr(), items.len());
        (*ctx).heap.inc_rc(t).unwrap();
        let t2 = zed_jit_tuple_reuse_owned(
            ctx,
            atoms,
            t.tag(),
            t.payload_bits(),
            items.as_ptr(),
            items.len(),
        );
        assert_eq!(
            zed_jit_len(ctx, atoms, t2.tag(), t2.payload_bits()),
            Word::int(2)
        );
        (*ctx).heap.dec_rc(t).unwrap();
        (*ctx).heap.dec_rc(t2).unwrap();

        let arr = zed_jit_array_new_owned(ctx, atoms, items.as_ptr(), items.len());
        (*ctx).heap.inc_rc(arr).unwrap();
        let arr2 = zed_jit_array_reuse_owned(
            ctx,
            atoms,
            arr.tag(),
            arr.payload_bits(),
            items.as_ptr(),
            items.len(),
        );
        let bad_sl = zed_jit_array_slice_owned(
            ctx,
            atoms,
            arr2.tag(),
            arr2.payload_bits(),
            Word::int(5).tag(),
            5,
            Word::int(1).tag(),
            1,
        );
        assert_eq!(
            zed_jit_len(ctx, atoms, bad_sl.tag(), bad_sl.payload_bits()),
            Word::int(0)
        );
        (*ctx).heap.dec_rc(bad_sl).unwrap();
        (*ctx).heap.dec_rc(arr).unwrap();
        (*ctx).heap.dec_rc(arr2).unwrap();

        // Atom wrap 0 args, wrap reuse multi-arg fallback, atom_tag/payload mismatch
        assert_eq!(
            zed_jit_atom_wrap_owned(ctx, atoms, 42, std::ptr::null(), 0),
            Word::atom(42)
        );
        let ap = zed_jit_atom_wrap_owned(ctx, atoms, 42, items.as_ptr(), 2);
        let ap2 = zed_jit_atom_wrap_reuse_owned(
            ctx,
            atoms,
            ap.tag(),
            ap.payload_bits(),
            43,
            items.as_ptr(),
            2,
        );
        assert_eq!(
            zed_jit_atom_tag(cctx, atoms, ap2.tag(), ap2.payload_bits()),
            Word::atom(43)
        );
        assert_eq!(
            zed_jit_atom_tag(cctx, atoms, Word::int(1).tag(), 1),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_atom_payload_owned(ctx, atoms, Word::int(1).tag(), 1),
            Word::atom(at.type_mismatch)
        );
        (*ctx).heap.dec_rc(ap2).unwrap();

        // Closure reuse + bad rat/bigint blobs
        let clo = zed_jit_closure_new_owned(ctx, atoms, 1, 0, std::ptr::null(), 0);
        let clo2 = zed_jit_closure_reuse_owned(
            ctx,
            atoms,
            clo.tag(),
            clo.payload_bits(),
            2,
            0,
            std::ptr::null(),
            0,
        );
        (*ctx).heap.dec_rc(clo2).unwrap();

        assert_eq!(
            zed_jit_const_rat(ctx, atoms, [0u8; 3].as_ptr(), 3),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_const_rat(ctx, atoms, [0u8; 10].as_ptr(), 10),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let zero_rat = Rat::new(Int::zero(), Int::one()).unwrap();
        let zblob = encode_rat_blob(&zero_rat);
        let zrw = zed_jit_const_rat(ctx, atoms, zblob.as_ptr(), zblob.len());
        assert_eq!(word_to_rat(&*ctx, zrw), Some(zero_rat));
        (*ctx).heap.dec_rc(zrw).unwrap();

        let zbig = zed_jit_const_bigint(ctx, atoms, 0, std::ptr::null(), 0);
        assert_eq!(word_to_int(&*ctx, zbig), Some(Int::zero()));
        (*ctx).heap.dec_rc(zbig).unwrap();
    }
    assert_eq!(rt.heap.live_objects(), 0);
}

#[expect(
    unsafe_code,
    reason = "unit testing boxed arithmetic C-ABI shim branches"
)]
#[test]
fn rt_arith_covers_unary_binary_rat_f64_pow_shift_and_error_paths() {
    let (mut rt, at) = (RtContext::default(), AtomTable::default());
    let (ctx, atoms): (*mut RtContext, *const AtomTable) = (&raw mut rt, &raw const at);

    assert!(prim_opcode(PrimOp::TupleMake).is_err());
    assert!(prim_opcode(PrimOp::Classes).is_err());
    let d = |a, b| zed_jit_i64_div_euclid(a, b);
    assert_eq!((d(-7, 2), d(7, -2), d(-7, -2), d(-1, 4)), (-4, -3, 4, -1));
    assert_eq!(zed_jit_i64_rem_pos(-7, 5), 3);
    assert!(SsaVal::from_slice(ValRepr::UnboxedI64, &[], &mut 0).is_err());
    assert!(crate::need::<u32>(None, "x").is_err());

    // SAFETY: `ctx` and `atoms` are valid live pointers for this test.
    unsafe {
        let unary = move |op: PrimOp, w: Word| {
            let code = prim_opcode(op).expect("scalar unary PrimOp");
            zed_jit_prim_unary(ctx, code, atoms, w.tag(), w.payload_bits())
        };
        let bin = move |op: PrimOp, a: Word, b: Word| {
            let code = prim_opcode(op).expect("scalar binary PrimOp");
            zed_jit_prim_binary(
                ctx,
                code,
                atoms,
                a.tag(),
                a.payload_bits(),
                b.tag(),
                b.payload_bits(),
            )
        };

        let err_a = Word::atom(77);
        assert_eq!(unary(PrimOp::Neg, err_a), err_a);
        assert_eq!(unary(PrimOp::Neg, Word::f64(2.5)), Word::f64(-2.5));
        assert_eq!(unary(PrimOp::Abs, Word::f64(-2.5)), Word::f64(2.5));
        assert_eq!(
            unary(PrimOp::Neg, Word::bool(true)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            unary(PrimOp::Abs, Word::bool(true)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            unary(PrimOp::Not, Word::int(1)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            unary(PrimOp::BitNot, Word::bool(true)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            zed_jit_prim_unary(ctx, 99, atoms, Word::int(1).tag(), 1),
            Word::atom(at.type_mismatch)
        );

        let r1 = rat_to_word(&mut *ctx, &Rat::new(Int::from(-3), Int::from(2)).unwrap());
        let r2 = rat_to_word(&mut *ctx, &Rat::new(Int::from(1), Int::from(4)).unwrap());
        for w in [
            unary(PrimOp::Neg, r1),
            unary(PrimOp::Abs, r1),
            bin(PrimOp::Sub, r1, r2),
            bin(PrimOp::Mul, r1, r2),
            bin(PrimOp::Mod, r1, r2),
        ] {
            (*ctx).heap.dec_rc(w).unwrap();
        }
        (*ctx).heap.dec_rc(r1).unwrap();
        (*ctx).heap.dec_rc(r2).unwrap();

        assert_eq!(bin(PrimOp::Add, err_a, Word::int(1)), err_a);
        assert_eq!(bin(PrimOp::Add, Word::int(1), err_a), err_a);
        assert_eq!(
            bin(PrimOp::Pow, Word::int(2), Word::int(-1)),
            Word::atom(at.invalid)
        );
        assert_eq!(
            bin(PrimOp::Pow, Word::int(2), Word::int(10_000_000)),
            Word::atom(at.int_overflow)
        );
        assert_eq!(
            bin(PrimOp::Pow, Word::f64(2.0), Word::int(3)),
            Word::f64(8.0)
        );
        assert_eq!(
            bin(PrimOp::Pow, Word::f64(f64::NAN), Word::int(0)),
            Word::f64(f64::NAN)
        );
        assert_eq!(
            bin(PrimOp::Mod, Word::f64(5.5), Word::f64(2.0)),
            Word::f64(1.5)
        );
        assert_eq!(
            bin(PrimOp::Pow, Word::f64(2.0), Word::f64(3.0)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            bin(PrimOp::Add, Word::bool(true), Word::int(1)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            bin(PrimOp::And, Word::bool(true), Word::bool(false)),
            Word::bool(false)
        );
        assert_eq!(
            bin(PrimOp::Or, Word::bool(true), Word::bool(false)),
            Word::bool(true)
        );
        assert_eq!(
            bin(PrimOp::Xor, Word::bool(true), Word::bool(false)),
            Word::bool(true)
        );
        assert_eq!(
            bin(PrimOp::BitAnd, Word::bool(true), Word::bool(false)),
            Word::atom(at.type_mismatch)
        );
        let shl_2000 = bin(PrimOp::Shl, Word::int(1), Word::int(2000));
        assert_eq!(
            word_to_int(&rt, shl_2000),
            Some(Int::from_bigint(Int::from(1).as_bigint() << 2000_usize))
        );
        rt.heap.dec_rc(shl_2000).unwrap();
        assert_eq!(
            bin(PrimOp::Shr, Word::int(1), Word::int(2000)),
            Word::int(0)
        );
        assert_eq!(
            bin(PrimOp::Shr, Word::int(-1), Word::int(2000)),
            Word::int(-1)
        );
        assert_eq!(
            bin(PrimOp::Shl, Word::int(1), Word::int(2_000_000)),
            Word::atom(at.int_overflow)
        );
        assert_eq!(
            bin(PrimOp::Shl, Word::int(1), Word::int(-1)),
            Word::atom(at.invalid)
        );
        assert_eq!(
            bin(PrimOp::Shr, Word::int(1), Word::int(-1)),
            Word::atom(at.invalid)
        );
        assert_eq!(
            bin(PrimOp::And, Word::int(1), Word::int(2)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            bin(PrimOp::And, Word::f64(1.0), Word::f64(2.0)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            bin(PrimOp::Lt, Word::int(1), Word::bool(true)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            bin(PrimOp::Le, Word::int(1), Word::int(2)),
            Word::bool(true)
        );
        assert_eq!(
            bin(PrimOp::Gt, Word::int(2), Word::int(1)),
            Word::bool(true)
        );
        assert_eq!(
            bin(PrimOp::Ge, Word::int(2), Word::int(2)),
            Word::bool(true)
        );
        assert_eq!(
            bin(PrimOp::Lt, Word::f64(f64::NAN), Word::f64(1.0)),
            Word::bool(false)
        );
        assert_eq!(
            zed_jit_prim_binary(ctx, 99, atoms, Word::int(1).tag(), 1, Word::int(2).tag(), 2),
            Word::atom(at.type_mismatch)
        );
    }
    assert_eq!(rt.heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test exercises unsafe raw Word helpers on live heap"
)]
fn bytes_lexicographical_ordering_and_rat_oom_short_circuit() {
    let mut rt = RtContext::default();
    let make = |rt: &mut RtContext, xs: &[i64]| {
        let ws: Vec<Word> = xs.iter().copied().map(Word::int).collect();
        // SAFETY: `ws` are scalar `Word::int`s; `arr` was just allocated in `rt.heap`.
        unsafe {
            let arr = rt.heap.alloc_array(&ws).unwrap();
            let out = rt
                .heap
                .alloc_atom_payload(crate::abi_map::INTERNAL_BYTES_TAG, arr)
                .unwrap();
            rt.heap.dec_rc(arr).unwrap();
            out
        }
    };
    let b1 = make(&mut rt, &[1, 2]);
    let b2 = make(&mut rt, &[1, 3]);
    let b3 = make(&mut rt, &[1, 2, 0]);
    // SAFETY: `b1`, `b2`, `b3` are live words owned by `rt.heap`.
    unsafe {
        assert_eq!(format_word_canonical(&rt, b1), "bytes:[1,2]");
        assert_eq!(word_ieee_order(&rt, b1, b1), Some(Some(Ordering::Equal)));
        assert_eq!(word_ieee_order(&rt, b1, b2), Some(Some(Ordering::Less)));
        assert_eq!(word_ieee_order(&rt, b1, b3), Some(Some(Ordering::Less)));
        assert_eq!(word_ieee_order(&rt, b2, b3), Some(Some(Ordering::Greater)));
        for w in [b1, b2, b3] {
            rt.heap.dec_rc(w).unwrap();
        }
    }
    assert_eq!(rt.heap.live_objects(), 0);

    let big = Int::from(i128::MAX);
    let big_r = Rat::new(
        big.mul(&Int::from(3)),
        big.mul(&Int::from(5)).add(&Int::from(1)),
    )
    .unwrap();
    let probe = int_to_word(&mut rt, &big_r.num());
    let num_bytes = rt.heap.stats().live_bytes;
    // SAFETY: `probe` was allocated in `rt.heap`.
    unsafe { rt.heap.dec_rc(probe).unwrap() };
    let af = Word::atom(builtin_atom::ALLOC_FAILED);
    assert_eq!(rat_to_word(&mut RtContext::with_limits(64, 0), &big_r), af);
    let mut rt_den = RtContext::with_limits(64, num_bytes);
    assert_eq!(rat_to_word(&mut rt_den, &big_r), af);
    assert_eq!(rt_den.heap.live_objects(), 0);
}

#[test]
fn prim_opcode_rejects_every_non_scalar_category() {
    use zed_zir::PrimOp as P;

    let non_scalar = [
        P::TupleMake,
        P::ArraySlice,
        P::IsAnyAtom,
        P::ArrayPush,
        P::MapMake,
        P::MapContains,
        P::SetRemove,
        P::SetDiff,
        P::BytesConcat,
        P::RangeGet,
        P::Discard,
        P::SeqConcat,
        P::SeqRangeSummary,
        P::JoinDiff,
    ];
    for op in non_scalar {
        let err = crate::ssa_prim::prim_opcode(op)
            .expect_err("non-scalar PrimOp must be rejected by scalar opcode dispatch");
        assert!(err.to_string().contains("unhandled non-scalar PrimOp"));
    }
}
