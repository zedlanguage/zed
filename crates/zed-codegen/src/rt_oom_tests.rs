//! Targeted unit tests for OOM fallback paths, tuple in-place reuse,
//! malformed internal representations, `proof_fold` boundary guards, and
//! `lib.rs` error/linker helpers (`R1-08a`).

use cranelift_module::ModuleError;
use zed_ds::DenseMap;
use zed_num::{Int, Rat};
use zed_rt::{RtContext, Word, builtin_atom};
use zed_zir::{ConstVal, PrimOp, ValueId, ZirGraph, ZirNode, ZirOp, ZirRegion};

use crate::abi_map::{AtomTable, INTERNAL_RAT_TAG};
use crate::proof_fold::{check_arith_traps, record_const_val, static_gamma_choice, try_fold_prim};
use crate::proof_opts::{ConstScalar, NodeOptInfo, OptStats};
use crate::rt_arith::{
    int_to_word, rat_to_word, word_to_int, word_to_rat, zed_jit_const_bigint, zed_jit_prim_binary,
};
use crate::rt_atoms::{
    zed_jit_atom_is, zed_jit_atom_payload_owned, zed_jit_atom_wrap_owned,
    zed_jit_atom_wrap_reuse_owned, zed_jit_closure_new_owned, zed_jit_closure_reuse_owned,
    zed_jit_const_bytes, zed_jit_const_str, zed_jit_drop_words, zed_jit_user_atom_id,
};
use crate::rt_shims::{
    zed_jit_array_get_owned, zed_jit_array_get_unchecked_owned, zed_jit_array_new_owned,
    zed_jit_array_reuse_owned, zed_jit_array_slice_owned, zed_jit_len, zed_jit_tuple_get_owned,
    zed_jit_tuple_new_owned, zed_jit_tuple_reuse_owned,
};
use crate::ssa_prim::prim_opcode;
use crate::{
    CodegenError, LinkerKind, OptLevel, backend_err, emit_object, eval_i64_jit, target_err,
};

#[test]
fn lib_error_conversions_linker_fallback_and_graph_validation() {
    let mod_err = CodegenError::from(ModuleError::InvalidImportDefinition("x".to_owned()));
    assert!(matches!(mod_err, CodegenError::Backend(_)));
    assert_eq!(LinkerKind::detect_in_paths(None), LinkerKind::SystemDriver);
    assert_eq!(
        target_err("no target"),
        CodegenError::Target("no target".to_owned())
    );
    assert_eq!(
        backend_err("emit failed"),
        CodegenError::Backend("emit failed".to_owned())
    );

    let empty = ZirGraph { regions: vec![] };
    assert_eq!(
        eval_i64_jit(&empty, OptLevel::Fast),
        Err(CodegenError::MissingResult)
    );
    assert_eq!(
        emit_object(&empty, OptLevel::Fast),
        Err(CodegenError::MissingResult)
    );

    let invalid = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::AddI64,
                inputs: vec![zed_zir::NodeId(99), zed_zir::NodeId(100)],
            }],
            result: Some(zed_zir::NodeId(0)),
        }],
    };
    assert!(matches!(
        eval_i64_jit(&invalid, OptLevel::Fast),
        Err(CodegenError::InvalidZir(_))
    ));
}

#[expect(
    unsafe_code,
    reason = "unit testing OOM, slice-guard, and tuple in-place reuse C-ABI shim paths"
)]
#[test]
fn rt_shims_and_atoms_cover_inplace_tuple_reuse_and_oom_fallbacks() {
    let mut rt = RtContext::default();
    let at = AtomTable::default();
    let ctx: *mut RtContext = &raw mut rt;
    let atoms: *const AtomTable = &raw const at;

    // SAFETY: Valid `ctx` and slice pointers; testing explicit invalid slice args too.
    unsafe {
        // Unique tuple in-place reuse (`reuse_slots_inplace(..., is_tuple = true)`)
        let items = [Word::int(10), Word::int(20)];
        let repl = [Word::int(30), Word::int(40)];
        let tup = zed_jit_tuple_new_owned(ctx, atoms, items.as_ptr(), items.len());
        let reused = zed_jit_tuple_reuse_owned(
            ctx,
            atoms,
            tup.tag(),
            tup.payload_bits(),
            repl.as_ptr(),
            repl.len(),
        );
        assert_eq!((*ctx).heap.tuple_get(reused, 0).unwrap(), Word::int(30));
        assert_eq!((*ctx).heap.tuple_get(reused, 1).unwrap(), Word::int(40));
        assert!((*ctx).heap.stats().total_reuses >= 1);
        (*ctx).heap.dec_rc(reused).unwrap();

        // Non-null check & byte-size overflow in `slice_from_raw`
        assert_eq!(
            zed_jit_tuple_new_owned(ctx, atoms, std::ptr::null(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_tuple_new_owned(ctx, atoms, items.as_ptr(), usize::MAX),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        // `zed_jit_len` on a heap Closure object hits `_ => None` -> type_mismatch
        let clo = zed_jit_closure_new_owned(ctx, atoms, 1, 0, std::ptr::null(), 0);
        assert_eq!(
            zed_jit_len(ctx, atoms, clo.tag(), clo.payload_bits()),
            Word::atom(at.type_mismatch)
        );
        (*ctx).heap.dec_rc(clo).unwrap();

        // Happy paths in unit instantiation for shims & atoms (tuple/array get/slice/reuse, atom reuse/payload/is/id, bytes, drop_words)
        let arr = zed_jit_array_new_owned(ctx, atoms, items.as_ptr(), items.len());
        let arr_r = zed_jit_array_reuse_owned(
            ctx,
            atoms,
            arr.tag(),
            arr.payload_bits(),
            repl.as_ptr(),
            repl.len(),
        );
        assert_eq!(
            zed_jit_array_get_unchecked_owned(
                std::ptr::null_mut(),
                arr_r.tag(),
                arr_r.payload_bits(),
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_array_get_unchecked_owned(ctx, arr_r.tag(), arr_r.payload_bits(), 99),
            Word::atom(builtin_atom::OUT_OF_BOUNDS)
        );
        assert_eq!(
            zed_jit_array_get_unchecked_owned(ctx, arr_r.tag(), arr_r.payload_bits(), 0),
            Word::int(30)
        );
        assert_eq!(
            zed_jit_array_get_owned(
                ctx,
                atoms,
                arr_r.tag(),
                arr_r.payload_bits(),
                Word::int(1).tag(),
                1
            ),
            Word::int(40)
        );
        assert_eq!(
            zed_jit_array_get_owned(
                ctx,
                atoms,
                arr_r.tag(),
                arr_r.payload_bits(),
                Word::int(9).tag(),
                9
            ),
            Word::atom(at.out_of_bounds)
        );
        assert_eq!(
            zed_jit_array_get_owned(
                ctx,
                atoms,
                arr_r.tag(),
                arr_r.payload_bits(),
                Word::bool(false).tag(),
                0
            ),
            Word::atom(at.out_of_bounds)
        );
        let sl = zed_jit_array_slice_owned(
            ctx,
            atoms,
            arr_r.tag(),
            arr_r.payload_bits(),
            Word::int(0).tag(),
            0,
            Word::int(1).tag(),
            1,
        );
        assert_eq!(
            zed_jit_len(ctx, atoms, sl.tag(), sl.payload_bits()),
            Word::int(1)
        );
        (*ctx).heap.dec_rc(sl).unwrap();
        (*ctx).heap.dec_rc(arr_r).unwrap();

        let tup2 = zed_jit_tuple_new_owned(ctx, atoms, items.as_ptr(), items.len());
        assert_eq!(
            zed_jit_tuple_get_owned(ctx, atoms, tup2.tag(), tup2.payload_bits(), 0),
            Word::int(10)
        );
        let drop_buf = [tup2];
        zed_jit_drop_words(ctx, drop_buf.as_ptr(), 1);

        let rop = (*ctx).heap.alloc_rope_str("abc").unwrap();
        assert_eq!(
            zed_jit_len(ctx, atoms, rop.tag(), rop.payload_bits()),
            Word::int(3)
        );
        (*ctx).heap.dec_rc(rop).unwrap();

        let by = zed_jit_const_bytes(ctx, atoms, [1u8, 2].as_ptr(), 2);
        assert_eq!(
            zed_jit_len(ctx, atoms, by.tag(), by.payload_bits()),
            Word::int(2)
        );
        assert_eq!(zed_jit_user_atom_id(&*ctx, by.tag(), by.payload_bits()), -1);
        (*ctx).heap.dec_rc(by).unwrap();

        let a1 = zed_jit_atom_wrap_owned(ctx, atoms, 12, [Word::int(5)].as_ptr(), 1);
        let a2 = zed_jit_atom_wrap_reuse_owned(
            ctx,
            atoms,
            a1.tag(),
            a1.payload_bits(),
            13,
            [Word::int(6)].as_ptr(),
            1,
        );
        assert_eq!(zed_jit_atom_is(&*ctx, a2.tag(), a2.payload_bits(), 13), 1);
        assert_eq!(zed_jit_user_atom_id(&*ctx, a2.tag(), a2.payload_bits()), 13);
        assert_eq!(
            zed_jit_atom_payload_owned(ctx, atoms, a2.tag(), a2.payload_bits()),
            Word::int(6)
        );
        (*ctx).heap.dec_rc(a2).unwrap();
    }
    assert_eq!(rt.heap.live_objects(), 0);

    // Zero-byte memory limit triggers every shifted `alloc_failed` fallback deterministically
    let mut oom = RtContext::with_limits(64, 0);
    let octx: *mut RtContext = &raw mut oom;
    let shifted_at = AtomTable {
        alloc_failed: 901,
        ..AtomTable::default()
    };
    let shifted_atoms: *const AtomTable = &raw const shifted_at;
    let items1 = [Word::int(1)];
    let items2 = [Word::int(1), Word::int(2)];
    let raw_bytes = [1u8, 2, 3];
    // SAFETY: `octx` points to a valid live `RtContext` with 0-byte memory budget.
    unsafe {
        let af = Word::atom(shifted_at.alloc_failed);
        assert_eq!(
            zed_jit_tuple_new_owned(octx, shifted_atoms, items2.as_ptr(), 2),
            af
        );
        assert_eq!(
            zed_jit_tuple_reuse_owned(octx, shifted_atoms, 0, 0, items2.as_ptr(), 2),
            af
        );
        assert_eq!(
            zed_jit_array_new_owned(octx, shifted_atoms, items2.as_ptr(), 2),
            af
        );
        assert_eq!(
            zed_jit_array_reuse_owned(octx, shifted_atoms, 0, 0, items2.as_ptr(), 2),
            af
        );
        assert_eq!(
            zed_jit_atom_wrap_owned(octx, shifted_atoms, 5, items1.as_ptr(), 1),
            af
        );
        assert_eq!(
            zed_jit_atom_wrap_owned(octx, shifted_atoms, 5, items2.as_ptr(), 2),
            af
        );
        assert_eq!(
            zed_jit_atom_wrap_reuse_owned(octx, shifted_atoms, 0, 0, 5, items1.as_ptr(), 1),
            af
        );
        assert_eq!(
            zed_jit_closure_new_owned(octx, shifted_atoms, 1, 0, std::ptr::null(), 0),
            af
        );
        assert_eq!(
            zed_jit_closure_reuse_owned(octx, shifted_atoms, 0, 0, 1, 0, std::ptr::null(), 0),
            af
        );
        let long_oom = b"0123456789abcdef_oom";
        assert_eq!(
            zed_jit_const_str(octx, shifted_atoms, long_oom.as_ptr(), long_oom.len()),
            af
        );
        assert_eq!(
            zed_jit_const_bytes(octx, shifted_atoms, long_oom.as_ptr(), long_oom.len()),
            af
        );
        assert_eq!(
            zed_jit_const_bigint(octx, shifted_atoms, 1, raw_bytes.as_ptr(), 0),
            af
        );
        let r = Rat::new(Int::from(1), Int::from(2)).unwrap();
        assert_eq!(
            rat_to_word(&mut *octx, &r),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
    }
    assert_eq!(oom.heap.live_objects(), 0);
}

#[expect(
    unsafe_code,
    reason = "unit testing negative BigInt, malformed Rat, and boxed f64/bool/rope OOM paths"
)]
#[test]
fn rt_arith_covers_negative_bigint_malformed_rat_and_f64_bool_ops() {
    let mut rt = RtContext::default();
    let at = AtomTable::default();
    let ctx: *mut RtContext = &raw mut rt;
    let atoms: *const AtomTable = &raw const at;

    // Negative BigInt roundtrip covers `Sign::Minus` in `int_to_word` and `word_to_int`
    let neg_big = Int::from(-i128::from(i64::MAX) * 5);
    let w_neg = int_to_word(&mut rt, &neg_big);
    // SAFETY: All test words are freshly allocated in `rt.heap` and released once.
    unsafe {
        assert_eq!(word_to_int(&rt, w_neg), Some(neg_big));
        rt.heap.dec_rc(w_neg).unwrap();

        // Malformed `INTERNAL_RAT_TAG` objects cover every `None` bailout in `word_to_rat`
        let bad_non_tup = rt
            .heap
            .alloc_atom_payload(INTERNAL_RAT_TAG, Word::int(1))
            .unwrap();
        assert_eq!(word_to_rat(&rt, bad_non_tup), None);
        rt.heap.dec_rc(bad_non_tup).unwrap();

        let t1 = rt.heap.alloc_tuple(&[Word::int(1)]).unwrap();
        let bad_len = rt.heap.alloc_atom_payload(INTERNAL_RAT_TAG, t1).unwrap();
        assert_eq!(word_to_rat(&rt, bad_len), None);
        rt.heap.dec_rc(t1).unwrap();
        rt.heap.dec_rc(bad_len).unwrap();

        let t_bad_n = rt
            .heap
            .alloc_tuple(&[Word::bool(true), Word::int(1)])
            .unwrap();
        let bad_n = rt
            .heap
            .alloc_atom_payload(INTERNAL_RAT_TAG, t_bad_n)
            .unwrap();
        assert_eq!(word_to_rat(&rt, bad_n), None);
        rt.heap.dec_rc(t_bad_n).unwrap();
        rt.heap.dec_rc(bad_n).unwrap();

        let t_bad_d = rt
            .heap
            .alloc_tuple(&[Word::int(1), Word::bool(false)])
            .unwrap();
        let bad_d = rt
            .heap
            .alloc_atom_payload(INTERNAL_RAT_TAG, t_bad_d)
            .unwrap();
        assert_eq!(word_to_rat(&rt, bad_d), None);
        rt.heap.dec_rc(t_bad_d).unwrap();
        rt.heap.dec_rc(bad_d).unwrap();
    }

    // SAFETY: `ctx` and `atoms` are live for the duration of these calls.
    unsafe {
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
        assert_eq!(
            bin(PrimOp::Sub, Word::f64(5.5), Word::f64(2.0)),
            Word::f64(3.5)
        );
        assert_eq!(
            bin(PrimOp::Mul, Word::f64(3.0), Word::f64(2.5)),
            Word::f64(7.5)
        );
        assert_eq!(
            bin(PrimOp::Add, Word::f64(1.0), Word::f64(2.0)),
            Word::f64(3.0)
        );
        assert_eq!(
            bin(PrimOp::Div, Word::f64(6.0), Word::f64(2.0)),
            Word::f64(3.0)
        );
        assert_eq!(
            bin(PrimOp::Or, Word::bool(false), Word::bool(true)),
            Word::bool(true)
        );
        // Int + Str + Rat + Bit + Shift + Eq/Ne/Unary happy paths in unit instantiation
        let s1 = (*ctx).heap.alloc_rope_str("a").unwrap();
        let s2 = (*ctx).heap.alloc_rope_str("b").unwrap();
        let sc = bin(PrimOp::Add, s1, s2);
        for w in [s1, s2, sc] {
            (*ctx).heap.dec_rc(w).unwrap();
        }
        assert_eq!(bin(PrimOp::Add, Word::int(2), Word::int(3)), Word::int(5));
        assert_eq!(bin(PrimOp::Sub, Word::int(5), Word::int(2)), Word::int(3));
        assert_eq!(bin(PrimOp::Mul, Word::int(3), Word::int(4)), Word::int(12));
        assert_eq!(bin(PrimOp::Div, Word::int(7), Word::int(2)), Word::int(3));
        assert_eq!(
            bin(PrimOp::Div, Word::int(7), Word::int(0)),
            Word::atom(at.div_by_zero)
        );
        assert_eq!(bin(PrimOp::Mod, Word::int(7), Word::int(2)), Word::int(1));
        assert_eq!(
            bin(PrimOp::Mod, Word::int(7), Word::int(0)),
            Word::atom(at.div_by_zero)
        );
        assert_eq!(bin(PrimOp::Pow, Word::int(2), Word::int(3)), Word::int(8));
        assert_eq!(
            bin(PrimOp::Eq, Word::int(2), Word::int(2)),
            Word::bool(true)
        );
        assert_eq!(
            bin(PrimOp::Ne, Word::int(2), Word::int(3)),
            Word::bool(true)
        );
        assert_eq!(
            bin(PrimOp::BitAnd, Word::int(6), Word::int(3)),
            Word::int(2)
        );
        assert_eq!(bin(PrimOp::BitOr, Word::int(4), Word::int(1)), Word::int(5));
        assert_eq!(
            bin(PrimOp::BitXor, Word::int(6), Word::int(3)),
            Word::int(5)
        );
        assert_eq!(bin(PrimOp::Shl, Word::int(1), Word::int(3)), Word::int(8));
        assert_eq!(bin(PrimOp::Shr, Word::int(8), Word::int(1)), Word::int(4));
        assert_eq!(
            crate::rt_arith::zed_jit_prim_unary(
                ctx,
                prim_opcode(PrimOp::Neg).expect("Neg opcode"),
                atoms,
                Word::int(3).tag(),
                3
            ),
            Word::int(-3)
        );
        assert_eq!(
            crate::rt_arith::zed_jit_prim_unary(
                ctx,
                prim_opcode(PrimOp::Abs).expect("Abs opcode"),
                atoms,
                Word::int(-3).tag(),
                (-3i64) as u64
            ),
            Word::int(3)
        );
        assert_eq!(
            crate::rt_arith::zed_jit_prim_unary(
                ctx,
                prim_opcode(PrimOp::Not).expect("Not opcode"),
                atoms,
                Word::bool(true).tag(),
                1
            ),
            Word::bool(false)
        );
        assert_eq!(
            crate::rt_arith::zed_jit_prim_unary(
                ctx,
                prim_opcode(PrimOp::BitNot).expect("BitNot opcode"),
                atoms,
                Word::int(0).tag(),
                0
            ),
            Word::int(-1)
        );
        let ra = rat_to_word(&mut *ctx, &Rat::new(Int::from(1), Int::from(2)).unwrap());
        let rb = rat_to_word(&mut *ctx, &Rat::new(Int::from(1), Int::from(3)).unwrap());
        let rz = rat_to_word(&mut *ctx, &Rat::new(Int::from(0), Int::from(1)).unwrap());
        for w in [
            bin(PrimOp::Add, ra, rb),
            bin(PrimOp::Div, ra, rb),
            bin(PrimOp::Div, ra, rz),
            ra,
            rb,
            rz,
        ] {
            (*ctx).heap.dec_rc(w).unwrap();
        }
    }
    assert_eq!(rt.heap.live_objects(), 0);
}

#[test]
fn proof_fold_covers_overflow_guards_div_min_and_fallback_arms() {
    let mut consts: DenseMap<ValueId, Option<ConstScalar>> = DenseMap::with_capacity(8);
    let mut bounds: DenseMap<ValueId, Option<(i128, i128)>> = DenseMap::with_capacity(8);
    let ids: Vec<ValueId> = (0..8).map(ValueId).collect();
    for &id in &ids {
        consts.insert(id, None);
        bounds.insert(id, None);
    }

    // Const > i128::MAX hits `to_i128() == None`
    let huge = Int::from(i128::MAX).mul(&Int::from(4));
    record_const_val(&ConstVal::Int(huge), ids[0], &mut consts, &mut bounds);
    assert_eq!(bounds.get(ids[0]).copied().flatten(), None);

    // Neg overflowing i64::MIN, Add overflowing i64::MAX, Div with unbounded a + safe/unsafe b
    bounds.insert(ids[1], Some((i128::from(i64::MIN), 0)));
    bounds.insert(ids[2], Some((i128::from(i64::MAX), i128::from(i64::MAX))));
    bounds.insert(ids[3], Some((1, 1)));
    bounds.insert(ids[4], Some((2, 5)));
    bounds.insert(ids[5], Some((-5, -2)));
    bounds.insert(ids[6], Some((-1, -1)));

    let mut stats = OptStats::default();
    let mut info = NodeOptInfo::default();
    check_arith_traps(
        PrimOp::Neg,
        &[ids[1]],
        ids[7],
        &mut bounds,
        &mut info,
        &mut stats,
    );
    assert!(!info.elide_overflow);

    let mut info_add = NodeOptInfo::default();
    check_arith_traps(
        PrimOp::Add,
        &[ids[2], ids[3]],
        ids[7],
        &mut bounds,
        &mut info_add,
        &mut stats,
    );
    assert!(!info_add.elide_overflow);

    // Div where `a` has lo == i64::MIN: b in [2..5] -> blo > -1 -> safe; b in [-5..-2] -> bhi < -1 -> safe; b == -1 -> unsafe
    for (b_id, want_ovf) in [(ids[4], true), (ids[5], true), (ids[6], false)] {
        let mut dinfo = NodeOptInfo::default();
        check_arith_traps(
            PrimOp::Div,
            &[ids[1], b_id],
            ids[7],
            &mut bounds,
            &mut dinfo,
            &mut stats,
        );
        assert!(dinfo.elide_div_zero);
        assert_eq!(dinfo.elide_overflow, want_ovf);
    }

    // `try_fold_prim` and `static_gamma_choice` fallback arms
    consts.insert(ids[0], Some(ConstScalar::Int(i64::MIN)));
    consts.insert(ids[1], Some(ConstScalar::Int(-1)));
    consts.insert(ids[2], Some(ConstScalar::Bool(false)));
    consts.insert(ids[3], Some(ConstScalar::Bool(true)));
    consts.insert(ids[4], Some(ConstScalar::Unit));
    assert_eq!(try_fold_prim(PrimOp::Add, &[], &consts), None);
    assert_eq!(try_fold_prim(PrimOp::ArrayLen, &[ids[0]], &consts), None);
    assert_eq!(try_fold_prim(PrimOp::Div, &[ids[0], ids[1]], &consts), None);
    assert_eq!(
        try_fold_prim(PrimOp::Or, &[ids[2], ids[3]], &consts),
        Some(ConstScalar::Bool(true))
    );
    assert_eq!(try_fold_prim(PrimOp::Add, &[ids[2], ids[3]], &consts), None);
    assert_eq!(static_gamma_choice(&consts, ids[4], 2), None);
}
