//! Unit tests for `rt_restitute` C-ABI shims covering unique, shared, OOB,
//! empty, type-mismatch, atom-bubbling, OOM, and null-context branches.

use std::error::Error;

use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_restitute::{
    zed_jit_pvec_pop_restitute, zed_jit_pvec_set_restitute, zed_jit_record_refill_owned,
    zed_jit_record_take_owned, zed_jit_tuple_refill_owned, zed_jit_tuple_take_owned,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing C-ABI §2.4.1/§2.4.2 runtime shims directly"
)]
fn rt_restitute_shims_cover_unique_shared_oob_empty_and_error_branches() -> TestRes {
    let mut rt = RtContext::default();
    let atoms = AtomTable::default();
    let ap = &raw const atoms;
    let cp = &raw mut rt;
    let null_c = std::ptr::null_mut::<RtContext>();

    // Null-context guards on all 6 shims.
    // SAFETY: `ap` points to a valid `AtomTable`; every shim guards `ctx.is_null()` before dereference.
    unsafe {
        assert_eq!(
            zed_jit_pvec_set_restitute(null_c, ap, 1, 0, 0, 0, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_pvec_pop_restitute(null_c, ap, 1, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_record_take_owned(null_c, ap, 0, 0, 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_jit_tuple_take_owned(null_c, ap, 0, 0, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        zed_jit_record_refill_owned(null_c, 0, 0, 1, 0, 0);
        zed_jit_tuple_refill_owned(null_c, 0, 0, 0, 0, 0);
    }

    // pvec_set_restitute: Array & PVec OOB (restituted + non-restituted), in-bounds, bad type, atom bubble.
    let arr = rt.heap.alloc_array(&[Word::int(10), Word::int(20)])?;
    let val_s = rt.heap.alloc_rope_str("v")?;
    let idx_oob = Word::int(9);
    let idx_neg = Word::int(-1);
    let idx_ok = Word::int(1);
    let idx_bad = Word::bool(true);
    // SAFETY: `cp` and `ap` point to live `RtContext` and `AtomTable` values with owned/retained words.
    unsafe {
        let r1 = zed_jit_pvec_set_restitute(
            cp,
            ap,
            0b101,
            arr.tag,
            arr.payload,
            idx_oob.tag,
            idx_oob.payload,
            val_s.tag,
            val_s.payload,
        );
        assert_eq!(r1, Word::atom(atoms.out_of_bounds));
        assert!(rt.heap.is_unique(arr));
        assert!(rt.heap.is_unique(val_s));

        let r_neg = zed_jit_pvec_set_restitute(
            cp,
            ap,
            0b101,
            arr.tag,
            arr.payload,
            idx_neg.tag,
            idx_neg.payload,
            val_s.tag,
            val_s.payload,
        );
        assert_eq!(r_neg, Word::atom(atoms.out_of_bounds));

        rt.heap.inc_rc(arr)?;
        rt.heap.inc_rc(val_s)?;
        let r2 = zed_jit_pvec_set_restitute(
            cp,
            ap,
            0,
            arr.tag,
            arr.payload,
            idx_oob.tag,
            idx_oob.payload,
            val_s.tag,
            val_s.payload,
        );
        assert_eq!(r2, Word::atom(atoms.out_of_bounds));
        assert!(rt.heap.is_unique(arr));
        assert!(rt.heap.is_unique(val_s));

        let r3 = zed_jit_pvec_set_restitute(
            cp,
            ap,
            0b101,
            arr.tag,
            arr.payload,
            idx_ok.tag,
            idx_ok.payload,
            val_s.tag,
            val_s.payload,
        );
        assert_eq!(rt.heap.pvec_len(r3)?, 2);

        rt.heap.inc_rc(r3)?;
        let r_bad_i = zed_jit_pvec_set_restitute(
            cp,
            ap,
            1,
            r3.tag,
            r3.payload,
            idx_bad.tag,
            idx_bad.payload,
            Word::int(0).tag,
            Word::int(0).payload,
        );
        assert_eq!(r_bad_i, Word::atom(atoms.type_mismatch));
        let r_bad_a = zed_jit_pvec_set_restitute(
            cp,
            ap,
            1,
            Word::int(5).tag,
            Word::int(5).payload,
            idx_ok.tag,
            idx_ok.payload,
            Word::int(0).tag,
            Word::int(0).payload,
        );
        assert_eq!(r_bad_a, Word::atom(atoms.type_mismatch));
        let err_w = Word::atom(77);
        let r_bub = zed_jit_pvec_set_restitute(
            cp,
            ap,
            1,
            err_w.tag,
            err_w.payload,
            idx_ok.tag,
            idx_ok.payload,
            Word::int(0).tag,
            Word::int(0).payload,
        );
        assert_eq!(r_bub, err_w);
        rt.heap.dec_rc(r3)?;
    }

    // pvec_pop_restitute: empty (restituted + non-restituted), non-empty, atom bubble, bad type.
    let empty_pv = rt.heap.alloc_pvec(&[])?;
    let nonempty = rt.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
    // SAFETY: `cp` and `ap` are valid pointers; `empty_pv` and `nonempty` are live owned words in `rt.heap`.
    unsafe {
        let pe = zed_jit_pvec_pop_restitute(cp, ap, 1, empty_pv.tag, empty_pv.payload);
        assert_eq!(pe, Word::atom(atoms.empty));
        assert!(rt.heap.is_unique(empty_pv));
        let pe2 = zed_jit_pvec_pop_restitute(cp, ap, 0, empty_pv.tag, empty_pv.payload);
        assert_eq!(pe2, Word::atom(atoms.empty));

        let pop_ok = zed_jit_pvec_pop_restitute(cp, ap, 1, nonempty.tag, nonempty.payload);
        assert_eq!(rt.heap.tuple_get(pop_ok, 1)?, Word::int(2));
        rt.heap.dec_rc(pop_ok)?;

        let pop_bad = zed_jit_pvec_pop_restitute(cp, ap, 1, Word::int(3).tag, Word::int(3).payload);
        assert_eq!(pop_bad, Word::atom(atoms.type_mismatch));
        let pop_atom =
            zed_jit_pvec_pop_restitute(cp, ap, 1, Word::atom(88).tag, Word::atom(88).payload);
        assert_eq!(pop_atom, Word::atom(88));
    }

    // record_take + record_refill & tuple_take + tuple_refill: unique (rc==1) AND shared (rc==2).
    let xs = rt.heap.alloc_pvec(&[Word::int(42)])?;
    let rec = rt.heap.alloc_record(&[(1, Word::int(5)), (2, xs)])?;
    rt.heap.dec_rc(xs)?;
    // SAFETY: `cp` and `ap` are valid pointers and `rec` is a live record word allocated in `rt.heap`.
    unsafe {
        let taken = zed_jit_record_take_owned(cp, ap, rec.tag, rec.payload, 2);
        assert!(rt.heap.is_unique(taken));
        assert_eq!(rt.heap.record_get(rec, 2)?, Word::unit());
        zed_jit_record_refill_owned(cp, rec.tag, rec.payload, 2, taken.tag, taken.payload);
        assert_eq!(rt.heap.pvec_len(rt.heap.record_get(rec, 2)?)?, 1);

        assert_eq!(
            zed_jit_record_take_owned(cp, ap, rec.tag, rec.payload, 1),
            Word::int(5)
        );
        assert_eq!(
            zed_jit_record_take_owned(cp, ap, rec.tag, rec.payload, 99),
            Word::atom(atoms.type_mismatch)
        );
        assert_eq!(
            zed_jit_record_take_owned(cp, ap, Word::atom(55).tag, Word::atom(55).payload, 2),
            Word::atom(55)
        );

        rt.heap.inc_rc(rec)?;
        let shared_v = zed_jit_record_take_owned(cp, ap, rec.tag, rec.payload, 2);
        assert!(!rt.heap.is_unique(shared_v));
        assert_ne!(rt.heap.record_get(rec, 2)?, Word::unit());
        zed_jit_record_refill_owned(cp, rec.tag, rec.payload, 2, shared_v.tag, shared_v.payload);
        rt.heap.dec_rc(rec)?;
        rt.heap.dec_rc(rec)?;
    }

    let ys = rt.heap.alloc_pvec(&[Word::int(99)])?;
    let tup = rt.heap.alloc_tuple(&[ys, Word::int(7)])?;
    rt.heap.dec_rc(ys)?;
    // SAFETY: `cp` and `ap` are valid pointers and `tup` is a live tuple word allocated in `rt.heap`.
    unsafe {
        let t0 = zed_jit_tuple_take_owned(cp, ap, tup.tag, tup.payload, 0);
        assert!(rt.heap.is_unique(t0));
        assert_eq!(rt.heap.tuple_get(tup, 0)?, Word::unit());
        zed_jit_tuple_refill_owned(cp, tup.tag, tup.payload, 0, t0.tag, t0.payload);
        assert_eq!(rt.heap.pvec_len(rt.heap.tuple_get(tup, 0)?)?, 1);
        assert_eq!(
            zed_jit_tuple_take_owned(cp, ap, tup.tag, tup.payload, 1),
            Word::int(7)
        );
        assert_eq!(
            zed_jit_tuple_take_owned(cp, ap, tup.tag, tup.payload, 9),
            Word::atom(atoms.out_of_bounds)
        );
        assert_eq!(
            zed_jit_tuple_take_owned(cp, ap, Word::atom(66).tag, Word::atom(66).payload, 0),
            Word::atom(66)
        );
        rt.heap.inc_rc(tup)?;
        let st0 = zed_jit_tuple_take_owned(cp, ap, tup.tag, tup.payload, 0);
        assert!(!rt.heap.is_unique(st0));
        zed_jit_tuple_refill_owned(cp, tup.tag, tup.payload, 0, st0.tag, st0.payload);
        rt.heap.dec_rc(tup)?;
        rt.heap.dec_rc(tup)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);

    // Heap non-array tag hits `seq_len_checked` fallback arm `_ => None`.
    let non_arr = rt.heap.alloc_rope_str("not_a_vec")?;
    let non_arr2 = rt.heap.alloc_rope_str("not_a_vec2")?;
    // SAFETY: `cp` and `ap` are valid pointers; `non_arr` and `non_arr2` are owned heap words.
    unsafe {
        let bad_set = zed_jit_pvec_set_restitute(
            cp,
            ap,
            0,
            non_arr.tag,
            non_arr.payload,
            Word::int(0).tag,
            Word::int(0).payload,
            Word::int(1).tag,
            Word::int(1).payload,
        );
        assert_eq!(bad_set, Word::atom(atoms.type_mismatch));
        let bad_pop = zed_jit_pvec_pop_restitute(cp, ap, 0, non_arr2.tag, non_arr2.payload);
        assert_eq!(bad_pop, Word::atom(atoms.type_mismatch));
    }
    assert_eq!(rt.heap.live_objects(), 0);

    // Tight OOM limits cover `ensure_pvec_owned` and `pvec_set`/`pvec_pop` error arms cleanly.
    let probe = rt.heap.alloc_array(&[Word::int(1), Word::int(2)])?;
    let arr_bytes = rt.heap.stats().live_bytes;
    rt.heap.dec_rc(probe)?;
    let pv_probe = rt.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
    let pv_bytes = rt.heap.stats().live_bytes;
    rt.heap.dec_rc(pv_probe)?;

    let mut oom_arr_set = RtContext::with_limits(64, arr_bytes);
    let a1 = oom_arr_set
        .heap
        .alloc_array(&[Word::int(1), Word::int(2)])?;
    // SAFETY: `oom_arr_set` and `ap` are live pointers; `a1` is owned in `oom_arr_set.heap`.
    unsafe {
        let r = zed_jit_pvec_set_restitute(
            &raw mut oom_arr_set,
            ap,
            1,
            a1.tag,
            a1.payload,
            Word::int(0).tag,
            Word::int(0).payload,
            Word::int(9).tag,
            Word::int(9).payload,
        );
        assert_eq!(r, Word::atom(atoms.alloc_failed));
    }
    assert_eq!(oom_arr_set.heap.live_objects(), 0);

    let mut oom_pv_set = RtContext::with_limits(64, pv_bytes);
    let p1 = oom_pv_set.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
    oom_pv_set.heap.inc_rc(p1)?;
    // SAFETY: `oom_pv_set` and `ap` are live pointers; `p1` is shared (rc==2) forcing COW OOM.
    unsafe {
        let r = zed_jit_pvec_set_restitute(
            &raw mut oom_pv_set,
            ap,
            1,
            p1.tag,
            p1.payload,
            Word::int(0).tag,
            Word::int(0).payload,
            Word::int(9).tag,
            Word::int(9).payload,
        );
        assert_eq!(r, Word::atom(atoms.alloc_failed));
    }
    oom_pv_set.heap.dec_rc(p1)?;
    assert_eq!(oom_pv_set.heap.live_objects(), 0);

    let mut oom_arr_pop = RtContext::with_limits(64, arr_bytes);
    let a2 = oom_arr_pop
        .heap
        .alloc_array(&[Word::int(1), Word::int(2)])?;
    // SAFETY: `oom_arr_pop` and `ap` are live pointers; `a2` is owned in `oom_arr_pop.heap`.
    unsafe {
        let r = zed_jit_pvec_pop_restitute(&raw mut oom_arr_pop, ap, 1, a2.tag, a2.payload);
        assert_eq!(r, Word::atom(atoms.alloc_failed));
    }
    assert_eq!(oom_arr_pop.heap.live_objects(), 0);

    let mut oom_pv_pop = RtContext::with_limits(64, pv_bytes);
    let p2 = oom_pv_pop.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
    oom_pv_pop.heap.inc_rc(p2)?;
    // SAFETY: `oom_pv_pop` and `ap` are live pointers; `p2` is shared (rc==2) forcing COW OOM.
    unsafe {
        let r = zed_jit_pvec_pop_restitute(&raw mut oom_pv_pop, ap, 1, p2.tag, p2.payload);
        assert_eq!(r, Word::atom(atoms.alloc_failed));
    }
    oom_pv_pop.heap.dec_rc(p2)?;
    assert_eq!(oom_pv_pop.heap.live_objects(), 0);
    Ok(())
}
