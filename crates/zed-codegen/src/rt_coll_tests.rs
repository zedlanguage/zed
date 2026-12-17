//! Unit coverage for `R3-01` collection C-ABI runtime shims (`rt_coll`,
//! `rt_coll_seq`, `rt_coll_map`, and PVec/length branches in `rt_shims`),
//! covering null contexts, OOM, tag mismatches, `#errs` flattening, legacy
//! `ObjTag::Array`/`INTERNAL_BYTES_TAG`, `BigInt` bounds, and non-unit steps.

use zed_num::Int;
use zed_rt::{RtContext, RtError, Word, builtin_atom};

use crate::abi_map::{AtomTable, INTERNAL_BYTES_TAG};
use crate::rt_arith::int_to_word;
use crate::rt_coll::{
    or_rt_err, rt_err_atom, zed_jit_pvec_concat_owned, zed_jit_pvec_pop_owned,
    zed_jit_pvec_push_owned, zed_jit_pvec_set_owned,
};
use crate::rt_coll_map::{
    zed_jit_pmap_contains, zed_jit_pmap_extract_owned, zed_jit_pmap_get_owned,
    zed_jit_pmap_make_owned, zed_jit_pmap_remove_owned, zed_jit_pmap_set_owned,
    zed_jit_pset_binary_owned, zed_jit_pset_insert_owned, zed_jit_pset_make_owned,
    zed_jit_pset_remove_owned,
};
use crate::rt_coll_seq::{
    zed_jit_bytes_concat_owned, zed_jit_bytes_get, zed_jit_bytes_make_owned,
    zed_jit_bytes_slice_owned, zed_jit_range_contains, zed_jit_range_get,
    zed_jit_range_make_open_owned, zed_jit_range_make_owned, zed_jit_range_slice_owned,
};
use crate::rt_shims::{zed_jit_array_reuse_owned, zed_jit_array_slice_owned, zed_jit_len};

type Shim1 = unsafe extern "C" fn(*mut RtContext, *const AtomTable, u64, u64) -> Word;
type Shim2 = unsafe extern "C" fn(*mut RtContext, *const AtomTable, u64, u64, u64, u64) -> Word;
type Shim3 =
    unsafe extern "C" fn(*mut RtContext, *const AtomTable, u64, u64, u64, u64, u64, u64) -> Word;

#[expect(
    unsafe_code,
    reason = "test wrapper forwarding valid ctx/atoms to C-ABI shim"
)]
unsafe fn c1(f: Shim1, c: *mut RtContext, a: *const AtomTable, x: Word) -> Word {
    // SAFETY: Caller passes valid `c` and `a` (or intentional null for null-guard tests).
    unsafe { f(c, a, x.tag(), x.payload_bits()) }
}

#[expect(
    unsafe_code,
    reason = "test wrapper forwarding valid ctx/atoms to C-ABI shim"
)]
unsafe fn c2(f: Shim2, c: *mut RtContext, a: *const AtomTable, x: Word, y: Word) -> Word {
    // SAFETY: Caller passes valid `c` and `a` (or intentional null for null-guard tests).
    unsafe { f(c, a, x.tag(), x.payload_bits(), y.tag(), y.payload_bits()) }
}

#[expect(
    unsafe_code,
    reason = "test wrapper forwarding valid ctx/atoms to C-ABI shim"
)]
unsafe fn c3(f: Shim3, c: *mut RtContext, a: *const AtomTable, x: Word, y: Word, z: Word) -> Word {
    // SAFETY: Caller passes valid `c` and `a` (or intentional null for null-guard tests).
    unsafe {
        f(
            c,
            a,
            x.tag(),
            x.payload_bits(),
            y.tag(),
            y.payload_bits(),
            z.tag(),
            z.payload_bits(),
        )
    }
}

#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn mk_tup(c: &mut RtContext) -> Word {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe { c.heap.alloc_tuple(&[Word::int(1)]).unwrap_or(Word::unit()) }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing C-ABI collection runtime shims directly"
)]
fn rt_coll_null_and_error_branches_cover_pvec_and_errs_merge() {
    let at = AtomTable::default();
    let a = &raw const at;
    let null_m: *mut RtContext = std::ptr::null_mut();
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let oob = Word::atom(at.out_of_bounds);
    let (i0, i1, i9, m1) = (Word::int(0), Word::int(1), Word::int(9), Word::int(-1));
    let (a50, a51, a52) = (Word::atom(50), Word::atom(51), Word::atom(52));
    let mut rt = RtContext::default();
    let c = &raw mut rt;

    assert_eq!(or_rt_err(&at, Ok(Word::int(7))), Word::int(7));
    assert_eq!(
        or_rt_err(&at, Err(RtError::OutOfMemory { bytes: 8 })),
        Word::atom(at.alloc_failed)
    );
    assert_eq!(
        rt_err_atom(&at, &RtError::OutOfBounds { index: 1, len: 0 }),
        oob
    );
    assert_eq!(
        rt_err_atom(&at, &RtError::InvalidRange { reason: "step" }),
        Word::atom(at.invalid)
    );
    assert_eq!(rt_err_atom(&at, &RtError::NotHeapPtr { tag: 0 }), tm);

    // SAFETY: `c` is exclusively owned; `null_m` exercises null-context guards.
    unsafe {
        for w in [
            c2(zed_jit_pvec_push_owned, null_m, a, i0, i0),
            c1(zed_jit_pvec_pop_owned, null_m, a, i0),
            c3(zed_jit_pvec_set_owned, null_m, a, i0, i0, i0),
            c2(zed_jit_pvec_concat_owned, null_m, a, i0, i0),
        ] {
            assert_eq!(w, tm);
        }

        // Legacy ObjTag::Array reuse, len, slice, push, pop + legacy INTERNAL_BYTES_TAG len
        let a1 = (*c)
            .heap
            .alloc_array(&[i1, Word::int(2)])
            .unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_len, c, a, a1), Word::int(2));
        let leg_b = (*c)
            .heap
            .alloc_atom_payload(INTERNAL_BYTES_TAG, a1)
            .unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_len, c, a, leg_b), Word::int(2));
        let _ = (*c).heap.dec_rc(leg_b);
        let repl = [i9, Word::int(8)];
        let a1_r = zed_jit_array_reuse_owned(c, a, a1.tag(), a1.payload_bits(), repl.as_ptr(), 2);
        let a1_sl = c3(zed_jit_array_slice_owned, c, a, a1_r, Word::int(-5), i1);
        assert_eq!(c1(zed_jit_len, c, a, a1_sl), i1);
        let _ = (*c).heap.dec_rc(a1_sl);
        let pushed = c2(zed_jit_pvec_push_owned, c, a, a1_r, Word::int(7));
        let popped = c1(zed_jit_pvec_pop_owned, c, a, pushed);
        assert_eq!(c1(zed_jit_len, c, a, popped), Word::int(2));
        let _ = (*c).heap.dec_rc(popped);

        // Empty PVec pop -> #empty; atom receiver on push/pop/set; OOB & tag mismatches
        let pe0 = (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_pvec_pop_owned, c, a, pe0), Word::atom(at.empty));
        let hv1 = mk_tup(&mut *c);
        assert_eq!(c2(zed_jit_pvec_push_owned, c, a, a50, hv1), a50);
        let hv2 = mk_tup(&mut *c);
        assert_eq!(c3(zed_jit_pvec_set_owned, c, a, a50, i0, hv2), a50);
        let t1 = mk_tup(&mut *c);
        assert_eq!(c2(zed_jit_pvec_push_owned, c, a, t1, i1), tm);
        let t2 = mk_tup(&mut *c);
        assert_eq!(c1(zed_jit_pvec_pop_owned, c, a, t2), tm);
        let t3 = mk_tup(&mut *c);
        assert_eq!(c3(zed_jit_pvec_set_owned, c, a, t3, m1, i1), tm);
        let pv_tm = (*c).heap.alloc_pvec(&[i1]).unwrap_or(Word::unit());
        assert_eq!(
            c3(zed_jit_pvec_set_owned, c, a, pv_tm, Word::bool(true), i1),
            tm
        );

        let pv1 = (*c).heap.alloc_pvec(&[i1]).unwrap_or(Word::unit());
        assert_eq!(c3(zed_jit_pvec_set_owned, c, a, pv1, m1, i1), oob);
        let pv2 = (*c).heap.alloc_pvec(&[i1]).unwrap_or(Word::unit());
        assert_eq!(c3(zed_jit_pvec_set_owned, c, a, pv2, i9, i1), oob);
        let big_i = int_to_word(&mut *c, &Int::from(i128::MAX));
        let pv_big = (*c).heap.alloc_pvec(&[i1]).unwrap_or(Word::unit());
        assert_eq!(c3(zed_jit_pvec_set_owned, c, a, pv_big, big_i, i1), oob);
        let _ = (*c).heap.dec_rc(big_i);

        let pe1 = (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        let pv3 = (*c)
            .heap
            .alloc_pvec(&[Word::int(3)])
            .unwrap_or(Word::unit());
        let cc = c2(zed_jit_pvec_concat_owned, c, a, pe1, pv3);
        let pe2 = (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        let cc2 = c2(zed_jit_pvec_concat_owned, c, a, cc, pe2);
        let _ = (*c).heap.dec_rc(cc2);

        let (tl, pr) = (
            mk_tup(&mut *c),
            (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit()),
        );
        assert_eq!(c2(zed_jit_pvec_concat_owned, c, a, tl, pr), tm);
        let (pl, tr) = (
            (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit()),
            mk_tup(&mut *c),
        );
        assert_eq!(c2(zed_jit_pvec_concat_owned, c, a, pl, tr), tm);

        // Multi-atom merge -> #errs(PSet) -> nested #errs flattening & pop atom bubbling
        let errs = c2(zed_jit_pvec_concat_owned, c, a, a50, a51);
        let errs2 = c2(zed_jit_pvec_concat_owned, c, a, errs, a52);
        let _ = (*c).heap.dec_rc(errs2);
        assert_eq!(c1(zed_jit_pvec_pop_owned, c, a, a50), a50);

        // Reuse fallback, non-int slice bounds, and wrong-tag slice
        let tu = mk_tup(&mut *c);
        assert_eq!(c3(zed_jit_array_slice_owned, c, a, tu, i0, i1), tm);
        let rf = zed_jit_array_reuse_owned(
            c,
            a,
            tu.tag(),
            tu.payload_bits(),
            [Word::int(2)].as_ptr(),
            1,
        );
        let _ = (*c).heap.dec_rc(rf);
        let b_true = Word::bool(true);
        let ps = (*c).heap.alloc_pvec(&[i1]).unwrap_or(Word::unit());
        assert_eq!(c3(zed_jit_array_slice_owned, c, a, ps, b_true, i1), oob);
        let _ = (*c).heap.dec_rc(ps);
        let as_w = (*c).heap.alloc_array(&[i1]).unwrap_or(Word::unit());
        assert_eq!(c3(zed_jit_array_slice_owned, c, a, as_w, b_true, i1), oob);
        let _ = (*c).heap.dec_rc(as_w);

        // OOM with custom AtomTable (alloc_failed != builtin_atom::ALLOC_FAILED)
        let custom_at = AtomTable {
            alloc_failed: 777,
            ..AtomTable::default()
        };
        let ca = &raw const custom_at;
        let caf = Word::atom(777);
        let mut oom = RtContext::with_limits(64, 0);
        let af = Word::atom(at.alloc_failed);
        assert_eq!(
            c2(zed_jit_pvec_concat_owned, &raw mut oom, ca, a50, a51),
            caf
        );
        assert_eq!(
            zed_jit_pmap_make_owned(&raw mut oom, ca, [i1, i1].as_ptr(), 2),
            caf
        );
        assert_eq!(
            zed_jit_pset_make_owned(&raw mut oom, ca, [i1].as_ptr(), 1),
            caf
        );
        assert_eq!(oom.heap.live_objects(), 0);
        // Tight OOM where PSet allocation succeeds but AtomPayload wrapping fails -> 777
        let probe_set = (*c).heap.alloc_pset(&[a50, a51]).unwrap_or(Word::unit());
        let pset_bytes = (*c).heap.stats().live_bytes;
        let _ = (*c).heap.dec_rc(probe_set);
        let mut oom_wrap = RtContext::with_limits(64, pset_bytes);
        assert_eq!(
            c2(zed_jit_pvec_concat_owned, &raw mut oom_wrap, ca, a50, a51),
            caf
        );
        assert_eq!(oom_wrap.heap.live_objects(), 0);

        let elems: Vec<Word> = (0..32).map(Word::int).collect();
        let probe = (*c).heap.alloc_pvec(&elems).unwrap_or(Word::unit());
        let pv_bytes = (*c).heap.stats().live_bytes;
        let _ = (*c).heap.dec_rc(probe);

        let mut oom_push = RtContext::with_limits(64, pv_bytes);
        let p_in = oom_push.heap.alloc_pvec(&elems).unwrap_or(Word::unit());
        assert_eq!(
            c2(zed_jit_pvec_push_owned, &raw mut oom_push, a, p_in, i1),
            af
        );
        assert_eq!(oom_push.heap.live_objects(), 0);

        let mut oom_pop = RtContext::with_limits(64, pv_bytes);
        let p_sh = oom_pop.heap.alloc_pvec(&elems).unwrap_or(Word::unit());
        let _ = oom_pop.heap.inc_rc(p_sh);
        assert_eq!(c1(zed_jit_pvec_pop_owned, &raw mut oom_pop, a, p_sh), af);
        let _ = oom_pop.heap.dec_rc(p_sh);
        assert_eq!(oom_pop.heap.live_objects(), 0);

        let mut oom_cat = RtContext::with_limits(64, pv_bytes * 2);
        let p_l = oom_cat.heap.alloc_pvec(&elems).unwrap_or(Word::unit());
        let p_r = oom_cat.heap.alloc_pvec(&elems).unwrap_or(Word::unit());
        assert_eq!(
            c2(zed_jit_pvec_concat_owned, &raw mut oom_cat, a, p_l, p_r),
            af
        );
        assert_eq!(oom_cat.heap.live_objects(), 0);
    }
    assert_eq!(rt.heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing C-ABI map/set/bytes/range shims directly"
)]
fn rt_coll_map_and_seq_cover_null_oom_bigint_and_edge_branches() {
    let at = AtomTable::default();
    let a = &raw const at;
    let null_m: *mut RtContext = std::ptr::null_mut();
    let (tm, oob, nf, ovf) = (
        Word::atom(builtin_atom::TYPE_MISMATCH),
        Word::atom(at.out_of_bounds),
        Word::atom(at.not_found),
        Word::atom(at.int_overflow),
    );
    let (i0, i1, i4, i5, i6) = (
        Word::int(0),
        Word::int(1),
        Word::int(4),
        Word::int(5),
        Word::int(6),
    );
    let (i20, i99, m1, bt, a9) = (
        Word::int(20),
        Word::int(99),
        Word::int(-1),
        Word::bool(true),
        Word::atom(9),
    );
    let mut rt = RtContext::default();
    let c = &raw mut rt;

    // SAFETY: `c` is exclusively owned; `null_m` exercises null-context guards.
    unsafe {
        for w in [
            zed_jit_pmap_make_owned(null_m, a, std::ptr::null(), 0),
            c2(zed_jit_pmap_get_owned, null_m, a, i0, i0),
            c3(zed_jit_pmap_set_owned, null_m, a, i0, i0, i0),
            c2(zed_jit_pmap_remove_owned, null_m, a, i0, i0),
            c2(zed_jit_pmap_contains, null_m, a, i0, i0),
            zed_jit_pmap_extract_owned(null_m, a, 0, 0, 0),
            zed_jit_pset_make_owned(null_m, a, std::ptr::null(), 0),
            c2(zed_jit_pset_insert_owned, null_m, a, i0, i0),
            c2(zed_jit_pset_remove_owned, null_m, a, i0, i0),
            zed_jit_pset_binary_owned(null_m, 0, a, 0, 0, 0, 0),
            zed_jit_bytes_make_owned(null_m, a, std::ptr::null(), 0),
            c2(zed_jit_bytes_get, null_m, a, i0, i0),
            c3(zed_jit_bytes_slice_owned, null_m, a, i0, i0, i0),
            c2(zed_jit_bytes_concat_owned, null_m, a, i0, i0),
            zed_jit_range_make_owned(null_m, a, 0, 0, 0, 0, 0),
            c1(zed_jit_range_make_open_owned, null_m, a, i0),
            c2(zed_jit_range_get, null_m, a, i0, i0),
            c2(zed_jit_range_contains, null_m, a, i0, i0),
            c3(zed_jit_range_slice_owned, null_m, a, i0, i0, i0),
        ] {
            assert_eq!(w, tm);
        }

        // Map/Set mismatches, odd-length MapMake, hit/miss, heap removal, atom bubbling
        assert_eq!(zed_jit_pmap_make_owned(c, a, [i1].as_ptr(), 1), tm);
        let tup = mk_tup(&mut *c);
        assert_eq!(c2(zed_jit_pmap_get_owned, c, a, a9, i1), a9);
        assert_eq!(c2(zed_jit_pmap_get_owned, c, a, i1, i1), tm);
        assert_eq!(c2(zed_jit_pmap_get_owned, c, a, tup, i1), tm);
        assert_eq!(c2(zed_jit_pmap_contains, c, a, tup, i1), tm);
        assert_eq!(c2(zed_jit_pmap_contains, c, a, i1, i1), tm);
        assert_eq!(
            zed_jit_pmap_extract_owned(c, a, tup.tag(), tup.payload_bits(), 0),
            tm
        );
        assert_eq!(
            zed_jit_pmap_extract_owned(c, a, a9.tag(), a9.payload_bits(), 0),
            a9
        );
        assert_eq!(c2(zed_jit_pmap_contains, c, a, a9, i1), a9);
        assert_eq!(c3(zed_jit_pmap_set_owned, c, a, a9, i1, i1), a9);
        assert_eq!(c2(zed_jit_pmap_remove_owned, c, a, a9, i1), a9);
        assert_eq!(c2(zed_jit_pset_insert_owned, c, a, a9, i1), a9);
        assert_eq!(c2(zed_jit_pset_remove_owned, c, a, a9, i1), a9);
        let mp = zed_jit_pmap_make_owned(c, a, [i1, tup].as_ptr(), 2);
        let _ = (*c).heap.inc_rc(mp);
        let got = c2(zed_jit_pmap_get_owned, c, a, mp, i1);
        let _ = (*c).heap.dec_rc(got);
        assert_eq!(c2(zed_jit_pmap_get_owned, c, a, mp, i99), nf);
        assert_eq!(c2(zed_jit_pmap_contains, c, a, mp, i1), bt);
        let ks = zed_jit_pmap_extract_owned(c, a, mp.tag(), mp.payload_bits(), 0);
        let vs = zed_jit_pmap_extract_owned(c, a, mp.tag(), mp.payload_bits(), 1);
        let _ = (*c).heap.dec_rc(ks);
        let _ = (*c).heap.dec_rc(vs);
        let mp2 = c3(zed_jit_pmap_set_owned, c, a, mp, i4, i5);
        let mp_rm = c2(zed_jit_pmap_remove_owned, c, a, mp2, i1);
        let mp_rm2 = c2(zed_jit_pmap_remove_owned, c, a, mp_rm, i99);
        let _ = (*c).heap.dec_rc(mp_rm2);
        let _ = (*c).heap.dec_rc(mp);

        for k in 0..4 {
            let t = mk_tup(&mut *c);
            let out = match k {
                0 => c3(zed_jit_pmap_set_owned, c, a, t, i1, i1),
                1 => c2(zed_jit_pmap_remove_owned, c, a, t, i1),
                2 => c2(zed_jit_pset_insert_owned, c, a, t, i1),
                _ => c2(zed_jit_pset_remove_owned, c, a, t, i1),
            };
            assert_eq!(out, tm);
        }
        let ps = zed_jit_pset_make_owned(c, a, [i1].as_ptr(), 1);
        let ps2 = c2(zed_jit_pset_insert_owned, c, a, ps, i4);
        assert_eq!(c2(zed_jit_pmap_contains, c, a, ps2, i1), bt);
        assert_eq!(c2(zed_jit_pmap_get_owned, c, a, ps2, i1), i1);
        assert_eq!(c2(zed_jit_pmap_get_owned, c, a, ps2, i99), nf);
        for op in 0..3 {
            let sr = zed_jit_pset_binary_owned(
                c,
                op,
                a,
                ps2.tag(),
                ps2.payload_bits(),
                ps2.tag(),
                ps2.payload_bits(),
            );
            let _ = (*c).heap.dec_rc(sr);
        }
        assert_eq!(
            zed_jit_pset_binary_owned(
                c,
                0,
                a,
                a9.tag(),
                a9.payload_bits(),
                ps2.tag(),
                ps2.payload_bits()
            ),
            a9
        );
        assert_eq!(
            zed_jit_pset_binary_owned(
                c,
                99,
                a,
                ps2.tag(),
                ps2.payload_bits(),
                ps2.tag(),
                ps2.payload_bits()
            ),
            tm
        );
        assert_eq!(
            zed_jit_pset_binary_owned(
                c,
                0,
                a,
                ps2.tag(),
                ps2.payload_bits(),
                i1.tag(),
                i1.payload_bits()
            ),
            tm
        );
        let ps3 = c2(zed_jit_pset_remove_owned, c, a, ps2, i4);
        let _ = (*c).heap.dec_rc(ps3);

        // Bytes happy + error/atom/OOB/invalid-byte branches
        assert_eq!(zed_jit_bytes_make_owned(c, a, [a9].as_ptr(), 1), a9);
        assert_eq!(
            zed_jit_bytes_make_owned(c, a, [Word::int(300)].as_ptr(), 1),
            Word::atom(at.invalid)
        );
        let bs = zed_jit_bytes_make_owned(c, a, [i1, Word::int(2)].as_ptr(), 2);
        assert_eq!(c2(zed_jit_bytes_get, c, a, bs, i0), i1);
        assert_eq!(c2(zed_jit_bytes_get, c, a, a9, i0), a9);
        assert_eq!(c2(zed_jit_bytes_get, c, a, bs, m1), oob);
        assert_eq!(c2(zed_jit_bytes_get, c, a, bs, i99), oob);
        let bsl = c3(zed_jit_bytes_slice_owned, c, a, bs, i0, i1);
        let bcc = c2(zed_jit_bytes_concat_owned, c, a, bs, bsl);
        let _ = (*c).heap.dec_rc(bsl);
        let _ = (*c).heap.dec_rc(bcc);
        assert_eq!(c3(zed_jit_bytes_slice_owned, c, a, a9, i0, i1), a9);
        assert_eq!(c3(zed_jit_bytes_slice_owned, c, a, i1, i0, i1), tm);
        assert_eq!(c3(zed_jit_bytes_slice_owned, c, a, bs, bt, i1), tm);
        assert_eq!(c2(zed_jit_bytes_concat_owned, c, a, a9, bs), a9);
        assert_eq!(c2(zed_jit_bytes_concat_owned, c, a, bs, i1), tm);
        let _ = (*c).heap.dec_rc(bs);

        // Range happy + error, atom, BigInt, non-unit step, open range, OOB, and clamping
        let big = int_to_word(&mut *c, &Int::from(i128::MAX));
        assert_eq!(
            zed_jit_range_make_owned(
                c,
                a,
                a9.tag(),
                a9.payload_bits(),
                i1.tag(),
                i1.payload_bits(),
                0
            ),
            a9
        );
        assert_eq!(
            zed_jit_range_make_owned(
                c,
                a,
                big.tag(),
                big.payload_bits(),
                i1.tag(),
                i1.payload_bits(),
                0
            ),
            ovf
        );
        assert_eq!(c1(zed_jit_range_make_open_owned, c, a, a9), a9);
        assert_eq!(c1(zed_jit_range_make_open_owned, c, a, big), ovf);
        let r_inc = zed_jit_range_make_owned(
            c,
            a,
            i0.tag(),
            i0.payload_bits(),
            i5.tag(),
            i5.payload_bits(),
            1,
        );
        assert_eq!(c2(zed_jit_range_get, c, a, r_inc, i1), i1);
        assert_eq!(c2(zed_jit_range_contains, c, a, r_inc, i5), bt);
        let _ = (*c).heap.dec_rc(r_inc);
        let r_op0 = c1(zed_jit_range_make_open_owned, c, a, i0);
        let _ = (*c).heap.dec_rc(r_op0);

        let rs = (*c)
            .heap
            .alloc_range(0, 10, 2, true)
            .unwrap_or(Word::unit());
        assert_eq!(c2(zed_jit_range_contains, c, a, rs, i4), Word::bool(true));
        assert_eq!(c2(zed_jit_range_contains, c, a, rs, big), Word::bool(false));
        assert_eq!(c2(zed_jit_range_contains, c, a, a9, i1), a9);
        assert_eq!(c2(zed_jit_range_contains, c, a, i1, i1), tm);
        assert_eq!(c2(zed_jit_range_contains, c, a, rs, bt), tm);
        assert_eq!(c2(zed_jit_range_get, c, a, a9, i0), a9);
        assert_eq!(c2(zed_jit_range_get, c, a, i1, i0), tm);
        assert_eq!(c2(zed_jit_range_get, c, a, rs, bt), tm);
        assert_eq!(c2(zed_jit_range_get, c, a, rs, m1), oob);
        assert_eq!(c2(zed_jit_range_get, c, a, rs, i99), oob);
        assert_eq!(c3(zed_jit_range_slice_owned, c, a, a9, i0, i1), a9);
        assert_eq!(c3(zed_jit_range_slice_owned, c, a, i1, i0, i1), tm);
        assert_eq!(c3(zed_jit_range_slice_owned, c, a, rs, bt, i1), tm);
        let sa = c3(zed_jit_range_slice_owned, c, a, rs, m1, i99);
        let sb = c3(zed_jit_range_slice_owned, c, a, rs, i0, i6);
        let sc = c3(zed_jit_range_slice_owned, c, a, rs, i99, i99);
        assert_eq!((*c).heap.range_body(sa).ok(), (*c).heap.range_body(sb).ok());
        assert_eq!(c1(zed_jit_len, c, a, sc), i0);
        for w in [sa, sb, sc, rs] {
            let _ = (*c).heap.dec_rc(w);
        }

        let ro = (*c).heap.alloc_range_open(10, 1).unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_len, c, a, ro), tm);
        assert_eq!(c2(zed_jit_range_contains, c, a, ro, i4), Word::bool(false));
        assert_eq!(c2(zed_jit_range_contains, c, a, ro, i20), Word::bool(true));
        assert_eq!(c3(zed_jit_range_slice_owned, c, a, ro, i0, big), ovf);
        let sl = c3(zed_jit_range_slice_owned, c, a, ro, i4, i1);
        let ro2 = (*c).heap.alloc_range_open(0, 2).unwrap_or(Word::unit());
        let ro_neg = (*c).heap.alloc_range_open(0, -2).unwrap_or(Word::unit());
        let big_even = int_to_word(&mut *c, &Int::from(i128::MAX - 1));
        let big_neg = int_to_word(&mut *c, &Int::from(i128::MIN));
        assert_eq!(c2(zed_jit_range_contains, c, a, ro2, big_even), bt);
        assert_eq!(
            c2(zed_jit_range_contains, c, a, ro2, big),
            Word::bool(false)
        );
        assert_eq!(c2(zed_jit_range_contains, c, a, ro_neg, big_neg), bt);
        assert_eq!(
            c2(zed_jit_range_contains, c, a, ro_neg, big),
            Word::bool(false)
        );
        for w in [sl, ro, ro2, ro_neg, big, big_even, big_neg] {
            let _ = (*c).heap.dec_rc(w);
        }

        let re = (*c)
            .heap
            .alloc_range(0, 5, 1, false)
            .unwrap_or(Word::unit());
        assert_eq!(c2(zed_jit_range_contains, c, a, re, i5), Word::bool(false));
        let _ = (*c).heap.dec_rc(re);
    }
    assert_eq!(rt.heap.live_objects(), 0);
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit-testing flat-vec branches in rt_shims, rt_coll, and rt_restitute"
)]
fn rt_flat_vec_shims_and_oom_paths() {
    use crate::rt_coll::{ensure_pvec_owned, seq_items_vec};
    use crate::rt_shims::{zed_jit_array_get_owned, zed_jit_array_get_unchecked_owned};

    let at = AtomTable::default();
    let a = &raw const at;
    let oob = Word::atom(at.out_of_bounds);
    let af = Word::atom(at.alloc_failed);
    let mut rt = RtContext::default();
    let c = &raw mut rt;

    // SAFETY: All words belong exclusively to `rt` (or tight-budget `oom` contexts).
    unsafe {
        // PVec reuse in-place on [bool] + array_get & array_get_unchecked across all seq tags.
        let pv = (*c)
            .heap
            .alloc_pvec(&[Word::bool(true), Word::bool(false)])
            .unwrap_or(Word::unit());
        let repl = [Word::bool(false), Word::bool(true)];
        let pv_r = zed_jit_array_reuse_owned(c, a, pv.tag(), pv.payload_bits(), repl.as_ptr(), 2);
        let arr = (*c)
            .heap
            .alloc_array(&[Word::bool(true)])
            .unwrap_or(Word::unit());
        let pam = (*c)
            .heap
            .alloc_pam_seq(&[Word::int(42)])
            .unwrap_or(Word::unit());
        let fi = (*c)
            .heap
            .alloc_flat_i64(&[10, 20], 2)
            .unwrap_or(Word::unit());
        assert_eq!(
            c2(zed_jit_array_get_owned, c, a, pam, Word::int(0)),
            Word::int(42)
        );
        let pam_sl = c3(
            zed_jit_array_slice_owned,
            c,
            a,
            pam,
            Word::int(0),
            Word::int(1),
        );
        assert_eq!(c1(zed_jit_len, c, a, pam_sl), Word::int(1));
        let _ = (*c).heap.dec_rc(pam_sl);
        let pam_pv = ensure_pvec_owned(&mut *c, pam).unwrap_or(Word::unit());
        let _ = (*c).heap.dec_rc(pam_pv);
        let pam = (*c)
            .heap
            .alloc_pam_seq(&[Word::int(42)])
            .unwrap_or(Word::unit());
        let pm = (*c)
            .heap
            .alloc_pmap(&[(Word::atom(10), Word::atom(10))])
            .unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_len, c, a, pm), Word::int(1));
        let ps_w = (*c)
            .heap
            .alloc_pset(&[Word::int(1)])
            .unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_len, c, a, ps_w), Word::int(1));
        let iv_w = (*c)
            .heap
            .alloc_interval_set(&[(1, 3)])
            .unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_len, c, a, iv_w), Word::int(3));
        let errs_pm = (*c)
            .heap
            .alloc_atom_payload(at.errs, pm)
            .unwrap_or(Word::unit());
        let _ = (*c).heap.dec_rc(pm);
        let merged_pm =
            crate::rt_coll::merge_failure_words(&mut *c, &at, &[errs_pm, Word::atom(10)]);
        for w in [ps_w, iv_w, errs_pm, merged_pm] {
            let _ = (*c).heap.dec_rc(w);
        }
        assert_eq!(
            c2(zed_jit_array_get_owned, c, a, arr, Word::int(0)),
            Word::bool(true)
        );
        assert_eq!(
            c2(zed_jit_array_get_owned, c, a, Word::unit(), Word::int(0)),
            oob
        );
        assert_eq!(
            zed_jit_array_get_unchecked_owned(c, pv_r.tag(), pv_r.payload_bits(), 1),
            Word::bool(true)
        );
        assert_eq!(
            zed_jit_array_get_unchecked_owned(c, pam.tag(), pam.payload_bits(), 0),
            Word::int(42)
        );
        assert_eq!(
            zed_jit_array_get_unchecked_owned(c, arr.tag(), arr.payload_bits(), 0),
            Word::bool(true)
        );
        assert_eq!(
            zed_jit_array_get_unchecked_owned(c, fi.tag(), fi.payload_bits(), 1),
            Word::int(20)
        );
        let tup = (*c)
            .heap
            .alloc_tuple(&[Word::int(77), Word::int(88)])
            .unwrap_or(Word::unit());
        assert_eq!(
            zed_jit_array_get_unchecked_owned(c, tup.tag(), tup.payload_bits(), 1),
            Word::int(88)
        );
        let _ = (*c).heap.dec_rc(tup);
        assert_eq!(zed_jit_array_get_unchecked_owned(c, 0, 0, 0), oob);
        assert_eq!(
            c3(
                zed_jit_array_slice_owned,
                c,
                a,
                fi,
                Word::bool(true),
                Word::int(1)
            ),
            oob
        );
        assert_eq!(seq_items_vec(&*c, fi), vec![Word::int(10), Word::int(20)]);

        // FlatI64 empty-left / empty-right concat + ensure_pvec_owned promotion.
        let emp = (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        let cat_r = c2(zed_jit_pvec_concat_owned, c, a, emp, fi);
        let emp2 = (*c).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        let cat_l = c2(zed_jit_pvec_concat_owned, c, a, cat_r, emp2);
        let prom = ensure_pvec_owned(&mut *c, cat_l).unwrap_or(Word::unit());
        for w in [pv_r, arr, pam, prom] {
            let _ = (*c).heap.dec_rc(w);
        }
        assert_eq!((*c).heap.live_objects(), 0);

        // FlatI64 OOM paths in push/set/pop/concat/empty-pvec-singleton.
        let mut oom = RtContext::with_limits(64, 48);
        let oc = &raw mut oom;
        let f1 = (*oc)
            .heap
            .alloc_flat_i64(&[1, 2], 2)
            .unwrap_or(Word::unit());
        assert_eq!(c2(zed_jit_pvec_push_owned, oc, a, f1, Word::int(3)), af);
        let f2 = (*oc)
            .heap
            .alloc_flat_i64(&[1, 2], 2)
            .unwrap_or(Word::unit());
        let _ = (*oc).heap.inc_rc(f2);
        assert_eq!(
            c3(
                zed_jit_pvec_set_owned,
                oc,
                a,
                f2,
                Word::int(0),
                Word::int(9)
            ),
            af
        );
        let _ = (*oc).heap.dec_rc(f2);
        let f3 = (*oc)
            .heap
            .alloc_flat_i64(&[1, 2], 2)
            .unwrap_or(Word::unit());
        let _ = (*oc).heap.inc_rc(f3);
        assert_eq!(c1(zed_jit_pvec_pop_owned, oc, a, f3), af);
        let _ = (*oc).heap.dec_rc(f3);
        let mut oom2 = RtContext::with_limits(64, 80);
        let oc2 = &raw mut oom2;
        let p0 = (*oc2).heap.alloc_pvec_empty().unwrap_or(Word::unit());
        assert_eq!(c2(zed_jit_pvec_push_owned, oc2, a, p0, Word::int(1)), af);
        let fa = (*oc2).heap.alloc_flat_i64(&[1], 1).unwrap_or(Word::unit());
        let fb = (*oc2).heap.alloc_flat_i64(&[2], 1).unwrap_or(Word::unit());
        assert_eq!(c2(zed_jit_pvec_concat_owned, oc2, a, fa, fb), af);
        assert_eq!(
            c2(zed_jit_pvec_push_owned, oc2, a, Word::int(0), Word::int(1)),
            Word::atom(at.type_mismatch)
        );
        assert_eq!((*oc).heap.live_objects(), 0);
        assert_eq!((*oc2).heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "direct C-ABI shim test for Wave O16 paths")]
fn wave_o16_large_record_heap_pairs_and_rope_bytes_len() {
    use crate::rt_atoms::zed_jit_record_make_owned;
    let at = AtomTable::default();
    let mut ctx = RtContext::new(64);
    let (c, a) = (&raw mut ctx, &raw const at);
    // SAFETY: `c` and `a` are valid live pointers for this test.
    unsafe {
        // 17-field UNSORTED record forces alloc_record_sorted_owned -> Ok(None) -> SmallPairsBuf::Heap.
        let mut items = Vec::with_capacity(34);
        for k in 0u32..17 {
            items.push(Word::atom(100 + (16 - k)));
            items.push(Word::int(i64::from(k)));
        }
        let rec17 = zed_jit_record_make_owned(c, a, items.as_ptr(), items.len());
        assert!(rec17.is_heap_ptr());
        let _ = (*c).heap.dec_rc(rec17);
        // 17-field record with non-atom last key covers sorted Err(TagMismatch) AND reuse Heap `as_atom()?`.
        items[32] = Word::int(99);
        assert_eq!(
            zed_jit_record_make_owned(c, a, items.as_ptr(), items.len()),
            Word::atom(at.type_mismatch)
        );
        assert_eq!(
            crate::rt_atoms::zed_jit_record_make_reuse_owned(
                c,
                a,
                Word::unit().tag(),
                Word::unit().payload(),
                items.as_ptr(),
                items.len()
            ),
            Word::atom(at.type_mismatch)
        );
        // Sorted 2-field record under 0-byte heap budget hits Err(OutOfMemory) -> alloc_failed.
        let mut oom_ctx = RtContext::with_limits(64, 0);
        let oc = &raw mut oom_ctx;
        let sorted = [Word::atom(10), Word::int(1), Word::atom(20), Word::int(2)];
        assert_eq!(
            zed_jit_record_make_owned(oc, a, sorted.as_ptr(), sorted.len()),
            Word::atom(at.alloc_failed)
        );
        // Cover `decode_atom_payload` non-atom + bare-atom None and `record_make_reuse_owned` non-atom inline None.
        assert!(crate::rt_atoms::decode_atom_payload(&*c, Word::int(1)).is_none());
        assert!(crate::rt_atoms::decode_atom_payload(&*c, Word::atom(100)).is_some());
        let bad_inline = [Word::int(7), Word::int(8)];
        assert_eq!(
            crate::rt_atoms::zed_jit_record_make_reuse_owned(
                c,
                a,
                Word::unit().tag(),
                Word::unit().payload(),
                bad_inline.as_ptr(),
                bad_inline.len()
            ),
            Word::atom(at.type_mismatch)
        );
        // Duplicate key triggers alloc_record_sorted_owned -> Ok(None) -> unpack_record_pairs.
        let dup = [Word::atom(20), Word::int(1), Word::atom(20), Word::int(2)];
        let rec_dup = zed_jit_record_make_owned(c, a, dup.as_ptr(), dup.len());
        assert!(rec_dup.is_heap_ptr());
        let _ = (*c).heap.dec_rc(rec_dup);
        // Non-atom key triggers unpack_record_pairs -> None -> type_mismatch.
        let bad_k = [Word::int(1), Word::int(2)];
        assert_eq!(
            zed_jit_record_make_owned(c, a, bad_k.as_ptr(), bad_k.len()),
            Word::atom(at.type_mismatch)
        );
        // Cover flat_concat fast path + heap RopeLeaf + heap BytesSlice (> 14 B) in word_len_u128.
        let fl1 = (*c).heap.alloc_flat_i64(&[1, 2], 2).unwrap_or(Word::unit());
        let fl2 = (*c).heap.alloc_flat_i64(&[3, 4], 2).unwrap_or(Word::unit());
        let fl3 = c2(zed_jit_pvec_concat_owned, c, a, fl1, fl2);
        assert_eq!(c1(zed_jit_len, c, a, fl3), Word::int(4));
        let _ = (*c).heap.dec_rc(fl3);
        let rope = (*c)
            .heap
            .alloc_rope_str("hello world longer than 14 bytes")
            .unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_len, c, a, rope), Word::int(32));
        let _ = (*c).heap.dec_rc(rope);
        let bs = (*c)
            .heap
            .alloc_bytes(b"0123456789abcdef")
            .unwrap_or(Word::unit());
        assert_eq!(c1(zed_jit_len, c, a, bs), Word::int(16));
        let _ = (*c).heap.dec_rc(bs);
        assert_eq!((*c).heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn flat_concat_shared_and_oom_paths() {
    let mut ctx = RtContext::default();
    let at = AtomTable::default();
    let c: *mut RtContext = &mut ctx;
    let a: *const AtomTable = &at;
    let af = Word::atom(at.alloc_failed);
    // SAFETY: Test owns `ctx`, `oom_u`, and `oom_s` exclusively and releases all Words.
    unsafe {
        // Shared flat concat (rc == 2 on lhs) takes the `flat_concat` branch.
        let fl1 = (*c).heap.alloc_flat_i64(&[1, 2], 2).unwrap_or(Word::unit());
        let fl2 = (*c).heap.alloc_flat_i64(&[3, 4], 2).unwrap_or(Word::unit());
        let _ = (*c).heap.inc_rc(fl1);
        let shared_out = c2(zed_jit_pvec_concat_owned, c, a, fl1, fl2);
        assert_eq!(c1(zed_jit_len, c, a, shared_out), Word::int(4));
        let _ = (*c).heap.dec_rc(shared_out);
        let _ = (*c).heap.dec_rc(fl1);
        assert_eq!((*c).heap.live_objects(), 0);

        // Measure exact bytes for two 2-element flat arrays so the next alloc hits OOM.
        let m1 = (*c).heap.alloc_flat_i64(&[1, 2], 2).unwrap_or(Word::unit());
        let m2 = (*c).heap.alloc_flat_i64(&[3, 4], 2).unwrap_or(Word::unit());
        let pair_bytes = (*c).heap.stats().live_bytes;
        let _ = (*c).heap.dec_rc(m1);
        let _ = (*c).heap.dec_rc(m2);

        // Unique flat concat OOM path.
        let mut oom_u = RtContext::with_limits(64, pair_bytes);
        let u1 = oom_u
            .heap
            .alloc_flat_i64(&[1, 2], 2)
            .unwrap_or(Word::unit());
        let u2 = oom_u
            .heap
            .alloc_flat_i64(&[3, 4], 2)
            .unwrap_or(Word::unit());
        assert_eq!(c2(zed_jit_pvec_concat_owned, &raw mut oom_u, a, u1, u2), af);
        assert_eq!(oom_u.heap.live_objects(), 0);

        // Shared flat concat OOM path.
        let mut oom_s = RtContext::with_limits(64, pair_bytes);
        let s1 = oom_s
            .heap
            .alloc_flat_i64(&[1, 2], 2)
            .unwrap_or(Word::unit());
        let s2 = oom_s
            .heap
            .alloc_flat_i64(&[3, 4], 2)
            .unwrap_or(Word::unit());
        let _ = oom_s.heap.inc_rc(s1);
        assert_eq!(c2(zed_jit_pvec_concat_owned, &raw mut oom_s, a, s1, s2), af);
        let _ = oom_s.heap.dec_rc(s1);
        assert_eq!(oom_s.heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test closing rt_coll_map interval_set and error edges"
)]
fn c4_rt_coll_map_interval_set_and_error_edges() {
    use zed_rt::{RtContext, Word};
    let mut ctx = RtContext::new(64);
    let at = crate::AtomTable::default();
    let c = &raw mut ctx;
    let a = &raw const at;
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let iv = (*c)
            .heap
            .alloc_interval_set(&[(1, 3), (10, 12)])
            .unwrap_or(Word::unit());
        assert_eq!(
            crate::rt_coll_map::zed_jit_pmap_contains(
                c,
                a,
                iv.tag(),
                iv.payload_bits(),
                Word::int(2).tag(),
                Word::int(2).payload_bits()
            ),
            Word::bool(true)
        );
        assert_eq!(
            crate::rt_coll_map::zed_jit_pmap_contains(
                c,
                a,
                iv.tag(),
                iv.payload_bits(),
                Word::bool(true).tag(),
                Word::bool(true).payload_bits()
            ),
            Word::atom(at.type_mismatch)
        );
        let iv_cnt =
            crate::rt_coll_map::zed_jit_pmap_extract_owned(c, a, iv.tag(), iv.payload_bits(), 2);
        assert!(iv_cnt.as_int().is_some());
        let _ = (*c).heap.dec_rc(iv);

        let inner = (*c)
            .heap
            .alloc_pvec(&[Word::int(5), Word::atom(at.not_found)])
            .unwrap_or(Word::unit());
        let nested_elems = [Word::atom(crate::abi_map::INTERNAL_INTERVAL_SET_TAG), inner];
        let res = crate::rt_coll_map::zed_jit_pset_make_owned(
            c,
            a,
            nested_elems.as_ptr(),
            nested_elems.len(),
        );
        assert_eq!(res, Word::atom(at.not_found));
        let _ = (*c).heap.dec_rc(inner);
        assert_eq!((*c).heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "unit test closing rt_owned contains_closure and compute_func_closure_flags"
)]
fn c4_rt_owned_contains_closure_and_closure_flags() -> Result<(), Box<dyn std::error::Error>> {
    use zed_intern::Interner;
    use zed_rt::{RtContext, Word};
    use zed_span::Span;
    use zed_zir::{ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType};

    let mut ctx = RtContext::new(64);
    // SAFETY: valid test RtContext pointer and heap words owned by this test.
    unsafe {
        let clo = ctx.heap.alloc_closure(0x1000, 1, &[])?;
        let arr_c = ctx.heap.alloc_array(&[Word::int(1), clo])?;
        let pv_c = ctx.heap.alloc_pvec(&[Word::int(1), clo])?;
        let pam_c = ctx.heap.alloc_pam_seq(&[Word::int(1), clo])?;
        let ap_c = ctx.heap.alloc_atom_payload(77, clo)?;
        let tup_c = ctx.heap.alloc_tuple(&[arr_c, arr_c])?;
        let rec_c = ctx.heap.alloc_record(&[(1, clo)])?;
        let pmap_c = ctx.heap.alloc_pmap(&[(Word::int(1), clo)])?;
        let pset_c = ctx.heap.alloc_pset(&[Word::int(1)])?;
        let rope = ctx.heap.alloc_rope_str("leaf_no_closure")?;

        assert!(!crate::rt_owned::contains_closure(&ctx, Word::int(1)));
        assert!(!crate::rt_owned::contains_closure(&ctx, rope));
        assert!(!crate::rt_owned::contains_closure(&ctx, pset_c));
        assert!(crate::rt_owned::contains_closure(&ctx, clo));
        assert!(crate::rt_owned::contains_closure(&ctx, arr_c));
        assert!(crate::rt_owned::contains_closure(&ctx, pv_c));
        assert!(crate::rt_owned::contains_closure(&ctx, pam_c));
        assert!(crate::rt_owned::contains_closure(&ctx, ap_c));
        assert!(crate::rt_owned::contains_closure(&ctx, tup_c));
        assert!(crate::rt_owned::contains_closure(&ctx, rec_c));
        assert!(crate::rt_owned::contains_closure(&ctx, pmap_c));

        for w in [
            rope, pset_c, pmap_c, rec_c, tup_c, ap_c, pam_c, pv_c, arr_c, clo,
        ] {
            let _ = ctx.heap.dec_rc(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let p_x = ParamSpec {
        name: Some(interner.intern("x")),
        fact: EdgeFact::unknown(),
    };
    let (callee_id, r_cal, ps_cal) = mb.begin_function(
        interner.intern("callee"),
        std::slice::from_ref(&p_x),
        true,
        sp,
    )?;
    let (_, c_bool) = mb.emit_const(
        r_cal,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, c_zero) = mb.emit_const(
        r_cal,
        ConstVal::Int(zed_num::Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c_j3) = mb.emit_const(
        r_cal,
        ConstVal::Int(zed_num::Int::from(1024)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, _) = mb.emit_prim(
        r_cal,
        PrimOp::PrefixScan,
        &[ps_cal[0], c_zero, ps_cal[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, _) = mb.emit_prim(
        r_cal,
        PrimOp::Join3,
        &[ps_cal[0], ps_cal[0], c_j3, ps_cal[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, _) = mb.emit_prim(
        r_cal,
        PrimOp::Reindex,
        &[ps_cal[0], ps_cal[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, _) = mb.emit_prim(
        r_cal,
        PrimOp::SeqSort,
        &[ps_cal[0], c_bool, ps_cal[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, _) = mb.emit_prim(
        r_cal,
        PrimOp::SeqSliceByKey,
        &[ps_cal[0], ps_cal[0], ps_cal[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, _) = mb.emit_prim(
        r_cal,
        PrimOp::SeqChunkBy,
        &[ps_cal[0], ps_cal[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, prim_out) = mb.emit_prim(
        r_cal,
        PrimOp::Add,
        &[ps_cal[0], ps_cal[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, _) = mb.emit_prim(
        r_cal,
        PrimOp::PrefixScan,
        &[ps_cal[0], prim_out, ps_cal[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, _) = mb.emit_apply(
        r_cal,
        ApplyTarget::Indirect,
        &[ps_cal[0]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    mb.set_region_results(r_cal, &[ps_cal[0]])?;

    let (caller_id, r_top, ps_top) =
        mb.begin_function(interner.intern("caller"), &[p_x], true, sp)?;
    let (_, call_out) = mb.emit_apply(
        r_top,
        ApplyTarget::Direct(callee_id),
        &[ps_top[0]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    mb.set_region_results(r_top, &call_out)?;
    mb.set_entry(caller_id);

    let module = mb.finish();
    let flags = crate::rt_owned::compute_func_closure_flags(&module);
    assert_ne!(
        flags[callee_id.0 as usize] & crate::rt_owned::FUNC_MAY_INDIRECT,
        0
    );
    assert_ne!(
        flags[caller_id.0 as usize] & crate::rt_owned::FUNC_MAY_INDIRECT,
        0
    );
    Ok(())
}

#[test]
fn c4_rt_owned_final_edge_closure() -> Result<(), Box<dyn std::error::Error>> {
    use zed_rt::{OwnedWord, RtContext};
    let mut ctx = RtContext::new(64);
    // word_ref_to_rat with INTERNAL_RAT_TAG wrapping a 1-element tuple (hits line 114)
    let tup1 = ctx.heap.alloc_tuple_owned(&[&OwnedWord::int(1)])?;
    let bad_rat = ctx
        .heap
        .alloc_atom_payload_owned(crate::abi_map::INTERNAL_RAT_TAG, &tup1)?;
    assert_eq!(
        crate::rt_owned::word_ref_to_rat(&ctx, bad_rat.as_ref(&ctx.heap)?),
        None
    );
    ctx.heap.release(bad_rat)?;
    ctx.heap.release(tup1)?;
    let bi0 = ctx.heap.alloc_bigint_owned(0, &[])?;
    assert_eq!(
        crate::rt_owned::word_ref_to_int(&ctx, bi0.as_ref(&ctx.heap)?),
        Some(zed_num::Int::from(0))
    );
    ctx.heap.release(bi0)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // OOM sweep for encode_atom_payload_owned multi-payload (hits line 157-158)
    let m1 = OwnedWord::int(1);
    let m2 = OwnedWord::int(2);
    for limit in [16u64, 24, 32, 40, 48, 56, 64, 72, 80, 96, 112] {
        let mut oom = RtContext::with_limits(64, limit);
        if let Ok(w) = crate::rt_owned::encode_atom_payload_owned(&mut oom, 88, &[&m1, &m2]) {
            oom.heap.release(w)?;
        }
        assert_eq!(oom.heap.live_objects(), 0);
    }
    Ok(())
}
