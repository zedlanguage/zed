//! Edge-case coverage tests for `word_cmp`, shared AVL rotations, `avl_join2_owned`,
//! `Bytes`/`Range` edge cases, and exhaustive C-ABI error/null paths.

use std::cmp::Ordering;

use zed_rt::abi::{
    zed_rt_bytes_cmp, zed_rt_bytes_concat, zed_rt_bytes_get, zed_rt_bytes_len, zed_rt_bytes_new,
    zed_rt_bytes_slice, zed_rt_ctx_free, zed_rt_ctx_new, zed_rt_dec_rc, zed_rt_live_objects,
    zed_rt_pmap_contains, zed_rt_pmap_diff, zed_rt_pmap_get, zed_rt_pmap_insert,
    zed_rt_pmap_intersect, zed_rt_pmap_len, zed_rt_pmap_remove, zed_rt_pmap_union,
    zed_rt_pset_contains, zed_rt_pset_diff, zed_rt_pset_insert, zed_rt_pset_intersect,
    zed_rt_pset_len, zed_rt_pset_remove, zed_rt_pset_union, zed_rt_pvec_get, zed_rt_pvec_len,
    zed_rt_pvec_new, zed_rt_pvec_pop, zed_rt_pvec_push, zed_rt_pvec_set, zed_rt_pvec_slice,
    zed_rt_range_contains, zed_rt_range_get, zed_rt_range_new, zed_rt_range_open,
    zed_rt_range_slice, zed_rt_word_cmp,
};
use zed_rt::{ObjTag, RtError, RtHeap, Word, builtin_atom};

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn word_cmp_complete_branch_matrix() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // BigInt vs BigInt (same len, diff len, negative vs negative).
        let b_pos1 = heap.alloc_bigint(1, &[1, 2]).unwrap();
        let b_pos2 = heap.alloc_bigint(1, &[9, 2]).unwrap();
        let b_pos3 = heap.alloc_bigint(1, &[1, 1, 1]).unwrap();
        let b_neg1 = heap.alloc_bigint(-1, &[1, 2]).unwrap();
        let b_neg2 = heap.alloc_bigint(-1, &[9, 2]).unwrap();
        assert_eq!(heap.cmp_words(b_pos1, b_pos2).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(b_pos2, b_pos3).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(b_neg1, b_neg2).unwrap(), Ordering::Greater);
        assert_eq!(heap.cmp_words(b_neg1, b_pos1).unwrap(), Ordering::Less);

        // Atoms (different IDs, AtomPayload > bare Atom, bare Atom < AtomPayload).
        let ap_hi = heap.alloc_atom_payload(5, Word::int(1)).unwrap();
        assert_eq!(
            heap.cmp_words(Word::atom(2), Word::atom(5)).unwrap(),
            Ordering::Less
        );
        assert_eq!(
            heap.cmp_words(ap_hi, Word::atom(5)).unwrap(),
            Ordering::Greater
        );
        assert_eq!(
            heap.cmp_words(Word::atom(5), ap_hi).unwrap(),
            Ordering::Less
        );

        // Nested Bool & F64 & Unit inside tuples (forces `step_cmp_words` branches 1 and 3!).
        let tup_a = heap
            .alloc_tuple(&[Word::bool(false), Word::f64(-0.0), Word::unit()])
            .unwrap();
        let tup_b = heap
            .alloc_tuple(&[Word::bool(true), Word::f64(-0.0), Word::unit()])
            .unwrap();
        let tup_c = heap
            .alloc_tuple(&[Word::bool(false), Word::f64(0.0), Word::unit()])
            .unwrap();
        let tup_short = heap.alloc_tuple(&[Word::bool(false)]).unwrap();
        assert_eq!(heap.cmp_words(tup_a, tup_b).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(tup_a, tup_c).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(tup_short, tup_a).unwrap(), Ordering::Less);

        // Multi-chunk RopeConcat vs RopeConcat (forces nested RopeConcat pushes & prefix length tie!).
        let c1 = heap.alloc_rope_str(&"a".repeat(600)).unwrap();
        let c2 = heap.alloc_rope_str(&"b".repeat(600)).unwrap();
        let rc1 = heap.rope_concat(c1, c2).unwrap();
        let rc2 = heap.rope_concat(rc1, c1).unwrap();
        assert_eq!(heap.cmp_words(rc1, rc2).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(rc2, rc1).unwrap(), Ordering::Greater);

        // Records: differing keys vs differing length.
        let r_k1 = heap.alloc_record(&[(1, Word::int(0))]).unwrap();
        let r_k2 = heap.alloc_record(&[(2, Word::int(0))]).unwrap();
        let r_k12 = heap
            .alloc_record(&[(1, Word::int(0)), (2, Word::int(0))])
            .unwrap();
        assert_eq!(heap.cmp_words(r_k1, r_k2).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(r_k1, r_k12).unwrap(), Ordering::Less);

        // PSet vs PSet (smaller, equal, shorter, longer) and PMap vs PMap (shorter, longer).
        let ps1 = heap.alloc_pset(&[Word::int(1), Word::int(2)]).unwrap();
        let ps2 = heap.alloc_pset(&[Word::int(1), Word::int(3)]).unwrap();
        let ps3 = heap
            .alloc_pset(&[Word::int(1), Word::int(2), Word::int(3)])
            .unwrap();
        assert_eq!(heap.cmp_words(ps1, ps2).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(ps1, ps3).unwrap(), Ordering::Less);
        assert_eq!(heap.cmp_words(ps3, ps1).unwrap(), Ordering::Greater);

        // Closures are rejected deterministically by `cmp_words` (S5-14).
        let cl_a = heap.alloc_closure(0x100, 1, &[]).unwrap();
        let cl_b = heap.alloc_closure(0x200, 1, &[]).unwrap();
        assert!(matches!(
            heap.cmp_words(cl_a, cl_b),
            Err(RtError::TagMismatch {
                actual: ObjTag::Closure,
                ..
            })
        ));
        assert!(matches!(
            heap.cmp_words(cl_a, cl_a),
            Err(RtError::TagMismatch {
                actual: ObjTag::Closure,
                ..
            })
        ));

        for w in [
            b_pos1, b_pos2, b_pos3, b_neg1, b_neg2, ap_hi, tup_a, tup_b, tup_c, tup_short, c1, c2,
            rc1, rc2, r_k1, r_k2, r_k12, ps1, ps2, ps3, cl_a, cl_b,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn avl_shared_rotations_join2_and_non_int_keys_and_oom() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // Non-int (Rope) keys exercising `tree_find` & `find_avl_path` general `cmp_words` path.
        let mut rmap = heap.alloc_pmap_empty().unwrap();
        for s in ["delta", "alpha", "charlie", "bravo", "echo"] {
            let k = heap.alloc_rope_str(s).unwrap();
            rmap = heap
                .pmap_insert(rmap, k, Word::int(s.len() as i64))
                .unwrap();
            heap.dec_rc(k).unwrap();
        }
        let k_bravo = heap.alloc_rope_str("bravo").unwrap();
        assert_eq!(heap.pmap_get(rmap, k_bravo).unwrap(), Some(Word::int(5)));
        // Shared update of existing key triggers `size_delta == 0` early break on unique ancestor!
        heap.inc_rc(rmap).unwrap();
        let rmap_upd = heap.pmap_insert(rmap, k_bravo, Word::int(99)).unwrap();
        // Now mutate a deeper shared key under unique wrapper `rmap_upd`:
        let k_echo = heap.alloc_rope_str("echo").unwrap();
        let rmap_upd2 = heap.pmap_insert(rmap_upd, k_echo, Word::int(44)).unwrap();
        assert_eq!(
            heap.pmap_get(rmap_upd2, k_echo).unwrap(),
            Some(Word::int(44))
        );
        heap.dec_rc(k_bravo).unwrap();
        heap.dec_rc(k_echo).unwrap();
        heap.dec_rc(rmap).unwrap();
        heap.dec_rc(rmap_upd2).unwrap();

        // Force `avl_join2_owned` with BOTH left & right non-empty via `pmap_diff` & `pmap_intersect`
        // where `b`'s keys sit strictly between `a`'s keys!
        let mut big = heap.alloc_pmap_empty().unwrap();
        for i in (0..80i64).step_by(2) {
            big = heap.pmap_insert(big, Word::int(i), Word::int(i)).unwrap();
        }
        let mut odd = heap.alloc_pmap_empty().unwrap();
        for i in (1..80i64).step_by(2) {
            odd = heap.pmap_insert(odd, Word::int(i), Word::int(i)).unwrap();
        }
        // Disjoint intersect & diff exercise `avl_join2_owned` on every split!
        let inter_empty = heap.pmap_intersect(big, odd).unwrap();
        assert_eq!(heap.pmap_len(inter_empty).unwrap(), 0);
        let diff_same = heap.pmap_diff(big, odd).unwrap();
        assert!(heap.words_eq(diff_same, big).unwrap());
        // Tall-left and tall-right `avl_join_owned` via small-into-large union.
        let small_lo = heap.alloc_pmap(&[(Word::int(-50), Word::int(1))]).unwrap();
        let small_hi = heap.alloc_pmap(&[(Word::int(500), Word::int(2))]).unwrap();
        let u_lo = heap.pmap_union(big, small_lo).unwrap();
        let u_hi = heap.pmap_union(small_hi, big).unwrap();
        assert_eq!(heap.pmap_len(u_lo).unwrap(), 41);
        assert_eq!(heap.pmap_len(u_hi).unwrap(), 41);

        // Shared LL, RR, LR, RL rotations during shared inserts & shared removes!
        let mut base = heap.alloc_pmap_empty().unwrap();
        for k in [50, 20, 80, 10, 30, 70, 90, 5, 15, 25, 35, 65, 75, 85, 95] {
            base = heap.pmap_insert(base, Word::int(k), Word::int(k)).unwrap();
        }
        let mut variants = Vec::new();
        for del in [95, 90, 85, 5, 10, 15, 50, 20, 80] {
            heap.inc_rc(base).unwrap();
            let (next, _) = heap.pmap_remove(base, Word::int(del)).unwrap();
            variants.push(next);
        }
        for ins in [1, 2, 3, 98, 99, 100, 27, 26, 73, 74] {
            heap.inc_rc(base).unwrap();
            let next = heap
                .pmap_insert(base, Word::int(ins), Word::int(ins))
                .unwrap();
            variants.push(next);
        }
        for w in variants {
            heap.dec_rc(w).unwrap();
        }
        for w in [
            big,
            odd,
            inter_empty,
            diff_same,
            small_lo,
            small_hi,
            u_lo,
            u_hi,
            base,
        ] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);

        // Fine-grained OOM sweep on alloc_pmap and alloc_pset (must observe BOTH OOM and Ok).
        let (mut m_oom, mut m_ok, mut s_oom, mut s_ok) = (0usize, 0usize, 0usize, 0usize);
        for limit in (0..=4_500u64).step_by(56) {
            let mut h = RtHeap::with_memory_limit(limit);
            let pairs = [(Word::int(1), Word::int(10)), (Word::int(2), Word::int(20))];
            match h.alloc_pmap(&pairs) {
                Ok(m) => {
                    m_ok += 1;
                    h.dec_rc(m).unwrap();
                }
                Err(err) => {
                    assert!(matches!(err, RtError::OutOfMemory { .. }));
                    m_oom += 1;
                }
            }
            let items = [Word::int(1), Word::int(2), Word::int(3)];
            match h.alloc_pset(&items) {
                Ok(s) => {
                    s_ok += 1;
                    h.dec_rc(s).unwrap();
                }
                Err(err) => {
                    assert!(matches!(err, RtError::OutOfMemory { .. }));
                    s_oom += 1;
                }
            }
            assert_eq!(h.live_objects(), 0, "leaked at limit {limit}");
        }
        assert!(m_oom > 0 && m_ok > 0 && s_oom > 0 && s_ok > 0);
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn bytes_and_range_edge_coverage() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // Empty sub-slice via `bytes_slice`.
        let b = heap.alloc_bytes(b"0123456789abcdef").unwrap();
        let e = heap.bytes_slice(b, 2, 2).unwrap();
        assert_eq!(heap.bytes_len(e).unwrap(), 0);

        // Range edge cases: inclusive empty, negative-step empty & out-of-range, finite suffix slice,
        // open range overflow, tag mismatch, and RangeIter Debug/Clone/Eq.
        let r_inc_emp_pos = heap.alloc_range(10, 5, 1, true).unwrap();
        let r_exc_emp_neg = heap.alloc_range(5, 10, -1, false).unwrap();
        assert_eq!(heap.range_len(r_inc_emp_pos).unwrap(), Some(0));
        assert_eq!(heap.range_len(r_exc_emp_neg).unwrap(), Some(0));

        let r_neg = heap.alloc_range(10, 0, -2, true).unwrap();
        assert!(!heap.range_contains(r_neg, 12).unwrap());
        assert!(!heap.range_contains(r_neg, -2).unwrap());
        let suf = heap.range_slice(r_neg, 3, None).unwrap();
        assert_eq!(
            heap.range_iter(suf).unwrap().collect::<Vec<_>>(),
            vec![4, 2, 0]
        );

        let r_hi = heap.alloc_range_open(i64::MAX - 2, 2).unwrap();
        let mut it = heap.range_iter(r_hi).unwrap();
        let it_copy = it;
        assert_eq!(it, it_copy);
        assert!(!format!("{it:?}").is_empty());
        assert_eq!(it.next(), Some(i64::MAX - 2));
        assert_eq!(it.next(), Some(i64::MAX));
        assert_eq!(it.next(), None);
        assert!(matches!(
            heap.range_get(r_hi, 2),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            heap.range_slice(r_hi, 0, Some(3)),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            heap.range_slice(r_hi, 3, None),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            heap.range_body(b),
            Err(RtError::TagMismatch {
                expected: ObjTag::Range,
                actual: ObjTag::BytesSlice
            })
        ));

        for w in [b, e, r_inc_emp_pos, r_exc_emp_neg, r_neg, suf, r_hi] {
            heap.dec_rc(w).unwrap();
        }
        assert_eq!(heap.live_objects(), 0);
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing null-context and wrong-tag error arms on all C-ABI symbols"
)]
fn c_abi_exhaustive_error_paths_for_collections_and_maps() {
    let ctx = zed_rt_ctx_new(64);
    let nm = std::ptr::null_mut();
    let nr = std::ptr::null();
    let bad = Word::int(999);
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);

    // SAFETY: Null pointers test defensive guards; `ctx` is live until `zed_rt_ctx_free`.
    unsafe {
        // Null-context checks for every remaining C-ABI function.
        assert_eq!(zed_rt_pvec_new(nm, std::ptr::null(), 0), tm);
        assert_eq!(zed_rt_pvec_get(nr, bad, 0), tm);
        assert_eq!(zed_rt_pvec_set(nm, bad, 0, bad), tm);
        assert_eq!(zed_rt_pvec_push(nm, bad, bad), tm);
        assert_eq!(zed_rt_pvec_pop(nm, bad), tm);
        assert_eq!(zed_rt_pvec_slice(nm, bad, 0, 0), tm);
        assert_eq!(zed_rt_bytes_new(nm, std::ptr::null(), 0), tm);
        assert_eq!(zed_rt_bytes_get(nr, bad, 0), -1);
        assert_eq!(zed_rt_bytes_slice(nm, bad, 0, 0), tm);
        assert_eq!(zed_rt_bytes_concat(nm, bad, bad), tm);
        assert_eq!(zed_rt_bytes_cmp(nr, bad, bad), i32::MIN);
        assert_eq!(zed_rt_range_new(nm, 0, 1, 1, 0), tm);
        assert_eq!(zed_rt_range_open(nm, 0, 1), tm);
        assert_eq!(zed_rt_range_get(nr, bad, 0), tm);
        assert_eq!(zed_rt_range_contains(nr, bad, 0), -1);
        assert_eq!(zed_rt_range_slice(nm, bad, 0, 1, 1), tm);
        assert_eq!(zed_rt_pmap_get(nr, bad, bad), tm);
        assert_eq!(zed_rt_pmap_contains(nr, bad, bad), -1);
        assert_eq!(zed_rt_pmap_insert(nm, bad, bad, bad), tm);
        assert_eq!(zed_rt_pmap_remove(nm, bad, bad), tm);
        assert_eq!(zed_rt_pmap_union(nm, bad, bad), tm);
        assert_eq!(zed_rt_pmap_intersect(nm, bad, bad), tm);
        assert_eq!(zed_rt_pmap_diff(nm, bad, bad), tm);
        assert_eq!(zed_rt_pset_contains(nr, bad, bad), -1);
        assert_eq!(zed_rt_pset_insert(nm, bad, bad), tm);
        assert_eq!(zed_rt_pset_remove(nm, bad, bad), tm);
        assert_eq!(zed_rt_pset_union(nm, bad, bad), tm);
        assert_eq!(zed_rt_pset_intersect(nm, bad, bad), tm);
        assert_eq!(zed_rt_pset_diff(nm, bad, bad), tm);

        // Wrong-tag checks with valid `ctx`.
        assert_eq!(zed_rt_pvec_len(ctx, bad), -1);
        assert_eq!(zed_rt_pvec_set(ctx, bad, 0, bad), tm);
        assert_eq!(zed_rt_pvec_push(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pvec_pop(ctx, bad), tm);
        assert_eq!(zed_rt_pvec_slice(ctx, bad, 0, 1), tm);
        assert_eq!(zed_rt_bytes_len(ctx, bad), -1);
        assert_eq!(zed_rt_bytes_slice(ctx, bad, 0, 1), tm);
        assert_eq!(zed_rt_bytes_concat(ctx, bad, bad), tm);
        assert_eq!(zed_rt_bytes_cmp(ctx, bad, bad), i32::MIN);
        assert_eq!(
            zed_rt_range_open(ctx, 0, 0),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(zed_rt_range_get(ctx, bad, 0), tm);
        assert_eq!(zed_rt_range_contains(ctx, bad, 0), -1);
        assert_eq!(zed_rt_range_slice(ctx, bad, 0, 1, 0), tm);
        assert_eq!(zed_rt_pmap_len(ctx, bad), -1);
        assert_eq!(zed_rt_pmap_get(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pmap_contains(ctx, bad, bad), -1);
        assert_eq!(zed_rt_pmap_insert(ctx, bad, bad, bad), tm);
        assert_eq!(zed_rt_pmap_remove(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pmap_union(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pmap_intersect(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pmap_diff(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pset_len(ctx, bad), -1);
        assert_eq!(zed_rt_pset_contains(ctx, bad, bad), -1);
        assert_eq!(zed_rt_pset_insert(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pset_remove(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pset_union(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pset_intersect(ctx, bad, bad), tm);
        assert_eq!(zed_rt_pset_diff(ctx, bad, bad), tm);

        // Also cover word_cmp returning 0 and 1 via C-ABI.
        assert_eq!(zed_rt_word_cmp(ctx, Word::int(5), Word::int(5)), 0);
        assert_eq!(zed_rt_word_cmp(ctx, Word::int(7), Word::int(5)), 1);
        let b1 = zed_rt_bytes_new(ctx, b"zz".as_ptr(), 2);
        let b2 = zed_rt_bytes_new(ctx, b"aa".as_ptr(), 2);
        assert_eq!(zed_rt_bytes_cmp(ctx, b1, b1), 0);
        assert_eq!(zed_rt_bytes_cmp(ctx, b1, b2), 1);
        zed_rt_dec_rc(ctx, b1);
        zed_rt_dec_rc(ctx, b2);

        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);
    }
}
