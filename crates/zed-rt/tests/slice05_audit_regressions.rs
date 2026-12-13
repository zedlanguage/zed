//! Slice-05 (`crates/zed-rt`) heap, RC, rope, PAM, and word-comparison audit
//! regressions (`S5-01`..`S5-04`, `S5-06`, `S5-07`, `S5-14`, `S5-17`, `S5-23`).

use std::cmp::Ordering;
use std::error::Error;

use zed_rt::{
    Join3Policy, JoinRegion, ObjTag, PamError, PamOrder, PamTree, RegionPolicy, RtError, RtHeap,
    SizeOnly, SumI64, Word, builtin_atom, tag,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn s5_01_self_set_tuple_and_array_no_rc_cycle_and_oom_rollback() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let t = heap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        let t2 = heap.tuple_set_or_reuse(t, 0, t)?;
        assert_ne!(t2, t);
        assert_eq!(heap.tuple_get(t2, 0)?, t);
        assert_eq!(heap.refcount(t)?, 1);
        heap.dec_rc(t2)?;

        let a = heap.alloc_array(&[Word::int(10), Word::int(20)])?;
        let a2 = heap.array_set_or_reuse(a, 1, a)?;
        assert_ne!(a2, a);
        assert_eq!(heap.array_get(a2, 1)?, a);
        heap.dec_rc(a2)?;
        assert_eq!(heap.live_objects(), 0);

        // Shared-clone OOM restores `new_val` RC cleanly with zero leaks.
        let probe_bytes = {
            let mut p = RtHeap::new();
            let x = p.alloc_tuple(&[Word::int(1), Word::int(2)])?;
            let y = p.alloc_rope_str("heap-allocated-oom-rollback-payload")?;
            let bytes = p.stats().live_bytes;
            p.dec_rc(y)?;
            p.dec_rc(x)?;
            bytes
        };
        let mut cap = RtHeap::with_memory_limit(probe_bytes);
        let x = cap.alloc_tuple(&[Word::int(1), Word::int(2)])?;
        let y = cap.alloc_rope_str("heap-allocated-oom-rollback-payload")?;
        cap.inc_rc(x)?;
        assert!(matches!(
            cap.tuple_set_or_reuse(x, 0, y),
            Err(RtError::OutOfMemory { .. })
        ));
        assert_eq!(cap.refcount(y)?, 1);
        for w in [y, x, x] {
            cap.dec_rc(w)?;
        }
        assert_eq!(cap.live_objects(), 0);
        Ok(())
    }
}

#[test]
fn s5_02_word_accessors_and_s5_03_pam_borrows_live_across_share_drop() -> TestRes {
    let mut heap = RtHeap::new();
    let w = Word::int(42);
    assert_eq!((w.tag(), w.payload()), (tag::INT, 42));
    #[expect(
        unsafe_code,
        reason = "testing unsafe Word::from_raw_parts and RtHeap raw helpers"
    )]
    // SAFETY: `w` is an immediate `Int` scalar, null heap ptr triggers error checks without deref,
    // and `tup` is a live heap object from `heap`.
    unsafe {
        assert_eq!(Word::from_raw_parts(w.tag(), w.payload()), w);
        let null_ptr = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(matches!(
            heap.atom_payload_or_reuse(null_ptr, 1, Word::int(1)),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert!(matches!(
            heap.tuple_set_or_reuse(Word::int(0), 0, Word::int(1)),
            Err(RtError::NotHeapPtr { tag: tag::INT })
        ));
        let tup = heap.alloc_tuple(&[Word::int(7)])?;
        assert!(matches!(
            heap.tuple_set_or_reuse(tup, 0, null_ptr),
            Err(RtError::NotHeapPtr { tag: tag::HEAP_PTR })
        ));
        assert_eq!(heap.header_raw(tup)?.tag, ObjTag::Tuple);
        heap.inc_rc_raw(tup)?;
        assert_eq!(heap.refcount(tup)?, 2);
        heap.dec_rc_raw(tup)?;
        heap.dec_rc_raw(tup)?;
    }
    assert_eq!(heap.live_objects(), 0);

    // S5-03: active `&K`/`&V` borrows remain valid across `share` + `drop` refcount updates.
    let tree: PamTree<i64, String, SizeOnly> =
        PamTree::from_sorted((0..32usize).map(|k| (k as i64, format!("v{k}"))))?;
    let v_lookup = tree.lookup(&10).ok_or("missing key 10")?;
    let (nth_k, nth_v) = tree.nth(20)?;
    let mut iter = tree.iter();
    let first = iter.next().ok_or("empty iter")?;
    let snap_a = tree.share()?;
    let snap_b = tree.share()?;
    assert_eq!(tree.root_refcount(), 3);
    drop(snap_a);
    drop(snap_b);
    assert_eq!(tree.root_refcount(), 1);
    assert_eq!(v_lookup, "v10");
    assert_eq!((*nth_k, nth_v.as_str()), (20, "v20"));
    assert_eq!((*first.0, first.1.as_str()), (0, "v0"));
    assert_eq!(iter.count(), 31);
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn s5_04_large_rope_chunked_alloc_multibyte_and_oom() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let unit = "z-\u{00E9}-\u{20AC}-\u{1F600}-";
        let mut big = String::new();
        while big.len() < 12_000 {
            big.push_str(unit);
        }
        let mut heap = RtHeap::new();
        let rope = heap.alloc_rope_str(&big)?;
        assert_eq!(heap.header(rope)?.tag, ObjTag::RopeConcat);
        assert_eq!(heap.rope_byte_len(rope)?, big.len() as u64);
        assert_eq!(heap.rope_char_len(rope)?, big.chars().count() as u64);
        assert_eq!(heap.rope_to_string(rope)?, big);

        let chars: Vec<char> = big.chars().collect();
        for idx in [0usize, 1, 511, 512, 1024, chars.len() / 2, chars.len() - 1] {
            assert_eq!(heap.rope_char_at(rope, idx as u64)?, chars[idx]);
        }
        let mid_byte = big
            .char_indices()
            .find(|&(i, _)| i >= 4_500)
            .map(|(i, _)| i)
            .ok_or("no mid char boundary")?;
        let (l, r) = heap.rope_split_byte(rope, mid_byte as u64)?;
        assert_eq!(heap.rope_to_string(l)?, &big[..mid_byte]);
        assert_eq!(heap.rope_to_string(r)?, &big[mid_byte..]);
        let bad_pos = big
            .char_indices()
            .find(|&(i, ch)| i > 1_200 && ch.len_utf8() >= 3)
            .map(|(i, _)| i + 1)
            .ok_or("no multibyte char")?;
        assert!(matches!(
            heap.rope_split_byte(rope, bad_pos as u64),
            Err(RtError::InvalidUtf8 { .. })
        ));
        for w in [l, r, rope] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);

        let (mut oom, mut ok) = (0usize, 0usize);
        for limit in (0..=20_000u64).step_by(1_024) {
            let mut h = RtHeap::with_memory_limit(limit);
            match h.alloc_rope_str(&big) {
                Ok(w) => {
                    ok += 1;
                    h.dec_rc(w)?;
                }
                Err(err) => {
                    assert!(matches!(err, RtError::OutOfMemory { .. }));
                    oom += 1;
                }
            }
            assert_eq!(h.live_objects(), 0);
        }
        assert!(oom > 0 && ok > 0);
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct TaggedKey {
    id: i64,
    tag: u8,
}

struct ByIdOrd;
impl PamOrder<TaggedKey> for ByIdOrd {
    fn cmp_keys(&self, a: &TaggedKey, b: &TaggedKey) -> Result<Ordering, PamError> {
        Ok(a.id.cmp(&b.id))
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn s5_06_insert_key_determinism_s5_07_euclid_div_and_s5_14_cmp() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let arr_k = heap.alloc_array(&[Word::int(1)])?;
        let pvec_k = heap.alloc_pvec(&[Word::int(1)])?;
        let m0 = heap.alloc_pmap(&[(arr_k, Word::int(10))])?;
        heap.inc_rc(m0)?;
        let m_shared = heap.pmap_insert(m0, pvec_k, Word::int(20))?;
        let m_unique = heap.pmap_insert(m0, pvec_k, Word::int(20))?;
        assert_eq!(
            heap.header(heap.pmap_entries(m_shared)?[0].0)?.tag,
            ObjTag::Array
        );
        assert_eq!(
            heap.header(heap.pmap_entries(m_unique)?[0].0)?.tag,
            ObjTag::Array
        );
        for w in [m_shared, m_unique, arr_k, pvec_k] {
            heap.dec_rc(w)?;
        }

        let t0: PamTree<TaggedKey, i64, SizeOnly> =
            PamTree::singleton(TaggedKey { id: 1, tag: 1 }, 10)?;
        let snap = t0.share()?;
        let t_shared = t0.insert_by(&ByIdOrd, TaggedKey { id: 1, tag: 2 }, 20)?;
        let t_unique = snap.insert_by(&ByIdOrd, TaggedKey { id: 1, tag: 2 }, 20)?;
        assert_eq!(t_shared.nth(0)?, (&TaggedKey { id: 1, tag: 1 }, &20));
        assert_eq!(t_unique.nth(0)?, (&TaggedKey { id: 1, tag: 1 }, &20));

        // S5-07: Euclidean division across all 4 sign quadrants + error cases.
        assert_eq!(Word::int(7).div_i64(Word::int(2)), Word::int(3));
        assert_eq!(Word::int(-7).div_i64(Word::int(2)), Word::int(-4));
        assert_eq!(Word::int(7).div_i64(Word::int(-2)), Word::int(-3));
        assert_eq!(Word::int(-7).div_i64(Word::int(-2)), Word::int(4));
        assert_eq!(
            Word::int(1).div_i64(Word::int(0)),
            Word::atom(builtin_atom::DIV_BY_ZERO)
        );
        assert_eq!(
            Word::int(i64::MIN).div_i64(Word::int(-1)),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        assert_eq!(
            Word::bool(true).div_i64(Word::int(2)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        // S5-14: Empty ranges equal regardless of bounds; closures rejected.
        let e1 = heap.alloc_range(5, 5, 1, false)?;
        let e2 = heap.alloc_range(10, 2, 1, true)?;
        let e3 = heap.alloc_range(2, 10, -1, false)?;
        let ne = heap.alloc_range(0, 1, 1, false)?;
        assert_eq!(heap.cmp_words(e1, e2)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(e2, e3)?, Ordering::Equal);
        assert_eq!(heap.cmp_words(e1, ne)?, Ordering::Less);
        let cl = heap.alloc_closure(0x1000, 1, &[])?;
        assert!(matches!(
            heap.cmp_words(cl, cl),
            Err(RtError::TagMismatch {
                actual: ObjTag::Closure,
                ..
            })
        ));
        for w in [e1, e2, e3, ne, cl] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
fn s5_17_join3_error_priority_and_s5_23_exhaustive_wb_invariants() -> TestRes {
    let big_left: PamTree<i64, i64, SizeOnly> =
        PamTree::from_sorted((0..20usize).map(|k| (k as i64, k as i64)))?;
    let small_right: PamTree<i64, i64, SizeOnly> = PamTree::from_sorted([(5, 5), (50, 50)])?;
    for (lhs, rhs) in [(&big_left, &small_right), (&small_right, &big_left)] {
        let res = PamTree::<i64, i64, SizeOnly>::join3::<i64, SizeOnly, i64, SizeOnly>(
            lhs,
            rhs,
            Join3Policy::zip(),
            |_, x| *x,
            |_, x, y| x + y,
            |_, y| *y,
        );
        assert_eq!(
            res.err(),
            Some(PamError::RegionNotEmpty {
                region: JoinRegion::LeftOnly
            })
        );
    }

    // Both < RightOnly when LeftOnly is Keep; plus trailing LeftOnly after right exhausted.
    let policy_both_right = Join3Policy {
        left_only: RegionPolicy::Keep,
        both: RegionPolicy::AssertEmpty,
        right_only: RegionPolicy::AssertEmpty,
    };
    let res_both = PamTree::<i64, i64, SizeOnly>::join3::<i64, SizeOnly, i64, SizeOnly>(
        &big_left,
        &small_right,
        policy_both_right,
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    );
    assert_eq!(
        res_both.err(),
        Some(PamError::RegionNotEmpty {
            region: JoinRegion::Both
        })
    );
    let hi_left: PamTree<i64, i64, SizeOnly> = PamTree::from_sorted([(10, 10), (20, 20)])?;
    let lo_right: PamTree<i64, i64, SizeOnly> = PamTree::from_sorted([(1, 1), (2, 2)])?;
    let res_tail_left = PamTree::<i64, i64, SizeOnly>::join3::<i64, SizeOnly, i64, SizeOnly>(
        &hi_left,
        &lo_right,
        Join3Policy::zip(),
        |_, x| *x,
        |_, x, y| x + y,
        |_, y| *y,
    );
    assert_eq!(
        res_tail_left.err(),
        Some(PamError::RegionNotEmpty {
            region: JoinRegion::LeftOnly
        })
    );

    for n1 in 0..=6usize {
        for n2 in 0..=6usize {
            let l: PamTree<i64, i64, SumI64> =
                PamTree::from_sorted((0..n1).map(|k| (k as i64, k as i64)))?;
            let r: PamTree<i64, i64, SumI64> =
                PamTree::from_sorted((0..n2).map(|k| ((n1 + 1 + k) as i64, k as i64)))?;
            let joined = PamTree::join(l.share()?, n1 as i64, n1 as i64, r.share()?)?;
            assert_eq!(joined.check_invariants(), Ok(()));
            assert_eq!(joined.len(), (n1 + n2 + 1) as u64);
            let j2 = PamTree::join2(l, r)?;
            assert_eq!(j2.check_invariants(), Ok(()));
            assert_eq!(j2.len(), (n1 + n2) as u64);
            let (sl, mid, sr) = joined.split(&(n1 as i64))?;
            assert_eq!(mid, Some(n1 as i64));
            assert_eq!(sl.check_invariants(), Ok(()));
            assert_eq!(sr.check_invariants(), Ok(()));
            assert_eq!((sl.len(), sr.len()), (n1 as u64, n2 as u64));
        }
    }
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe raw-Word RtHeap rope APIs"
)]
fn rope_balance_height_bounded_under_sequential_and_self_concat() -> TestRes {
    // SAFETY: All rope words are allocated and released within this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        // 1. 200 sequential balanced concats of 1-byte leaves coalesce and stay shallow.
        let mut small = heap.alloc_rope_str("a")?;
        for _ in 1..200 {
            let leaf = heap.alloc_rope_str("a")?;
            let next = heap.rope_concat(small, leaf)?;
            heap.dec_rc(small)?;
            heap.dec_rc(leaf)?;
            small = next;
        }
        assert_eq!(heap.rope_byte_len(small)?, 200);
        assert!(
            heap.rope_height(small)? < 128,
            "1-byte sequential rope must stay well below MAX_ROPE_DEPTH"
        );
        assert_eq!(heap.rope_byte_at(small, 0)?, b'a');
        assert_eq!(heap.rope_byte_at(small, 199)?, b'a');
        heap.dec_rc(small)?;
        assert_eq!(heap.live_objects(), 0);

        // 2. 200 sequential balanced concats of 513-byte leaves (> LEAF_COALESCE_BYTES = 512)
        //    force interior AVL rebalancing so height stays logarithmic (<< MAX_ROPE_DEPTH = 128)
        //    with zero false OutOfMemory errors.
        let chunk = "x".repeat(513);
        let mut wide = heap.alloc_rope_str(&chunk)?;
        for _ in 1..200 {
            let leaf = heap.alloc_rope_str(&chunk)?;
            let next = heap.rope_concat(wide, leaf)?;
            heap.dec_rc(wide)?;
            heap.dec_rc(leaf)?;
            wide = next;
        }
        assert_eq!(heap.rope_byte_len(wide)?, 200 * 513);
        let wide_h = heap.rope_height(wide)?;
        assert!(
            wide_h <= 24,
            "balanced 200x513B rope height must stay logarithmic (<< MAX_ROPE_DEPTH = 128), got {wide_h}"
        );
        assert_eq!(heap.rope_byte_at(wide, 0)?, b'x');
        assert_eq!(heap.rope_byte_at(wide, 200 * 513 - 1)?, b'x');
        heap.dec_rc(wide)?;
        assert_eq!(heap.live_objects(), 0);

        // 3. Exponential self-concat reaches 2^63 logical bytes with height <= 64 < 128,
        //    then cleanly fails with OutOfMemory on u64 length overflow at doubling 64.
        let mut dag = heap.alloc_rope_str("z")?;
        for step in 0..63u32 {
            let next = heap.rope_concat(dag, dag)?;
            heap.dec_rc(dag)?;
            dag = next;
            let h = heap.rope_height(dag)?;
            assert!(
                h <= 64,
                "self-concat step {step} height must stay <= 64 (< MAX_ROPE_DEPTH = 128), got {h}"
            );
        }
        assert_eq!(heap.rope_byte_len(dag)?, 1u64 << 63);
        assert_eq!(heap.rope_byte_at(dag, 0)?, b'z');
        assert_eq!(heap.rope_byte_at(dag, (1u64 << 63) - 1)?, b'z');
        assert!(matches!(
            heap.rope_concat(dag, dag),
            Err(RtError::OutOfMemory { .. })
        ));
        heap.dec_rc(dag)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}
