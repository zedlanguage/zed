//! Comprehensive tests for persistent radix-32 vectors (`ObjTag::PVecRoot` / `PVecNode`),
//! Perceus refcount-1 in-place reuse, persistence across shared snapshots, 10k-deep
//! iterative drop, and OOM cleanup.

use std::error::Error;

use zed_rt::{ObjTag, RtError, RtHeap, Word};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_push_get_pop_across_three_radix_levels() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let mut v = heap.alloc_pvec_empty()?;
        assert_eq!(heap.pvec_len(v)?, 0);
        assert!(matches!(
            heap.pvec_get(v, 0),
            Err(RtError::OutOfBounds { index: 0, len: 0 })
        ));
        assert!(matches!(
            heap.pvec_pop(v),
            Err(RtError::OutOfBounds { index: 0, len: 0 })
        ));

        // Push past 32 (shift 0), past 64 (shift 5), and past 1056 (shift 10 -> 3 levels).
        let n = 2_100u64;
        for i in 0..n {
            let s = heap.alloc_rope_str(&format!("v{i}"))?;
            v = heap.pvec_push(v, s)?;
            heap.dec_rc(s)?;
        }
        assert_eq!(heap.pvec_len(v)?, n);
        for i in 0..n {
            let w = heap.pvec_get(v, i)?;
            assert_eq!(heap.rope_to_string(w)?, format!("v{i}"));
        }

        let vec_items = heap.pvec_to_vec(v)?;
        assert_eq!(vec_items.len(), n as usize);
        assert_eq!(heap.rope_to_string(vec_items[0])?, "v0");
        assert_eq!(
            heap.rope_to_string(vec_items[(n - 1) as usize])?,
            format!("v{}", n - 1)
        );

        for i in (0..n).rev() {
            let (next, popped) = heap.pvec_pop(v)?;
            assert_eq!(heap.rope_to_string(popped)?, format!("v{i}"));
            heap.dec_rc(popped)?;
            v = next;
            assert_eq!(heap.pvec_len(v)?, i);
        }
        heap.dec_rc(v)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_perceus_unique_set_push_pop_zero_allocs() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let items: Vec<Word> = (0..1_200).map(Word::int).collect();
        let mut v = heap.alloc_pvec(&items)?;

        let allocs_before = heap.stats().total_allocs;
        let reuses_before = heap.stats().total_reuses;
        for i in 0..1_200u64 {
            v = heap.pvec_set(v, i, Word::int((i as i64) * 10))?;
        }
        assert_eq!(heap.stats().total_allocs, allocs_before);
        assert_eq!(heap.stats().total_reuses, reuses_before + 1_200);
        for i in 0..1_200u64 {
            assert_eq!(heap.pvec_get(v, i)?, Word::int((i as i64) * 10));
        }

        let allocs_mid = heap.stats().total_allocs;
        let (v_pop, popped) = heap.pvec_pop(v)?;
        assert_eq!(popped, Word::int(11_990));
        let v_push = heap.pvec_push(v_pop, Word::int(42))?;
        assert_eq!(heap.stats().total_allocs, allocs_mid);
        assert_eq!(heap.pvec_get(v_push, 1_199)?, Word::int(42));

        heap.dec_rc(v_push)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_shared_snapshot_set_push_pop_and_boundaries() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let items: Vec<Word> = (0..1_100).map(Word::int).collect();
        let v0 = heap.alloc_pvec(&items)?;

        heap.inc_rc(v0)?;
        let v1 = heap.pvec_set(v0, 0, Word::int(-1))?;
        let v2 = heap.pvec_set(v1, 1_099, Word::int(-2))?;
        let v3 = heap.pvec_set(v2, 500, Word::int(-3))?;
        heap.inc_rc(v0)?;
        let v_push = heap.pvec_push(v0, Word::int(9_999))?;
        heap.inc_rc(v0)?;
        let (v_pop, popped) = heap.pvec_pop(v0)?;
        assert_eq!(popped, Word::int(1_099));

        let empty = heap.alloc_pvec_empty()?;
        heap.inc_rc(empty)?;
        let one = heap.pvec_push(empty, Word::int(7))?;
        heap.inc_rc(one)?;
        let (empty2, p7) = heap.pvec_pop(one)?;
        assert_eq!(p7, Word::int(7));
        assert_eq!(heap.pvec_len(empty2)?, 0);

        let items32: Vec<Word> = (0..32).map(Word::int).collect();
        let v32 = heap.alloc_pvec(&items32)?;
        heap.inc_rc(v32)?;
        let v33 = heap.pvec_push(v32, Word::int(32))?;
        heap.inc_rc(v33)?;
        let (v32_back, p32) = heap.pvec_pop(v33)?;
        assert_eq!(p32, Word::int(32));
        assert_eq!(heap.pvec_len(v32_back)?, 32);

        let mut seen = 0usize;
        heap.pvec_for_each(empty, |_| seen += 1)?;
        assert_eq!(seen, 0);
        assert!(matches!(
            heap.pvec_set(empty, 0, Word::int(1)),
            Err(RtError::OutOfBounds { index: 0, len: 0 })
        ));

        assert_eq!(heap.pvec_get(v0, 0)?, Word::int(0));
        assert_eq!(heap.pvec_get(v0, 500)?, Word::int(500));
        assert_eq!(heap.pvec_get(v0, 1_099)?, Word::int(1_099));
        assert_eq!(heap.pvec_len(v0)?, 1_100);
        assert_eq!(heap.pvec_get(v3, 0)?, Word::int(-1));
        assert_eq!(heap.pvec_get(v3, 500)?, Word::int(-3));
        assert_eq!(heap.pvec_get(v3, 1_099)?, Word::int(-2));
        assert_eq!(heap.pvec_get(v_push, 1_100)?, Word::int(9_999));
        assert_eq!(heap.pvec_len(v_pop)?, 1_099);

        for w in [
            v0, v3, v_push, v_pop, empty, one, empty2, v32, v33, v32_back,
        ] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_partial_path_reuse_across_three_level_boundaries() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let items1057: Vec<Word> = (0..1_057).map(Word::int).collect();
        let v1057 = heap.alloc_pvec(&items1057)?;
        heap.inc_rc(v1057)?;
        let (v1056, p1056) = heap.pvec_pop(v1057)?;
        assert_eq!(p1056, Word::int(1_056));
        assert_eq!(heap.pvec_len(v1056)?, 1_056);

        let v1056_set = heap.pvec_set(v1056, 0, Word::int(-77))?;
        assert_eq!(heap.pvec_get(v1056_set, 0)?, Word::int(-77));
        let v1057_b = heap.pvec_push(v1056_set, Word::int(777))?;
        assert_eq!(heap.pvec_get(v1057_b, 1_056)?, Word::int(777));
        let (v1056_c, p777) = heap.pvec_pop(v1057_b)?;
        assert_eq!(p777, Word::int(777));
        let (v1055_c, _) = heap.pvec_pop(v1056_c)?;
        let v1056_d = heap.pvec_push(v1055_c, Word::int(888))?;
        assert_eq!(heap.pvec_get(v1056_d, 1_055)?, Word::int(888));

        let items1089: Vec<Word> = (0..1_089).map(Word::int).collect();
        let v1089 = heap.alloc_pvec(&items1089)?;
        heap.inc_rc(v1089)?;
        let (v1088, p1088) = heap.pvec_pop(v1089)?;
        assert_eq!(p1088, Word::int(1_088));
        assert_eq!(heap.pvec_len(v1088)?, 1_088);

        let mut v_grow = v1088;
        for k in 0..34i64 {
            v_grow = heap.pvec_push(v_grow, Word::int(k))?;
        }
        assert_eq!(heap.pvec_len(v_grow)?, 1_122);
        for _ in 0..35 {
            let (next, _) = heap.pvec_pop(v_grow)?;
            v_grow = next;
        }
        assert_eq!(heap.pvec_len(v_grow)?, 1_087);

        for w in [v1057, v1056_d, v1089, v_grow] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_self_insertion_and_slice_and_10k_deep_iterative_drop() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();

        let v = heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
        let v_self = heap.pvec_set(v, 0, v)?;
        let inner = heap.pvec_get(v_self, 0)?;
        assert_eq!(heap.pvec_get(inner, 0)?, Word::int(1));
        let v_self2 = heap.pvec_push(v_self, v_self)?;
        assert_eq!(heap.pvec_len(v_self2)?, 3);
        heap.dec_rc(v_self2)?;
        assert_eq!(heap.live_objects(), 0);

        let items: Vec<Word> = (0..100).map(Word::int).collect();
        let full = heap.alloc_pvec(&items)?;
        let sl = heap.pvec_slice(full, 15, 70)?;
        assert_eq!(heap.pvec_len(sl)?, 55);
        assert_eq!(heap.pvec_get(sl, 0)?, Word::int(15));
        assert_eq!(heap.pvec_get(sl, 54)?, Word::int(69));
        let empty_sl = heap.pvec_slice(full, 50, 50)?;
        assert_eq!(heap.pvec_len(empty_sl)?, 0);
        assert!(matches!(
            heap.pvec_slice(full, 70, 50),
            Err(RtError::OutOfBounds { .. })
        ));
        assert!(matches!(
            heap.pvec_slice(full, 0, 101),
            Err(RtError::OutOfBounds { .. })
        ));
        for w in [full, sl, empty_sl] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);

        let mut nested = heap.alloc_pvec(&[Word::int(0)])?;
        for _ in 0..10_000 {
            let next = heap.alloc_pvec(&[nested])?;
            heap.dec_rc(nested)?;
            nested = next;
        }
        heap.dec_rc(nested)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn pvec_type_and_tag_mismatch_errors() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut heap = RtHeap::new();
        let tup = heap.alloc_tuple(&[Word::int(1)])?;
        assert!(matches!(
            heap.pvec_len(tup),
            Err(RtError::TagMismatch {
                expected: ObjTag::PVecRoot,
                actual: ObjTag::Tuple
            })
        ));
        assert!(matches!(
            heap.pvec_set(tup, 0, Word::int(2)),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.pvec_push(Word::int(1), Word::int(2)),
            Err(RtError::NotHeapPtr { .. })
        ));
        heap.dec_rc(tup)?;
        assert_eq!(heap.live_objects(), 0);
    }
    Ok(())
}

#[derive(Default)]
struct OomCounts {
    bulk_oom: usize,
    bulk_ok: usize,
    push_oom: usize,
    push_ok: usize,
    set_oom: usize,
    set_ok: usize,
    pop_oom: usize,
    pop_ok: usize,
    slice_oom: usize,
    slice_ok: usize,
}

#[expect(unsafe_code, reason = "helper exercises raw-Word OOM sweep per limit")]
fn run_pvec_oom_step(limit: u64, counts: &mut OomCounts) -> TestRes {
    // SAFETY: All heap Words belong exclusively to local `h`.
    unsafe {
        let mut h = RtHeap::with_memory_limit(limit);
        let bulk_items: Vec<Word> = (0..40).map(Word::int).collect();
        match h.alloc_pvec(&bulk_items) {
            Ok(b) => {
                counts.bulk_ok += 1;
                h.dec_rc(b)?;
            }
            Err(RtError::OutOfMemory { .. }) => counts.bulk_oom += 1,
            Err(err) => return Err(err.into()),
        }
        let Ok(mut v) = h.alloc_pvec_empty() else {
            assert_eq!(h.live_objects(), 0);
            return Ok(());
        };
        let mut snapshots = Vec::new();
        for i in 0..70i64 {
            if i == 0 || i == 1 || i == 32 || i == 64 {
                h.inc_rc(v)?;
                snapshots.push(v);
            }
            let Ok(s) = h.alloc_rope_str("oom-elem") else {
                break;
            };
            match h.pvec_push(v, s) {
                Ok(next) => {
                    counts.push_ok += 1;
                    h.dec_rc(s)?;
                    v = next;
                }
                Err(RtError::OutOfMemory { .. }) => {
                    counts.push_oom += 1;
                    h.dec_rc(s)?;
                    break;
                }
                Err(err) => return Err(err.into()),
            }
        }
        if h.pvec_len(v)? > 35 {
            h.inc_rc(v)?;
            snapshots.push(v);
            v = probe_pvec_oom_ops(&mut h, v, counts)?;
        }
        h.dec_rc(v)?;
        for snap in snapshots {
            h.dec_rc(snap)?;
        }
        assert_eq!(
            h.live_objects(),
            0,
            "leaked objects under OOM limit {limit}"
        );
        Ok(())
    }
}

#[expect(
    unsafe_code,
    reason = "helper exercises raw-Word set/pop/slice OOM ops"
)]
fn probe_pvec_oom_ops(
    h: &mut RtHeap,
    mut v: Word,
    counts: &mut OomCounts,
) -> Result<Word, RtError> {
    // SAFETY: `v` belongs exclusively to `h`.
    unsafe {
        match h.pvec_set(v, 5, Word::int(77)) {
            Ok(v2) => {
                counts.set_ok += 1;
                v = v2;
            }
            Err(RtError::OutOfMemory { .. }) => counts.set_oom += 1,
            Err(err) => return Err(err),
        }
        match h.pvec_set(v, h.pvec_len(v)? - 1, Word::int(88)) {
            Ok(v3) => {
                counts.set_ok += 1;
                v = v3;
            }
            Err(RtError::OutOfMemory { .. }) => counts.set_oom += 1,
            Err(err) => return Err(err),
        }
        match h.pvec_pop(v) {
            Ok((v4, popped)) => {
                counts.pop_ok += 1;
                h.dec_rc(popped)?;
                v = v4;
            }
            Err(RtError::OutOfMemory { .. }) => counts.pop_oom += 1,
            Err(err) => return Err(err),
        }
        match h.pvec_slice(v, 0, 20) {
            Ok(sl) => {
                counts.slice_ok += 1;
                h.dec_rc(sl)?;
            }
            Err(RtError::OutOfMemory { .. }) => counts.slice_oom += 1,
            Err(err) => return Err(err),
        }
        Ok(v)
    }
}

#[test]
fn pvec_oom_sweep_cleanup_zero_leaks() -> TestRes {
    let mut counts = OomCounts::default();
    for limit in (0..=8_000u64).step_by(48) {
        run_pvec_oom_step(limit, &mut counts)?;
    }
    assert!(counts.bulk_oom > 0 && counts.bulk_ok > 0);
    assert!(counts.push_oom > 0 && counts.push_ok > 0);
    assert!(counts.set_oom > 0 && counts.set_ok > 0);
    assert!(counts.pop_oom > 0 && counts.pop_ok > 0);
    assert!(counts.slice_oom > 0 && counts.slice_ok > 0);
    Ok(())
}
