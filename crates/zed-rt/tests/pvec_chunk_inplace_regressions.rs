//! Perceus in-place `push` / `set` regression tests for `PVEC_MODE_CHUNK_TREE`
//! (`design/03-04 §4.5`), verifying 31-of-32 zero-allocation leaf fills, zero-allocation
//! unique updates, persistent isolation on shared handles/spines/leaves, cycle-free
//! self-insertion, bounded retained bytes, and OOM restitution.

use std::error::Error;

use zed_rt::{RtError, RtHeap, Word};

type TestRes = Result<(), Box<dyn Error>>;

#[expect(unsafe_code, reason = "test helper builds sliced chunk-tree PVec")]
fn make_unique_chunk_pvec(
    heap: &mut RtHeap,
    total: i64,
    start: u64,
    end: u64,
) -> Result<Word, RtError> {
    let items: Vec<Word> = (0..total).map(Word::int).collect();
    // SAFETY: All `items` are immediate integer Words owned by `heap`.
    unsafe {
        let base = heap.alloc_pvec(&items)?;
        let sliced = match heap.pvec_slice(base, start, end) {
            Ok(w) => w,
            Err(err) => {
                heap.dec_rc(base)?;
                return Err(err);
            }
        };
        heap.dec_rc(base)?;
        Ok(sliced)
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises raw-Word RtHeap PVec APIs")]
fn chunk_push_after_slice_is_in_place() -> TestRes {
    // SAFETY: All heap Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        let mut v = make_unique_chunk_pvec(&mut heap, 2_048, 32, 1_088)?;
        let allocs_start = heap.stats().total_allocs;
        let reuses_start = heap.stats().total_reuses;

        // First push appends a fresh 32-slot leaf chunk (when rightmost chunk is full or shift > 0);
        // the next 31 pushes fill slots 1..32 completely in place with zero allocations.
        v = heap.pvec_push(v, Word::int(10_000))?;
        let allocs_after_first = heap.stats().total_allocs;
        let reuses_after_first = heap.stats().total_reuses;
        for k in 1..32i64 {
            v = heap.pvec_push(v, Word::int(10_000 + k))?;
        }
        assert_eq!(heap.stats().total_allocs, allocs_after_first);
        assert_eq!(heap.stats().total_reuses, reuses_after_first + 31);

        // Push 96 more elements (3 full chunks -> total 128 pushes).
        for k in 32..128i64 {
            v = heap.pvec_push(v, Word::int(10_000 + k))?;
        }
        assert!(heap.stats().total_allocs - allocs_start <= 64);
        assert!(heap.stats().total_reuses - reuses_start >= 120);
        assert_eq!(heap.pvec_len(v)?, 1_056 + 128);
        assert_eq!(heap.pvec_get(v, 0)?, Word::int(32));
        assert_eq!(heap.pvec_get(v, 1_055)?, Word::int(1_087));
        for k in 0..128i64 {
            assert_eq!(heap.pvec_get(v, 1_056 + k as u64)?, Word::int(10_000 + k));
        }

        heap.dec_rc(v)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises raw-Word RtHeap PVec APIs")]
fn chunk_unique_set_is_zero_alloc() -> TestRes {
    // SAFETY: All heap Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        // Unaligned slice exercises both `shift == 0` boundary chunks and `shift > 0` interior chunks.
        let mut v = make_unique_chunk_pvec(&mut heap, 2_048, 5, 1_077)?;
        let len = heap.pvec_len(v)?;
        let allocs_before = heap.stats().total_allocs;
        let reuses_before = heap.stats().total_reuses;

        for i in 0..512u64 {
            let idx = (i * 17) % len;
            v = heap.pvec_set(v, idx, Word::int(-(i as i64) - 1))?;
        }
        assert_eq!(heap.stats().total_allocs, allocs_before);
        assert_eq!(heap.stats().total_reuses, reuses_before + 512);
        assert_eq!(heap.pvec_get(v, 0)?, Word::int(-1));

        heap.dec_rc(v)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises raw-Word RtHeap PVec APIs")]
fn chunk_shared_set_and_push_stay_persistent() -> TestRes {
    // SAFETY: All heap Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        let items: Vec<Word> = (0..2_048i64).map(Word::int).collect();
        let base = heap.alloc_pvec(&items)?;
        // Keep `base` alive so sliced chunk leaves are shared (`rc >= 2`), exercising the
        // unique-root + shared-leaf fallback in both `chunk_set_in_place` and `chunk_push_in_place`.
        let s_shared_leaves = heap.pvec_slice(base, 32, 1_088)?;
        let s_mut_leaf = heap.pvec_set(s_shared_leaves, 100, Word::int(-100))?;
        let s_pushed = heap.pvec_push(s_mut_leaf, Word::int(9_999))?;

        // Also share the `PVecRoot` handle directly (`rc == 2`) to test `!is_unique_ptr(old_ptr)`.
        heap.inc_rc(s_pushed)?;
        let s_root_set = heap.pvec_set(s_pushed, 100, Word::int(-200))?;
        heap.inc_rc(s_pushed)?;
        let s_root_push = heap.pvec_push(s_pushed, Word::int(8_888))?;

        // Also create a unique root with a shared chunk-tree spine node (`rc == 2`) by pushing
        // a second leaf while shared, then updating a left-subtree index on the unique new root.
        let s_spine_set = heap.pvec_set(s_root_push, 0, Word::int(-300))?;

        assert_eq!(heap.pvec_get(base, 132)?, Word::int(132));
        assert_eq!(heap.pvec_get(s_pushed, 100)?, Word::int(-100));
        assert_eq!(heap.pvec_get(s_root_set, 100)?, Word::int(-200));
        assert_eq!(heap.pvec_get(s_spine_set, 0)?, Word::int(-300));
        assert_eq!(heap.pvec_get(s_spine_set, 1_057)?, Word::int(8_888));

        // Also test unique chunk root whose partial rightmost leaf (`len = 4 < 32`) is shared
        // with `base100`, exercising `!is_unique_ptr` inside `chunk_radix_push_in_place`.
        let items100: Vec<Word> = (0..100i64).map(Word::int).collect();
        let base100 = heap.alloc_pvec(&items100)?;
        let s100 = heap.pvec_slice(base100, 32, 100)?;
        let s100_p = heap.pvec_push(s100, Word::int(777))?;
        assert_eq!(heap.pvec_len(base100)?, 100);
        assert_eq!(heap.pvec_get(s100_p, 68)?, Word::int(777));

        // Atomically promoted chunk-tree (`AtomicU64` RC_ATOMIC_BIT set -> `is_unique_ptr == false`)
        // MUST fall back cleanly to persistent copy on both `pvec_set` and `pvec_push`.
        let atom_v = make_unique_chunk_pvec(&mut heap, 100, 1, 99)?;
        heap.promote_rc_atomic(atom_v)?;
        heap.inc_rc(atom_v)?;
        let atom_set = heap.pvec_set(atom_v, 0, Word::int(-999))?;
        assert_ne!(atom_set, atom_v);
        assert_eq!(heap.pvec_get(atom_v, 0)?, Word::int(1));
        assert_eq!(heap.pvec_get(atom_set, 0)?, Word::int(-999));
        let atom_push = heap.pvec_push(atom_set, Word::int(4242))?;
        assert_eq!(heap.pvec_get(atom_push, 98)?, Word::int(4242));

        for w in [
            base,
            s_pushed,
            s_root_set,
            s_spine_set,
            base100,
            s100_p,
            atom_v,
            atom_push,
        ] {
            heap.dec_rc(w)?;
        }
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises raw-Word RtHeap PVec APIs")]
fn chunk_self_insert_does_not_cycle() -> TestRes {
    // SAFETY: All heap Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        let v = make_unique_chunk_pvec(&mut heap, 2_048, 5, 1_077)?;
        // Push one element first so rightmost leaf has spare capacity (`len = 1 < 32`)!
        let v_room = heap.pvec_push(v, Word::int(555))?;
        // Self-set and self-push on a unique chunk-tree MUST retain `val` before checking
        // uniqueness so both fall back to persistent copy and form ZERO RC cycles.
        let v_set = heap.pvec_set(v_room, 0, v_room)?;
        let inner = heap.pvec_get(v_set, 0)?;
        assert_eq!(heap.pvec_get(inner, 0)?, Word::int(5));

        let v_push = heap.pvec_push(v_set, v_set)?;
        let last_idx = heap.pvec_len(v_push)? - 1;
        let pushed_inner = heap.pvec_get(v_push, last_idx)?;
        assert_eq!(heap.pvec_len(pushed_inner)?, last_idx);

        heap.dec_rc(v_push)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises raw-Word RtHeap PVec APIs")]
fn chunk_retained_bytes_per_push() -> TestRes {
    // SAFETY: All heap Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        let mut v = make_unique_chunk_pvec(&mut heap, 2_048, 32, 1_088)?;
        let bytes_before = heap.stats().live_bytes;
        for i in 0..1_024i64 {
            v = heap.pvec_push(v, Word::int(i))?;
        }
        let delta_bytes = heap.stats().live_bytes.saturating_sub(bytes_before);
        assert!(
            delta_bytes <= 1_024 * 64,
            "chunk-tree push retained {delta_bytes} B for 1024 pushes (> 64 B/push)"
        );
        assert_eq!(heap.pvec_len(v)?, 2_080);
        assert_eq!(heap.pvec_get(v, 2_079)?, Word::int(1_023));
        heap.dec_rc(v)?;
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[expect(
    unsafe_code,
    reason = "helper probes one shared chunk-tree op under OOM"
)]
fn run_chunk_op_oom_probe(extra: usize, mode: u8) -> Result<bool, RtError> {
    // SAFETY: All heap Words belong exclusively to local `h`.
    unsafe {
        let mut h = RtHeap::with_memory_limit(192 * 1024);
        let mut v = make_unique_chunk_pvec(&mut h, 2_048, 32, 1_088)?;
        // Push 5 times while shared so the chunk tree has depth >= 3 AND a 1-element
        // rightmost chunk node (covering ancestor rebuild and `wrap_chunk_tree_pvec` OOMs).
        for k in 0..5i64 {
            h.inc_rc(v)?;
            let prev = v;
            v = h.pvec_push(v, Word::int(k))?;
            h.dec_rc(prev)?;
        }
        h.inc_rc(v)?;
        let snap = v;
        let elem = h.alloc_rope_str("oom-chunk")?;
        let mut pads = Vec::new();
        while h.remaining_budget().unwrap_or(0) > extra {
            let Ok(p) = h.alloc_bytes(&[0u8; 1]) else {
                break;
            };
            pads.push(p);
        }
        let succeeded = match mode {
            0 => match h.pvec_push(v, elem) {
                Ok(next) => {
                    v = next;
                    true
                }
                Err(RtError::OutOfMemory { .. }) => false,
                Err(other) => return Err(other),
            },
            1 => match h.pvec_set(v, 500, elem) {
                Ok(next) => {
                    v = next;
                    true
                }
                Err(RtError::OutOfMemory { .. }) => false,
                Err(other) => return Err(other),
            },
            _ => match h.pvec_pop(v) {
                Ok((next, popped)) => {
                    v = next;
                    h.dec_rc(popped)?;
                    true
                }
                Err(RtError::OutOfMemory { .. }) => false,
                Err(other) => return Err(other),
            },
        };
        for p in pads {
            h.dec_rc(p)?;
        }
        h.dec_rc(elem)?;
        h.dec_rc(v)?;
        h.dec_rc(snap)?;
        assert_eq!(
            h.live_objects(),
            0,
            "leak under OOM mode={mode} extra={extra}"
        );
        Ok(succeeded)
    }
}

#[test]
fn chunk_push_set_oom_restitutes() -> TestRes {
    let (mut push_ok, mut push_oom) = (0usize, 0usize);
    let (mut set_ok, mut set_oom) = (0usize, 0usize);
    let (mut pop_ok, mut pop_oom) = (0usize, 0usize);
    for extra in (0..=2_048usize).step_by(16) {
        if run_chunk_op_oom_probe(extra, 0)? {
            push_ok += 1;
        } else {
            push_oom += 1;
        }
        if run_chunk_op_oom_probe(extra, 1)? {
            set_ok += 1;
        } else {
            set_oom += 1;
        }
        if run_chunk_op_oom_probe(extra, 2)? {
            pop_ok += 1;
        } else {
            pop_oom += 1;
        }
    }
    assert!(push_ok > 0 && push_oom > 0);
    assert!(set_ok > 0 && set_oom > 0);
    assert!(pop_ok > 0 && pop_oom > 0);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unique chunk radix growth and OOM"
)]
fn chunk_unique_radix_growth_and_oom_restitutes() -> TestRes {
    // SAFETY: All heap Words belong exclusively to local `heap` / `h`.
    unsafe {
        let mut heap = RtHeap::new();
        let mut v = make_unique_chunk_pvec(&mut heap, 100, 1, 99)?;
        for k in 0..1_100i64 {
            v = heap.pvec_push(v, Word::int(10_000 + k))?;
        }
        assert_eq!(heap.pvec_len(v)?, 1_198);
        assert_eq!(heap.pvec_get(v, 0)?, Word::int(1));
        assert_eq!(heap.pvec_get(v, 97)?, Word::int(98));
        assert_eq!(heap.pvec_get(v, 98)?, Word::int(10_000));
        assert_eq!(heap.pvec_get(v, 1_197)?, Word::int(11_099));
        // Slice and pop across the grown `shift = 10` rightmost radix chunk.
        let sub = heap.pvec_slice(v, 90, 1_150)?;
        assert_eq!(heap.pvec_len(sub)?, 1_060);
        assert_eq!(heap.pvec_get(sub, 0)?, Word::int(91));
        assert_eq!(heap.pvec_get(sub, 1_059)?, Word::int(11_051));
        let (popped_v, popped) = heap.pvec_pop(v)?;
        assert_eq!(popped, Word::int(11_099));
        heap.dec_rc(sub)?;
        heap.dec_rc(popped_v)?;
        assert_eq!(heap.live_objects(), 0);

        // Sweep OOM right at the `shift = 5 -> 10` (1024 -> 1025) unique chunk growth boundary.
        let (mut ok_cnt, mut oom_cnt) = (0usize, 0usize);
        for extra in (0..=2_048usize).step_by(64) {
            let mut h = RtHeap::with_memory_limit(128 * 1024);
            let mut u = make_unique_chunk_pvec(&mut h, 100, 1, 99)?;
            // `slice(100, 1, 99)` rightmost leaf has len 3; pushing 1021 fills it to exact 1024!
            for k in 0..1_021i64 {
                u = h.pvec_push(u, Word::int(k))?;
            }
            let elem = h.alloc_rope_str("grow-oom")?;
            let mut pads = Vec::new();
            while h.remaining_budget().unwrap_or(0) > extra {
                let Ok(p) = h.alloc_bytes(&[0u8; 1]) else {
                    break;
                };
                pads.push(p);
            }
            match h.pvec_push(u, elem) {
                Ok(next) => {
                    ok_cnt += 1;
                    u = next;
                }
                Err(RtError::OutOfMemory { .. }) => oom_cnt += 1,
                Err(other) => return Err(other.into()),
            }
            for p in pads {
                h.dec_rc(p)?;
            }
            h.dec_rc(elem)?;
            h.dec_rc(u)?;
            assert_eq!(
                h.live_objects(),
                0,
                "unique radix growth OOM leak extra={extra}"
            );
        }
        assert!(ok_cnt > 0 && oom_cnt > 0);
        Ok(())
    }
}
