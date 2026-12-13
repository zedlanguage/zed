//! Integration tests verifying [`RtHeap`] internal [`RetireQueue`] wiring
//! (`design/05-01 §2.9(2)`): bounded-quantum deferral, heartbeat stepping,
//! allocation-time budget backpressure relief, default eager compatibility,
//! acyclic leaf bypass, and atomic-tree coexistence.

use std::error::Error;

use zed_rt::{LimitTracker, MainLimits, RtError, RtHeap, Word};

type TestRes = Result<(), Box<dyn Error>>;

#[expect(unsafe_code, reason = "test helper builds tuple chain in local RtHeap")]
fn build_tuple_chain(heap: &mut RtHeap, depth: usize) -> Result<Word, RtError> {
    // SAFETY: All allocated Words belong exclusively to `heap`.
    unsafe {
        let mut cur = heap.alloc_tuple(&[Word::int(0), Word::unit()])?;
        for i in 1..depth {
            let next = heap.alloc_tuple(&[Word::int(i as i64), cur])?;
            heap.dec_rc(cur)?;
            cur = next;
        }
        Ok(cur)
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises raw-Word RtHeap drop/retire APIs"
)]
fn retire_quantum_defers_deep_chain_and_drains_via_heartbeat() -> TestRes {
    // SAFETY: All Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        assert_eq!(heap.retire_quantum(), 0);
        heap.set_retire_quantum(64);
        assert_eq!(heap.retire_quantum(), 64);

        let root = build_tuple_chain(&mut heap, 2_000)?;
        assert_eq!(heap.live_objects(), 2_000);

        let tel = heap.dec_rc_with_telemetry(root)?;
        assert_eq!(tel.freed_objects, 64);
        assert!(heap.retire_pending() > 0);
        assert_eq!(heap.live_objects(), 2_000 - 64);

        // `pulse_fired = false` without budget overrun must be a strict no-op.
        let noop = heap.retire_heartbeat_step(None, false, 64)?;
        assert_eq!(noop.freed_objects, 0);
        assert_eq!(heap.live_objects(), 2_000 - 64);

        // Drain incrementally via heartbeat pulses until empty.
        let mut steps = 0usize;
        while heap.retire_pending() > 0 {
            let st = heap.retire_heartbeat_step(None, true, 64)?;
            assert!(st.freed_objects > 0 && st.freed_objects <= 64);
            steps += 1;
        }
        assert!(steps >= 30);
        assert_eq!(heap.live_objects(), 0);
        assert_eq!(heap.stats().live_bytes, 0);
        Ok(())
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises raw-Word RtHeap budget backpressure"
)]
fn retire_wired_backpressure_relieves_alloc_oom() -> TestRes {
    // SAFETY: All Words belong exclusively to local `heap`.
    unsafe {
        // Probe exact byte footprint of 256 chain nodes (each 2-word Tuple = 40 B).
        let mut probe = RtHeap::new();
        let p_root = build_tuple_chain(&mut probe, 256)?;
        let chain_bytes = probe.stats().live_bytes;
        probe.dec_rc(p_root)?;

        // Limit allows 1 chain plus tiny margin, NOT 2 chains simultaneously.
        let limit = chain_bytes + 256;
        let mut heap = RtHeap::with_memory_limit(limit);
        heap.set_retire_quantum(4);

        let c1 = build_tuple_chain(&mut heap, 256)?;
        heap.dec_rc(c1)?;
        assert!(heap.retire_pending() > 0);
        assert_eq!(heap.live_objects(), 252);

        // Allocating a second 200-node chain exceeds `limit` while `c1` sits retired;
        // `budget_check_with_retire_relief` MUST drain `self.retire` so this succeeds!
        let c2 = build_tuple_chain(&mut heap, 200)?;
        assert!(heap.stats().live_bytes <= limit);

        // True OOM when live (non-retired) objects fill the budget still fails cleanly.
        let oom_res = heap.alloc_bytes(&vec![0u8; limit as usize]);
        assert!(matches!(oom_res, Err(RtError::OutOfMemory { .. })));

        heap.dec_rc(c2)?;
        let _ = heap.retire_drain_all()?;
        assert_eq!(heap.retire_pending(), 0);
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises raw-Word RtHeap default eager drop"
)]
fn retire_default_quantum_zero_preserves_eager_drop() -> TestRes {
    // SAFETY: All Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        assert_eq!(heap.retire_quantum(), 0);
        let root = build_tuple_chain(&mut heap, 512)?;
        heap.dec_rc(root)?;
        assert_eq!(heap.retire_pending(), 0);
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises raw-Word RtHeap retire branches")]
fn retire_handles_still_live_acyclic_leaves_limits_and_drain_all() -> TestRes {
    // SAFETY: All Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        heap.set_retire_quantum(8);

        // 1. Acyclic leaf bypasses retire queue and updates telemetry directly.
        let leaf = heap.alloc_rope_str("acyclic-heap-leaf-payload")?;
        let leaf_tel = heap.dec_rc_with_telemetry(leaf)?;
        assert_eq!(leaf_tel.freed_objects, 1);
        assert_eq!(leaf_tel.acyclic_bypassed, 1);
        assert_eq!(heap.retire_pending(), 0);

        // 2. Shared container (`rc == 2 -> 1`) returns `StillLive` without enqueuing.
        let chain = build_tuple_chain(&mut heap, 128)?;
        heap.inc_rc(chain)?;
        let shared_tel = heap.dec_rc_with_telemetry(chain)?;
        assert_eq!(shared_tel.freed_objects, 0);
        assert_eq!(heap.retire_pending(), 0);
        assert_eq!(heap.live_objects(), 128);

        // 3. Final drop defers remainder; LimitTracker backpressure drains under cap.
        heap.dec_rc(chain)?;
        assert!(heap.retire_pending() > 0);
        let limits = MainLimits {
            max_heap_bytes: Some(1_024),
            ..MainLimits::unbounded()
        };
        let tracker = LimitTracker::new(limits);
        let bp = heap.retire_heartbeat_step(Some(&tracker), false, 4)?;
        assert!(bp.freed_objects > 0);
        assert!(heap.stats().live_bytes <= 1_024);

        // 4. `retire_drain_all` flushes all remaining nodes cleanly.
        let _ = heap.retire_drain_all()?;
        assert_eq!(heap.retire_pending(), 0);
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises atomic RC drop with retire quantum set"
)]
fn retire_atomic_root_bypasses_non_atomic_retire_queue() -> TestRes {
    // SAFETY: All Words belong exclusively to local `heap`.
    unsafe {
        let mut heap = RtHeap::new();
        heap.set_retire_quantum(8);
        let root = build_tuple_chain(&mut heap, 64)?;
        heap.promote_rc_atomic(root)?;
        heap.dec_rc(root)?;
        assert_eq!(heap.retire_pending(), 0);
        assert_eq!(heap.live_objects(), 0);
        Ok(())
    }
}
