//! Whitebox unit tests for defense-in-depth cycle draining and digest paths in [`super::stop`].

#![forbid(unsafe_code)]

use crate::heap::RtHeap;

use super::error::FfiHandleError;
use super::registry::FfiHandleRegistry;
use super::stop::compute_handle_digest;
use super::types::{
    ConsumeMode, FinalizerReturnMapping, HandleConsumePolicy, HandleKind, HandleSpec,
};

#[test]
fn drain_residual_stop_cycle_releases_pinned_words_and_fails_closed()
-> Result<(), Box<dyn std::error::Error>> {
    let mut heap = RtHeap::new();
    let pin_a = heap.alloc_bytes_owned(b"res-a")?;
    let pin_b = heap.alloc_bytes_owned(b"res-b")?;
    let mut reg = FfiHandleRegistry::new();
    let mk_spec = |fd| HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd: fd,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    };
    let a = reg.register_with_pinned_word(mk_spec(3), &pin_a, &mut heap)?;
    let b = reg.register_with_pinned_word(mk_spec(4), &pin_b, &mut heap)?;
    let c = reg.register(mk_spec(5))?;
    // Record a fallible-finalizer failure atom on `c`, digest it, then mark lost so a non-live slot
    // also exists when `drain_residual_stop_cycle` scans `self.slots`.
    let mapping = FinalizerReturnMapping::zero_is_ok_close_failed();
    let _ = reg.consume_with_finalizer(
        c,
        "close",
        ConsumeMode::UnlessCode(-1),
        &mapping,
        None,
        |_| -1,
    )?;
    let d_fail = compute_handle_digest(&reg, c)?;
    assert_ne!(d_fail, [0u8; 32]);
    reg.mark_lost(c, None)?;

    // Inject a synthetic residual cycle directly into private slots to test defense-in-depth.
    reg.slots[a.slot as usize].keeps.push(b);
    reg.slots[b.slot as usize].active_dependents += 1;
    reg.slots[b.slot as usize].keeps.push(a);
    reg.slots[a.slot as usize].active_dependents += 1;

    let res = reg.stop_release_all(Some(&mut heap), |_, _, _| 0);
    assert!(matches!(res, Err(FfiHandleError::DependencyCycle { .. })));
    assert_eq!(reg.live_count(), 0);
    assert!(heap.release(pin_a).is_ok());
    assert!(heap.release(pin_b).is_ok());
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
