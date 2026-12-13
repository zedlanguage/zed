//! Functional, adversarial, and `RtHeap::live_objects() == 0` verification suite
//! for [`zed_rt::ffi_handle`] (`R7-03a/foreign-call`, `design/05-06 §§3–5, 8`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::ffi_handle::{
    ConsumeMode, ConsumeOutcome, FailureAtom, FfiHandleError, FfiHandleRegistry,
    FinalizerReturnMapping, HandleConsumePolicy, HandleId, HandleKind, HandleSpec, HandleState,
    StopReleaseAction, StopReleaseReport, compute_handle_digest, compute_registry_digest,
    digest_to_hex,
};
use zed_rt::{ResourceConsumeContract, RtHeap, builtin_atom};

fn tx_contract(on_abort: Option<&str>) -> Result<ResourceConsumeContract, Box<dyn Error>> {
    Ok(ResourceConsumeContract::new(
        "DbTxn",
        vec!["commit".to_owned(), "rollback".to_owned()],
        "call commit(tx) or rollback(tx)",
        on_abort.map(ToOwned::to_owned),
    )?)
}

fn auto_spec(kind: HandleKind, release_fn: &str, keeps: Vec<HandleId>) -> HandleSpec {
    HandleSpec {
        kind,
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: release_fn.to_owned(),
        },
        keeps,
        not_passed_during_stop: false,
    }
}

#[test]
fn linear_must_consume_and_fallible_finalizer_mapping() -> Result<(), Box<dyn Error>> {
    let mut reg = FfiHandleRegistry::default();
    let mut heap = RtHeap::new();
    let buf = heap.alloc_bytes_owned(b"sqlite-tx-state")?;
    assert!(heap.live_objects() > 0);

    let contract = tx_contract(Some("rollback"))?;
    let tx_id = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x4000,
                type_tag: "sqlite3_txn".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::MustConsume { contract },
            keeps: Vec::new(),
            not_passed_during_stop: false,
        },
        &buf,
        &mut heap,
    )?;
    assert_eq!(reg.live_count(), 1);
    assert_eq!(reg.pinned_word_count(), 1);
    assert_eq!(reg.total_registered(), 1);
    assert!(reg.is_live(tx_id));
    assert_eq!(reg.state(tx_id), Some(HandleState::Live));
    assert_eq!(reg.active_dependents(tx_id), Some(0));
    assert_eq!(reg.active_held_children(tx_id), Some(0));
    assert!(matches!(
        reg.kind(tx_id),
        Some(HandleKind::OpaquePtr { .. })
    ));
    assert_eq!(format!("{tx_id}"), "h0@g1");

    // Unauthorized consumer is rejected with the author's remediation message.
    let unauth = reg.consume_with_finalizer(
        tx_id,
        "drop_silently",
        ConsumeMode::Unconditional,
        &FinalizerReturnMapping::zero_is_ok_close_failed(),
        Some(&mut heap),
        |_| 0,
    );
    assert!(matches!(
        unauth,
        Err(FfiHandleError::UnauthorizedConsumer { ref consumer, ref else_msg, .. })
            if consumer == "drop_silently" && else_msg.contains("commit")
    ));

    // Omitting `&mut RtHeap` fails non-destructively without leaking the pinned word.
    let no_heap = reg.consume_with_finalizer(
        tx_id,
        "commit",
        ConsumeMode::Unconditional,
        &FinalizerReturnMapping::zero_is_ok_close_failed(),
        None,
        |_| 0,
    );
    assert!(matches!(
        no_heap,
        Err(FfiHandleError::MissingHeapForPinnedWord { id }) if id == tx_id
    ));
    assert!(reg.is_live(tx_id));

    // `consumes(unless: 5)` retains ownership when C returns SQLITE_BUSY (5).
    let mapping = FinalizerReturnMapping::ZeroIsOk {
        nonzero_atom: FailureAtom::CloseFailed,
        overrides: vec![(5, FailureAtom::Busy), (13, FailureAtom::IoError)],
    };
    let busy_out = reg.consume_with_finalizer(
        tx_id,
        "commit",
        ConsumeMode::UnlessCode(5),
        &mapping,
        Some(&mut heap),
        |_| 5,
    )?;
    assert_eq!(
        busy_out,
        ConsumeOutcome::FailedAtom {
            atom: FailureAtom::Busy,
            raw_code: 5,
            retained: true,
        }
    );
    assert!(reg.is_live(tx_id));
    assert_eq!(reg.pinned_word_count(), 1);

    // Retrying with `rollback` returning a non-zero failure under unconditional consume
    // transitions the handle to `ConsumedWithFailure`, releases the pinned word, and
    // prevents double-consume.
    let fail_out = reg.consume_with_finalizer(
        tx_id,
        "rollback",
        ConsumeMode::Unconditional,
        &mapping,
        Some(&mut heap),
        |_| 99,
    )?;
    assert_eq!(
        fail_out,
        ConsumeOutcome::FailedAtom {
            atom: FailureAtom::CloseFailed,
            raw_code: 99,
            retained: false,
        }
    );
    assert!(!reg.is_live(tx_id));
    assert_eq!(reg.state(tx_id), Some(HandleState::ConsumedWithFailure));
    assert_eq!(reg.pinned_word_count(), 0);
    assert_eq!(reg.live_count(), 0);

    // Double-consume on the same generation is rejected.
    let dup = reg.consume_with_finalizer(
        tx_id,
        "rollback",
        ConsumeMode::Unconditional,
        &mapping,
        Some(&mut heap),
        |_| 0,
    );
    assert!(matches!(
        dup,
        Err(FfiHandleError::AlreadyConsumed {
            id,
            state: HandleState::ConsumedWithFailure
        }) if id == tx_id
    ));

    // Slot reuse increments generation and rejects stale generation tokens (ABA guard).
    let tx2 = reg.register(HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd: 7,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    })?;
    assert_eq!(tx2.slot, tx_id.slot);
    assert_eq!(tx2.generation, 2);
    assert_eq!(reg.state(tx_id), None);
    assert_eq!(reg.active_dependents(tx_id), None);
    assert_eq!(reg.active_held_children(tx_id), None);
    assert_eq!(reg.kind(tx_id), None);
    assert!(matches!(
        reg.consume_with_finalizer(
            tx_id,
            "close",
            ConsumeMode::Unconditional,
            &mapping,
            None,
            |_| 0,
        ),
        Err(FfiHandleError::StaleGeneration {
            id,
            current_generation: 2
        }) if id == tx_id
    ));

    // P1: `ConsumeMode::UnlessCode` must still consume cleanly when C returns an `Ok` code.
    let ok_unless_id = reg.register(HandleSpec {
        kind: HandleKind::IntegerFd {
            raw_fd: 9,
            min_valid: 0,
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "close".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: false,
    })?;
    let ok_unless = reg.consume_with_finalizer(
        ok_unless_id,
        "close",
        ConsumeMode::UnlessCode(0),
        &mapping,
        None,
        |_| 0,
    )?;
    assert_eq!(ok_unless, ConsumeOutcome::ConsumedOk { raw_code: 0 });
    assert!(!reg.is_live(ok_unless_id));

    // Consume `tx2` cleanly via `NonNegativeIsOk`.
    let posix_map = FinalizerReturnMapping::NonNegativeIsOk {
        negative_atom: FailureAtom::CloseFailed,
        overrides: vec![(-1, FailureAtom::IoError)],
    };
    assert_eq!(posix_map.map_code(-1), FailureAtom::IoError);
    assert_eq!(posix_map.map_code(-22), FailureAtom::CloseFailed);
    let ok_out = reg.consume_with_finalizer(
        tx2,
        "close",
        ConsumeMode::Unconditional,
        &posix_map,
        None,
        |k| match k {
            HandleKind::IntegerFd { raw_fd, .. } => *raw_fd,
            _ => -1,
        },
    )?;
    assert_eq!(ok_out, ConsumeOutcome::ConsumedOk { raw_code: 7 });
    reg.audit_scope_exit()?;

    // Release caller's original `OwnedWord` and prove `live_objects() == 0`.
    heap.release(buf).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn held_buffers_io_uring_lifecycle_and_drops_held() -> Result<(), Box<dyn Error>> {
    let mut reg = FfiHandleRegistry::with_capacity(8);
    let mut heap = RtHeap::new();
    let page1_word = heap.alloc_bytes_owned(&[0xAA; 64])?;
    let page2_word = heap.alloc_bytes_owned(&[0xBB; 64])?;
    let page3_word = heap.alloc_bytes_owned(&[0xCC; 64])?;

    let ring = reg.register(auto_spec(
        HandleKind::OpaquePtr {
            raw_addr: 0x10_000,
            type_tag: "Ring".to_owned(),
            required_align: 16,
        },
        "ringExit",
        Vec::new(),
    ))?;

    let p1 = reg.register_with_pinned_word(
        auto_spec(
            HandleKind::HeldBuffer {
                raw_addr: 0x20_000,
                byte_len: 4096,
                align: 4096,
                holder: ring,
            },
            "freePage",
            Vec::new(),
        ),
        &page1_word,
        &mut heap,
    )?;
    let p2 = reg.register_with_pinned_word(
        auto_spec(
            HandleKind::HeldBuffer {
                raw_addr: 0x21_000,
                byte_len: 4096,
                align: 4096,
                holder: ring,
            },
            "freePage",
            Vec::new(),
        ),
        &page2_word,
        &mut heap,
    )?;
    let p3 = reg.register_with_pinned_word(
        auto_spec(
            HandleKind::HeldBuffer {
                raw_addr: 0x22_000,
                byte_len: 4096,
                align: 4096,
                holder: ring,
            },
            "freePage",
            vec![ring], // redundant holder in `keeps` is stripped automatically
        ),
        &page3_word,
        &mut heap,
    )?;

    // `holder` is tracked via intrusive held-child list, NOT `active_dependents` (P0-1).
    assert_eq!(reg.active_held_children(ring), Some(3));
    assert_eq!(reg.active_dependents(ring), Some(0));
    assert_eq!(reg.pinned_word_count(), 3);

    // Premature `ringExit(ring)` and `mark_lost(ring)` are blocked while pinned pages remain held.
    let map = FinalizerReturnMapping::zero_is_ok_close_failed();
    let early = reg.consume_with_finalizer(
        ring,
        "ringExit",
        ConsumeMode::Unconditional,
        &map,
        None,
        |_| 0,
    );
    assert!(matches!(
        early,
        Err(FfiHandleError::HasActiveDependents {
            id,
            active_dependents: 3
        }) if id == ring
    ));
    assert!(matches!(
        reg.mark_lost(ring, None),
        Err(FfiHandleError::HasActiveDependents {
            id,
            active_dependents: 3
        }) if id == ring
    ));

    // Handing back `p1` (tail) and an extra middle node exercises all intrusive unlink branches.
    assert!(matches!(
        reg.hand_back_held(p1, p2, Some(&mut heap)),
        Err(FfiHandleError::NotHeldByHolder { .. })
    ));
    assert!(matches!(
        reg.hand_back_held(ring, ring, None),
        Err(FfiHandleError::NotHeldByHolder { .. })
    ));
    let p_mid = reg.register(auto_spec(
        HandleKind::HeldBuffer {
            raw_addr: 0x23_000,
            byte_len: 4096,
            align: 4096,
            holder: ring,
        },
        "freePage",
        Vec::new(),
    ))?;
    // List head -> p_mid -> p3 -> p2 -> p1: hand back `p3` (middle), `p_mid` (head), then `p1` (tail).
    reg.hand_back_held(p3, ring, Some(&mut heap))?;
    reg.hand_back_held(p_mid, ring, None)?;
    reg.hand_back_held(p1, ring, Some(&mut heap))?;
    assert_eq!(reg.state(p1), Some(HandleState::HandedBack));
    assert_eq!(reg.active_held_children(ring), Some(1));
    assert_eq!(reg.pinned_word_count(), 1);

    // If a dependent keeps `p2`, both `hand_back_held` and `drop_held_for_holder` reject!
    let view = reg.register(auto_spec(
        HandleKind::OpaquePtr {
            raw_addr: 0x30_000,
            type_tag: "PageView".to_owned(),
            required_align: 8,
        },
        "dropView",
        vec![p2],
    ))?;
    assert!(matches!(
        reg.hand_back_held(p2, ring, Some(&mut heap)),
        Err(FfiHandleError::HasActiveDependents { id, .. }) if id == p2
    ));
    assert!(matches!(
        reg.drop_held_for_holder(ring, Some(&mut heap)),
        Err(FfiHandleError::HasActiveDependents { id, .. }) if id == p2
    ));
    reg.consume_with_finalizer(
        view,
        "dropView",
        ConsumeMode::Unconditional,
        &map,
        None,
        |_| 0,
    )?;

    // `with dropsHeld()` fails closed when heap is omitted for pinned buffers, then releases cleanly.
    assert!(matches!(
        reg.drop_held_for_holder(ring, None),
        Err(FfiHandleError::MissingHeapForPinnedWord { .. })
    ));
    assert!(matches!(
        reg.drop_held_for_holder(HandleId::new(99, 1), None),
        Err(FfiHandleError::UnknownHandle { .. })
    ));
    assert!(matches!(
        reg.hand_back_held(HandleId::new(99, 1), ring, None),
        Err(FfiHandleError::UnknownHandle { .. })
    ));
    let dropped = reg.drop_held_for_holder(ring, Some(&mut heap))?;
    assert_eq!(dropped, 1);
    assert_eq!(reg.state(p2), Some(HandleState::HandedBack));
    assert_eq!(reg.state(p3), Some(HandleState::HandedBack));
    assert_eq!(reg.active_held_children(ring), Some(0));
    assert_eq!(reg.active_dependents(ring), Some(0));
    assert_eq!(reg.pinned_word_count(), 0);

    // Now `ring` can be released cleanly.
    let res = reg.consume_with_finalizer(
        ring,
        "ringExit",
        ConsumeMode::Unconditional,
        &map,
        None,
        |_| 0,
    )?;
    assert_eq!(res, ConsumeOutcome::ConsumedOk { raw_code: 0 });
    reg.audit_scope_exit()?;

    heap.release(page1_word).map_err(|e| e.to_string())?;
    heap.release(page2_word).map_err(|e| e.to_string())?;
    heap.release(page3_word).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn dag_postorder_stop_release_and_lost_boundary_cleanup() -> Result<(), Box<dyn Error>> {
    let mut reg = FfiHandleRegistry::new();
    let mut heap = RtHeap::new();
    let w_db = heap.alloc_rope_str_owned("db-session")?;
    let w_tx = heap.alloc_rope_str_owned("tx-log")?;
    let w_held = heap.alloc_bytes_owned(b"dma-page-payload")?;
    let w_iso = heap.alloc_rope_str_owned("isolated-handle")?;

    // Build dependency DAG (`design/05-06 §3.1`):
    // `tx_abort`, `tx_no_abort` keep `db`; `db` keeps `lib`; `held` is held by `db`
    // (must drop strictly AFTER `db` runs cancelAll/close!); `view` keeps `held`.
    let lib = reg.register(HandleSpec {
        kind: HandleKind::LibraryState {
            library: "sqlite3".to_owned(),
            sub_state: Some("vfs".to_owned()),
        },
        policy: HandleConsumePolicy::AutoRelease {
            release_fn: "sqlite3_shutdown".to_owned(),
        },
        keeps: Vec::new(),
        not_passed_during_stop: true,
    })?;
    let db = reg.register_with_pinned_word(
        auto_spec(
            HandleKind::OpaquePtr {
                raw_addr: 0x8000,
                type_tag: "sqlite3".to_owned(),
                required_align: 8,
            },
            "sqlite3_close_v2",
            vec![lib, lib], // duplicate `keeps` deduplicated cleanly
        ),
        &w_db,
        &mut heap,
    )?;
    let tx_abort = reg.register_with_pinned_word(
        HandleSpec {
            kind: HandleKind::OpaquePtr {
                raw_addr: 0x8080,
                type_tag: "sqlite3_txn".to_owned(),
                required_align: 8,
            },
            policy: HandleConsumePolicy::MustConsume {
                contract: tx_contract(Some("rollback"))?,
            },
            keeps: vec![db],
            not_passed_during_stop: false,
        },
        &w_tx,
        &mut heap,
    )?;
    let tx_no_abort = reg.register(HandleSpec {
        kind: HandleKind::OpaquePtr {
            raw_addr: 0x8100,
            type_tag: "StrictLease".to_owned(),
            required_align: 8,
        },
        policy: HandleConsumePolicy::MustConsume {
            contract: tx_contract(None)?,
        },
        keeps: vec![db],
        not_passed_during_stop: false,
    })?;
    let held = reg.register_with_pinned_word(
        auto_spec(
            HandleKind::HeldBuffer {
                raw_addr: 0x9000,
                byte_len: 1024,
                align: 64,
                holder: db,
            },
            "freeBuf",
            Vec::new(),
        ),
        &w_held,
        &mut heap,
    )?;
    let view = reg.register(auto_spec(
        HandleKind::OpaquePtr {
            raw_addr: 0x9400,
            type_tag: "PageView".to_owned(),
            required_align: 8,
        },
        "dropView",
        vec![held],
    ))?;

    // Register an isolated handle and mark it `#lost` cleanly before stop-release.
    let iso = reg.register_with_pinned_word(
        auto_spec(
            HandleKind::OpaquePtr {
                raw_addr: 0xA000,
                type_tag: "CodecCtx".to_owned(),
                required_align: 16,
            },
            "codec_free",
            Vec::new(),
        ),
        &w_iso,
        &mut heap,
    )?;
    // Marking a handle with active dependents `#lost` is blocked.
    assert!(matches!(
        reg.mark_lost(db, Some(&mut heap)),
        Err(FfiHandleError::HasActiveDependents { id, .. }) if id == db
    ));
    assert_eq!(reg.mark_lost(iso, Some(&mut heap))?, FailureAtom::Lost);
    assert_eq!(reg.state(iso), Some(HandleState::Lost));

    // Scope-exit leak audit fails with deterministic diagnostics for all 6 remaining handles.
    let leak_err = reg.audit_scope_exit();
    let leaks = match leak_err {
        Err(FfiHandleError::LeakedHandles(v)) => v,
        other => return Err(format!("expected LeakedHandles, got {other:?}").into()),
    };
    assert_eq!(leaks.len(), 6);
    assert!(leaks.iter().any(|d| d.id == tx_abort && d.is_must_consume));
    assert!(leaks.iter().any(|d| d.id == lib && !d.is_must_consume));

    // Step-2 stop-release missing heap fails non-destructively before mutating state!
    let mut pre_report = StopReleaseReport::with_capacity(8);
    assert!(matches!(
        reg.stop_release_into(&mut pre_report, None, |_, _, _| 0),
        Err(FfiHandleError::MissingHeapForPinnedWord { .. })
    ));
    assert_eq!(reg.live_count(), 6);

    // Step-2 DAG-postorder stop-release with `&mut heap`:
    // dependents release before `db`, `db` releases before `lib`, AND `db` + `view`
    // both release strictly BEFORE `held` DMA buffer is unpinned (`design/05-06 §3.1:107`).
    let mut hook_log: Vec<(HandleId, String)> = Vec::new();
    let report = reg.stop_release_all(Some(&mut heap), |id, hook, _| {
        hook_log.push((id, hook.to_owned()));
        0
    })?;
    assert_eq!(report.entries.len(), 6);
    assert_eq!(report.unabortable_leaks, 1);
    assert_eq!(report.pinned_words_released, 3);
    assert_eq!(reg.live_count(), 0);
    assert_eq!(reg.pinned_word_count(), 0);

    let pos = |target: HandleId| {
        report
            .entries
            .iter()
            .position(|e| e.id == target)
            .ok_or_else(|| format!("missing {target}"))
    };
    assert!(pos(tx_abort)? < pos(db)?);
    assert!(pos(tx_no_abort)? < pos(db)?);
    assert!(pos(db)? < pos(lib)?);
    assert!(pos(db)? < pos(held)?);
    assert!(pos(view)? < pos(held)?);

    assert!(report.entries.iter().any(|e| {
        e.id == tx_abort && e.action == StopReleaseAction::AbortedWithHook && e.raw_code == Some(0)
    }));
    assert!(report.entries.iter().any(|e| {
        e.id == tx_no_abort
            && e.action == StopReleaseAction::UnabortableMustConsumeLeak
            && e.raw_code.is_none()
    }));
    assert!(
        report
            .entries
            .iter()
            .any(|e| e.id == held && e.action == StopReleaseAction::HeldBufferDropped)
    );
    assert!(report.entries.iter().any(|e| {
        e.id == lib && e.action == StopReleaseAction::AutoReleased && e.not_passed_during_stop
    }));
    assert!(
        hook_log
            .iter()
            .any(|(id, h)| *id == tx_abort && h == "rollback")
    );
    assert!(
        hook_log
            .iter()
            .any(|(id, h)| *id == lib && h == "sqlite3_shutdown")
    );

    // Empty stop-release is an instant zero-op.
    let empty_rep = reg.stop_release_all(Some(&mut heap), |_, _, _| 0)?;
    assert!(empty_rep.entries.is_empty());

    heap.release(w_db).map_err(|e| e.to_string())?;
    heap.release(w_tx).map_err(|e| e.to_string())?;
    heap.release(w_held).map_err(|e| e.to_string())?;
    heap.release(w_iso).map_err(|e| e.to_string())?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn validation_edges_atoms_and_blake3_digest_determinism() -> Result<(), Box<dyn Error>> {
    let mut reg = FfiHandleRegistry::new();

    // Validation edge cases: null ptr, bad align, misaligned ptr, negative fd, empty names, inactive dep.
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::OpaquePtr {
                raw_addr: 0,
                type_tag: "X".to_owned(),
                required_align: 8,
            },
            "free_x",
            Vec::new(),
        )),
        Err(FfiHandleError::NullHandle)
    ));
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::OpaquePtr {
                raw_addr: 16,
                type_tag: "X".to_owned(),
                required_align: 3,
            },
            "free_x",
            Vec::new(),
        )),
        Err(FfiHandleError::InvalidAlignment { align: 3 })
    ));
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::OpaquePtr {
                raw_addr: 12,
                type_tag: "X".to_owned(),
                required_align: 8,
            },
            "free_x",
            Vec::new(),
        )),
        Err(FfiHandleError::MisalignedPointer {
            addr: 12,
            required_align: 8
        })
    ));
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::OpaquePtr {
                raw_addr: 16,
                type_tag: "  ".to_owned(),
                required_align: 8,
            },
            "free_x",
            Vec::new(),
        )),
        Err(FfiHandleError::EmptyIdentifier { field: "type_tag" })
    ));
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::IntegerFd {
                raw_fd: -1,
                min_valid: 0,
            },
            "close",
            Vec::new(),
        )),
        Err(FfiHandleError::InvalidIntegerHandle {
            raw_fd: -1,
            min_valid: 0
        })
    ));
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::LibraryState {
                library: String::new(),
                sub_state: None,
            },
            "fin",
            Vec::new(),
        )),
        Err(FfiHandleError::EmptyIdentifier { field: "library" })
    ));
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::LibraryState {
                library: "curl".to_owned(),
                sub_state: Some(" ".to_owned()),
            },
            "fin",
            Vec::new(),
        )),
        Err(FfiHandleError::EmptyIdentifier { field: "sub_state" })
    ));
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::LibraryState {
                library: "curl".to_owned(),
                sub_state: None,
            },
            " ",
            Vec::new(),
        )),
        Err(FfiHandleError::EmptyIdentifier {
            field: "release_fn"
        })
    ));
    assert!(matches!(
        reg.register(auto_spec(
            HandleKind::IntegerFd {
                raw_fd: 3,
                min_valid: 0,
            },
            "close",
            vec![HandleId::new(99, 1)],
        )),
        Err(FfiHandleError::InactiveDependency { .. })
    ));

    // Cross-heap error protection: pinning on heap A and releasing with heap B fails cleanly.
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let word_a = heap_a.alloc_bytes_owned(b"alpha-heap-owned-pinned-payload-a")?;
    let _seed_b = heap_b.alloc_bytes_owned(b"beta-heap-owned-pinned-payload-b")?;
    // Registering with wrong heap fails cleanly.
    assert!(matches!(
        reg.register_with_pinned_word(
            auto_spec(
                HandleKind::IntegerFd {
                    raw_fd: 4,
                    min_valid: 0,
                },
                "close",
                Vec::new(),
            ),
            &word_a,
            &mut heap_b,
        ),
        Err(FfiHandleError::Heap(_))
    ));
    // Registering with invalid spec rolls back the retained `OwnedWord` automatically.
    assert!(matches!(
        reg.register_with_pinned_word(
            auto_spec(
                HandleKind::IntegerFd {
                    raw_fd: -5,
                    min_valid: 0,
                },
                "close",
                Vec::new(),
            ),
            &word_a,
            &mut heap_a,
        ),
        Err(FfiHandleError::InvalidIntegerHandle { .. })
    ));
    let h_ok = reg.register_with_pinned_word(
        auto_spec(
            HandleKind::IntegerFd {
                raw_fd: 5,
                min_valid: 0,
            },
            "close",
            Vec::new(),
        ),
        &word_a,
        &mut heap_a,
    )?;
    // Wrong heap on consume fails non-destructively.
    let custom_map = FinalizerReturnMapping::Custom {
        ok_codes: vec![200, 204],
        overrides: vec![(404, FailureAtom::Custom("notFoundRemote".to_owned()))],
        default_failure: FailureAtom::InvalidHandle,
    };
    assert_eq!(custom_map.map_code(200), FailureAtom::Ok);
    assert_eq!(
        custom_map.map_code(404),
        FailureAtom::Custom("notFoundRemote".to_owned())
    );
    assert_eq!(custom_map.map_code(500), FailureAtom::InvalidHandle);
    assert!(matches!(
        reg.consume_with_finalizer(
            h_ok,
            "close",
            ConsumeMode::Unconditional,
            &custom_map,
            Some(&mut heap_b),
            |_| 200,
        ),
        Err(FfiHandleError::Heap(_))
    ));
    assert!(reg.is_live(h_ok));
    // AutoRelease wrong consumer rejected.
    assert!(matches!(
        reg.consume_with_finalizer(
            h_ok,
            "wrong_close",
            ConsumeMode::Unconditional,
            &custom_map,
            Some(&mut heap_a),
            |_| 200,
        ),
        Err(FfiHandleError::UnauthorizedConsumer { .. })
    ));

    // All FailureAtom names, tags, and builtin_word mappings.
    let all_atoms = [
        FailureAtom::Ok,
        FailureAtom::CloseFailed,
        FailureAtom::Lost,
        FailureAtom::IoError,
        FailureAtom::Busy,
        FailureAtom::InvalidHandle,
        FailureAtom::Custom("customErr".to_owned()),
    ];
    for atom in &all_atoms {
        assert!(!atom.atom_name().is_empty());
        assert!(atom.tag() >= 1);
    }
    assert_eq!(
        FailureAtom::Ok.builtin_word().and_then(|w| w.as_atom()),
        Some(builtin_atom::OK)
    );
    assert_eq!(
        FailureAtom::IoError
            .builtin_word()
            .and_then(|w| w.as_atom()),
        Some(builtin_atom::IO_ERROR)
    );
    assert_eq!(FailureAtom::CloseFailed.builtin_word(), None);

    // Deterministic framed BLAKE3 digests change across state transitions.
    let d1 = compute_handle_digest(&reg, h_ok)?;
    let rd1 = compute_registry_digest(&reg);
    assert_eq!(digest_to_hex(&d1).len(), 64);
    assert_eq!(compute_handle_digest(&reg, h_ok)?, d1);
    assert!(matches!(
        compute_handle_digest(&reg, HandleId::new(999, 1)),
        Err(FfiHandleError::UnknownHandle { .. })
    ));
    assert!(matches!(
        compute_handle_digest(&reg, HandleId::new(h_ok.slot, 99)),
        Err(FfiHandleError::StaleGeneration { .. })
    ));

    let _ = reg.consume_with_finalizer(
        h_ok,
        "close",
        ConsumeMode::Unconditional,
        &custom_map,
        Some(&mut heap_a),
        |_| 204,
    )?;
    let d2 = compute_handle_digest(&reg, h_ok)?;
    let rd2 = compute_registry_digest(&reg);
    assert_ne!(d1, d2);
    assert_ne!(rd1, rd2);

    // Clean up both heaps (`live_objects() == 0`).
    heap_a.release(word_a).map_err(|e| e.to_string())?;
    heap_b.release(_seed_b).map_err(|e| e.to_string())?;
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
    Ok(())
}
