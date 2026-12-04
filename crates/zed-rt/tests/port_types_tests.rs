//! Comprehensive unit tests for `R5-01a/port-types` in `zed-rt`:
//! - Closed 17-variant `IoReason`, strict 5-variant retryability, `EINTR`/`EBADF`/`EFAULT` containment
//! - `CommitStrength`, `CommutesClass`, `OverflowPolicy`, 6-row `PortKind` table, `PortAck`, `PortDescriptor`
//! - `ResourceConsumeContract` verifying `onAbort` never satisfies normal drop.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::io::{Error as IoError, ErrorKind};

use zed_rt::{
    CommitStrength, CommutesClass, FailureAction, IoReason, IoReasonFault, OverflowPolicy, PortAck,
    PortDescriptor, PortDescriptorError, PortDirection, PortKind, PurityRegionTag,
    ResourceConsumeContract, ResourceContractError, StreamDescriptor, Word, builtin_atom,
    retry_on_eintr,
};

#[test]
fn io_reason_has_exact_17_variants_unique_atoms_and_strict_retryability() {
    assert_eq!(IoReason::VARIANT_COUNT, 17);
    assert_eq!(IoReason::UNIT_VARIANTS.len(), 16);

    let all_17: Vec<IoReason> = IoReason::UNIT_VARIANTS
        .into_iter()
        .chain(std::iter::once(IoReason::Other(999)))
        .collect();
    assert_eq!(all_17.len(), 17);

    let mut ids = BTreeSet::new();
    let mut names = BTreeSet::new();
    let mut retryable = Vec::new();
    for reason in all_17 {
        assert!(
            ids.insert(reason.atom_id()),
            "duplicate atom id for {reason:?}"
        );
        assert!(
            names.insert(reason.atom_name()),
            "duplicate atom name for {reason:?}"
        );
        assert_eq!(reason.to_atom_word(), Word::atom(reason.atom_id()));
        if reason.is_retryable() {
            retryable.push(reason);
        }
        let formatted = format!("{reason}");
        assert!(formatted.starts_with('#'));
        if let IoReason::Other(code) = reason {
            assert_eq!(formatted, format!("#other({code})"));
        } else {
            assert_eq!(formatted, format!("#{}", reason.atom_name()));
        }
    }
    assert_eq!(IoReason::NotFound.atom_id(), builtin_atom::NOT_FOUND);
    assert_eq!(builtin_atom::FULL, 16);
    assert_eq!(builtin_atom::BREAKER_OPEN, 17);
    assert_eq!(builtin_atom::CONTRACT_MISMATCH, 18);
    assert_eq!(builtin_atom::COLLISION, 19);
    assert_eq!(
        retryable,
        vec![
            IoReason::Busy,
            IoReason::Limit,
            IoReason::Refused,
            IoReason::Unreachable,
            IoReason::Lost,
        ]
    );
}

#[test]
fn io_reason_maps_os_errnos_and_error_kinds_while_containing_eintr_faults() {
    // Internal faults must never surface as IoReason (`design/03-06 §6.2`).
    assert_eq!(
        IoReason::from_raw_os_error(4),
        Err(IoReasonFault::Interrupted)
    );
    assert_eq!(
        IoReason::from_raw_os_error(9),
        Err(IoReasonFault::BadFileDescriptor)
    );
    assert_eq!(
        IoReason::from_raw_os_error(14),
        Err(IoReasonFault::BadAddress)
    );
    assert_eq!(
        IoReason::from_io_error(&IoError::new(ErrorKind::Interrupted, "eintr")),
        Err(IoReasonFault::Interrupted)
    );
    assert_eq!(
        IoReason::from_io_error(&IoError::from_raw_os_error(4)),
        Err(IoReasonFault::Interrupted)
    );

    // Exhaustive raw errno -> IoReason checks covering all 17 variants.
    let raw_cases = [
        (2, IoReason::NotFound),
        (21, IoReason::NotAFile),
        (20, IoReason::NotADirectory),
        (1, IoReason::Denied),
        (13, IoReason::Denied),
        (30, IoReason::Denied),
        (17, IoReason::Exists),
        (39, IoReason::Exists),
        (16, IoReason::Busy),
        (11, IoReason::Busy),
        (26, IoReason::Busy),
        (28, IoReason::NoSpace),
        (122, IoReason::NoSpace),
        (24, IoReason::Limit),
        (23, IoReason::Limit),
        (12, IoReason::Limit),
        (27, IoReason::TooLarge),
        (90, IoReason::TooLarge),
        (22, IoReason::BadName),
        (36, IoReason::BadName),
        (84, IoReason::BadName),
        (8, IoReason::NotExecutable),
        (111, IoReason::Refused),
        (100, IoReason::Unreachable),
        (101, IoReason::Unreachable),
        (112, IoReason::Unreachable),
        (113, IoReason::Unreachable),
        (32, IoReason::Lost),
        (103, IoReason::Lost),
        (104, IoReason::Lost),
        (107, IoReason::Lost),
        (108, IoReason::Lost),
        (110, IoReason::Lost),
        (5, IoReason::DeviceError),
        (6, IoReason::DeviceError),
        (19, IoReason::DeviceError),
        (38, IoReason::Unsupported),
        (95, IoReason::Unsupported),
        (18, IoReason::Unsupported),
        (777, IoReason::Other(777)),
    ];
    for (errno, want) in raw_cases {
        assert_eq!(
            IoReason::from_raw_os_error(errno),
            Ok(want),
            "errno={errno}"
        );
        assert_eq!(
            IoReason::from_io_error(&IoError::from_raw_os_error(errno)),
            Ok(want),
            "io::Error raw errno={errno}"
        );
    }

    // ErrorKind fallback checks (non-raw std::io::Error).
    let kind_cases = [
        (ErrorKind::NotFound, IoReason::NotFound),
        (ErrorKind::IsADirectory, IoReason::NotAFile),
        (ErrorKind::NotADirectory, IoReason::NotADirectory),
        (ErrorKind::PermissionDenied, IoReason::Denied),
        (ErrorKind::ReadOnlyFilesystem, IoReason::Denied),
        (ErrorKind::AlreadyExists, IoReason::Exists),
        (ErrorKind::DirectoryNotEmpty, IoReason::Exists),
        (ErrorKind::WouldBlock, IoReason::Busy),
        (ErrorKind::ResourceBusy, IoReason::Busy),
        (ErrorKind::ExecutableFileBusy, IoReason::Busy),
        (ErrorKind::Deadlock, IoReason::Busy),
        (ErrorKind::StorageFull, IoReason::NoSpace),
        (ErrorKind::OutOfMemory, IoReason::Limit),
        (ErrorKind::QuotaExceeded, IoReason::Limit),
        (ErrorKind::FileTooLarge, IoReason::TooLarge),
        (ErrorKind::InvalidFilename, IoReason::BadName),
        (ErrorKind::InvalidInput, IoReason::BadName),
        (ErrorKind::ConnectionRefused, IoReason::Refused),
        (ErrorKind::NetworkUnreachable, IoReason::Unreachable),
        (ErrorKind::HostUnreachable, IoReason::Unreachable),
        (ErrorKind::NetworkDown, IoReason::Unreachable),
        (ErrorKind::ConnectionReset, IoReason::Lost),
        (ErrorKind::ConnectionAborted, IoReason::Lost),
        (ErrorKind::NotConnected, IoReason::Lost),
        (ErrorKind::BrokenPipe, IoReason::Lost),
        (ErrorKind::UnexpectedEof, IoReason::Lost),
        (ErrorKind::TimedOut, IoReason::Lost),
        (ErrorKind::Unsupported, IoReason::Unsupported),
        (ErrorKind::CrossesDevices, IoReason::Unsupported),
        (ErrorKind::Other, IoReason::Other(0)),
    ];
    for (kind, want) in kind_cases {
        assert_eq!(
            IoReason::from_io_error(&IoError::new(kind, "synthetic")),
            Ok(want),
            "kind={kind:?}"
        );
    }

    // `retry_on_eintr` loops past transient Interrupted and surfaces Ok or non-EINTR Err.
    let mut attempts = 0usize;
    let val = retry_on_eintr(|| {
        attempts += 1;
        if attempts < 3 {
            Err(IoError::new(ErrorKind::Interrupted, "signal"))
        } else {
            Ok(42usize)
        }
    });
    assert_eq!(val.ok(), Some(42));
    assert_eq!(attempts, 3);
    let err = retry_on_eintr(|| Err::<(), _>(IoError::new(ErrorKind::NotFound, "gone")));
    assert_eq!(err.err().map(|e| e.kind()), Some(ErrorKind::NotFound));
}

#[test]
fn commit_strength_commutes_overflow_ack_and_descriptor_validation() {
    // CommitStrength: Raw strictly refuses retry/hedge and collision discharge.
    assert!(CommitStrength::Transactional.allows_retry_or_hedge());
    assert!(CommitStrength::Idempotent.allows_retry_or_hedge());
    assert!(!CommitStrength::Raw.allows_retry_or_hedge());
    assert!(CommitStrength::Transactional.allows_collision_discharge());
    assert!(!CommitStrength::Idempotent.allows_collision_discharge());
    assert!(!CommitStrength::Raw.allows_collision_discharge());
    assert_eq!(CommitStrength::Transactional.atom_name(), "transactional");
    assert_eq!(CommitStrength::Idempotent.atom_name(), "idempotent");
    assert_eq!(CommitStrength::Raw.atom_name(), "raw");

    // CommutesClass names and pure-region admission matrix.
    assert_eq!(CommutesClass::All.atom_name(), "all");
    assert_eq!(
        CommutesClass::Interchangeable.atom_name(),
        "interchangeable"
    );
    assert_eq!(CommutesClass::Keypath.atom_name(), "keypath");
    assert_eq!(CommutesClass::DistinctKeys.atom_name(), "distinctKeys");
    assert_eq!(CommutesClass::None.atom_name(), "none");
    for reg in [
        PurityRegionTag::Fam,
        PurityRegionTag::Reindex,
        PurityRegionTag::Discard,
    ] {
        assert!(!CommutesClass::None.allows_in_pure_region(reg, false, false));
        assert!(!CommutesClass::None.allows_in_pure_region(reg, true, false));
        assert!(CommutesClass::None.allows_in_pure_region(reg, true, true));
        for c in [
            CommutesClass::All,
            CommutesClass::Interchangeable,
            CommutesClass::Keypath,
            CommutesClass::DistinctKeys,
        ] {
            assert!(c.allows_in_pure_region(reg, false, false));
            assert!(c.allows_in_pure_region(reg, true, false));
        }
    }
    for reg in [PurityRegionTag::Fold, PurityRegionTag::Fix] {
        assert!(CommutesClass::All.allows_in_pure_region(reg, true, false));
        assert!(CommutesClass::Keypath.allows_in_pure_region(reg, false, false));
        assert!(CommutesClass::DistinctKeys.allows_in_pure_region(reg, false, false));
        assert!(!CommutesClass::Interchangeable.allows_in_pure_region(reg, false, false));
        assert!(!CommutesClass::Keypath.allows_in_pure_region(reg, true, false));
        assert!(CommutesClass::Keypath.allows_in_pure_region(reg, true, true));
    }

    // OverflowPolicy & 6-row PortKind table (`design/03-06 §6.9`).
    assert!(OverflowPolicy::Block.is_blocking());
    assert!(!OverflowPolicy::DropOldest.is_blocking());
    assert!(!OverflowPolicy::DropNewest.is_blocking());
    assert!(!OverflowPolicy::Full.is_blocking());
    assert_eq!(OverflowPolicy::Block.atom_name(), "block");
    assert_eq!(OverflowPolicy::DropOldest.atom_name(), "dropOldest");
    assert_eq!(OverflowPolicy::DropNewest.atom_name(), "dropNewest");
    assert_eq!(OverflowPolicy::Full.atom_name(), "full");

    assert_eq!(
        PortKind::PausableInput.default_overflow(),
        Some(OverflowPolicy::Block)
    );
    assert_eq!(
        PortKind::Listen.default_overflow(),
        Some(OverflowPolicy::Block)
    );
    assert_eq!(
        PortKind::Output.default_overflow(),
        Some(OverflowPolicy::Block)
    );
    assert_eq!(
        PortKind::Call.default_overflow(),
        Some(OverflowPolicy::Block)
    );
    assert_eq!(PortKind::NonPausingSource.default_overflow(), None);
    assert_eq!(PortKind::Signals.default_overflow(), None);

    assert!(PortKind::PausableInput.permits_overflow(OverflowPolicy::DropOldest));
    assert!(!PortKind::PausableInput.permits_overflow(OverflowPolicy::Full));
    assert!(PortKind::Listen.permits_overflow(OverflowPolicy::DropNewest));
    assert!(!PortKind::Listen.permits_overflow(OverflowPolicy::DropOldest));
    assert!(PortKind::Output.permits_overflow(OverflowPolicy::Full));
    assert!(PortKind::Call.permits_overflow(OverflowPolicy::Full));
    assert!(!PortKind::Call.permits_overflow(OverflowPolicy::DropNewest));
    assert!(PortKind::NonPausingSource.permits_overflow(OverflowPolicy::DropOldest));
    assert!(!PortKind::NonPausingSource.permits_overflow(OverflowPolicy::Block));
    assert!(!PortKind::Signals.permits_overflow(OverflowPolicy::Block));
    assert!(PortKind::NonPausingSource.permits_coalesce());
    assert!(!PortKind::Output.permits_coalesce());

    assert!(PortDirection::InStream.is_push_input());
    assert!(!PortDirection::Pull.is_push_input());
    assert!(PortDirection::OutStream.accepts_push());
    assert!(PortDirection::Store.accepts_push());
    assert!(!PortDirection::InStream.accepts_push());

    // PortAck semantics.
    assert!(PortAck::Ok.is_ok());
    assert!(!PortAck::Ok.is_failure());
    assert!(!PortAck::Ok.is_retryable());
    assert!(!PortAck::Ok.should_bubble_when_unread(FailureAction::Bubble));
    assert_eq!(PortAck::Ok.to_atom_word(), Word::atom(builtin_atom::OK));

    assert!(PortAck::Timeout.is_failure());
    assert!(PortAck::Timeout.is_retryable());
    assert!(PortAck::Timeout.should_bubble_when_unread(FailureAction::Bubble));
    assert!(!PortAck::Timeout.should_bubble_when_unread(FailureAction::AbortWave));
    assert_eq!(
        PortAck::Timeout.to_atom_word(),
        Word::atom(builtin_atom::TIMEOUT)
    );

    assert!(PortAck::Full.is_failure());
    assert!(!PortAck::Full.is_retryable());
    assert_eq!(PortAck::Full.to_atom_word(), Word::atom(builtin_atom::FULL));

    assert!(PortAck::IoError(IoReason::Busy).is_retryable());
    assert!(!PortAck::IoError(IoReason::Denied).is_retryable());
    assert_eq!(
        PortAck::IoError(IoReason::NotFound).to_atom_word(),
        Word::atom(builtin_atom::IO_ERROR)
    );

    // PortDescriptor validation & ack admission.
    let valid_out = PortDescriptor {
        name: "stdout",
        stream: StreamDescriptor {
            direction: PortDirection::OutStream,
            kind: PortKind::Output,
            bound: Some(64),
            overflow: Some(OverflowPolicy::Full),
            has_coalesce: false,
            has_timeout: true,
            nonblocking: true,
        },
        commit_strength: CommitStrength::Raw,
        commutes: CommutesClass::Keypath,
        failure_action: FailureAction::Bubble,
        is_log: false,
        concurrency: Some(4),
    };
    assert_eq!(valid_out.validate(), Ok(()));
    assert!(!valid_out.allows_retry_or_hedge());
    assert!(valid_out.admits_ack(PortAck::Ok));
    assert!(valid_out.admits_ack(PortAck::IoError(IoReason::NoSpace)));
    assert!(valid_out.admits_ack(PortAck::Timeout));
    assert!(valid_out.admits_ack(PortAck::Full));
    assert!(valid_out.allows_in_pure_region(PurityRegionTag::Fam, true));
    assert!(!valid_out.allows_in_pure_region(PurityRegionTag::Fold, true));

    // Error paths on StreamDescriptor & PortDescriptor.
    let mut bad = valid_out;
    bad.concurrency = Some(0);
    assert_eq!(bad.validate(), Err(PortDescriptorError::ZeroConcurrency));

    let mut bad = valid_out;
    bad.stream.bound = Some(0);
    assert_eq!(bad.validate(), Err(PortDescriptorError::ZeroBound));

    let mut bad = valid_out;
    bad.stream.has_coalesce = true;
    assert_eq!(
        bad.validate(),
        Err(PortDescriptorError::CoalesceOnNonPushPort)
    );

    let bad_call = StreamDescriptor {
        direction: PortDirection::Pull,
        kind: PortKind::Call,
        bound: None,
        overflow: Some(OverflowPolicy::DropOldest),
        has_coalesce: false,
        has_timeout: false,
        nonblocking: false,
    };
    assert_eq!(
        bad_call.validate(),
        Err(PortDescriptorError::DisallowedOverflowPolicy {
            kind: PortKind::Call,
            policy: OverflowPolicy::DropOldest,
        })
    );

    let bad_clock = StreamDescriptor {
        direction: PortDirection::InStream,
        kind: PortKind::NonPausingSource,
        bound: None,
        overflow: None,
        has_coalesce: false,
        has_timeout: false,
        nonblocking: true,
    };
    assert_eq!(
        bad_clock.validate(),
        Err(PortDescriptorError::MissingNonPausingPolicy {
            kind: PortKind::NonPausingSource,
        })
    );

    let good_clock = StreamDescriptor {
        has_coalesce: true,
        ..bad_clock
    };
    assert_eq!(good_clock.validate(), Ok(()));

    let bad_nb = StreamDescriptor {
        direction: PortDirection::OutStream,
        kind: PortKind::Output,
        bound: None,
        overflow: None, // defaults to Block!
        has_coalesce: false,
        has_timeout: false,
        nonblocking: true,
    };
    assert_eq!(
        bad_nb.validate(),
        Err(PortDescriptorError::BlockingInNonblockingPort)
    );
}

#[test]
fn resource_consume_contract_validates_and_never_allows_normal_drop_via_on_abort() {
    let txn = ResourceConsumeContract::new(
        "StoreTxn",
        vec!["commit".to_owned(), "rollback".to_owned()],
        "call commit(tx) or rollback(tx)",
        Some("rollback".to_owned()),
    )
    .expect("valid StoreTxn contract");
    assert!(txn.is_valid_consumer("commit"));
    assert!(txn.is_valid_consumer("rollback"));
    assert!(!txn.is_valid_consumer("drop"));
    assert_eq!(txn.abort_handler(), Some("rollback"));
    // CRITICAL: `onAbort(rollback)` NEVER satisfies normal drop!
    assert!(!txn.satisfies_normal_drop());

    let no_abort = ResourceConsumeContract::new(
        "GpuFence",
        vec!["wait".to_owned()],
        "call wait(fence)",
        None,
    )
    .expect("valid GpuFence contract");
    assert_eq!(no_abort.abort_handler(), None);
    assert!(!no_abort.satisfies_normal_drop());

    assert_eq!(
        ResourceConsumeContract::new("Bad", Vec::new(), "msg", None),
        Err(ResourceContractError::EmptyConsumers {
            type_name: "Bad".to_owned()
        })
    );
    assert_eq!(
        ResourceConsumeContract::new(
            "Dup",
            vec!["commit".to_owned(), "commit".to_owned()],
            "msg",
            None
        ),
        Err(ResourceContractError::DuplicateConsumer {
            type_name: "Dup".to_owned(),
            consumer: "commit".to_owned(),
        })
    );
    assert_eq!(
        ResourceConsumeContract::new("EmptyMsg", vec!["close".to_owned()], "   ", None),
        Err(ResourceContractError::EmptyElseMessage {
            type_name: "EmptyMsg".to_owned()
        })
    );
}
