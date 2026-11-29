//! Checked `MainLimits` duration/memory parsing, overflow regression, and
//! deterministic `LimitTracker` enforcement tests for `zed-rt` (`R1-03b`).

use zed_rt::{
    LimitError, LimitTracker, MainLimits, MemoryPortHost, PortCaps, RtContext, Word, builtin_atom,
};

#[test]
fn main_limits_checked_nanos_text_parsing_and_enforcement() {
    // Checked nanosecond conversions reject negative values and u64 overflows cleanly.
    assert_eq!(MainLimits::nanos_from_seconds_i64(0), Ok(0));
    assert_eq!(MainLimits::nanos_from_seconds_i64(5), Ok(5_000_000_000));
    assert_eq!(MainLimits::nanos_from_millis_i64(250), Ok(250_000_000));
    assert_eq!(MainLimits::nanos_from_micros_i64(75), Ok(75_000));
    assert_eq!(
        MainLimits::nanos_from_seconds_i64(-1),
        Err(LimitError::NegativeDuration(-1))
    );
    assert_eq!(
        MainLimits::nanos_from_millis_i64(i64::MIN),
        Err(LimitError::NegativeDuration(i64::MIN))
    );
    assert!(matches!(
        MainLimits::nanos_from_seconds_i64(i64::MAX),
        Err(LimitError::DurationOverflow { unit: "s", .. })
    ));
    assert!(matches!(
        MainLimits::nanos_from_millis_i64(i64::MAX),
        Err(LimitError::DurationOverflow { unit: "ms", .. })
    ));
    assert!(matches!(
        MainLimits::nanos_from_micros_i64(i64::MAX),
        Err(LimitError::DurationOverflow { unit: "us", .. })
    ));
    assert_eq!(
        LimitError::NegativeDuration(-1).to_atom(),
        Word::atom(builtin_atom::INVALID_LIMIT)
    );

    // Duration & memory text parsing across every supported unit plus errors.
    assert_eq!(MainLimits::nanos_from_text("42ns"), Ok(42));
    assert_eq!(MainLimits::nanos_from_text("10us"), Ok(10_000));
    assert_eq!(MainLimits::nanos_from_text("250 ms"), Ok(250_000_000));
    assert_eq!(MainLimits::nanos_from_text("3s"), Ok(3_000_000_000));
    assert_eq!(MainLimits::nanos_from_text("2m"), Ok(120_000_000_000));
    assert_eq!(MainLimits::nanos_from_text("1h"), Ok(3_600_000_000_000));
    assert!(matches!(
        MainLimits::nanos_from_text(""),
        Err(LimitError::InvalidDurationText(_))
    ));
    assert!(matches!(
        MainLimits::nanos_from_text("-5s"),
        Err(LimitError::InvalidDurationText(_))
    ));
    assert!(matches!(
        MainLimits::nanos_from_text("12d"),
        Err(LimitError::InvalidDurationText(_))
    ));
    assert!(matches!(
        MainLimits::nanos_from_text("99999999999999999999999ns"),
        Err(LimitError::DurationOverflow { unit: "ns", .. })
    ));
    assert!(matches!(
        MainLimits::nanos_from_text("20000000000s"),
        Err(LimitError::DurationOverflow { unit: "s", .. })
    ));

    assert_eq!(MainLimits::bytes_from_text("512B"), Ok(512));
    assert_eq!(MainLimits::bytes_from_text("4KB"), Ok(4_000));
    assert_eq!(MainLimits::bytes_from_text("4KiB"), Ok(4_096));
    assert_eq!(MainLimits::bytes_from_text("2MB"), Ok(2_000_000));
    assert_eq!(MainLimits::bytes_from_text("2MiB"), Ok(2 * 1024 * 1024));
    assert_eq!(MainLimits::bytes_from_text("1GB"), Ok(1_000_000_000));
    assert_eq!(MainLimits::bytes_from_text("1GiB"), Ok(1024 * 1024 * 1024));
    assert!(matches!(
        MainLimits::bytes_from_text("10TB"),
        Err(LimitError::InvalidMemoryText(_))
    ));
    assert!(matches!(
        MainLimits::bytes_from_text("abcB"),
        Err(LimitError::InvalidMemoryText(_))
    ));
    assert!(matches!(
        MainLimits::bytes_from_text("9999999999999999999999B"),
        Err(LimitError::MemoryOverflow(_))
    ));
    assert!(matches!(
        MainLimits::bytes_from_text("20000000000GiB"),
        Err(LimitError::MemoryOverflow(_))
    ));

    // Builder chaining + deterministic LimitTracker enforcement.
    let limits = MainLimits::unbounded()
        .with_wall_seconds_i64(1)
        .unwrap()
        .with_wall_millis_i64(500)
        .unwrap()
        .with_wall_text("1000ns")
        .unwrap()
        .with_steps(10)
        .with_heap_bytes(256)
        .with_stack_depth(4);
    assert_eq!(limits.max_wall_ns, Some(1_000));
    assert_eq!(limits.max_steps, Some(10));
    assert_eq!(limits.max_heap_bytes, Some(256));
    assert_eq!(limits.max_stack_depth, Some(4));
    assert!(MainLimits::unbounded().with_wall_seconds_i64(-2).is_err());
    assert!(MainLimits::unbounded().with_wall_millis_i64(-2).is_err());
    assert!(MainLimits::unbounded().with_wall_text("bad").is_err());

    let mut tracker = LimitTracker::new(limits);
    assert_eq!(tracker.limits(), limits);
    assert_eq!(tracker.tick(5, Some(10_000), 128, 2), Ok(()));
    assert_eq!(tracker.steps(), 5);
    assert_eq!(tracker.elapsed_ns(), 0);
    assert_eq!(
        tracker.tick(0, Some(11_001), 128, 2),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );
    assert_eq!(tracker.elapsed_ns(), 1_001);
    assert_eq!(
        tracker.tick(0, Some(10_500), 512, 2),
        Err(Word::atom(builtin_atom::OUT_OF_MEMORY))
    );
    assert_eq!(
        tracker.tick(0, Some(10_500), 128, 5),
        Err(Word::atom(builtin_atom::STACK_OVERFLOW))
    );
    assert_eq!(
        tracker.tick(6, Some(10_500), 128, 2),
        Err(Word::atom(builtin_atom::TIMEOUT))
    );

    // RtContext::with_main_limits + port wall-clock anchoring.
    let host = MemoryPortHost::new(PortCaps::deny_all()).with_clock(100, 5_000, 0);
    let mut ctx = RtContext::with_main_limits(limits).with_ports(Box::new(host));
    assert!(ctx.ports().is_some());
    assert!(format!("{ctx:?}").contains("has_ports: true"));
    assert_eq!(ctx.check_limits(3), Ok(()));
    let detached = ctx.take_ports().unwrap();
    assert_eq!(detached.monotonic_ns_unchecked(), 5_000);
    assert!(ctx.ports().is_none());
    let _ = detached.caps();
}
