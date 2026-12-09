//! Boundary cases for streaming offsets and runtime resource configuration.
#![forbid(unsafe_code)]

use std::time::Duration;
use zed_rt::{
    BoundedPortQueue, HeartbeatConfig, HeartbeatScheduler, OverflowPolicy, PolicyError,
    VarintDecoder,
};

#[test]
fn streaming_offsets_saturate_across_chunks() -> Result<(), Box<dyn std::error::Error>> {
    let mut decoder = VarintDecoder::with_base_offset(u64::MAX);
    let mut values = Vec::new();
    decoder.push_chunk(&[0x80], &mut values)?;
    decoder.push_chunk(&[1, 0], &mut values)?;
    assert_eq!(values, [(u64::MAX, 128), (u64::MAX, 0)]);
    Ok(())
}

#[test]
fn manual_clock_preserves_carry() -> Result<(), Box<dyn std::error::Error>> {
    let (_, clock) =
        HeartbeatScheduler::new_with_clock(HeartbeatConfig::manual(1, Duration::from_nanos(2)))?;
    assert_eq!(clock.advance_by(Duration::from_nanos(1)), 0);
    assert_eq!(clock.advance_by(Duration::from_nanos(u64::MAX)), 1 << 63);
    assert_eq!(clock.pulse_count(), 1 << 63);
    assert_eq!(clock.mock_elapsed(), Duration::from_nanos(u64::MAX));
    clock.pulse_n(u64::MAX);
    assert_eq!(clock.pending_credits(), u64::MAX);
    assert_eq!(clock.pulse_count(), u64::MAX);
    Ok(())
}

#[test]
fn unfolding_depth_is_bounded() {
    let mut config = HeartbeatConfig::with_workers(1);
    config.max_unfolding_depth = usize::MAX;
    assert!(config.validate().is_err());
    assert!(HeartbeatScheduler::new(config).is_err());
}

#[test]
fn deque_capacities_are_bounded() {
    let mut config = HeartbeatConfig::with_workers(1);
    config.max_deque_capacity = 1 << (usize::BITS - 2);
    assert!(config.validate().is_err());
    config.initial_deque_capacity = config.max_deque_capacity;
    assert!(HeartbeatScheduler::new(config).is_err());
}

#[test]
fn port_capacity_overflow_is_an_error() {
    type EmptyRing = BoundedPortQueue<std::convert::Infallible>;
    assert!(EmptyRing::new(EmptyRing::MAX_CAPACITY, OverflowPolicy::Full).is_ok());
    assert!(EmptyRing::new(EmptyRing::MAX_CAPACITY + 1, OverflowPolicy::Full).is_err());
    assert!(EmptyRing::new(isize::MAX as usize, OverflowPolicy::Full).is_err());
    assert!(BoundedPortQueue::<u64>::new(isize::MAX as usize, OverflowPolicy::Full).is_err());
    assert!(matches!(
        BoundedPortQueue::<u64>::new(usize::MAX, OverflowPolicy::Full),
        Err(PolicyError::InvalidConfig { .. })
    ));
}

#[test]
fn manual_clock_uses_the_full_duration_interval() -> Result<(), Box<dyn std::error::Error>> {
    let interval = Duration::from_nanos(u64::MAX) + Duration::from_nanos(1);
    let (_, clock) = HeartbeatScheduler::new_with_clock(HeartbeatConfig::manual(1, interval))?;
    assert_eq!(clock.advance_by(Duration::from_nanos(u64::MAX)), 0);
    assert_eq!(clock.advance_by(Duration::from_nanos(1)), 1);
    assert_eq!(clock.advance_by(interval * 2), 2);
    Ok(())
}
