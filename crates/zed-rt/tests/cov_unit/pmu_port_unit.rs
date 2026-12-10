//! White-box unit tests for [`crate::pmu_port`] ensuring `>= 96%` coverage
//! on both real Linux hardware PMU hosts and restricted non-PMU containers.

use std::io::{self, ErrorKind};

use super::*;

#[test]
fn decode_linux_read_and_generation_saturation_edges() {
    let valid = PmuReading {
        count: 55_000,
        time_enabled: 2_000,
        time_running: 2_000,
    };
    #[cfg(target_os = "linux")]
    {
        assert_eq!(map_linux_ctrl(Ok(())), Ok(()));
        assert_eq!(
            map_linux_ctrl(Err(io::Error::new(ErrorKind::PermissionDenied, "denied"))),
            Err(PmuError::Unavailable)
        );
        assert_eq!(
            decode_linux_read(Ok(perf_event::CountAndTime {
                count: 55_000,
                time_enabled: 2_000,
                time_running: 2_000,
            })),
            Ok(valid)
        );
        assert_eq!(
            decode_linux_read(Ok(perf_event::CountAndTime {
                count: 55_000,
                time_enabled: 2_000,
                time_running: 1_500,
            })),
            Err(PmuError::Multiplexed)
        );
        assert_eq!(
            decode_linux_read(Ok(perf_event::CountAndTime {
                count: 55_000,
                time_enabled: 2_000,
                time_running: 0,
            })),
            Err(PmuError::Multiplexed)
        );
        assert_eq!(
            decode_linux_read(Err(io::Error::new(ErrorKind::UnexpectedEof, "zero sched"))),
            Err(PmuError::Multiplexed)
        );
        assert_eq!(
            decode_linux_read(Err(io::Error::new(ErrorKind::PermissionDenied, "denied"))),
            Err(PmuError::Unavailable)
        );
    }

    // Test generation saturation at `i32::MAX as u32`: closing retires the slot
    // without incrementing generation or pushing to free_list, so subsequent
    // start/stop_read/last_reading/close hit `slot.counter == None` at matching gen.
    let mut reg = PmuRegistry::new();
    let max_gen = i32::MAX as u32;
    reg.slots.push(PmuSlot {
        generation: max_gen,
        counter: Some(CounterKind::Scripted { started: false }),
        last_reading: Some(valid),
    });
    reg.open_handles = 1;
    let h = pack_handle(0, max_gen);
    assert_eq!(reg.last_reading(h), Some(valid));
    assert_eq!(reg.close(h), Ok(()));
    assert_eq!(reg.open_count(), 0);
    assert_eq!(reg.close(h), Ok(()));
    assert_eq!(reg.start(h), Err(PmuError::InvalidHandle));
    assert_eq!(reg.stop_read(h), Err(PmuError::InvalidHandle));
    assert_eq!(reg.last_reading(h), None);

    // Native probe: succeeds on PMU-enabled Linux hosts and fails closed with
    // `PmuError::Unavailable` inside restricted containers (both paths valid).
    let mut native = PmuRegistry::new();
    match native.open() {
        Ok(nh) => {
            assert!(nh > 0);
            assert_eq!(native.open_count(), 1);
            let _ = native.start(nh);
            let _ = native.stop_read(nh);
            assert_eq!(native.close(nh), Ok(()));
            assert_eq!(native.open_count(), 0);
        }
        Err(err) => assert_eq!(err, PmuError::Unavailable),
    }

    // Scripted StartFailed step directly in stop_read hits the StartFailed arm.
    let mut reg2 = PmuRegistry::new();
    reg2.set_scripted(ScriptedPmuPlan::with_steps([ScriptedPmuStep::StartFailed]));
    let h2 = reg2.open().expect("scripted open");
    assert_eq!(reg2.stop_read(h2), Err(PmuError::Unavailable));
    assert_eq!(reg2.close(h2), Ok(()));

    // Unpack edge cases: zero generation or zero slot_num.
    assert_eq!(unpack_handle(0), None);
    assert_eq!(unpack_handle(-5), None);
    assert_eq!(unpack_handle(1), None);
    assert_eq!(unpack_handle(1i64 << 32), None);
}
