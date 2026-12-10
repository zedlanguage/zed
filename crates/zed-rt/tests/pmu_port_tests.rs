//! Unit and C-ABI tests for `crates/zed-rt/src/{pmu_port.rs,pmu_abi.rs}` (`R8-00/pmu-port`).

use std::error::Error;

use zed_rt::abi::{
    zed_rt_heap_alloc_bytes, zed_rt_heap_live_objects, zed_rt_pmu_close, zed_rt_pmu_open,
    zed_rt_pmu_start, zed_rt_pmu_stop_read,
};
use zed_rt::pmu_abi::pmu_error_atom;
use zed_rt::{
    MAX_OPEN_PMU_HANDLES, MemoryPortHost, PmuError, PmuReading, PortCaps, RtContext,
    ScriptedPmuPlan, ScriptedPmuStep, StdPortHost, Word, builtin_atom, map_linux_read_error,
    validate_pmu_reading,
};

type TestRes = Result<(), Box<dyn Error>>;

#[cfg(target_os = "linux")]
fn open_fd_count() -> Result<usize, Box<dyn Error>> {
    Ok(std::fs::read_dir("/proc/self/fd")?.count())
}

fn pmu_ctx() -> RtContext {
    let caps = PortCaps::deny_all().with_pmu(true);
    RtContext::default().with_ports(Box::new(StdPortHost::new(caps)))
}

#[test]
fn capability_denial_and_narrowing_fail_closed() {
    let deny = PortCaps::deny_all();
    assert!(!deny.pmu);
    assert!(deny.check_pmu().is_err());
    assert!(!PortCaps::stdio().pmu);

    let granted = PortCaps::deny_all().with_pmu(true);
    assert!(granted.pmu);
    assert!(granted.check_pmu().is_ok());
    assert!(!granted.intersect(&deny).pmu);
    assert!(granted.intersect(&granted).pmu);

    // No port host attached -> denied.
    let mut no_ports = RtContext::default();
    assert!(!no_ports.has_pmu_cap());
    assert_eq!(no_ports.pmu_open(), Err(PmuError::Unavailable));
    assert_eq!(no_ports.pmu_start(1), Err(PmuError::Unavailable));
    assert_eq!(no_ports.pmu_stop_read(1), Err(PmuError::Unavailable));
    assert_eq!(no_ports.pmu_close(1), Err(PmuError::Unavailable));

    // Port host attached with PortCaps::deny_all() -> denied on all 6 C-ABI hooks.
    let mut denied_ctx = RtContext::default().with_ports(Box::new(MemoryPortHost::new(deny)));
    let ctx_ptr = &raw mut denied_ctx;
    let unavail = Word::atom(builtin_atom::PMU_UNAVAILABLE);
    #[expect(
        unsafe_code,
        reason = "testing C-ABI PMU hooks on valid stack RtContext"
    )]
    // SAFETY: `ctx_ptr` points to a live exclusively owned `RtContext`.
    unsafe {
        assert_eq!(zed_rt_pmu_open(ctx_ptr), unavail);
        assert_eq!(zed_rt_pmu_start(ctx_ptr, Word::int(1)), unavail);
        assert_eq!(zed_rt_pmu_stop_read(ctx_ptr, Word::int(1)), unavail);
        assert_eq!(zed_rt_pmu_close(ctx_ptr, Word::int(1)), unavail);
        assert_eq!(zed_rt_heap_alloc_bytes(ctx_ptr), unavail);
        assert_eq!(zed_rt_heap_live_objects(ctx_ptr), unavail);
    }
}

#[test]
fn null_ctx_and_bad_word_tags_return_type_mismatch() {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let mut ctx = pmu_ctx();
    let ptr = &raw mut ctx;
    let null_mut: *mut RtContext = std::ptr::null_mut();
    let null_const: *const RtContext = std::ptr::null();
    #[expect(unsafe_code, reason = "testing C-ABI null and tag validation")]
    // SAFETY: Null pointers are explicitly handled; `ptr` is valid and live.
    unsafe {
        assert_eq!(zed_rt_pmu_open(null_mut), tm);
        assert_eq!(zed_rt_pmu_start(null_mut, Word::int(1)), tm);
        assert_eq!(zed_rt_pmu_stop_read(null_mut, Word::int(1)), tm);
        assert_eq!(zed_rt_pmu_close(null_mut, Word::int(1)), tm);
        assert_eq!(zed_rt_heap_alloc_bytes(null_const), tm);
        assert_eq!(zed_rt_heap_live_objects(null_const), tm);

        assert_eq!(zed_rt_pmu_start(ptr, Word::bool(true)), tm);
        assert_eq!(zed_rt_pmu_stop_read(ptr, Word::unit()), tm);
        assert_eq!(zed_rt_pmu_close(ptr, Word::f64(1.0)), tm);
    }
}

#[test]
fn validate_reading_and_scripted_multiplexing_and_errors() {
    let ok_r = PmuReading {
        count: 1234,
        time_enabled: 500,
        time_running: 500,
    };
    assert_eq!(validate_pmu_reading(ok_r), Ok(ok_r));
    assert_eq!(
        validate_pmu_reading(PmuReading {
            count: 100,
            time_enabled: 500,
            time_running: 0,
        }),
        Err(PmuError::Multiplexed)
    );
    assert_eq!(
        validate_pmu_reading(PmuReading {
            count: 100,
            time_enabled: 500,
            time_running: 499,
        }),
        Err(PmuError::Multiplexed)
    );
    assert_eq!(
        map_linux_read_error(std::io::ErrorKind::UnexpectedEof),
        PmuError::Multiplexed
    );
    assert_eq!(
        map_linux_read_error(std::io::ErrorKind::PermissionDenied),
        PmuError::Unavailable
    );
    assert_eq!(
        pmu_error_atom(PmuError::Unavailable),
        Word::atom(builtin_atom::PMU_UNAVAILABLE)
    );
    assert_eq!(
        pmu_error_atom(PmuError::InvalidHandle),
        Word::atom(builtin_atom::PMU_UNAVAILABLE)
    );
    assert_eq!(
        pmu_error_atom(PmuError::Multiplexed),
        Word::atom(builtin_atom::PMU_MULTIPLEXED)
    );

    // Scripted kernel open denial.
    let mut ctx = pmu_ctx();
    ctx.pmu.set_scripted(ScriptedPmuPlan::deny_all_opens());
    let ptr = &raw mut ctx;
    #[expect(unsafe_code, reason = "testing scripted PMU C-ABI paths")]
    // SAFETY: `ptr` points to a live stack-owned `RtContext`.
    unsafe {
        assert_eq!(
            zed_rt_pmu_open(ptr),
            Word::atom(builtin_atom::PMU_UNAVAILABLE)
        );
    }

    // Scripted sequence: valid, multiplexed (running < enabled), multiplexed (running == 0),
    // StartFailed, ReadFailed, overflow count, and exhausted queue.
    ctx.pmu.set_scripted(ScriptedPmuPlan::with_steps([
        ScriptedPmuStep::Reading(ok_r),
        ScriptedPmuStep::Reading(PmuReading {
            count: 999,
            time_enabled: 1000,
            time_running: 500,
        }),
        ScriptedPmuStep::Reading(PmuReading {
            count: 999,
            time_enabled: 1000,
            time_running: 0,
        }),
        ScriptedPmuStep::StartFailed,
        ScriptedPmuStep::ReadFailed,
        ScriptedPmuStep::Reading(PmuReading {
            count: u64::MAX,
            time_enabled: 10,
            time_running: 10,
        }),
    ]));

    let ptr = &raw mut ctx;
    #[expect(unsafe_code, reason = "testing scripted PMU C-ABI transitions")]
    // SAFETY: `ptr` points to a live stack-owned `RtContext`.
    unsafe {
        let h = zed_rt_pmu_open(ptr);
        let h_id = h.as_int().expect("expected handle");
        assert!(h_id > 0);
        assert_eq!(zed_rt_pmu_start(ptr, h), Word::unit());
        assert_eq!(zed_rt_pmu_stop_read(ptr, h), Word::int(1234));
        assert_eq!(ctx.pmu.last_reading(h_id), Some(ok_r));

        assert_eq!(zed_rt_pmu_start(&raw mut ctx, h), Word::unit());
        assert_eq!(
            zed_rt_pmu_stop_read(&raw mut ctx, h),
            Word::atom(builtin_atom::PMU_MULTIPLEXED)
        );

        assert_eq!(zed_rt_pmu_start(&raw mut ctx, h), Word::unit());
        assert_eq!(
            zed_rt_pmu_stop_read(&raw mut ctx, h),
            Word::atom(builtin_atom::PMU_MULTIPLEXED)
        );

        assert_eq!(
            zed_rt_pmu_start(&raw mut ctx, h),
            Word::atom(builtin_atom::PMU_UNAVAILABLE)
        );
        assert_eq!(
            zed_rt_pmu_stop_read(&raw mut ctx, h),
            Word::atom(builtin_atom::PMU_UNAVAILABLE)
        );
        assert_eq!(
            zed_rt_pmu_stop_read(&raw mut ctx, h),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        // Queue exhausted -> Unavailable.
        assert_eq!(
            zed_rt_pmu_stop_read(&raw mut ctx, h),
            Word::atom(builtin_atom::PMU_UNAVAILABLE)
        );
        assert_eq!(zed_rt_pmu_close(&raw mut ctx, h), Word::unit());
    }
    ctx.pmu.use_native();
    assert_eq!(ctx.pmu.open_count(), 0);
}

#[test]
fn invalid_handle_double_close_aba_and_capacity_limit() -> TestRes {
    let mut ctx = pmu_ctx();
    ctx.pmu
        .set_scripted(ScriptedPmuPlan::with_steps([ScriptedPmuStep::Reading(
            PmuReading {
                count: 77,
                time_enabled: 10,
                time_running: 10,
            },
        )]));

    // Invalid / never-opened handles fail closed.
    for bad in [0i64, -1, 1, 999_999, (1i64 << 32) | 50, (99i64 << 32) | 1] {
        assert_eq!(ctx.pmu_start(bad), Err(PmuError::InvalidHandle));
        assert_eq!(ctx.pmu_stop_read(bad), Err(PmuError::InvalidHandle));
        assert_eq!(ctx.pmu_close(bad), Err(PmuError::InvalidHandle));
        assert_eq!(ctx.pmu.last_reading(bad), None);
    }

    // Open h1, close h1 twice (idempotent!), verify start/stop on closed h1 rejected.
    let h1 = ctx.pmu_open()?;
    assert_eq!(ctx.pmu.open_count(), 1);
    assert_eq!(ctx.pmu_close(h1), Ok(()));
    assert_eq!(ctx.pmu.open_count(), 0);
    assert_eq!(ctx.pmu_close(h1), Ok(()));
    assert_eq!(ctx.pmu_start(h1), Err(PmuError::InvalidHandle));
    assert_eq!(ctx.pmu_stop_read(h1), Err(PmuError::InvalidHandle));
    assert_eq!(ctx.pmu.last_reading(h1), None);

    // Future generation on existing slot fails closed.
    let future_gen = h1 + (10i64 << 32);
    assert_eq!(ctx.pmu_close(future_gen), Err(PmuError::InvalidHandle));

    // ABA check: open h2 (reuses slot 0 with gen 2), stale close(h1) must NOT close h2!
    let h2 = ctx.pmu_open()?;
    assert_ne!(h1, h2);
    assert_eq!(ctx.pmu_close(h1), Ok(()));
    assert_eq!(ctx.pmu.open_count(), 1);
    ctx.pmu_start(h2)?;
    assert_eq!(ctx.pmu_stop_read(h2)?.count, 77);
    ctx.pmu_close(h2)?;

    // Capacity bound: MAX_OPEN_PMU_HANDLES open handles succeed; next fails closed.
    let mut handles = Vec::with_capacity(MAX_OPEN_PMU_HANDLES);
    for _ in 0..MAX_OPEN_PMU_HANDLES {
        handles.push(ctx.pmu_open()?);
    }
    assert_eq!(ctx.pmu.open_count(), MAX_OPEN_PMU_HANDLES);
    assert_eq!(ctx.pmu_open(), Err(PmuError::Unavailable));
    let first = handles.remove(0);
    ctx.pmu_close(first)?;
    let reused = ctx.pmu_open()?;
    handles.push(reused);
    for h in handles {
        ctx.pmu_close(h)?;
    }
    assert_eq!(ctx.pmu.open_count(), 0);
    assert!(format!("{ctx:?}").contains("PmuRegistry"));
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
fn real_linux_hardware_pmu_heap_bytes_and_zero_fd_leaks() -> TestRes {
    let fds_before = open_fd_count()?;
    {
        let mut ctx = pmu_ctx();
        let ptr = &raw mut ctx;
        #[expect(unsafe_code, reason = "exercising real Linux PMU & heap C-ABI hooks")]
        // SAFETY: `ptr` points to a live stack-owned `RtContext`.
        unsafe {
            let h = zed_rt_pmu_open(ptr);
            assert!(h.as_int().is_some_and(|v| v > 0), "open failed: {h:?}");
            let b0 = zed_rt_heap_alloc_bytes(ptr)
                .as_int()
                .ok_or("expected int bytes")?;
            let l0 = zed_rt_heap_live_objects(ptr)
                .as_int()
                .ok_or("expected int live")?;
            assert_eq!(l0, 0);

            // ExpectZero scalar workload.
            assert_eq!(zed_rt_pmu_start(ptr, h), Word::unit());
            let mut acc = 0u64;
            for i in 0..20_000u64 {
                acc = acc.wrapping_add(std::hint::black_box(i.wrapping_mul(3)));
            }
            let _ = std::hint::black_box(acc);
            let ins1 = zed_rt_pmu_stop_read(ptr, h)
                .as_int()
                .ok_or("expected int instructions")?;
            let b1 = zed_rt_heap_alloc_bytes(ptr)
                .as_int()
                .ok_or("expected int bytes")?;
            assert!(
                ins1 > 10_000,
                "expected real retired instructions, got {ins1}"
            );
            assert_eq!(b1 - b0, 0, "pure loop must allocate 0 RtHeap bytes");

            // MustAllocate RtHeap workload + leak check.
            assert_eq!(zed_rt_pmu_start(ptr, h), Word::unit());
            let s = ctx.heap.alloc_rope_str("hello hardware pmu telemetry")?;
            let ins2 = zed_rt_pmu_stop_read(&raw mut ctx, h)
                .as_int()
                .ok_or("expected int instructions")?;
            let b2 = zed_rt_heap_alloc_bytes(&raw const ctx)
                .as_int()
                .ok_or("expected int bytes")?;
            let live_mid = zed_rt_heap_live_objects(&raw const ctx)
                .as_int()
                .ok_or("expected int live")?;
            assert!(ins2 > 0);
            assert!(
                b2 > b1,
                "expected positive RtHeap alloc delta: {b1} -> {b2}"
            );
            assert_eq!(live_mid, 1);
            ctx.heap.dec_rc(s)?;
            let live_end = zed_rt_heap_live_objects(&raw const ctx)
                .as_int()
                .ok_or("expected int live")?;
            assert_eq!(live_end, 0);

            // Idempotent close.
            assert_eq!(zed_rt_pmu_close(&raw mut ctx, h), Word::unit());
            assert_eq!(zed_rt_pmu_close(&raw mut ctx, h), Word::unit());

            // Open another handle and leave it for Drop cleanup -> zero FD leaks!
            let h_drop = zed_rt_pmu_open(&raw mut ctx);
            assert!(h_drop.as_int().is_some_and(|v| v > 0));
        }
    }
    let fds_after = open_fd_count()?;
    assert_eq!(
        fds_before, fds_after,
        "PMU handles leaked kernel file descriptors ({fds_before} -> {fds_after})"
    );
    Ok(())
}
