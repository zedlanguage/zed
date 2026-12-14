//! Dedicated audit regression tests and negative controls for `zed-rt`
//! (`R9` audit hardening: C-ABI slice alignment/overflow guards, deterministic
//! `InterruptState` hook order & `O(log N)` disarm, `PortCaps` hierarchical
//! path & `ProcGrant` intersection equivalence, typed `RtContext` extension
//! slots, and deterministic `FfiRuntimeState` `BTreeMap` teardown).

use std::collections::BTreeSet;
use std::error::Error;
use std::ptr;
use std::sync::{Arc, Mutex};

use zed_rt::abi_gen_wave::{
    zed_rt_wavefront_grid_2d_run, zed_rt_wavefront_hyperplane_run, zed_rt_wavefront_stencil_1d_run,
};
use zed_rt::cancel_group::CancelToken;
use zed_rt::cancel_group_abi::ParBoolLaneFn;
use zed_rt::ffi_runtime::{
    FfiRuntimeState, dispatch_ffi_isolate_batch, dispatch_ffi_isolate_payload,
};
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_proc::ProcGrant;
use zed_rt::{
    PortCaps, RtContext, RtDagScheduleDesc, Word, builtin_atom, zed_rt_dag_schedule_run,
    zed_rt_par_fork_all,
};

type TestRes = Result<(), Box<dyn Error>>;

#[expect(
    unsafe_code,
    reason = "C-ABI dummy wavefront callback for negative-control validation tests"
)]
unsafe extern "C" fn dummy_wave_cb(
    _coords_ptr: *const usize,
    _dims: usize,
    _flat_idx: usize,
    _grid_ptr: *const i64,
    _env_ptr: *const u8,
    _fail_atom_out: *mut i64,
) -> i64 {
    0
}

#[expect(
    unsafe_code,
    reason = "C-ABI dummy ParFork lane callback for negative-control validation tests"
)]
unsafe extern "C" fn dummy_lane_fn(
    _ctx: *mut RtContext,
    _env_ptr: *const Word,
    _cancel_ptr: *const u8,
) -> Word {
    Word::int(1)
}

#[test]
fn cabi_slice_from_raw_mut_guards_reject_overflow_misaligned_and_halo_overflow() {
    let dims = [2usize];
    let normal = [1i64];
    let deps = [1i32];
    let deps2d = [1i32, 0i32];
    let weights = [1i64, 2, 1];
    let mut grid = [0i64; 4];
    let unaligned_i64 = (&raw mut grid[0])
        .cast::<u8>()
        .wrapping_add(1)
        .cast::<i64>();

    #[expect(
        unsafe_code,
        reason = "testing fail-closed C-ABI validation on misaligned and overflowing lengths"
    )]
    // SAFETY: Passing intentionally invalid pointers/lengths to verify fail-closed rejection
    // before any slice creation or dereference occurs.
    unsafe {
        // Hyperplane: byte-span overflow and misaligned grid pointer both fail closed (`-2`).
        assert_eq!(
            zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                1,
                normal.as_ptr(),
                deps.as_ptr(),
                1,
                grid.as_mut_ptr(),
                usize::MAX,
                1,
                dummy_wave_cb,
                ptr::null(),
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_hyperplane_run(
                dims.as_ptr(),
                1,
                normal.as_ptr(),
                deps.as_ptr(),
                1,
                unaligned_i64,
                2,
                1,
                dummy_wave_cb,
                ptr::null(),
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -2
        );

        // 2D grid: byte-span overflow and misaligned grid pointer both fail closed (`-2`).
        assert_eq!(
            zed_rt_wavefront_grid_2d_run(
                2,
                2,
                deps2d.as_ptr(),
                1,
                1,
                1,
                grid.as_mut_ptr(),
                usize::MAX,
                1,
                dummy_wave_cb,
                ptr::null(),
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_grid_2d_run(
                2,
                2,
                deps2d.as_ptr(),
                1,
                1,
                1,
                unaligned_i64,
                4,
                1,
                dummy_wave_cb,
                ptr::null(),
                ptr::null_mut(),
                ptr::null_mut(),
            ),
            -2
        );

        // 1D stencil: halo > i32::MAX fails closed instead of silently clamping to 1,
        // and byte-span overflow / misaligned buffer fail closed (`-2`).
        let halo_overflow = (i32::MAX as usize) + 1;
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(
                4,
                1,
                weights.as_ptr(),
                4,
                halo_overflow,
                1,
                grid.as_mut_ptr(),
                1,
            ),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(
                4,
                1,
                weights.as_ptr(),
                4,
                1,
                halo_overflow,
                grid.as_mut_ptr(),
                1,
            ),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(
                usize::MAX,
                1,
                weights.as_ptr(),
                4,
                1,
                1,
                grid.as_mut_ptr(),
                1,
            ),
            -2
        );
        assert_eq!(
            zed_rt_wavefront_stencil_1d_run(4, 1, weights.as_ptr(), 4, 1, 1, unaligned_i64, 1),
            -2
        );

        // ParFork & DagSchedule: misaligned output slice, byte-overflow length, and
        // misaligned descriptor pointer fail closed with `TYPE_MISMATCH`.
        let mut ctx = RtContext::new(32);
        let lanes: [ParBoolLaneFn; 2] = [dummy_lane_fn, dummy_lane_fn];
        let mut out_words = [Word::unit(); 2];
        let unaligned_word = (&raw mut out_words[0])
            .cast::<u8>()
            .wrapping_add(1)
            .cast::<Word>();
        assert_eq!(
            zed_rt_par_fork_all(
                &raw mut ctx,
                lanes.as_ptr(),
                usize::MAX,
                ptr::null(),
                0,
                out_words.as_mut_ptr(),
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_par_fork_all(
                &raw mut ctx,
                lanes.as_ptr(),
                2,
                ptr::null(),
                0,
                unaligned_word,
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let raw_desc = [0u8; std::mem::size_of::<RtDagScheduleDesc>() + 8];
        let unaligned_desc = raw_desc
            .as_ptr()
            .wrapping_add(1)
            .cast::<RtDagScheduleDesc>();
        assert_eq!(
            zed_rt_dag_schedule_run(
                &raw mut ctx,
                unaligned_desc,
                ptr::null(),
                0,
                out_words.as_mut_ptr(),
                1,
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_dag_schedule_run(&raw mut ctx, ptr::null(), ptr::null(), 0, unaligned_word, 1,),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_dag_schedule_run(
                &raw mut ctx,
                ptr::null(),
                ptr::null(),
                0,
                out_words.as_mut_ptr(),
                usize::MAX,
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

#[test]
fn interrupt_hooks_preserve_exact_registration_order_after_middle_disarms() {
    let tok = CancelToken::new();
    let order = Arc::new(Mutex::new(Vec::new()));
    let mut regs = Vec::new();
    for i in 0..64usize {
        let log = Arc::clone(&order);
        regs.push(tok.on_interrupt(move || {
            log.lock().expect("lock").push(i);
        }));
    }
    // Disarm all even hooks in FIFO order — previously `swap_remove` scrambled odd hook order.
    for i in (0..64usize).step_by(2) {
        assert!(regs[i].disarm());
        assert!(!regs[i].disarm());
    }
    tok.cancel();
    let fired = order.lock().expect("lock").clone();
    let expected: Vec<usize> = (1..64usize).step_by(2).collect();
    assert_eq!(fired, expected);
    for (i, reg) in regs.iter_mut().enumerate() {
        assert_eq!(reg.was_invoked(), i % 2 == 1);
        assert!(!reg.disarm());
    }
}

#[test]
fn port_caps_path_and_proc_intersection_match_exact_semantics() -> TestRes {
    // Hierarchical absolute, relative, sibling-prefix, and root grants.
    let a = PortCaps::deny_all()
        .allow_read("/app")?
        .allow_read("/data/logs")?
        .allow_read("rel/sub")?
        .allow_proc_spawn(
            ProcGrant::new("/usr/bin/echo")?
                .allow_env("A")?
                .allow_env("B")?,
        )
        .allow_proc_spawn(ProcGrant::new("/usr/bin/echo")?.allow_env("C")?)
        .allow_proc_spawn(ProcGrant::new("/usr/bin/only_a")?);
    let b = PortCaps::deny_all()
        .allow_read("/app/sub/file.txt")?
        .allow_read("/apple")?
        .allow_read("/data")?
        .allow_read(".")?
        .allow_proc_spawn(
            ProcGrant::new("/usr/bin/echo")?
                .allow_env("B")?
                .allow_env("C")?,
        )
        .allow_proc_spawn(ProcGrant::new("/usr/bin/only_b")?);

    let narrow = a.intersect(&b);
    let expected_reads: BTreeSet<String> = ["/app/sub/file.txt", "/data/logs", "rel/sub"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    assert_eq!(narrow.read_paths, expected_reads);
    assert!(narrow.check_read_path("/app/sub/file.txt").is_ok());
    assert!(narrow.check_read_path("/apple").is_err());
    assert!(narrow.check_read_path("/app").is_err());
    assert!(narrow.check_read_path("rel/sub/child").is_ok());

    let root_caps = PortCaps::deny_all().allow_read("/")?;
    assert_eq!(
        root_caps.intersect(&b).read_paths,
        ["/app/sub/file.txt", "/apple", "/data"]
            .into_iter()
            .map(str::to_owned)
            .collect()
    );

    // Empty-string path grant fails closed and never grants root (`/`) access.
    let mut empty_grant = PortCaps::deny_all();
    empty_grant.read_paths.insert(String::new());
    assert!(empty_grant.check_read_path("/any/path").is_err());
    assert!(empty_grant.check_read_path("/").is_err());
    assert!(empty_grant.check_read_path("").is_err());
    assert!(empty_grant.check_read_path("rel/file.txt").is_err());

    let mut root_grant = PortCaps::deny_all();
    root_grant.read_paths.insert("/".to_owned());
    assert!(root_grant.check_read_path("/etc/passwd").is_ok());
    assert!(root_grant.check_read_path("rel/file.txt").is_err());

    let pmu_caps = PortCaps::deny_all().with_pmu(true);
    assert!(pmu_caps.check_pmu().is_ok());
    assert!(PortCaps::deny_all().check_pmu().is_err());

    let ga = ProcGrant::new("/bin/a")?;
    let gb = ProcGrant::new("/bin/b")?;
    let ca = PortCaps::deny_all().allow_proc_spawn(ga);
    let cb = PortCaps::deny_all().allow_proc_spawn(gb);
    assert!(ca.intersect(&cb).proc_spawn.is_empty());

    // ProcGrant intersection merges equal-executable runs without dropping multi-grant envs.
    let mut expected_procs = BTreeSet::new();
    expected_procs.insert(ProcGrant::new("/usr/bin/echo")?.allow_env("B")?);
    expected_procs.insert(ProcGrant::new("/usr/bin/echo")?.allow_env("C")?);
    assert_eq!(narrow.proc_spawn, expected_procs);
    Ok(())
}

#[test]
fn port_caps_narrow_builders_checks_and_short_circuits() -> TestRes {
    let t = PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .with_pmu(true)
        .with_signal(true);
    let f = PortCaps::deny_all();
    assert!(t.check_log().is_ok() && t.check_pmu().is_ok() && t.check_signal().is_ok());
    assert!(f.check_log().is_err() && f.check_pmu().is_err() && f.check_signal().is_err());
    assert!(t.intersect(&t).signal && !t.intersect(&f).signal && !f.intersect(&t).signal);

    let mut raw_e = PortCaps::deny_all();
    raw_e.read_paths.insert(String::new());
    assert!(raw_e.intersect(&raw_e).read_paths.is_empty());
    assert!(
        PortCaps::deny_all()
            .allow_read("/a")?
            .check_read_path("/x/y")
            .is_err()
    );
    assert!(
        PortCaps::deny_all()
            .allow_read("a")?
            .check_read_path("x/y")
            .is_err()
    );

    assert!(PortCaps::deny_all().allow_env("").is_err());
    let g_lo = NetGrant::loopback_v4(PortRange::single(8080));
    let g_h = NetGrant::new(
        HostPattern::exact_host("api.zed.dev")?,
        PortRange::single(443),
    );
    let c = PortCaps::deny_all()
        .allow_env("OK_ENV")?
        .allow_net_connect(g_lo.clone())
        .allow_net_connect(g_h)
        .allow_net_listen(g_lo)
        .allow_proc_spawn(ProcGrant::new("/bin/sh")?.allow_env("OK_ENV")?);
    assert!(
        c.check_env("OK_ENV").is_ok() && c.check_env("NO").is_err() && c.check_env("").is_err()
    );
    let a_ok: std::net::SocketAddr = "127.0.0.1:8080".parse()?;
    let a_no: std::net::SocketAddr = "127.0.0.1:9090".parse()?;
    assert!(c.check_net_connect(a_ok).is_ok() && c.check_net_connect(a_no).is_err());
    assert!(c.check_net_connect_host("api.zed.dev", 443).is_ok());
    assert!(c.check_net_connect_host("api.zed.dev", 80).is_err());
    assert!(c.check_net_listen(a_ok).is_ok() && c.check_net_listen(a_no).is_err());
    let nc = c.intersect(&c);
    assert!(nc.check_proc_spawn("/bin/sh", &["OK_ENV"]).is_ok());
    assert!(nc.check_proc_spawn("/bin/sh", &["NO"]).is_err());
    assert!(nc.check_proc_spawn("/bin/sh", &["BAD=1"]).is_err());
    assert!(nc.check_proc_spawn("/bin/other", &[]).is_err());
    assert!(nc.check_proc_spawn("/", &[]).is_err() && nc.check_proc_spawn("", &[]).is_err());
    Ok(())
}

#[test]
fn rt_context_typed_extension_slots_and_ffi_runtime_btreemap_paths() {
    let mut ctx = RtContext::new(32);
    assert!(ctx.ffi().is_none());
    let _ = ctx.stores_mut();
    let _ = ctx.policies_mut();
    assert_eq!(ctx.ffi_mut().live_handle_count(), 0);
    assert_eq!(ctx.ffi().map(FfiRuntimeState::live_handle_count), Some(0));

    // Exercise deterministic BTreeMap isolate payload dispatch error branches.
    let r1 = dispatch_ffi_isolate_payload(&[1, 2]);
    let r2 = dispatch_ffi_isolate_batch(&[&[10, 0, 0, 0], &[0, 0, 0, 0]]);
    assert!(matches!(
        r1,
        zed_rt::ffi_isolate::WorkerDispatchResult::Fault(_)
    ));
    assert_eq!(r2.len(), 2);

    // Multi-chunk rope carry chain balances cleanly with zero RC leaks.
    #[expect(
        unsafe_code,
        reason = "testing multi-chunk rope carry-chain balance with raw RtHeap words"
    )]
    // SAFETY: All rope words are freshly allocated on `ctx.heap` and released below.
    unsafe {
        let chunk = ctx.heap.alloc_rope_str(&"x".repeat(600)).expect("rope");
        let mut acc = ctx.heap.alloc_rope_str(&"y".repeat(600)).expect("rope");
        for _ in 0..8 {
            let next = ctx.heap.rope_concat(acc, chunk).expect("concat");
            ctx.heap.dec_rc(acc).expect("dec");
            acc = next;
        }
        assert_eq!(ctx.heap.rope_byte_len(acc).expect("len"), 5400);
        ctx.heap.dec_rc(acc).expect("dec");
        ctx.heap.dec_rc(chunk).expect("dec");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
