//! Coverage integration tests for `abi_ports_ext.rs` covering all Phase-2 port
//! C-ABI entrypoints (`stdin_read_bytes`, `file_exists`, `file_list`, `log_write`,
//! `proc_run`), arg decoding, budget/OOM rollbacks, and zero Perceus leaks.

use zed_rt::abi_ports_ext::{
    zed_rt_port_file_exists, zed_rt_port_file_list, zed_rt_port_log_write, zed_rt_port_proc_run,
    zed_rt_port_stdin_read_bytes,
};
use zed_rt::abi_ports_net::{zed_rt_port_net_local_addr, zed_rt_port_net_tcp_listen};
use zed_rt::port_mock::{FaultTarget, MockFault};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_proc::{ProcGrant, ProcStatus, RunOutput};
use zed_rt::port_types::IoReason;
use zed_rt::{MockPortHost, PortCaps, PortError, RtContext, Word, builtin_atom};

fn full_caps() -> Result<PortCaps, PortError> {
    let ng = NetGrant::loopback_v4(PortRange::new(0, 65535)?);
    Ok(PortCaps::stdio()
        .with_clock(true)
        .with_log(true)
        .allow_read("dir")?
        .allow_write("dir")?
        .allow_net_listen(ng.clone())
        .allow_net_connect(ng)
        .allow_proc_spawn(ProcGrant::new("/bin/sim")?))
}

#[test]
#[expect(unsafe_code, reason = "exercising abi_ports_ext C-ABI entrypoints")]
fn abi_ports_ext_full_edge_and_oom_matrix() {
    let caps = full_caps().expect("caps");
    let mut mock = MockPortHost::new(caps)
        .with_stdin("abcdef")
        .with_file("dir/f1.txt", b"1")
        .expect("f1")
        .with_file("dir/f2.txt", b"2")
        .expect("f2");
    mock.proc_mut().script_run(
        "/bin/sim",
        vec!["a".to_owned()],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: b"hello".to_vec(),
            stderr: b"warn".to_vec(),
        },
    );
    mock.proc_mut().script_run(
        "/bin/sim",
        vec![],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: vec![0xFF],
            stderr: vec![],
        },
    );
    mock.proc_mut().script_run(
        "/bin/sim",
        vec![],
        RunOutput {
            status: ProcStatus::Ok,
            stdout: b"ok".to_vec(),
            stderr: vec![0xFF],
        },
    );
    mock.faults_mut()
        .push_fault(FaultTarget::Stdin, MockFault::Io(IoReason::Lost));

    let mut ctx = RtContext::new(64).with_ports(Box::new(mock));
    let cp = &raw mut ctx;
    let null_p: *mut RtContext = std::ptr::null_mut();
    let dir_w = ctx.heap.alloc_rope_str("dir").expect("dir");
    let f1_w = ctx.heap.alloc_rope_str("dir/f1.txt").expect("f1");
    let msg_w = ctx.heap.alloc_rope_str("log-line").expect("msg");
    let exe_w = ctx.heap.alloc_rope_str("/bin/sim").expect("exe");
    let arg_a = ctx.heap.alloc_rope_str("a").expect("a");
    let addr_w = ctx.heap.alloc_rope_str("127.0.0.1:0").expect("addr");

    // SAFETY: All non-null pointers and heap words are live on `ctx.heap`.
    unsafe {
        let args_ok = ctx.heap.alloc_pvec(&[arg_a]).expect("args ok");
        let args_empty = ctx.heap.alloc_pvec(&[]).expect("args empty");
        let args_bad = ctx.heap.alloc_pvec(&[Word::int(5)]).expect("args bad");

        assert_eq!(
            zed_rt_port_stdin_read_bytes(null_p, Word::int(4)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_file_exists(null_p, f1_w),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_file_list(null_p, dir_w),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_log_write(null_p, msg_w),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_proc_run(null_p, exe_w, args_empty),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        assert_eq!(
            zed_rt_port_stdin_read_bytes(cp, Word::bool(true)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_stdin_read_bytes(cp, Word::int(-1)),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_stdin_read_bytes(cp, Word::int(65 * 1024 * 1024)),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            zed_rt_port_stdin_read_bytes(cp, Word::int(4)),
            Word::atom(builtin_atom::IO_ERROR)
        );
        let b_w = zed_rt_port_stdin_read_bytes(cp, Word::int(4));
        assert!(b_w.is_small_bytes() || b_w.is_heap_ptr());
        ctx.heap.dec_rc(b_w).expect("dec b");

        assert_eq!(
            zed_rt_port_file_exists(cp, Word::int(1)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_rt_port_file_exists(cp, f1_w), Word::bool(true));
        let outside_w = ctx.heap.alloc_rope_str("outside/f.txt").expect("out");
        assert_eq!(
            zed_rt_port_file_exists(cp, outside_w),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );
        ctx.heap.dec_rc(outside_w).expect("dec out");
        assert_eq!(
            zed_rt_port_file_list(cp, Word::int(1)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let ls_w = zed_rt_port_file_list(cp, dir_w);
        assert!(!ls_w.is_scalar());
        ctx.heap.dec_rc(ls_w).expect("dec ls");
        assert_eq!(
            zed_rt_port_log_write(cp, Word::int(1)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_log_write(cp, msg_w),
            Word::atom(builtin_atom::OK)
        );

        assert_eq!(
            zed_rt_port_proc_run(cp, Word::int(1), args_empty),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_proc_run(cp, exe_w, Word::int(1)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_proc_run(cp, exe_w, args_bad),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        let p_ok = zed_rt_port_proc_run(cp, exe_w, args_ok);
        assert!(!p_ok.is_scalar());
        ctx.heap.dec_rc(p_ok).expect("dec p_ok");
        assert_eq!(
            zed_rt_port_proc_run(cp, exe_w, args_empty),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        assert_eq!(
            zed_rt_port_proc_run(cp, exe_w, args_empty),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        assert_eq!(
            zed_rt_port_proc_run(cp, exe_w, args_empty),
            Word::atom(builtin_atom::NOT_FOUND)
        );

        let l_w = zed_rt_port_net_tcp_listen(cp, addr_w);
        let la_w = zed_rt_port_net_local_addr(cp, l_w);
        assert!(!la_w.is_scalar());
        ctx.heap.dec_rc(la_w).expect("dec la");

        for w in [
            dir_w, f1_w, msg_w, exe_w, arg_a, addr_w, args_ok, args_empty, args_bad,
        ] {
            ctx.heap.dec_rc(w).expect("dec");
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Denied capability paths on all 5 C-ABI entrypoints.
    let mut dctx = RtContext::new(64).with_ports(Box::new(MockPortHost::new(PortCaps::deny_all())));
    let dp = &raw mut dctx;
    let d_s = dctx.heap.alloc_rope_str("dir").expect("ds");
    // SAFETY: `dp` and `d_s` belong to `dctx`.
    unsafe {
        let d_ar = dctx.heap.alloc_pvec(&[]).expect("dar");
        assert_eq!(
            zed_rt_port_stdin_read_bytes(dp, Word::int(4)),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );
        assert_eq!(
            zed_rt_port_file_exists(dp, d_s),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );
        assert_eq!(
            zed_rt_port_file_list(dp, d_s),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );
        assert_eq!(
            zed_rt_port_log_write(dp, d_s),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );
        assert_eq!(
            zed_rt_port_proc_run(dp, d_s, d_ar),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );
        dctx.heap.dec_rc(d_ar).expect("dec dar");
        dctx.heap.dec_rc(d_s).expect("dec ds");
    }
    assert_eq!(dctx.heap.live_objects(), 0);

    // Budget OOM sweeps across stdin_read_bytes (including req <= rem < RcHeader+req),
    // file_list, proc_run, and net_local_addr (`alloc_str_or_err` Err branch).
    for budget in [20u64, 48, 80, 120, 180, 240, 320, 420] {
        let mut m2 = MockPortHost::new(full_caps().expect("caps"))
            .with_stdin("0123456789")
            .with_file("dir/alpha_file.txt", b"1")
            .expect("a")
            .with_file("dir/beta_file.txt", b"2")
            .expect("b")
            .with_file("dir/gamma_file.txt", b"3")
            .expect("g");
        m2.proc_mut().script_run(
            "/bin/sim",
            vec![],
            RunOutput {
                status: ProcStatus::Ok,
                stdout: b"stdout_payload_bytes".to_vec(),
                stderr: b"stderr_payload_bytes".to_vec(),
            },
        );
        let mut tctx = RtContext::with_limits(64, budget).with_ports(Box::new(m2));
        // SAFETY: All allocations belong to `tctx.heap`.
        unsafe {
            let _ = zed_rt_port_stdin_read_bytes(&raw mut tctx, Word::int(1000));
            let s_res = zed_rt_port_stdin_read_bytes(&raw mut tctx, Word::int(10));
            if !s_res.is_scalar() {
                let _ = tctx.heap.dec_rc(s_res);
            }
            if let Ok(d) = tctx.heap.alloc_rope_str("dir") {
                let r = zed_rt_port_file_list(&raw mut tctx, d);
                if !r.is_scalar() {
                    let _ = tctx.heap.dec_rc(r);
                }
                let _ = tctx.heap.dec_rc(d);
            }
            if let Ok(ex) = tctx.heap.alloc_rope_str("/bin/sim") {
                if let Ok(ar) = tctx.heap.alloc_pvec(&[]) {
                    let r = zed_rt_port_proc_run(&raw mut tctx, ex, ar);
                    if !r.is_scalar() {
                        let _ = tctx.heap.dec_rc(r);
                    }
                    let _ = tctx.heap.dec_rc(ar);
                }
                let _ = tctx.heap.dec_rc(ex);
            }
            if let Ok(ad) = tctx.heap.alloc_rope_str("127.0.0.1:0") {
                let lh = zed_rt_port_net_tcp_listen(&raw mut tctx, ad);
                let la = zed_rt_port_net_local_addr(&raw mut tctx, lh);
                if !la.is_scalar() {
                    let _ = tctx.heap.dec_rc(la);
                }
                let _ = tctx.heap.dec_rc(ad);
            }
        }
        assert_eq!(tctx.heap.live_objects(), 0);
    }
}
