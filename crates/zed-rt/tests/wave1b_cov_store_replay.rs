//! Coverage integration tests for `abi_ports_store.rs`, `replay_ext.rs`, and
//! `replay_ext_rec.rs` covering all transactional store C-ABI functions,
//! limit/OOM/overflow guards, and `ZEDRLOG3` recording & replay divergence edges.

use zed_rt::abi_ports_store::{
    zed_rt_port_store_begin, zed_rt_port_store_commit, zed_rt_port_store_delete,
    zed_rt_port_store_gen, zed_rt_port_store_get, zed_rt_port_store_new, zed_rt_port_store_put,
    zed_rt_port_store_rollback,
};
use zed_rt::port_mock::{NetEvent, ReplayNetOp};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::port_proc::ProcGrant;
use zed_rt::port_types::PortAck;
use zed_rt::{
    ClockReading, MainLimits, MockPortHost, PortCaps, PortError, RecordingHost, ReplayEvent,
    ReplayHost, ReplayLog, RtContext, RtPortHost, Word, builtin_atom,
};

#[expect(unsafe_code, reason = "C-ABI helper calling zed_rt_port_store_get")]
unsafe fn s_get(ctx: *mut RtContext, s: Word, t: Word, k: Word) -> Word {
    // SAFETY: Caller supplies valid ctx pointer and live words.
    unsafe {
        zed_rt_port_store_get(
            ctx,
            s.tag(),
            s.payload(),
            t.tag(),
            t.payload(),
            k.tag(),
            k.payload(),
        )
    }
}

#[expect(unsafe_code, reason = "C-ABI helper calling zed_rt_port_store_put")]
unsafe fn s_put(ctx: *mut RtContext, s: Word, t: Word, k: Word, v: Word) -> Word {
    // SAFETY: Caller supplies valid ctx pointer and live words.
    unsafe {
        zed_rt_port_store_put(
            ctx,
            s.tag(),
            s.payload(),
            t.tag(),
            t.payload(),
            k.tag(),
            k.payload(),
            v.tag(),
            v.payload(),
        )
    }
}

#[expect(unsafe_code, reason = "C-ABI helper calling zed_rt_port_store_delete")]
unsafe fn s_del(ctx: *mut RtContext, s: Word, t: Word, k: Word) -> Word {
    // SAFETY: Caller supplies valid ctx pointer and live words.
    unsafe {
        zed_rt_port_store_delete(
            ctx,
            s.tag(),
            s.payload(),
            t.tag(),
            t.payload(),
            k.tag(),
            k.payload(),
        )
    }
}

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

struct OutOfRangeExitHost {
    caps: PortCaps,
}

impl RtPortHost for OutOfRangeExitHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        Ok(None)
    }
    fn stdout_write(&mut self, _bytes: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn stderr_write(&mut self, _bytes: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        Err(PortError::NotFound {
            path: path.to_owned(),
        })
    }
    fn file_write(&mut self, _path: &str, _bytes: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        Ok(ClockReading {
            wall_ns: 1,
            monotonic_ns: 1,
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        1
    }
    fn proc_run(
        &mut self,
        _exe: &str,
        _args: &[String],
        _max_output_bytes: Option<usize>,
    ) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
        Ok((300, b"out".to_vec(), b"err".to_vec()))
    }
}

#[test]
#[expect(unsafe_code, reason = "exercising abi_ports_store C-ABI entrypoints")]
fn abi_ports_store_exhaustive_cabi_and_limits_matrix() {
    let mut ctx = RtContext::new(64);
    let cp = &raw mut ctx;
    let null_p: *mut RtContext = std::ptr::null_mut();
    let k = ctx.heap.alloc_rope_str("k1").expect("k");
    let v = ctx.heap.alloc_rope_str("val_long_enough").expect("v");
    let bad = Word::bool(true);
    let neg = Word::int(-2);

    // SAFETY: Null pointers are handled safely; live pointers/words belong to `ctx`.
    unsafe {
        assert_eq!(
            zed_rt_port_store_new(null_p, Word::unit()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_begin(null_p, Word::int(1)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            s_get(null_p, bad, bad, k),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            s_put(null_p, bad, bad, k, v),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            s_del(null_p, bad, bad, k),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_commit(null_p, Word::int(1), Word::int(1)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_rollback(null_p, Word::int(1), Word::int(1)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_gen(null_p, Word::int(1)),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        assert_eq!(
            zed_rt_port_store_new(cp, bad),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_new(cp, neg),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        let s0 = zed_rt_port_store_new(cp, Word::unit());
        let s5 = zed_rt_port_store_new(cp, Word::int(5));
        let s_max = zed_rt_port_store_new(cp, Word::int(-1));
        assert_eq!(zed_rt_port_store_gen(cp, s5), Word::int(5));
        assert_eq!(
            zed_rt_port_store_gen(cp, Word::int(999)),
            Word::atom(builtin_atom::NOT_FOUND)
        );
        assert_eq!(
            zed_rt_port_store_gen(cp, bad),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_gen(cp, neg),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );

        assert_eq!(
            zed_rt_port_store_begin(cp, bad),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_begin(cp, Word::int(999)),
            Word::atom(builtin_atom::NOT_FOUND)
        );
        let t1 = zed_rt_port_store_begin(cp, s0);
        let t2 = zed_rt_port_store_begin(cp, s0);
        assert_eq!(
            s_get(cp, bad, t1, k),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            s_get(cp, s0, t1, bad),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(s_get(cp, s0, t1, k), Word::atom(builtin_atom::NOT_FOUND));
        assert_eq!(
            s_put(cp, bad, t1, k, v),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            s_put(cp, s0, t1, bad, v),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            s_put(cp, s0, t1, k, bad),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(s_put(cp, s0, t1, k, v), Word::atom(builtin_atom::OK));
        let got = s_get(cp, s0, t1, k);
        assert_eq!(
            ctx.heap.rope_to_string(got).expect("str"),
            "val_long_enough"
        );
        ctx.heap.dec_rc(got).expect("dec got");
        assert_eq!(
            s_del(cp, bad, t1, k),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            s_del(cp, s0, t1, bad),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(s_del(cp, s0, t1, k), Word::atom(builtin_atom::OK));
        assert_eq!(s_put(cp, s0, t1, k, v), Word::atom(builtin_atom::OK));
        assert_eq!(zed_rt_port_store_commit(cp, s0, t1), Word::int(1));
        assert_eq!(
            zed_rt_port_store_commit(cp, bad, t1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_commit(cp, s0, t1),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_rollback(cp, bad, t2),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_port_store_rollback(cp, s0, t2),
            Word::atom(builtin_atom::OK)
        );
        assert_eq!(
            zed_rt_port_store_rollback(cp, s0, t2),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(
            s_put(cp, s0, t2, k, v),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(
            s_del(cp, s0, t2, k),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );

        let tmax = zed_rt_port_store_begin(cp, s_max);
        assert_eq!(s_put(cp, s_max, tmax, k, v), Word::atom(builtin_atom::OK));
        assert_eq!(
            zed_rt_port_store_commit(cp, s_max, tmax),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        assert_eq!(
            zed_rt_port_store_gen(cp, s_max),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        ctx.heap.dec_rc(k).expect("dec k");
        ctx.heap.dec_rc(v).expect("dec v");
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Exhausted step limit hits `check_limits(1)` Err across all 8 store C-ABI functions.
    let mut lim = MainLimits::unbounded();
    lim.max_steps = Some(0);
    let mut lctx = RtContext::with_main_limits(lim);
    let lp = &raw mut lctx;
    let u = Word::unit();
    // SAFETY: `lp` is exclusively owned by this test.
    unsafe {
        assert!(zed_rt_port_store_new(lp, u).as_atom().is_some());
        assert!(
            zed_rt_port_store_begin(lp, Word::int(1))
                .as_atom()
                .is_some()
        );
        assert!(s_get(lp, u, u, u).as_atom().is_some());
        assert!(s_put(lp, u, u, u, u).as_atom().is_some());
        assert!(s_del(lp, u, u, u).as_atom().is_some());
        assert!(
            zed_rt_port_store_commit(lp, Word::int(1), Word::int(1))
                .as_atom()
                .is_some()
        );
        assert!(
            zed_rt_port_store_rollback(lp, Word::int(1), Word::int(1))
                .as_atom()
                .is_some()
        );
        assert!(zed_rt_port_store_gen(lp, Word::int(1)).as_atom().is_some());
    }

    // Tight heap budget causes OOM on `alloc_rope_str(&val)` in `zed_rt_port_store_get`.
    let mut tctx = RtContext::with_limits(64, 120);
    let tk = tctx.heap.alloc_rope_str("k").expect("tk");
    let tv = tctx
        .heap
        .alloc_rope_str("0123456789abcdef0123456789abcdef")
        .expect("tv");
    // SAFETY: All allocations belong to `tctx.heap`.
    unsafe {
        let sid = zed_rt_port_store_new(&raw mut tctx, Word::unit());
        let tid = zed_rt_port_store_begin(&raw mut tctx, sid);
        assert_eq!(
            s_put(&raw mut tctx, sid, tid, tk, tv),
            Word::atom(builtin_atom::OK)
        );
        assert_eq!(
            s_get(&raw mut tctx, sid, tid, tk),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        tctx.heap.dec_rc(tk).expect("dec tk");
        tctx.heap.dec_rc(tv).expect("dec tv");
    }
    assert_eq!(tctx.heap.live_objects(), 0);
}

#[test]
fn replay_ext_and_rec_all_error_and_divergence_branches() {
    let caps = full_caps().expect("caps");
    let mut rec_err = RecordingHost::new(MockPortHost::new(caps.clone()));
    assert!(rec_err.net_tcp_send(999, b"fail").is_err());
    assert!(
        rec_err
            .net_udp_send_to(999, "127.0.0.1:9", b"fail")
            .is_err()
    );
    let (_, err_log) = rec_err.into_parts();
    let mut rep_err = ReplayHost::new(caps.clone(), err_log);
    assert!(rep_err.net_tcp_send(999, b"fail").is_err());
    assert!(
        rep_err
            .net_udp_send_to(999, "127.0.0.1:9", b"fail")
            .is_err()
    );

    let mut rec_oor = RecordingHost::new(OutOfRangeExitHost { caps: caps.clone() });
    let (code, _, _) = rec_oor.proc_run("/bin/sim", &[], None).expect("oor");
    assert_eq!(code, 300);
    let (_, oor_log) = rec_oor.into_parts();
    let mut rep_oor = ReplayHost::new(caps.clone(), oor_log);
    let (rep_code, _, _) = rep_oor.proc_run("/bin/sim", &[], None).expect("rep oor");
    assert_eq!(rep_code, 1);

    let mut bad_log = ReplayLog::default();
    bad_log.push(ReplayEvent::Net(NetEvent {
        op: ReplayNetOp::TcpSend,
        addr: "send:1".to_owned(),
        payload: [4u64.to_le_bytes().as_slice(), b"good"].concat(),
        ack: PortAck::Ok,
    }));
    let mut rep_div = ReplayHost::new(caps.clone(), bad_log);
    assert!(rep_div.net_tcp_send(1, b"DIFF").is_err());

    let mut utf8_log = ReplayLog::default();
    utf8_log.push(ReplayEvent::Net(NetEvent {
        op: ReplayNetOp::TcpListen,
        addr: "local:1".to_owned(),
        payload: vec![0xFF, 0xFE],
        ack: PortAck::Ok,
    }));
    let mut rep_utf8 = ReplayHost::new(caps, utf8_log);
    assert!(matches!(
        rep_utf8.net_local_addr(1),
        Err(PortError::Io {
            op: "net.local_addr",
            ..
        })
    ));

    let mut rep_denied = ReplayHost::new(PortCaps::deny_all(), ReplayLog::default());
    assert!(rep_denied.stdin_read_line().is_err());
    assert!(rep_denied.stdin_read_bytes_bounded(4).is_err());
    assert!(rep_denied.file_read("a").is_err());
    assert!(rep_denied.file_write("a", b"x").is_err());
    assert!(rep_denied.file_exists("a").is_err());
    assert!(rep_denied.file_list("a").is_err());
    assert!(rep_denied.clock_now().is_err());
    assert!(rep_denied.log_write("m").is_err());
    assert!(rep_denied.proc_run("/bin/sim", &[], None).is_err());
}
