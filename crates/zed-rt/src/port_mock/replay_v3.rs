//! Wave-boundary and R5 port/policy replay verification methods on [`ReplayHost`]
//! (`R5-01a/test-doubles`, `design/03-06 §6.10`, `design/05-05 §5.1`).

#![forbid(unsafe_code)]

use std::net::SocketAddr;

use crate::port_cap::PortError;
use crate::port_fs::DirEntry;
use crate::port_log::LogMode;
use crate::port_policy::PolicyClock;
use crate::port_proc::RunOutput;
use crate::port_types::{IoReason, PortAck};
use crate::replay::ReplayHost;
use crate::replay_codec::ReplayEvent;
use crate::store::StoreRow;

use super::wire::{
    ReplayFsDirOp, ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome, ReplayStoreOp,
    ReplayWaveStamp,
};

/// Result replayed for a `ZEDRLOG3` transactional store interaction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreReplayResult {
    /// Observed store generation after the operation.
    pub generation: u64,
    /// Row read or written, if any.
    pub row: Option<StoreRow>,
    /// `true` iff the recorded transaction terminated with `#collision`.
    pub collision: bool,
}

impl PolicyClock for ReplayHost {
    fn now_monotonic_ns(&self) -> u64 {
        self.monotonic_ns_snapshot()
    }

    fn advance_ns(&mut self, delta_ns: u64) {
        self.advance_monotonic_ns(delta_ns);
    }
}

impl ReplayHost {
    /// Verifies and consumes a strictly monotonic wave-boundary marker `(stamp, input_digest)`.
    pub fn expect_wave_boundary(
        &mut self,
        stamp: ReplayWaveStamp,
        input_digest: u64,
    ) -> Result<(), PortError> {
        let prev_wave = self.current_wave();
        let (idx, ev) = self.peek_event("wave.boundary")?;
        if let Some(prev) = prev_wave
            && stamp <= prev
        {
            let detail =
                format!("wave.boundary({stamp:?}) is not strictly monotonic after {prev:?}");
            return Err(self.latch_mismatch(idx, detail));
        }
        if let ReplayEvent::WaveBoundary {
            stamp: rec_stamp,
            input_digest: rec_digest,
        } = ev
            && *rec_stamp == stamp
            && *rec_digest == input_digest
        {
            self.set_current_wave(stamp);
            self.advance_cursor();
            return Ok(());
        }
        let detail =
            format!("wave.boundary({stamp:?}, {input_digest:#x}) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    /// Replays a capability-checked directory listing/edit or file deletion event.
    pub fn replay_fs_dir(
        &mut self,
        op: ReplayFsDirOp,
        path: &str,
    ) -> Result<Result<Vec<DirEntry>, IoReason>, PortError> {
        let norm = match op {
            ReplayFsDirOp::List => self.caps_ref().check_read_path(path)?,
            ReplayFsDirOp::Edit(_) | ReplayFsDirOp::Delete => {
                self.caps_ref().check_write_path(path)?
            }
        };
        let (idx, ev) = self.peek_event("fs.dir")?;
        if let ReplayEvent::FsDir(rec) = ev
            && rec.op == op
            && rec.path == norm
        {
            let outcome = match rec.reason {
                Some(reason) => Err(reason),
                None => Ok(rec.entries.clone()),
            };
            self.advance_cursor();
            return Ok(outcome);
        }
        let detail = format!("fs.dir({op:?}, `{norm}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    /// Replays a capability-checked network event, verifying outbound payload bytes.
    pub fn replay_net(
        &mut self,
        op: ReplayNetOp,
        addr: &str,
        outbound: Option<&[u8]>,
    ) -> Result<(Vec<u8>, PortAck), PortError> {
        let parsed: SocketAddr = addr.parse().map_err(|_| PortError::Io {
            op: "net",
            detail: format!("invalid socket address `{addr}`"),
        })?;
        match op {
            ReplayNetOp::TcpListen | ReplayNetOp::UdpRecv => {
                self.caps_ref().check_net_listen(parsed)?;
            }
            ReplayNetOp::TcpConnect
            | ReplayNetOp::TcpSend
            | ReplayNetOp::TcpRecv
            | ReplayNetOp::UdpSend => {
                self.caps_ref().check_net_connect(parsed)?;
            }
        }
        let (idx, ev) = self.peek_event("net")?;
        if let ReplayEvent::Net(rec) = ev
            && rec.op == op
            && rec.addr == addr
            && outbound.is_none_or(|sent| sent == rec.payload.as_slice())
        {
            let out = (rec.payload.clone(), rec.ack);
            self.advance_cursor();
            return Ok(out);
        }
        let detail = format!("net({op:?}, `{addr}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    /// Replays a capability-checked child process invocation, verifying path and argv.
    pub fn replay_proc(
        &mut self,
        executable: &str,
        args: &[String],
    ) -> Result<RunOutput, PortError> {
        let norm_exe = self.caps_ref().check_proc_spawn(executable, &[])?;
        let (idx, ev) = self.peek_event("proc.run")?;
        if let ReplayEvent::Proc(rec) = ev
            && rec.executable == norm_exe
            && rec.args.as_slice() == args
        {
            let out = RunOutput {
                stdout: rec.stdout.clone(),
                stderr: rec.stderr.clone(),
                status: rec.status,
            };
            self.advance_cursor();
            return Ok(out);
        }
        let detail = format!("proc.run(`{norm_exe}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    /// Replays a transactional store operation, verifying written rows bit-for-bit.
    pub fn replay_store(
        &mut self,
        op: ReplayStoreOp,
        key: &str,
        expected_row: Option<&StoreRow>,
    ) -> Result<StoreReplayResult, PortError> {
        let (idx, ev) = self.peek_event("store")?;
        if let ReplayEvent::Store(rec) = ev
            && rec.op == op
            && rec.key == key
            && expected_row.is_none_or(|row| rec.row.as_ref() == Some(row))
        {
            let out = StoreReplayResult {
                generation: rec.generation,
                row: rec.row.clone(),
                collision: rec.collision,
            };
            self.advance_cursor();
            return Ok(out);
        }
        let detail = format!("store({op:?}, `{key}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    /// Verifies a structured log emission or speculative discard line bit-for-bit.
    pub fn replay_log(
        &mut self,
        mode: LogMode,
        keypath: &[u64],
        rendered: &str,
        discarded: bool,
    ) -> Result<(), PortError> {
        self.caps_ref().check_log()?;
        let (idx, ev) = self.peek_event("log")?;
        if let ReplayEvent::Log(rec) = ev
            && rec.mode == mode
            && rec.keypath.as_slice() == keypath
            && rec.rendered == rendered
            && rec.discarded == discarded
        {
            self.advance_cursor();
            return Ok(());
        }
        let detail = format!("log({mode:?}, {keypath:?}) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    /// Replays a deterministic `seededRandom` draw, verifying keypath, index, and byte length.
    pub fn replay_random(
        &mut self,
        keypath: &[u64],
        draw_index: u64,
        len: usize,
    ) -> Result<Vec<u8>, PortError> {
        let (idx, ev) = self.peek_event("random")?;
        if let ReplayEvent::Random(rec) = ev
            && rec.keypath.as_slice() == keypath
            && rec.draw_index == draw_index
            && rec.bytes.len() == len
        {
            let bytes = rec.bytes.clone();
            self.advance_cursor();
            return Ok(bytes);
        }
        let detail = format!("random({keypath:?}#{draw_index}) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    /// Replays a resilience policy decision and synchronizes the virtual monotonic clock.
    pub fn replay_policy(
        &mut self,
        kind: ReplayPolicyKind,
        target: &str,
    ) -> Result<(u64, ReplayPolicyOutcome), PortError> {
        let (idx, ev) = self.peek_event("policy")?;
        if let ReplayEvent::Policy(rec) = ev
            && rec.kind == kind
            && rec.target == target
        {
            let clock_ns = rec.clock_ns;
            let out = (clock_ns, rec.outcome);
            self.sync_monotonic_ns(clock_ns);
            self.advance_cursor();
            return Ok(out);
        }
        let detail = format!("policy({kind:?}, `{target}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::port_cap::PortCaps;
    use crate::port_fs::{DirEntry, FileKind};
    use crate::port_mock::wire::{
        FsDirEvent, LogEvent, NetEvent, PolicyEvent, ProcEvent, RandomEvent, StoreEvent,
    };
    use crate::port_net::{HostPattern, NetGrant, PortRange};
    use crate::port_proc::{ProcGrant, ProcStatus};
    use crate::replay_codec::ReplayLog;
    use crate::store::StoreValue;

    fn test_caps() -> PortCaps {
        let net_all = NetGrant::new(
            HostPattern::loopback_v4(),
            PortRange {
                start: 1,
                end: 65535,
            },
        );
        let mk_proc = |exe: &str| ProcGrant {
            executable: exe.to_owned(),
            allowed_env: std::collections::BTreeSet::new(),
        };
        let mut caps = PortCaps::stdio()
            .with_clock(true)
            .with_log(true)
            .allow_net_connect(net_all.clone())
            .allow_net_listen(net_all)
            .allow_proc_spawn(mk_proc("/usr/bin/echo"))
            .allow_proc_spawn(mk_proc("/bin/false"));
        caps.read_paths.insert("work".to_owned());
        caps.write_paths.insert("work".to_owned());
        caps
    }

    #[test]
    fn replay_v3_wave_fs_mismatches() {
        let caps = test_caps();
        let single = |ev| ReplayHost::new(caps.clone(), ReplayLog::from_events(vec![ev]));
        let deny = |ev| ReplayHost::new(PortCaps::deny_all(), ReplayLog::from_events(vec![ev]));
        let wave_ev = ReplayEvent::WaveBoundary {
            stamp: ReplayWaveStamp::new(0, 0),
            input_digest: 1,
        };
        let fs_ev = ReplayEvent::FsDir(FsDirEvent {
            op: ReplayFsDirOp::List,
            path: "work".into(),
            entries: vec![DirEntry {
                name: "a".into(),
                kind: FileKind::File,
            }],
            reason: None,
        });
        let checks = [
            single(wave_ev.clone())
                .expect_wave_boundary(ReplayWaveStamp::new(1, 0), 1)
                .is_err(),
            single(wave_ev)
                .expect_wave_boundary(ReplayWaveStamp::new(0, 0), 2)
                .is_err(),
            single(fs_ev.clone())
                .replay_fs_dir(ReplayFsDirOp::Delete, "work")
                .is_err(),
            single(fs_ev.clone())
                .replay_fs_dir(ReplayFsDirOp::List, "work/x")
                .is_err(),
            deny(fs_ev.clone())
                .replay_fs_dir(ReplayFsDirOp::List, "work")
                .is_err(),
            deny(fs_ev)
                .replay_fs_dir(ReplayFsDirOp::Delete, "work")
                .is_err(),
        ];
        assert!(checks.into_iter().all(|ok| ok));
    }

    #[test]
    fn replay_v3_net_proc_mismatches() {
        let caps = test_caps();
        let single = |ev| ReplayHost::new(caps.clone(), ReplayLog::from_events(vec![ev]));
        let deny = |ev| ReplayHost::new(PortCaps::deny_all(), ReplayLog::from_events(vec![ev]));
        let net_ev = ReplayEvent::Net(NetEvent {
            op: ReplayNetOp::TcpSend,
            addr: "127.0.0.1:8080".into(),
            payload: b"hi".to_vec(),
            ack: PortAck::Ok,
        });
        let proc_ev = ReplayEvent::Proc(ProcEvent {
            executable: "/usr/bin/echo".into(),
            args: vec!["ok".into()],
            stdout: Vec::new(),
            stderr: Vec::new(),
            status: ProcStatus::Ok,
        });
        let checks = [
            single(net_ev.clone())
                .replay_net(ReplayNetOp::TcpListen, "127.0.0.1:8080", None)
                .is_err(),
            single(net_ev.clone())
                .replay_net(ReplayNetOp::TcpSend, "not-a-socket-addr", None)
                .is_err(),
            deny(net_ev.clone())
                .replay_net(ReplayNetOp::TcpListen, "127.0.0.1:8080", None)
                .is_err(),
            deny(net_ev.clone())
                .replay_net(ReplayNetOp::TcpSend, "127.0.0.1:8080", None)
                .is_err(),
            single(net_ev.clone())
                .replay_net(ReplayNetOp::UdpSend, "127.0.0.1:8080", None)
                .is_err(),
            single(net_ev.clone())
                .replay_net(ReplayNetOp::TcpSend, "127.0.0.1:9", None)
                .is_err(),
            single(net_ev)
                .replay_net(ReplayNetOp::TcpSend, "127.0.0.1:8080", Some(b"no"))
                .is_err(),
            deny(proc_ev.clone())
                .replay_proc("/usr/bin/echo", &["ok".into()])
                .is_err(),
            single(proc_ev.clone())
                .replay_proc("/bin/false", &["ok".into()])
                .is_err(),
            single(proc_ev)
                .replay_proc("/usr/bin/echo", &["no".into()])
                .is_err(),
        ];
        assert!(checks.into_iter().all(|ok| ok));
    }

    #[test]
    fn replay_v3_store_log_random_policy_mismatches() {
        let caps = test_caps();
        let single = |ev| ReplayHost::new(caps.clone(), ReplayLog::from_events(vec![ev]));
        let deny = |ev| ReplayHost::new(PortCaps::deny_all(), ReplayLog::from_events(vec![ev]));
        let row = StoreRow::new().with_col("id", StoreValue::Int(1));
        let other_row = StoreRow::new().with_col("id", StoreValue::Int(2));
        let store_ev = ReplayEvent::Store(StoreEvent {
            op: ReplayStoreOp::CommitPut,
            key: "k1".into(),
            generation: 1,
            row: Some(row),
            collision: false,
        });
        let log_ev = ReplayEvent::Log(LogEvent {
            mode: LogMode::Precise,
            keypath: vec![1],
            rendered: "1 ok\n".into(),
            discarded: false,
        });
        let rnd_ev = ReplayEvent::Random(RandomEvent {
            keypath: vec![2],
            draw_index: 0,
            bytes: vec![1, 2, 3, 4],
        });
        let pol_ev = ReplayEvent::Policy(PolicyEvent {
            kind: ReplayPolicyKind::Breaker,
            target: "net".into(),
            clock_ns: 100,
            outcome: ReplayPolicyOutcome::Ok,
        });
        let checks = [
            single(store_ev.clone())
                .replay_store(ReplayStoreOp::Get, "k1", None)
                .is_err(),
            single(store_ev.clone())
                .replay_store(ReplayStoreOp::CommitPut, "k2", None)
                .is_err(),
            single(store_ev)
                .replay_store(ReplayStoreOp::CommitPut, "k1", Some(&other_row))
                .is_err(),
            deny(log_ev.clone())
                .replay_log(LogMode::Precise, &[1], "1 ok\n", false)
                .is_err(),
            single(log_ev.clone())
                .replay_log(LogMode::AsObserved, &[1], "1 ok\n", false)
                .is_err(),
            single(log_ev.clone())
                .replay_log(LogMode::Precise, &[9], "1 ok\n", false)
                .is_err(),
            single(log_ev.clone())
                .replay_log(LogMode::Precise, &[1], "no", false)
                .is_err(),
            single(log_ev)
                .replay_log(LogMode::Precise, &[1], "1 ok\n", true)
                .is_err(),
            single(rnd_ev.clone()).replay_random(&[9], 0, 4).is_err(),
            single(rnd_ev.clone()).replay_random(&[2], 1, 4).is_err(),
            single(rnd_ev).replay_random(&[2], 0, 8).is_err(),
            single(pol_ev.clone())
                .replay_policy(ReplayPolicyKind::Retry, "net")
                .is_err(),
            single(pol_ev)
                .replay_policy(ReplayPolicyKind::Breaker, "other")
                .is_err(),
        ];
        assert!(checks.into_iter().all(|ok| ok));
    }
}
