//! Extended Phase-2 `ZEDRLOG3` [`ReplayHost`] [`RtPortHost`] implementation
//! (`stdio`, `fs`, `clock`, `log`, `proc`, `net`).

#![forbid(unsafe_code)]

use crate::port_cap::{ClockReading, PortCaps, PortError};
use crate::port_mock::wire::{ReplayFsDirOp, ReplayNetOp};
use crate::ports::RtPortHost;
use crate::replay::ReplayHost;
use crate::replay_codec::ReplayEvent;

pub(crate) use crate::replay_ext_rec::{
    record_file_exists, record_file_list, record_log_write, record_net_bytes, record_net_send,
    record_net_u64, record_net_udp_recv, record_proc_run, record_stdin_bytes,
};

fn replay_net_send(
    host: &mut ReplayHost,
    op: ReplayNetOp,
    addr: &str,
    sent: &[u8],
) -> Result<usize, PortError> {
    let (idx, ev) = host.peek_event("net.op")?;
    if let ReplayEvent::Net(ne) = ev
        && ne.op == op
        && ne.addr == addr
        && ne.payload.len() == 8 + sent.len()
        && &ne.payload[8..] == sent
    {
        let mut arr = [0u8; 8];
        arr.copy_from_slice(&ne.payload[..8]);
        host.advance_cursor();
        return Ok(usize::try_from(u64::from_le_bytes(arr)).unwrap_or(usize::MAX));
    }
    if let Some(err) = ReplayHost::match_nonwrite_error(ev, "net.op", Some(addr)) {
        host.advance_cursor();
        return Err(err);
    }
    let detail = format!("net {op:?}({addr}) payload diverged from {ev:?}");
    Err(host.latch_mismatch(idx, detail))
}

fn replay_net_u64(host: &mut ReplayHost, op: ReplayNetOp, addr: &str) -> Result<u64, PortError> {
    let (idx, ev) = host.peek_event("net.op")?;
    if let ReplayEvent::Net(ne) = ev
        && ne.op == op
        && ne.addr == addr
        && ne.payload.len() == 8
    {
        let mut arr = [0u8; 8];
        arr.copy_from_slice(&ne.payload);
        host.advance_cursor();
        return Ok(u64::from_le_bytes(arr));
    }
    if let Some(err) = ReplayHost::match_nonwrite_error(ev, "net.op", Some(addr)) {
        host.advance_cursor();
        return Err(err);
    }
    let detail = format!("net {op:?}({addr}) diverged from {ev:?}");
    Err(host.latch_mismatch(idx, detail))
}

fn replay_net_bytes(
    host: &mut ReplayHost,
    op: ReplayNetOp,
    addr: &str,
) -> Result<Vec<u8>, PortError> {
    let (idx, ev) = host.peek_event("net.op")?;
    if let ReplayEvent::Net(ne) = ev
        && ne.op == op
        && ne.addr == addr
    {
        let out = ne.payload.clone();
        host.advance_cursor();
        return Ok(out);
    }
    if let Some(err) = ReplayHost::match_nonwrite_error(ev, "net.op", Some(addr)) {
        host.advance_cursor();
        return Err(err);
    }
    let detail = format!("net {op:?}({addr}) diverged from {ev:?}");
    Err(host.latch_mismatch(idx, detail))
}

impl RtPortHost for ReplayHost {
    fn caps(&self) -> &PortCaps {
        self.caps_ref()
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.stdin_read_line_bounded(None)
    }

    fn stdin_read_line_bounded(
        &mut self,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.caps_ref().check_stdin()?;
        let (idx, ev) = self.peek_event("stdin.read_line")?;
        if let ReplayEvent::StdinRead { line } = ev {
            if let (Some(limit), Some(text)) = (max_bytes, line.as_ref())
                && text.len() > limit
            {
                let bytes = text.len();
                self.advance_cursor();
                return Err(PortError::BudgetExceeded { bytes, limit });
            }
            let out = line.clone();
            self.advance_cursor();
            return Ok(out);
        }
        if let Some(err) = Self::match_nonwrite_error(ev, "stdin.read_line", None) {
            self.advance_cursor();
            return Err(err);
        }
        let detail = format!("expected StdinRead, found {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn stdin_read_bytes_bounded(&mut self, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        self.caps_ref().check_stdin()?;
        let (idx, ev) = self.peek_event("stdin.read_bytes")?;
        if let ReplayEvent::FileRead {
            path,
            content: Some(bytes),
        } = ev
            && path == "__stdin_bytes__"
        {
            if bytes.len() > max_bytes {
                let got = bytes.len();
                self.advance_cursor();
                return Err(PortError::BudgetExceeded {
                    bytes: got,
                    limit: max_bytes,
                });
            }
            let out = bytes.clone();
            self.advance_cursor();
            return Ok(out);
        }
        let detail = format!("stdin.read_bytes diverged from {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.replay_stream_write(true, bytes)
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.replay_stream_write(false, bytes)
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.file_read_bounded(path, None)
    }

    fn file_read_bounded(
        &mut self,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        let norm = self.caps_ref().check_read_path(path)?;
        let (idx, ev) = self.peek_event("fs.read")?;
        if let ReplayEvent::FileRead {
            path: recorded_path,
            content,
        } = ev
            && recorded_path == &norm
        {
            return match content {
                Some(data) => {
                    if let Some(limit) = max_bytes
                        && data.len() > limit
                    {
                        let bytes = data.len();
                        self.advance_cursor();
                        return Err(PortError::BudgetExceeded { bytes, limit });
                    }
                    let out = data.clone();
                    self.advance_cursor();
                    Ok(out)
                }
                None => {
                    self.advance_cursor();
                    Err(PortError::NotFound { path: norm })
                }
            };
        }
        if let Some(err) = Self::match_nonwrite_error(ev, "fs.read", Some(&norm)) {
            self.advance_cursor();
            return Err(err);
        }
        let detail = format!("fs.read(`{norm}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps_ref().check_write_path(path)?;
        let (idx, ev) = self.peek_event("fs.write")?;
        if let ReplayEvent::FileWrite {
            path: recorded_path,
            bytes: recorded_bytes,
        } = ev
            && recorded_path == &norm
            && recorded_bytes.as_slice() == bytes
        {
            self.advance_cursor();
            self.insert_replayed_file(norm, bytes.to_vec());
            return Ok(());
        }
        if let Some(err) = Self::match_write_error(ev, "fs.write", &norm, bytes) {
            self.advance_cursor();
            return Err(err);
        }
        let detail = format!("fs.write(`{norm}`) diverged from recorded {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
        let norm = self.caps_ref().check_read_path(path)?;
        let key = format!("__exists__:{norm}");
        let (idx, ev) = self.peek_event("fs.exists")?;
        if let ReplayEvent::FileRead {
            path: recorded,
            content: Some(bytes),
        } = ev
            && recorded == &key
            && let Some(&b) = bytes.first()
        {
            self.advance_cursor();
            return Ok(b != 0);
        }
        let detail = format!("fs.exists(`{norm}`) diverged from {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
        let norm = self.caps_ref().check_read_path(path)?;
        let (idx, ev) = self.peek_event("fs.list")?;
        if let ReplayEvent::FsDir(dir_ev) = ev
            && dir_ev.op == ReplayFsDirOp::List
            && dir_ev.path == norm
            && dir_ev.reason.is_none()
        {
            let out = dir_ev.entries.iter().map(|e| e.name.clone()).collect();
            self.advance_cursor();
            return Ok(out);
        }
        let detail = format!("fs.list(`{norm}`) diverged from {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps_ref().check_clock()?;
        let (idx, ev) = self.peek_event("clock.now")?;
        if let ReplayEvent::ClockNow(reading) = ev {
            let reading = *reading;
            self.advance_cursor();
            self.sync_monotonic_ns(reading.monotonic_ns);
            return Ok(reading);
        }
        if let Some(err) = Self::match_nonwrite_error(ev, "clock.now", None) {
            self.advance_cursor();
            return Err(err);
        }
        let detail = format!("expected ClockNow, found {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.monotonic_ns_snapshot()
    }

    fn log_write(&mut self, message: &str) -> Result<(), PortError> {
        self.caps_ref().check_log()?;
        let (idx, ev) = self.peek_event("log.write")?;
        if let ReplayEvent::Log(log_ev) = ev
            && !log_ev.discarded
            && log_ev.rendered == message
        {
            self.advance_cursor();
            return Ok(());
        }
        let detail = format!("log.write(`{message}`) diverged from {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }

    fn net_tcp_listen(&mut self, addr: &str) -> Result<u64, PortError> {
        replay_net_u64(self, ReplayNetOp::TcpListen, addr)
    }

    fn net_tcp_connect(&mut self, addr: &str) -> Result<u64, PortError> {
        replay_net_u64(self, ReplayNetOp::TcpConnect, addr)
    }

    fn net_tcp_accept(&mut self, listener: u64) -> Result<u64, PortError> {
        replay_net_u64(self, ReplayNetOp::TcpListen, &format!("accept:{listener}"))
    }

    fn net_tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
        replay_net_send(self, ReplayNetOp::TcpSend, &format!("send:{handle}"), bytes)
    }

    fn net_tcp_recv(&mut self, handle: u64, _max_bytes: usize) -> Result<Vec<u8>, PortError> {
        replay_net_bytes(self, ReplayNetOp::TcpRecv, &format!("recv:{handle}"))
    }

    fn net_local_addr(&mut self, handle: u64) -> Result<String, PortError> {
        let bytes = replay_net_bytes(self, ReplayNetOp::TcpListen, &format!("local:{handle}"))?;
        String::from_utf8(bytes).map_err(|e| PortError::Io {
            op: "net.local_addr",
            detail: e.to_string(),
        })
    }

    fn net_udp_bind(&mut self, addr: &str) -> Result<u64, PortError> {
        replay_net_u64(self, ReplayNetOp::UdpRecv, addr)
    }

    fn net_udp_send_to(
        &mut self,
        handle: u64,
        addr: &str,
        bytes: &[u8],
    ) -> Result<usize, PortError> {
        replay_net_send(
            self,
            ReplayNetOp::UdpSend,
            &format!("udp_send:{handle}:{addr}"),
            bytes,
        )
    }

    fn net_udp_recv_from(
        &mut self,
        handle: u64,
        _max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        let framed = replay_net_bytes(self, ReplayNetOp::UdpRecv, &format!("udp_recv:{handle}"))?;
        if framed.len() < 4 {
            return Err(PortError::Io {
                op: "net.udp_recv",
                detail: "truncated UDP replay frame".to_owned(),
            });
        }
        let plen = u32::from_le_bytes([framed[0], framed[1], framed[2], framed[3]]) as usize;
        if framed.len() < 4 + plen {
            return Err(PortError::Io {
                op: "net.udp_recv",
                detail: "truncated UDP peer address".to_owned(),
            });
        }
        let peer = String::from_utf8(framed[4..4 + plen].to_vec()).map_err(|e| PortError::Io {
            op: "net.udp_recv",
            detail: e.to_string(),
        })?;
        Ok((peer, framed[4 + plen..].to_vec()))
    }

    fn net_close(&mut self, handle: u64) -> Result<(), PortError> {
        replay_net_u64(self, ReplayNetOp::TcpConnect, &format!("close:{handle}")).map(|_| ())
    }

    fn proc_run(
        &mut self,
        exe: &str,
        args: &[String],
        _max_output_bytes: Option<usize>,
    ) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
        let norm = self.caps_ref().check_proc_spawn(exe, &[])?;
        let (idx, ev) = self.peek_event("proc.run")?;
        if let ReplayEvent::Proc(pe) = ev
            && pe.executable == norm
            && pe.args == args
        {
            let out = (
                crate::port_host_ext::proc_status_code(pe.status),
                pe.stdout.clone(),
                pe.stderr.clone(),
            );
            self.advance_cursor();
            return Ok(out);
        }
        let detail = format!("proc.run(`{norm}`) diverged from {ev:?}");
        Err(self.latch_mismatch(idx, detail))
    }
}
