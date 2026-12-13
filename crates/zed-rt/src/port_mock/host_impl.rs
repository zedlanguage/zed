//! [`RtPortHost`] implementation for [`super::MockPortHost`] covering all R1 and
//! Phase-2 R5 ports (`stdio`, `fs`, `clock`, `log`, `net`, `proc`).

#![forbid(unsafe_code)]

use crate::port_cap::{ClockReading, PortCaps, PortError};
use crate::port_host_ext::{map_fs_err, map_log_err, map_proc_err, proc_status_code};
use crate::port_mock::fault::FaultTarget;
use crate::port_policy::PolicyClock;
use crate::port_proc::SpawnSpec;
use crate::port_signal::{SignalEvent, SignalKind};
use crate::ports::RtPortHost;

use super::MockPortHost;

impl RtPortHost for MockPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }

    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        self.stdin_read_line_bounded(None)
    }

    fn stdin_read_line_bounded(
        &mut self,
        max_bytes: Option<usize>,
    ) -> Result<Option<String>, PortError> {
        self.caps.check_stdin()?;
        if let Some(fault) = self.faults.next_fault(FaultTarget::Stdin) {
            return Err(fault.to_port_error("stdin.read_line", ""));
        }
        if let Some(limit) = max_bytes
            && let Some(front) = self.stdin_lines.front()
            && front.len() > limit
        {
            let bytes = front.len();
            let _ = self.stdin_lines.pop_front();
            return Err(PortError::BudgetExceeded { bytes, limit });
        }
        Ok(self.stdin_lines.pop_front())
    }

    fn stdin_read_bytes_bounded(&mut self, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        self.caps.check_stdin()?;
        if let Some(fault) = self.faults.next_fault(FaultTarget::Stdin) {
            return Err(fault.to_port_error("stdin.read_bytes", ""));
        }
        let Some(line) = self.stdin_lines.pop_front() else {
            return Ok(Vec::new());
        };
        let mut bytes = line.into_bytes();
        if bytes.len() > max_bytes {
            let tail = bytes.split_off(max_bytes);
            if let Ok(rest) = String::from_utf8(tail) {
                self.stdin_lines.push_front(rest);
            }
        }
        Ok(bytes)
    }

    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stdout()?;
        if let Some(fault) = self.faults.next_fault(FaultTarget::Stdout) {
            return Err(fault.to_port_error("stdout.write", ""));
        }
        self.stdout.extend_from_slice(bytes);
        Ok(())
    }

    fn stderr_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        self.caps.check_stderr()?;
        if let Some(fault) = self.faults.next_fault(FaultTarget::Stderr) {
            return Err(fault.to_port_error("stderr.write", ""));
        }
        self.stderr.extend_from_slice(bytes);
        Ok(())
    }

    fn file_read(&mut self, path: &str) -> Result<Vec<u8>, PortError> {
        self.file_read_bounded(path, None)
    }

    fn file_read_bounded(
        &mut self,
        path: &str,
        max_bytes: Option<usize>,
    ) -> Result<Vec<u8>, PortError> {
        let norm = self.caps.check_read_path(path)?;
        if let Some(fault) = self.faults.next_fault(FaultTarget::FsRead) {
            return Err(fault.to_port_error("fs.read", &norm));
        }
        self.fs.read_file(&self.caps, &norm, max_bytes)
    }

    fn file_write(&mut self, path: &str, bytes: &[u8]) -> Result<(), PortError> {
        let norm = self.caps.check_write_path(path)?;
        if let Some(fault) = self.faults.next_fault(FaultTarget::FsWrite) {
            return Err(fault.to_port_error("fs.write", &norm));
        }
        self.fs.write_file(&self.caps, &norm, bytes)
    }

    fn file_exists(&mut self, path: &str) -> Result<bool, PortError> {
        let norm = self.caps.check_read_path(path)?;
        Ok(self.fs.contains(&norm))
    }

    fn file_list(&mut self, path: &str) -> Result<Vec<String>, PortError> {
        let entries = self.list_dir(path).map_err(map_fs_err)?;
        Ok(entries.into_iter().map(|e| e.name).collect())
    }

    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        self.caps.check_clock()?;
        if let Some(fault) = self.faults.next_fault(FaultTarget::Clock) {
            return Err(fault.to_port_error("clock.now", ""));
        }
        if let Some(reading) = self.clock_queue.pop_front() {
            self.clock = crate::port_policy::ManualClock::from_reading(reading);
            return Ok(reading);
        }
        if self.clock_ticked {
            self.advance_ns(self.clock_step_ns);
        } else {
            self.clock_ticked = true;
        }
        Ok(self.clock.reading())
    }

    fn monotonic_ns_unchecked(&self) -> u64 {
        self.clock.now_monotonic_ns()
    }

    fn log_write(&mut self, message: &str) -> Result<(), PortError> {
        self.log_message(crate::port_log::LogKeypath::new(Vec::new()), message)
            .map_err(map_log_err)
    }

    fn net_tcp_listen(&mut self, addr: &str) -> Result<u64, PortError> {
        self.net_table.tcp_listen(&self.caps, addr)
    }

    fn net_tcp_connect(&mut self, addr: &str) -> Result<u64, PortError> {
        self.net_table.tcp_connect(&self.caps, addr)
    }

    fn net_tcp_accept(&mut self, listener: u64) -> Result<u64, PortError> {
        self.net_table.tcp_accept(listener)
    }

    fn net_tcp_send(&mut self, handle: u64, bytes: &[u8]) -> Result<usize, PortError> {
        self.net_table.tcp_send(handle, bytes)
    }

    fn net_tcp_recv(&mut self, handle: u64, max_bytes: usize) -> Result<Vec<u8>, PortError> {
        self.net_table.tcp_recv(handle, max_bytes)
    }

    fn net_local_addr(&mut self, handle: u64) -> Result<String, PortError> {
        self.net_table.local_addr(handle)
    }

    fn net_udp_bind(&mut self, addr: &str) -> Result<u64, PortError> {
        self.net_table.udp_bind(&self.caps, addr)
    }

    fn net_udp_send_to(
        &mut self,
        handle: u64,
        addr: &str,
        bytes: &[u8],
    ) -> Result<usize, PortError> {
        self.net_table.udp_send_to(&self.caps, handle, addr, bytes)
    }

    fn net_udp_recv_from(
        &mut self,
        handle: u64,
        max_bytes: usize,
    ) -> Result<(String, Vec<u8>), PortError> {
        self.net_table.udp_recv_from(handle, max_bytes)
    }

    fn net_close(&mut self, handle: u64) -> Result<(), PortError> {
        self.net_table.close(handle)
    }

    fn proc_run(
        &mut self,
        exe: &str,
        args: &[String],
        max_output_bytes: Option<usize>,
    ) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
        let mut spec = SpawnSpec::new(exe);
        spec.args = args.to_vec();
        spec.max_output_bytes = max_output_bytes;
        let out = self.run_proc(&spec).map_err(map_proc_err)?;
        Ok((proc_status_code(out.status), out.stdout, out.stderr))
    }

    fn signal_poll(&mut self) -> Result<Option<SignalEvent>, PortError> {
        self.caps.check_signal()?;
        if let Some(fault) = self.faults.next_fault(FaultTarget::Signal) {
            return Err(fault.to_port_error("signal.poll", ""));
        }
        Ok(self.signal.poll_signal())
    }

    fn signal_subscribe(&mut self, kind: SignalKind) -> Result<(), PortError> {
        self.caps.check_signal()?;
        self.signal.subscribe(kind);
        Ok(())
    }

    fn signal_unsubscribe(&mut self, kind: SignalKind) -> Result<(), PortError> {
        self.caps.check_signal()?;
        self.signal.unsubscribe(kind);
        Ok(())
    }
}
