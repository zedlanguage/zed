//! Extended Phase-2 `ZEDRLOG3` recording helpers for [`crate::RecordingHost`]
//! (`stdin` bytes, `fs.exists`/`list`, `log`, `proc`, `net`).

#![forbid(unsafe_code)]

use crate::port_cap::PortError;
use crate::port_fs::{DirEntry, FileKind};
use crate::port_log::LogMode;
use crate::port_mock::wire::{
    FsDirEvent, LogEvent, NetEvent, ProcEvent, ReplayFsDirOp, ReplayNetOp,
};
use crate::port_proc::{ExitCode, ProcStatus};
use crate::port_types::PortAck;
use crate::replay_codec::{ReplayEvent, ReplayLog};
use crate::replay_err::encode_port_error_event;

pub(crate) fn record_file_list(
    log: &mut ReplayLog,
    norm: String,
    res: Result<Vec<String>, PortError>,
) -> Result<Vec<String>, PortError> {
    match res {
        Ok(names) => {
            let entries = names
                .iter()
                .map(|n| DirEntry {
                    name: n.clone(),
                    kind: FileKind::File,
                })
                .collect();
            log.push(ReplayEvent::FsDir(FsDirEvent {
                op: ReplayFsDirOp::List,
                path: norm,
                entries,
                reason: None,
            }));
            Ok(names)
        }
        Err(err) => {
            log.push(encode_port_error_event("fs.list", &norm, &err));
            Err(err)
        }
    }
}

pub(crate) fn record_file_exists(
    log: &mut ReplayLog,
    norm: String,
    res: Result<bool, PortError>,
) -> Result<bool, PortError> {
    match res {
        Ok(exists) => {
            log.push(ReplayEvent::FileRead {
                path: format!("__exists__:{norm}"),
                content: Some(vec![u8::from(exists)]),
            });
            Ok(exists)
        }
        Err(err) => {
            log.push(encode_port_error_event("fs.exists", &norm, &err));
            Err(err)
        }
    }
}

pub(crate) fn record_stdin_bytes(
    log: &mut ReplayLog,
    res: Result<Vec<u8>, PortError>,
) -> Result<Vec<u8>, PortError> {
    match res {
        Ok(bytes) => {
            log.push(ReplayEvent::FileRead {
                path: "__stdin_bytes__".to_owned(),
                content: Some(bytes.clone()),
            });
            Ok(bytes)
        }
        Err(err) => {
            log.push(encode_port_error_event("stdin.read_bytes", "", &err));
            Err(err)
        }
    }
}

pub(crate) fn record_log_write(
    log: &mut ReplayLog,
    message: &str,
    res: Result<(), PortError>,
) -> Result<(), PortError> {
    match res {
        Ok(()) => {
            log.push(ReplayEvent::Log(LogEvent {
                mode: LogMode::Precise,
                keypath: Vec::new(),
                rendered: message.to_owned(),
                discarded: false,
            }));
            Ok(())
        }
        Err(err) => {
            log.push(encode_port_error_event("log.write", "log", &err));
            Err(err)
        }
    }
}

pub(crate) fn record_proc_run(
    log: &mut ReplayLog,
    exe: &str,
    args: &[String],
    res: Result<(i32, Vec<u8>, Vec<u8>), PortError>,
) -> Result<(i32, Vec<u8>, Vec<u8>), PortError> {
    match res {
        Ok((code, stdout, stderr)) => {
            log.push(ReplayEvent::Proc(ProcEvent {
                executable: exe.to_owned(),
                args: args.to_vec(),
                stdout: stdout.clone(),
                stderr: stderr.clone(),
                status: if code == 0 {
                    ProcStatus::Ok
                } else {
                    ProcStatus::Exit(
                        ExitCode::from_raw(code).unwrap_or_else(|| ExitCode::from_u8(1)),
                    )
                },
            }));
            Ok((code, stdout, stderr))
        }
        Err(err) => {
            log.push(encode_port_error_event("proc.run", exe, &err));
            Err(err)
        }
    }
}

pub(crate) fn record_net_u64(
    log: &mut ReplayLog,
    op: ReplayNetOp,
    addr: &str,
    res: Result<u64, PortError>,
) -> Result<u64, PortError> {
    match res {
        Ok(id) => {
            log.push(ReplayEvent::Net(NetEvent {
                op,
                addr: addr.to_owned(),
                payload: id.to_le_bytes().to_vec(),
                ack: PortAck::Ok,
            }));
            Ok(id)
        }
        Err(err) => {
            log.push(encode_port_error_event("net.op", addr, &err));
            Err(err)
        }
    }
}

pub(crate) fn record_net_bytes(
    log: &mut ReplayLog,
    op: ReplayNetOp,
    addr: &str,
    res: Result<Vec<u8>, PortError>,
) -> Result<Vec<u8>, PortError> {
    match res {
        Ok(bytes) => {
            log.push(ReplayEvent::Net(NetEvent {
                op,
                addr: addr.to_owned(),
                payload: bytes.clone(),
                ack: PortAck::Ok,
            }));
            Ok(bytes)
        }
        Err(err) => {
            log.push(encode_port_error_event("net.op", addr, &err));
            Err(err)
        }
    }
}

pub(crate) fn record_net_udp_recv(
    log: &mut ReplayLog,
    tag: &str,
    res: Result<(String, Vec<u8>), PortError>,
) -> Result<(String, Vec<u8>), PortError> {
    match res {
        Ok((peer, data)) => {
            let mut framed = Vec::with_capacity(4 + peer.len() + data.len());
            framed.extend_from_slice(&(peer.len() as u32).to_le_bytes());
            framed.extend_from_slice(peer.as_bytes());
            framed.extend_from_slice(&data);
            log.push(ReplayEvent::Net(NetEvent {
                op: ReplayNetOp::UdpRecv,
                addr: tag.to_owned(),
                payload: framed,
                ack: PortAck::Ok,
            }));
            Ok((peer, data))
        }
        Err(err) => {
            log.push(encode_port_error_event("net.op", tag, &err));
            Err(err)
        }
    }
}

pub(crate) fn record_net_send(
    log: &mut ReplayLog,
    op: ReplayNetOp,
    addr: &str,
    sent: &[u8],
    res: Result<usize, PortError>,
) -> Result<usize, PortError> {
    match res {
        Ok(n) => {
            let mut payload = Vec::with_capacity(8 + sent.len());
            payload.extend_from_slice(&(n as u64).to_le_bytes());
            payload.extend_from_slice(sent);
            log.push(ReplayEvent::Net(NetEvent {
                op,
                addr: addr.to_owned(),
                payload,
                ack: PortAck::Ok,
            }));
            Ok(n)
        }
        Err(err) => {
            log.push(encode_port_error_event("net.op", addr, &err));
            Err(err)
        }
    }
}
