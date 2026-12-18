//! Child-side strictly iterative framed RPC worker loop (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::io::{Read, Write};

use crate::ffi_handle::HandleId;

use super::config::LauncherMode;
use super::error::IsolateFailure;
use super::ipc::{IsolateFrame, IsolateFrameKind, read_frame, write_frame};
use super::sandbox::decode_sandbox_policy_bytes;
use super::sys_linux::open_child_ipc_files;
use super::sys_sandbox::apply_child_sandbox;

/// Result produced by a worker handler for one [`IsolateFrameKind::Request`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WorkerDispatchResult {
    /// Successful reply carrying `FfiArenaBuf` (or opaque) response bytes.
    Ok(Vec<u8>),
    /// Contained logical fault surfaced back to the host without killing the worker.
    Fault(String),
}

/// Strictly iterative, `#![forbid(unsafe_code)]` worker RPC loop over any `Read`/`Write` pair.
pub fn serve_worker_io<R, W, F>(
    reader: &mut R,
    writer: &mut W,
    max_payload_bytes: usize,
    mut handler: F,
) -> Result<usize, IsolateFailure>
where
    R: Read,
    W: Write,
    F: FnMut(u32, &[HandleId], &[u8]) -> WorkerDispatchResult,
{
    serve_worker_io_dyn(reader, writer, max_payload_bytes, &mut handler)
}

type DispatchFn<'a> = &'a mut dyn FnMut(u32, &[HandleId], &[u8]) -> WorkerDispatchResult;

fn serve_worker_io_dyn(
    mut reader: &mut dyn Read,
    mut writer: &mut dyn Write,
    max_payload_bytes: usize,
    handler: DispatchFn<'_>,
) -> Result<usize, IsolateFailure> {
    let mut handled = 0usize;
    loop {
        let frame = match read_frame(&mut reader, max_payload_bytes) {
            Ok(f) => f,
            Err(IsolateFailure::Lost { .. }) => break,
            Err(err) => return Err(err),
        };
        match frame.kind {
            IsolateFrameKind::Shutdown => break,
            IsolateFrameKind::Request => {
                handled += 1;
                let reply = match handler(frame.opcode, &frame.handles, &frame.payload) {
                    WorkerDispatchResult::Ok(bytes) => IsolateFrame::new(
                        IsolateFrameKind::ResponseOk,
                        frame.seq,
                        frame.opcode,
                        Vec::new(),
                        bytes,
                    ),
                    WorkerDispatchResult::Fault(msg) => IsolateFrame::new(
                        IsolateFrameKind::ResponseFault,
                        frame.seq,
                        frame.opcode,
                        Vec::new(),
                        msg.into_bytes(),
                    ),
                };
                write_frame(&mut writer, &reply, max_payload_bytes)?;
            }
            other => {
                let err_reply = IsolateFrame::new(
                    IsolateFrameKind::ResponseFault,
                    frame.seq,
                    frame.opcode,
                    Vec::new(),
                    format!("unexpected worker frame kind {other:?}").into_bytes(),
                );
                write_frame(&mut writer, &err_reply, max_payload_bytes)?;
            }
        }
    }
    Ok(handled)
}

/// Child-process entrypoint: reads `Init` policy from fd `3`, enforces kernel sandbox
/// (`PR_SET_DUMPABLE=0`, `setrlimit`, `NO_NEW_PRIVS`, Landlock, seccomp-bpf), replies
/// with `Handshake` [`super::SandboxReport`] on fd `4`, and runs [`serve_worker_io`].
pub fn run_child_worker_ipc_fds<F>(
    max_payload_bytes: usize,
    mut handler: F,
) -> Result<usize, IsolateFailure>
where
    F: FnMut(u32, &[HandleId], &[u8]) -> WorkerDispatchResult,
{
    let (mut rx, mut tx) = open_child_ipc_files();
    run_child_worker_over(&mut rx, &mut tx, max_payload_bytes, &mut handler)
}

pub(super) fn run_child_worker_over(
    rx: &mut dyn Read,
    tx: &mut dyn Write,
    max_payload_bytes: usize,
    handler: DispatchFn<'_>,
) -> Result<usize, IsolateFailure> {
    run_child_worker_over_with(rx, tx, max_payload_bytes, handler, apply_child_sandbox)
}

pub(super) fn run_child_worker_over_with(
    mut rx: &mut dyn Read,
    mut tx: &mut dyn Write,
    max_payload_bytes: usize,
    handler: DispatchFn<'_>,
    apply_sb: fn(
        &super::sandbox::CompiledSandboxPolicy,
        LauncherMode,
    ) -> Result<super::config::SandboxReport, IsolateFailure>,
) -> Result<usize, IsolateFailure> {
    let init = read_frame(&mut rx, max_payload_bytes)?;
    if init.kind != IsolateFrameKind::Init {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("expected Init frame, got {:?}", init.kind),
        });
    }
    let launcher_used =
        LauncherMode::from_tag(init.opcode as u8).unwrap_or(LauncherMode::SelfExeFallback);
    let policy = decode_sandbox_policy_bytes(&init.payload)?;
    match apply_sb(&policy, launcher_used) {
        Ok(report) => {
            let hs = IsolateFrame::new(
                IsolateFrameKind::Handshake,
                init.seq,
                0,
                Vec::new(),
                report.to_wire_bytes().to_vec(),
            );
            write_frame(&mut tx, &hs, max_payload_bytes)?;
        }
        Err(err) => {
            let fault = IsolateFrame::new(
                IsolateFrameKind::ResponseFault,
                init.seq,
                0,
                Vec::new(),
                err.to_string().into_bytes(),
            );
            let _ = write_frame(&mut tx, &fault, max_payload_bytes);
            return Err(err);
        }
    }
    serve_worker_io_dyn(rx, tx, max_payload_bytes, handler)
}
