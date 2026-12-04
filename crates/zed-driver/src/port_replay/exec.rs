//! Per-step wave recording, strict offline replay, and post-boundary live
//! continuation helpers for [`super::record_waves`] and [`super::replay_waves`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::net::SocketAddr;

use zed_rt::port_fs::DirEdit;
use zed_rt::port_log::{LogKeypath, LogMode};
use zed_rt::port_proc::SpawnSpec;
use zed_rt::{
    FsDirEvent, LogEvent, MockPortHost, NetEvent, PolicyClock, PolicyEvent, PortError, ProcEvent,
    RandomEvent, RecordingHost, ReplayFsDirOp, ReplayHost, ReplayNetOp, ReplayPolicyKind,
    ReplayPolicyOutcome, ReplayWaveStamp, RtPortHost, builtin_atom,
};

use crate::DriverError;

use super::{WaveBatch, WaveOutcome, WaveScriptStep};

pub(super) fn execute_recorded_step(
    rec: &mut RecordingHost<MockPortHost>,
    step: &WaveScriptStep,
    out: &mut WaveOutcome,
) -> Result<(), DriverError> {
    match step {
        WaveScriptStep::Stdout(bytes) => {
            rec.stdout_write(bytes)?;
            out.stdout.extend_from_slice(bytes);
            Ok(())
        }
        WaveScriptStep::Stderr(bytes) => {
            rec.stderr_write(bytes)?;
            out.stderr.extend_from_slice(bytes);
            Ok(())
        }
        WaveScriptStep::FileRead { path } => match rec.file_read(path) {
            Ok(data) => {
                out.read_bytes.push(data);
                Ok(())
            }
            Err(PortError::NotFound { .. }) => {
                out.failure_atoms.push(builtin_atom::NOT_FOUND);
                Ok(())
            }
            Err(err) => Err(DriverError::Port(err)),
        },
        WaveScriptStep::FileWrite { path, bytes } => Ok(rec.file_write(path, bytes)?),
        WaveScriptStep::Clock => {
            out.clock_ns.push(rec.clock_now()?.monotonic_ns);
            Ok(())
        }
        WaveScriptStep::FsList { path } => record_fs_list(rec, path, out),
        WaveScriptStep::FsEdit { path, edit } => record_fs_edit(rec, path, *edit, out),
        WaveScriptStep::FsDelete { path } => record_fs_delete(rec, path, out),
        WaveScriptStep::NetSend { addr, bytes } => record_net_send(rec, *addr, bytes, out),
        WaveScriptStep::ProcRun { spec } => record_proc_run(rec, spec, out),
        WaveScriptStep::Log { keypath, message } => record_log_step(rec, keypath, message),
        WaveScriptStep::Random { keypath, len } => {
            let (draw_index, bytes) = rec.inner_mut().draw_random(keypath, *len);
            rec.record_random(RandomEvent {
                keypath: keypath.clone(),
                draw_index,
                bytes: bytes.clone(),
            });
            out.random_draws.push(bytes);
            Ok(())
        }
        WaveScriptStep::PolicyCheck {
            kind,
            target,
            outcome,
        } => {
            record_policy_step(rec, *kind, target, *outcome, out);
            Ok(())
        }
    }
}

fn record_fs_list(
    rec: &mut RecordingHost<MockPortHost>,
    path: &str,
    out: &mut WaveOutcome,
) -> Result<(), DriverError> {
    let norm = rec.caps().check_read_path(path)?;
    match rec.inner_mut().list_dir(&norm) {
        Ok(entries) => {
            rec.record_fs_dir(FsDirEvent {
                op: ReplayFsDirOp::List,
                path: norm,
                entries: entries.clone(),
                reason: None,
            });
            out.dir_entries.push(entries);
        }
        Err(err) => {
            let reason = err.reason();
            rec.record_fs_dir(FsDirEvent {
                op: ReplayFsDirOp::List,
                path: norm,
                entries: Vec::new(),
                reason: Some(reason),
            });
            out.failure_atoms.push(reason.atom_id());
        }
    }
    Ok(())
}

fn record_fs_edit(
    rec: &mut RecordingHost<MockPortHost>,
    path: &str,
    edit: DirEdit,
    out: &mut WaveOutcome,
) -> Result<(), DriverError> {
    let norm = rec.caps().check_write_path(path)?;
    let reason = rec
        .inner_mut()
        .edit_dir(&norm, edit)
        .err()
        .map(|e| e.reason());
    rec.record_fs_dir(FsDirEvent {
        op: ReplayFsDirOp::Edit(edit),
        path: norm,
        entries: Vec::new(),
        reason,
    });
    if let Some(r) = reason {
        out.failure_atoms.push(r.atom_id());
    }
    Ok(())
}

fn record_fs_delete(
    rec: &mut RecordingHost<MockPortHost>,
    path: &str,
    out: &mut WaveOutcome,
) -> Result<(), DriverError> {
    let norm = rec.caps().check_write_path(path)?;
    let reason = rec.inner_mut().delete_file(&norm).err().map(|e| e.reason());
    rec.record_fs_dir(FsDirEvent {
        op: ReplayFsDirOp::Delete,
        path: norm,
        entries: Vec::new(),
        reason,
    });
    if let Some(r) = reason {
        out.failure_atoms.push(r.atom_id());
    }
    Ok(())
}

fn record_net_send(
    rec: &mut RecordingHost<MockPortHost>,
    addr: SocketAddr,
    bytes: &[u8],
    out: &mut WaveOutcome,
) -> Result<(), DriverError> {
    let ack = rec
        .inner_mut()
        .tcp_send(addr, bytes)
        .map_err(|e| DriverError::Port(e.to_port_error()))?;
    rec.record_net(NetEvent {
        op: ReplayNetOp::TcpSend,
        addr: addr.to_string(),
        payload: bytes.to_vec(),
        ack,
    });
    out.net_acks.push(ack);
    Ok(())
}

fn record_proc_run(
    rec: &mut RecordingHost<MockPortHost>,
    spec: &SpawnSpec,
    out: &mut WaveOutcome,
) -> Result<(), DriverError> {
    let env_keys: Vec<&str> = spec.env.keys().map(String::as_str).collect();
    let norm_exe = rec.caps().check_proc_spawn(&spec.executable, &env_keys)?;
    let run = rec
        .inner_mut()
        .run_proc(spec)
        .map_err(|e| DriverError::Port(e.to_port_error()))?;
    rec.record_proc(ProcEvent {
        executable: norm_exe,
        args: spec.args.clone(),
        stdout: run.stdout.clone(),
        stderr: run.stderr.clone(),
        status: run.status,
    });
    out.proc_outputs.push(run);
    Ok(())
}

fn record_log_step(
    rec: &mut RecordingHost<MockPortHost>,
    keypath: &[u64],
    message: &str,
) -> Result<(), DriverError> {
    let mode = rec.inner().logger().mode();
    rec.inner_mut()
        .log_message(LogKeypath::new(keypath.to_vec()), message)
        .map_err(|e| DriverError::Port(e.to_port_error()))?;
    for entry in rec.inner_mut().logger_mut().drain_entries() {
        rec.record_log(LogEvent {
            mode,
            keypath: entry.keypath.as_slice().to_vec(),
            rendered: entry.rendered,
            discarded: entry.discarded,
        });
    }
    Ok(())
}

fn record_policy_step(
    rec: &mut RecordingHost<MockPortHost>,
    kind: ReplayPolicyKind,
    target: &str,
    outcome: ReplayPolicyOutcome,
    out: &mut WaveOutcome,
) {
    let clock_ns = rec.now_monotonic_ns();
    rec.record_policy(PolicyEvent {
        kind,
        target: target.to_owned(),
        clock_ns,
        outcome,
    });
    out.policy_outcomes.push(outcome);
}

pub(super) fn execute_replayed_step(
    rep: &mut ReplayHost,
    step: &WaveScriptStep,
    draw_counters: &mut BTreeMap<Vec<u64>, u64>,
    log_mode: LogMode,
    out: &mut WaveOutcome,
) -> Result<(), DriverError> {
    match step {
        WaveScriptStep::Stdout(bytes) => {
            rep.stdout_write(bytes)?;
            out.stdout.extend_from_slice(bytes);
        }
        WaveScriptStep::Stderr(bytes) => {
            rep.stderr_write(bytes)?;
            out.stderr.extend_from_slice(bytes);
        }
        WaveScriptStep::FileRead { path } => match rep.file_read(path) {
            Ok(data) => out.read_bytes.push(data),
            Err(PortError::NotFound { .. }) => out.failure_atoms.push(builtin_atom::NOT_FOUND),
            Err(err) => return Err(DriverError::Port(err)),
        },
        WaveScriptStep::FileWrite { path, bytes } => rep.file_write(path, bytes)?,
        WaveScriptStep::Clock => out.clock_ns.push(rep.clock_now()?.monotonic_ns),
        WaveScriptStep::FsList { path } => match rep.replay_fs_dir(ReplayFsDirOp::List, path)? {
            Ok(entries) => out.dir_entries.push(entries),
            Err(reason) => out.failure_atoms.push(reason.atom_id()),
        },
        WaveScriptStep::FsEdit { path, edit } => {
            if let Err(reason) = rep.replay_fs_dir(ReplayFsDirOp::Edit(*edit), path)? {
                out.failure_atoms.push(reason.atom_id());
            }
        }
        WaveScriptStep::FsDelete { path } => {
            if let Err(reason) = rep.replay_fs_dir(ReplayFsDirOp::Delete, path)? {
                out.failure_atoms.push(reason.atom_id());
            }
        }
        WaveScriptStep::NetSend { addr, bytes } => {
            let (_, ack) = rep.replay_net(ReplayNetOp::TcpSend, &addr.to_string(), Some(bytes))?;
            out.net_acks.push(ack);
        }
        WaveScriptStep::ProcRun { spec } => {
            out.proc_outputs
                .push(rep.replay_proc(&spec.executable, &spec.args)?);
        }
        WaveScriptStep::Log { keypath, message } => {
            replay_log_step(rep, log_mode, keypath, message)?;
        }
        WaveScriptStep::Random { keypath, len } => {
            let counter = draw_counters.entry(keypath.clone()).or_insert(0);
            let idx = *counter;
            *counter += 1;
            out.random_draws
                .push(rep.replay_random(keypath, idx, *len)?);
        }
        WaveScriptStep::PolicyCheck { kind, target, .. } => {
            let (_, outcome) = rep.replay_policy(*kind, target)?;
            out.policy_outcomes.push(outcome);
        }
    }
    Ok(())
}

fn replay_log_step(
    rep: &mut ReplayHost,
    log_mode: LogMode,
    keypath: &[u64],
    message: &str,
) -> Result<(), DriverError> {
    let mut rendered = String::new();
    LogKeypath::new(keypath.to_vec()).write_prefix(&mut rendered);
    rendered.push(' ');
    zed_rt::port_log::escape_log_text(message, &mut rendered);
    rendered.push('\n');
    Ok(rep.replay_log(log_mode, keypath, &rendered, false)?)
}

pub(super) fn run_live_continuation(
    mut live: MockPortHost,
    min_clock_ns: u64,
    mut prev_wave: Option<ReplayWaveStamp>,
    remaining_waves: &[WaveBatch],
    outcomes: &mut Vec<WaveOutcome>,
) -> Result<usize, DriverError> {
    let delta = min_clock_ns.saturating_sub(live.now_monotonic_ns());
    live.advance_ns(delta);
    let mut live_rec = RecordingHost::new(live);
    for (idx, wave) in remaining_waves.iter().enumerate() {
        super::ensure_monotonic_wave(&mut prev_wave, wave.stamp, idx)?;
        live_rec.begin_wave(wave.stamp, wave.input_digest);
        let mut out = WaveOutcome {
            stamp: wave.stamp,
            ..WaveOutcome::default()
        };
        for step in &wave.steps {
            execute_recorded_step(&mut live_rec, step, &mut out)?;
        }
        outcomes.push(out);
    }
    Ok(remaining_waves.len())
}
