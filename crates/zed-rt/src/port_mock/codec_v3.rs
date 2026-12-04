//! Lossless `ZEDRLOG3` binary encoding and anti-OOM bounds-checked decoding for
//! wave-boundary and R5 port/policy events (`tags 11..=18`).

#![forbid(unsafe_code)]

use crate::port_cap::PortError;
use crate::port_log::LogMode;
use crate::port_proc::{ExitCode, OomCause, ProcStatus};
use crate::replay_codec::ReplayEvent;

use super::codec_v3_io::{
    decode_fs_dir, decode_net, encode_fs_dir, encode_net, push_io_reason, push_store_row,
    push_u64_slice, read_io_reason, read_store_row, read_u64_vec,
};
use super::wire::{
    Decoder, LogEvent, PolicyEvent, ProcEvent, RandomEvent, ReplayPolicyKind, ReplayPolicyOutcome,
    ReplayStoreOp, ReplayWaveStamp, StoreEvent, push_bytes,
};

pub(crate) const TAG_WAVE_BOUNDARY: u8 = 11;
pub(crate) const TAG_FS_DIR: u8 = 12;
pub(crate) const TAG_NET: u8 = 13;
pub(crate) const TAG_PROC: u8 = 14;
pub(crate) const TAG_STORE: u8 = 15;
pub(crate) const TAG_LOG: u8 = 16;
pub(crate) const TAG_RANDOM: u8 = 17;
pub(crate) const TAG_POLICY: u8 = 18;

pub(crate) const fn is_v3_event(ev: &ReplayEvent) -> bool {
    matches!(
        ev,
        ReplayEvent::WaveBoundary { .. }
            | ReplayEvent::FsDir(_)
            | ReplayEvent::Net(_)
            | ReplayEvent::Proc(_)
            | ReplayEvent::Store(_)
            | ReplayEvent::Log(_)
            | ReplayEvent::Random(_)
            | ReplayEvent::Policy(_)
    )
}

pub(crate) const fn is_v3_tag(tag: u8) -> bool {
    matches!(tag, TAG_WAVE_BOUNDARY..=TAG_POLICY)
}

/// Deterministic 64-bit integrity checksum appended to every `ZEDRLOG3` frame so
/// any single-bit flip (including inside recorded inputs or random draws) fails closed.
pub(crate) fn zedrlog3_checksum(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01B3);
    }
    h = (h ^ (h >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h = (h ^ (h >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^ (h >> 31)
}

fn encode_proc(out: &mut Vec<u8>, ev: &ProcEvent) {
    out.push(TAG_PROC);
    push_bytes(out, ev.executable.as_bytes());
    out.extend_from_slice(&(ev.args.len() as u64).to_le_bytes());
    for arg in &ev.args {
        push_bytes(out, arg.as_bytes());
    }
    push_bytes(out, &ev.stdout);
    push_bytes(out, &ev.stderr);
    match ev.status {
        ProcStatus::Ok => out.push(0),
        ProcStatus::Exit(code) => {
            out.push(1);
            out.push(code.code());
        }
        ProcStatus::Signal(sig) => {
            out.push(2);
            out.extend_from_slice(&sig.to_le_bytes());
        }
        ProcStatus::OutOfMemory(cause) => {
            out.push(3);
            out.push(match cause {
                OomCause::Limit => 0,
                OomCause::System => 1,
            });
        }
        ProcStatus::Timeout => out.push(4),
    }
}

fn decode_proc(dec: &mut Decoder<'_>) -> Result<ProcEvent, PortError> {
    let executable = dec.read_string("truncated proc executable")?;
    let argc = dec.read_checked_count(8, "proc arg count exceeds remaining input")?;
    let mut args = Vec::with_capacity(argc.min(4096));
    for _ in 0..argc {
        args.push(dec.read_string("truncated proc arg")?);
    }
    let stdout = dec.read_vec("truncated proc stdout")?;
    let stderr = dec.read_vec("truncated proc stderr")?;
    let st_pos = dec.pos;
    let status = match dec.read_u8("missing proc status tag")? {
        0 => ProcStatus::Ok,
        1 => ProcStatus::Exit(ExitCode::from_u8(dec.read_u8("truncated proc exit code")?)),
        2 => ProcStatus::Signal(dec.read_i32("truncated proc signal")?),
        3 => {
            let cause_pos = dec.pos;
            let cause = match dec.read_u8("missing oom cause tag")? {
                0 => OomCause::Limit,
                1 => OomCause::System,
                _ => {
                    return Err(PortError::CorruptReplayLog {
                        offset: cause_pos,
                        detail: "unknown oom cause tag",
                    });
                }
            };
            ProcStatus::OutOfMemory(cause)
        }
        4 => ProcStatus::Timeout,
        _ => {
            return Err(PortError::CorruptReplayLog {
                offset: st_pos,
                detail: "unknown proc status tag",
            });
        }
    };
    Ok(ProcEvent {
        executable,
        args,
        stdout,
        stderr,
        status,
    })
}

fn encode_store(out: &mut Vec<u8>, ev: &StoreEvent) {
    out.push(TAG_STORE);
    let op_tag = match ev.op {
        ReplayStoreOp::Get => 0u8,
        ReplayStoreOp::CommitPut => 1,
        ReplayStoreOp::CommitDelete => 2,
        ReplayStoreOp::Rollback => 3,
    };
    out.push(op_tag);
    push_bytes(out, ev.key.as_bytes());
    out.extend_from_slice(&ev.generation.to_le_bytes());
    match &ev.row {
        Some(row) => {
            out.push(1);
            push_store_row(out, row);
        }
        None => out.push(0),
    }
    out.push(u8::from(ev.collision));
}

fn decode_store(dec: &mut Decoder<'_>) -> Result<StoreEvent, PortError> {
    let op_pos = dec.pos;
    let op = match dec.read_u8("missing store op tag")? {
        0 => ReplayStoreOp::Get,
        1 => ReplayStoreOp::CommitPut,
        2 => ReplayStoreOp::CommitDelete,
        3 => ReplayStoreOp::Rollback,
        _ => {
            return Err(PortError::CorruptReplayLog {
                offset: op_pos,
                detail: "unknown store op tag",
            });
        }
    };
    let key = dec.read_string("truncated store key")?;
    let generation = dec.read_u64("truncated store generation")?;
    let row = if dec.read_flag("missing store row flag")? {
        Some(read_store_row(dec)?)
    } else {
        None
    };
    let collision = dec.read_flag("missing store collision flag")?;
    Ok(StoreEvent {
        op,
        key,
        generation,
        row,
        collision,
    })
}

fn encode_policy(out: &mut Vec<u8>, ev: &PolicyEvent) {
    out.push(TAG_POLICY);
    let kind_tag = match ev.kind {
        ReplayPolicyKind::Timeout => 0u8,
        ReplayPolicyKind::Retry => 1,
        ReplayPolicyKind::Hedge => 2,
        ReplayPolicyKind::Breaker => 3,
        ReplayPolicyKind::RateLimit => 4,
        ReplayPolicyKind::Bound => 5,
    };
    out.push(kind_tag);
    push_bytes(out, ev.target.as_bytes());
    out.extend_from_slice(&ev.clock_ns.to_le_bytes());
    match ev.outcome {
        ReplayPolicyOutcome::Ok => out.push(0),
        ReplayPolicyOutcome::Timeout => out.push(1),
        ReplayPolicyOutcome::Full => out.push(2),
        ReplayPolicyOutcome::BreakerOpen => out.push(3),
        ReplayPolicyOutcome::RateLimited => out.push(4),
        ReplayPolicyOutcome::IoError(reason) => {
            out.push(5);
            push_io_reason(out, reason);
        }
        ReplayPolicyOutcome::ContractMismatch => out.push(6),
    }
}

fn decode_policy(dec: &mut Decoder<'_>) -> Result<PolicyEvent, PortError> {
    let kind_pos = dec.pos;
    let kind = match dec.read_u8("missing policy kind tag")? {
        0 => ReplayPolicyKind::Timeout,
        1 => ReplayPolicyKind::Retry,
        2 => ReplayPolicyKind::Hedge,
        3 => ReplayPolicyKind::Breaker,
        4 => ReplayPolicyKind::RateLimit,
        5 => ReplayPolicyKind::Bound,
        _ => {
            return Err(PortError::CorruptReplayLog {
                offset: kind_pos,
                detail: "unknown policy kind tag",
            });
        }
    };
    let target = dec.read_string("truncated policy target")?;
    let clock_ns = dec.read_u64("truncated policy clock_ns")?;
    let out_pos = dec.pos;
    let outcome = match dec.read_u8("missing policy outcome tag")? {
        0 => ReplayPolicyOutcome::Ok,
        1 => ReplayPolicyOutcome::Timeout,
        2 => ReplayPolicyOutcome::Full,
        3 => ReplayPolicyOutcome::BreakerOpen,
        4 => ReplayPolicyOutcome::RateLimited,
        5 => ReplayPolicyOutcome::IoError(read_io_reason(dec)?),
        6 => ReplayPolicyOutcome::ContractMismatch,
        _ => {
            return Err(PortError::CorruptReplayLog {
                offset: out_pos,
                detail: "unknown policy outcome tag",
            });
        }
    };
    Ok(PolicyEvent {
        kind,
        target,
        clock_ns,
        outcome,
    })
}

pub(crate) fn encode_v3_event(out: &mut Vec<u8>, ev: &ReplayEvent) {
    match ev {
        ReplayEvent::WaveBoundary {
            stamp,
            input_digest,
        } => {
            out.push(TAG_WAVE_BOUNDARY);
            out.extend_from_slice(&stamp.wave_epoch.to_le_bytes());
            out.extend_from_slice(&stamp.arrival_seq.to_le_bytes());
            out.extend_from_slice(&input_digest.to_le_bytes());
        }
        ReplayEvent::FsDir(ev) => encode_fs_dir(out, ev),
        ReplayEvent::Net(ev) => encode_net(out, ev),
        ReplayEvent::Proc(ev) => encode_proc(out, ev),
        ReplayEvent::Store(ev) => encode_store(out, ev),
        ReplayEvent::Log(ev) => {
            out.push(TAG_LOG);
            out.push(match ev.mode {
                LogMode::Precise => 0,
                LogMode::AsObserved => 1,
            });
            push_u64_slice(out, &ev.keypath);
            push_bytes(out, ev.rendered.as_bytes());
            out.push(u8::from(ev.discarded));
        }
        ReplayEvent::Random(ev) => {
            out.push(TAG_RANDOM);
            push_u64_slice(out, &ev.keypath);
            out.extend_from_slice(&ev.draw_index.to_le_bytes());
            push_bytes(out, &ev.bytes);
        }
        ReplayEvent::Policy(ev) => encode_policy(out, ev),
        _ => {}
    }
}

pub(crate) fn decode_v3_event(
    tag: u8,
    tag_pos: usize,
    dec: &mut Decoder<'_>,
) -> Result<ReplayEvent, PortError> {
    match tag {
        TAG_WAVE_BOUNDARY => Ok(ReplayEvent::WaveBoundary {
            stamp: ReplayWaveStamp {
                wave_epoch: dec.read_u64("truncated wave_epoch")?,
                arrival_seq: dec.read_u64("truncated arrival_seq")?,
            },
            input_digest: dec.read_u64("truncated wave input_digest")?,
        }),
        TAG_FS_DIR => Ok(ReplayEvent::FsDir(decode_fs_dir(dec)?)),
        TAG_NET => Ok(ReplayEvent::Net(decode_net(dec)?)),
        TAG_PROC => Ok(ReplayEvent::Proc(decode_proc(dec)?)),
        TAG_STORE => Ok(ReplayEvent::Store(decode_store(dec)?)),
        TAG_LOG => {
            let mode_pos = dec.pos;
            let mode = match dec.read_u8("missing log mode tag")? {
                0 => LogMode::Precise,
                1 => LogMode::AsObserved,
                _ => {
                    return Err(PortError::CorruptReplayLog {
                        offset: mode_pos,
                        detail: "unknown log mode tag",
                    });
                }
            };
            let keypath = read_u64_vec(dec, "log keypath length exceeds remaining input")?;
            let rendered = dec.read_string("truncated log rendered line")?;
            let discarded = dec.read_flag("missing log discarded flag")?;
            Ok(ReplayEvent::Log(LogEvent {
                mode,
                keypath,
                rendered,
                discarded,
            }))
        }
        TAG_RANDOM => Ok(ReplayEvent::Random(RandomEvent {
            keypath: read_u64_vec(dec, "random keypath length exceeds remaining input")?,
            draw_index: dec.read_u64("truncated random draw_index")?,
            bytes: dec.read_vec("truncated random draw bytes")?,
        })),
        TAG_POLICY => Ok(ReplayEvent::Policy(decode_policy(dec)?)),
        _ => Err(PortError::CorruptReplayLog {
            offset: tag_pos,
            detail: "unknown replay event tag",
        }),
    }
}
