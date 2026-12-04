//! Binary `ZEDRLOG3` encoders and anti-OOM decoders for `IoReason`, `StoreRow`,
//! `FsDirEvent`, and `NetEvent`.

#![forbid(unsafe_code)]

use crate::port_cap::PortError;
use crate::port_fs::{DirEdit, DirEntry, FileKind};
use crate::port_types::{IoReason, PortAck};
use crate::store::{StoreRow, StoreValue};

use super::codec_v3::{TAG_FS_DIR, TAG_NET};
use super::wire::{Decoder, FsDirEvent, NetEvent, ReplayFsDirOp, ReplayNetOp, push_bytes};

pub(crate) fn push_io_reason(out: &mut Vec<u8>, reason: IoReason) {
    match reason {
        IoReason::Other(code) => {
            out.push(16);
            out.extend_from_slice(&code.to_le_bytes());
        }
        unit => {
            let idx = IoReason::UNIT_VARIANTS
                .iter()
                .position(|&candidate| candidate == unit)
                .unwrap_or(0);
            out.push(idx as u8);
        }
    }
}

pub(crate) fn read_io_reason(dec: &mut Decoder<'_>) -> Result<IoReason, PortError> {
    let start = dec.pos;
    let tag = dec.read_u8("missing io_reason tag")?;
    if let Some(&unit) = IoReason::UNIT_VARIANTS.get(usize::from(tag)) {
        return Ok(unit);
    }
    if tag == 16 {
        return Ok(IoReason::Other(dec.read_i32("truncated io_reason code")?));
    }
    Err(PortError::CorruptReplayLog {
        offset: start,
        detail: "unknown io_reason tag",
    })
}

pub(crate) fn push_u64_slice(out: &mut Vec<u8>, items: &[u64]) {
    out.extend_from_slice(&(items.len() as u64).to_le_bytes());
    for &item in items {
        out.extend_from_slice(&item.to_le_bytes());
    }
}

pub(crate) fn read_u64_vec(
    dec: &mut Decoder<'_>,
    detail: &'static str,
) -> Result<Vec<u64>, PortError> {
    let count = dec.read_checked_count(8, detail)?;
    let mut items = Vec::with_capacity(count.min(4096));
    for _ in 0..count {
        items.push(dec.read_u64(detail)?);
    }
    Ok(items)
}

pub(crate) fn push_store_row(out: &mut Vec<u8>, row: &StoreRow) {
    let cols = row.columns();
    out.extend_from_slice(&(cols.len() as u64).to_le_bytes());
    for (name, val) in cols {
        push_bytes(out, name.as_bytes());
        match val {
            StoreValue::Null => out.push(0),
            StoreValue::Bool(b) => {
                out.push(1);
                out.push(u8::from(*b));
            }
            StoreValue::Int(n) => {
                out.push(2);
                out.extend_from_slice(&n.to_le_bytes());
            }
            StoreValue::F64(bits) => {
                out.push(3);
                out.extend_from_slice(&bits.to_le_bytes());
            }
            StoreValue::Utf8(s) => {
                out.push(4);
                push_bytes(out, s.as_bytes());
            }
            StoreValue::Bytes(b) => {
                out.push(5);
                push_bytes(out, b);
            }
            StoreValue::Timestamp(ts) => {
                out.push(6);
                out.extend_from_slice(&ts.to_le_bytes());
            }
        }
    }
}

pub(crate) fn read_store_row(dec: &mut Decoder<'_>) -> Result<StoreRow, PortError> {
    let count = dec.read_checked_count(9, "store row column count exceeds remaining input")?;
    let mut row = StoreRow::new();
    for _ in 0..count {
        let name = dec.read_string("truncated store column name")?;
        let tag_pos = dec.pos;
        let val = match dec.read_u8("missing store value tag")? {
            0 => StoreValue::Null,
            1 => StoreValue::Bool(dec.read_flag("invalid store bool")?),
            2 => StoreValue::Int(dec.read_i64("truncated store int")?),
            3 => StoreValue::F64(dec.read_u64("truncated store f64")?),
            4 => StoreValue::Utf8(dec.read_string("truncated store utf8")?),
            5 => StoreValue::Bytes(dec.read_vec("truncated store bytes")?),
            6 => StoreValue::Timestamp(dec.read_i64("truncated store timestamp")?),
            _ => {
                return Err(PortError::CorruptReplayLog {
                    offset: tag_pos,
                    detail: "unknown store value tag",
                });
            }
        };
        row.set(name, val);
    }
    Ok(row)
}

pub(crate) fn encode_fs_dir(out: &mut Vec<u8>, ev: &FsDirEvent) {
    out.push(TAG_FS_DIR);
    let op_tag = match ev.op {
        ReplayFsDirOp::List => 0u8,
        ReplayFsDirOp::Edit(DirEdit::Create) => 1,
        ReplayFsDirOp::Edit(DirEdit::CreateParents) => 2,
        ReplayFsDirOp::Edit(DirEdit::Remove) => 3,
        ReplayFsDirOp::Edit(DirEdit::RemoveTree) => 4,
        ReplayFsDirOp::Delete => 5,
    };
    out.push(op_tag);
    push_bytes(out, ev.path.as_bytes());
    out.extend_from_slice(&(ev.entries.len() as u64).to_le_bytes());
    for entry in &ev.entries {
        push_bytes(out, entry.name.as_bytes());
        let kind_tag = match entry.kind {
            FileKind::File => 0u8,
            FileKind::Dir => 1,
            FileKind::Link => 2,
            FileKind::Other => 3,
        };
        out.push(kind_tag);
    }
    match ev.reason {
        Some(reason) => {
            out.push(1);
            push_io_reason(out, reason);
        }
        None => out.push(0),
    }
}

pub(crate) fn decode_fs_dir(dec: &mut Decoder<'_>) -> Result<FsDirEvent, PortError> {
    let op_pos = dec.pos;
    let op = match dec.read_u8("missing fs_dir op tag")? {
        0 => ReplayFsDirOp::List,
        1 => ReplayFsDirOp::Edit(DirEdit::Create),
        2 => ReplayFsDirOp::Edit(DirEdit::CreateParents),
        3 => ReplayFsDirOp::Edit(DirEdit::Remove),
        4 => ReplayFsDirOp::Edit(DirEdit::RemoveTree),
        5 => ReplayFsDirOp::Delete,
        _ => {
            return Err(PortError::CorruptReplayLog {
                offset: op_pos,
                detail: "unknown fs_dir op tag",
            });
        }
    };
    let path = dec.read_string("truncated fs_dir path")?;
    let count = dec.read_checked_count(9, "fs_dir entry count exceeds remaining input")?;
    let mut entries = Vec::with_capacity(count.min(4096));
    for _ in 0..count {
        let name = dec.read_string("truncated dir entry name")?;
        let kind_pos = dec.pos;
        let kind = match dec.read_u8("missing dir entry kind")? {
            0 => FileKind::File,
            1 => FileKind::Dir,
            2 => FileKind::Link,
            3 => FileKind::Other,
            _ => {
                return Err(PortError::CorruptReplayLog {
                    offset: kind_pos,
                    detail: "unknown dir entry kind",
                });
            }
        };
        entries.push(DirEntry { name, kind });
    }
    let reason = if dec.read_flag("missing fs_dir reason flag")? {
        Some(read_io_reason(dec)?)
    } else {
        None
    };
    Ok(FsDirEvent {
        op,
        path,
        entries,
        reason,
    })
}

pub(crate) fn encode_net(out: &mut Vec<u8>, ev: &NetEvent) {
    out.push(TAG_NET);
    let op_tag = match ev.op {
        ReplayNetOp::TcpConnect => 0u8,
        ReplayNetOp::TcpListen => 1,
        ReplayNetOp::TcpSend => 2,
        ReplayNetOp::TcpRecv => 3,
        ReplayNetOp::UdpSend => 4,
        ReplayNetOp::UdpRecv => 5,
    };
    out.push(op_tag);
    push_bytes(out, ev.addr.as_bytes());
    push_bytes(out, &ev.payload);
    match ev.ack {
        PortAck::Ok => out.push(0),
        PortAck::IoError(reason) => {
            out.push(1);
            push_io_reason(out, reason);
        }
        PortAck::Timeout => out.push(2),
        PortAck::Full => out.push(3),
    }
}

pub(crate) fn decode_net(dec: &mut Decoder<'_>) -> Result<NetEvent, PortError> {
    let op_pos = dec.pos;
    let op = match dec.read_u8("missing net op tag")? {
        0 => ReplayNetOp::TcpConnect,
        1 => ReplayNetOp::TcpListen,
        2 => ReplayNetOp::TcpSend,
        3 => ReplayNetOp::TcpRecv,
        4 => ReplayNetOp::UdpSend,
        5 => ReplayNetOp::UdpRecv,
        _ => {
            return Err(PortError::CorruptReplayLog {
                offset: op_pos,
                detail: "unknown net op tag",
            });
        }
    };
    let addr = dec.read_string("truncated net addr")?;
    let payload = dec.read_vec("truncated net payload")?;
    let ack_pos = dec.pos;
    let ack = match dec.read_u8("missing net ack tag")? {
        0 => PortAck::Ok,
        1 => PortAck::IoError(read_io_reason(dec)?),
        2 => PortAck::Timeout,
        3 => PortAck::Full,
        _ => {
            return Err(PortError::CorruptReplayLog {
                offset: ack_pos,
                detail: "unknown net ack tag",
            });
        }
    };
    Ok(NetEvent {
        op,
        addr,
        payload,
        ack,
    })
}
