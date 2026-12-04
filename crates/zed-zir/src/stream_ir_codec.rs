//! Versioned, bounds-checked, anti-OOM binary codec for [`StreamPlan`]
//! (`R5-03/ddg-zir-ir`).
//!
//! Encodes all 17 [`StreamStageKind`] variants (including `EnterScope`,
//! `LeaveScope`, and `NestedFixFeedback`) and runs [`validate_stream_plan`]
//! fail-closed on decode.

#![forbid(unsafe_code)]

use crate::codec_bin_dec_reader::BinReader;
use crate::codec_bin_nodes::{write_len, write_u16, write_u32, write_u64};
use crate::error::{CodecError, ZirError};
use crate::stream_ir::{
    FusedChainStep, FusedTerminalFold, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    WaveScopeDepth, validate_stream_plan,
};
use crate::stream_ir_codec_ops::{
    read_effect, read_fold_op, read_inv, read_key_extractor, read_map_op, read_order, read_pred_op,
    read_witness, write_effect, write_fold_op, write_inv, write_key_extractor, write_map_op,
    write_order, write_pred_op, write_witness,
};

/// Magic bytes identifying a canonical [`StreamPlan`] binary payload.
pub const STREAM_CODEC_MAGIC: [u8; 4] = *b"ZSTP";

/// Current binary format version for [`StreamPlan`].
pub const STREAM_CODEC_VERSION: u16 = 1;

/// Encodes `plan` into a canonical versioned binary payload.
#[must_use]
pub fn encode_stream_plan(plan: &StreamPlan) -> Vec<u8> {
    let mut out = Vec::with_capacity(64 + plan.stages.len() * 24 + plan.outputs.len() * 4);
    out.extend_from_slice(&STREAM_CODEC_MAGIC);
    write_u16(&mut out, STREAM_CODEC_VERSION);
    write_len(&mut out, plan.stages.len());
    for st in &plan.stages {
        write_u32(&mut out, st.id.0);
        write_u32(&mut out, st.region_id);
        write_u16(&mut out, st.scope.0);
        write_order(&mut out, st.order);
        write_effect(&mut out, st.effect);
        write_stage_kind(&mut out, &st.kind);
    }
    write_len(&mut out, plan.outputs.len());
    for out_id in &plan.outputs {
        write_u32(&mut out, out_id.0);
    }
    out
}

/// Decodes and structurally validates a [`StreamPlan`] from canonical binary bytes.
pub fn decode_stream_plan(bytes: &[u8]) -> Result<StreamPlan, CodecError> {
    let mut r = BinReader::new(bytes);
    if r.read_slice(4)? != STREAM_CODEC_MAGIC {
        return Err(CodecError::InvalidMagic);
    }
    let version = r.read_u16()?;
    if version != STREAM_CODEC_VERSION {
        return Err(CodecError::UnsupportedVersion { version });
    }
    let stage_count = r.read_count(12)?;
    let mut stages = Vec::with_capacity(stage_count);
    for _ in 0..stage_count {
        let id = StreamStageId(r.read_u32()?);
        let region_id = r.read_u32()?;
        let scope = WaveScopeDepth(r.read_u16()?);
        let order = read_order(&mut r)?;
        let effect = read_effect(&mut r)?;
        let kind = read_stage_kind(&mut r)?;
        stages.push(StreamStage {
            id,
            region_id,
            scope,
            order,
            effect,
            kind,
        });
    }
    let out_count = r.read_count(4)?;
    let mut outputs = Vec::with_capacity(out_count);
    for _ in 0..out_count {
        outputs.push(StreamStageId(r.read_u32()?));
    }
    if r.remaining() != 0 {
        return Err(CodecError::TrailingBytes {
            remaining: r.remaining(),
        });
    }
    let plan = StreamPlan { stages, outputs };
    validate_stream_plan(&plan).map_err(|e| {
        CodecError::Validation(ZirError::InvalidAttachedPlan {
            kind: "stream_plan",
            index: 0,
            detail: e.to_string(),
        })
    })?;
    Ok(plan)
}

fn write_stage_kind(out: &mut Vec<u8>, kind: &StreamStageKind) {
    match kind {
        StreamStageKind::Source {
            source_id,
            initially_distinct,
        } => {
            out.push(0);
            write_u32(out, *source_id);
            out.push(u8::from(*initially_distinct));
        }
        StreamStageKind::Map {
            input,
            op,
            invertibility,
            witness,
        } => {
            out.push(1);
            write_u32(out, input.0);
            write_map_op(out, *op);
            write_inv(out, *invertibility);
            write_witness(out, witness.as_ref());
        }
        StreamStageKind::Where { input, pred } => {
            out.push(2);
            write_u32(out, input.0);
            write_pred_op(out, *pred);
        }
        StreamStageKind::FlatMap {
            input,
            fanout_bound,
            op,
        } => {
            out.push(3);
            write_u32(out, input.0);
            match fanout_bound {
                None => out.push(0),
                Some(b) => {
                    out.push(1);
                    write_u32(out, *b);
                }
            }
            write_map_op(out, *op);
        }
        StreamStageKind::Distinct { input } => {
            out.push(4);
            write_u32(out, input.0);
        }
        StreamStageKind::Delay { input, depth } => {
            out.push(5);
            write_u32(out, input.0);
            write_u32(out, *depth);
        }
        StreamStageKind::Integrate { input } => {
            out.push(6);
            write_u32(out, input.0);
        }
        StreamStageKind::Differentiate { input } => {
            out.push(7);
            write_u32(out, input.0);
        }
        _ => write_stage_kind_hi(out, kind),
    }
}

fn write_stage_kind_hi(out: &mut Vec<u8>, kind: &StreamStageKind) {
    match kind {
        StreamStageKind::Arrangement {
            input,
            key_extractor,
            order,
            scope,
        } => {
            out.push(8);
            write_u32(out, input.0);
            write_key_extractor(out, *key_extractor);
            write_order(out, *order);
            write_u16(out, scope.0);
        }
        StreamStageKind::StreamJoin {
            left,
            right,
            one_sided_left_ephemeral,
        } => {
            out.push(9);
            write_u32(out, left.0);
            write_u32(out, right.0);
            out.push(u8::from(*one_sided_left_ephemeral));
        }
        StreamStageKind::StreamSemijoin {
            left,
            right,
            one_sided_left_ephemeral,
        } => {
            out.push(10);
            write_u32(out, left.0);
            write_u32(out, right.0);
            out.push(u8::from(*one_sided_left_ephemeral));
        }
        StreamStageKind::TumblingWindow {
            input,
            width,
            allowed_lateness,
        } => {
            out.push(11);
            write_u32(out, input.0);
            write_u64(out, width.cast_unsigned());
            write_u64(out, allowed_lateness.cast_unsigned());
        }
        StreamStageKind::Fold { input, op } => {
            out.push(12);
            write_u32(out, input.0);
            write_fold_op(out, *op);
        }
        StreamStageKind::FusedPushPull {
            input,
            steps,
            terminal_fold,
        } => write_fused_stage_kind(out, *input, steps, *terminal_fold),
        StreamStageKind::EnterScope { input, inner_scope } => {
            out.push(14);
            write_u32(out, input.0);
            write_u16(out, *inner_scope);
        }
        StreamStageKind::LeaveScope { input } => {
            out.push(15);
            write_u32(out, input.0);
        }
        StreamStageKind::NestedFixFeedback { input, step_inc } => {
            out.push(16);
            write_u32(out, input.0);
            write_u32(out, *step_inc);
        }
        _ => {}
    }
}

fn write_fused_stage_kind(
    out: &mut Vec<u8>,
    input: StreamStageId,
    steps: &[FusedChainStep],
    terminal_fold: Option<FusedTerminalFold>,
) {
    out.push(13);
    write_u32(out, input.0);
    write_len(out, steps.len());
    for step in steps {
        match *step {
            FusedChainStep::Map { op, effect } => {
                out.push(0);
                write_map_op(out, op);
                write_effect(out, effect);
            }
            FusedChainStep::Where { pred, effect } => {
                out.push(1);
                write_pred_op(out, pred);
                write_effect(out, effect);
            }
        }
    }
    match terminal_fold {
        None => out.push(0),
        Some(f) => {
            out.push(1);
            write_fold_op(out, f.op);
            write_effect(out, f.effect);
        }
    }
}

fn read_stage_kind(r: &mut BinReader<'_>) -> Result<StreamStageKind, CodecError> {
    let off = r.pos;
    let tag = r.read_u8()?;
    match tag {
        0 => Ok(StreamStageKind::Source {
            source_id: r.read_u32()?,
            initially_distinct: r.read_bool()?,
        }),
        1 => Ok(StreamStageKind::Map {
            input: StreamStageId(r.read_u32()?),
            op: read_map_op(r)?,
            invertibility: read_inv(r)?,
            witness: read_witness(r)?,
        }),
        2 => Ok(StreamStageKind::Where {
            input: StreamStageId(r.read_u32()?),
            pred: read_pred_op(r)?,
        }),
        3 => Ok(StreamStageKind::FlatMap {
            input: StreamStageId(r.read_u32()?),
            fanout_bound: r.read_opt_u32()?,
            op: read_map_op(r)?,
        }),
        4 => Ok(StreamStageKind::Distinct {
            input: StreamStageId(r.read_u32()?),
        }),
        5 => Ok(StreamStageKind::Delay {
            input: StreamStageId(r.read_u32()?),
            depth: r.read_u32()?,
        }),
        6 => Ok(StreamStageKind::Integrate {
            input: StreamStageId(r.read_u32()?),
        }),
        7 => Ok(StreamStageKind::Differentiate {
            input: StreamStageId(r.read_u32()?),
        }),
        _ => read_stage_kind_hi(r, tag, off),
    }
}

fn read_stage_kind_hi(
    r: &mut BinReader<'_>,
    tag: u8,
    off: usize,
) -> Result<StreamStageKind, CodecError> {
    match tag {
        8 => Ok(StreamStageKind::Arrangement {
            input: StreamStageId(r.read_u32()?),
            key_extractor: read_key_extractor(r)?,
            order: read_order(r)?,
            scope: WaveScopeDepth(r.read_u16()?),
        }),
        9 => Ok(StreamStageKind::StreamJoin {
            left: StreamStageId(r.read_u32()?),
            right: StreamStageId(r.read_u32()?),
            one_sided_left_ephemeral: r.read_bool()?,
        }),
        10 => Ok(StreamStageKind::StreamSemijoin {
            left: StreamStageId(r.read_u32()?),
            right: StreamStageId(r.read_u32()?),
            one_sided_left_ephemeral: r.read_bool()?,
        }),
        11 => Ok(StreamStageKind::TumblingWindow {
            input: StreamStageId(r.read_u32()?),
            width: r.read_i64()?,
            allowed_lateness: r.read_i64()?,
        }),
        12 => Ok(StreamStageKind::Fold {
            input: StreamStageId(r.read_u32()?),
            op: read_fold_op(r)?,
        }),
        13 => read_fused_stage_kind(r),
        14 => Ok(StreamStageKind::EnterScope {
            input: StreamStageId(r.read_u32()?),
            inner_scope: r.read_u16()?,
        }),
        15 => Ok(StreamStageKind::LeaveScope {
            input: StreamStageId(r.read_u32()?),
        }),
        16 => Ok(StreamStageKind::NestedFixFeedback {
            input: StreamStageId(r.read_u32()?),
            step_inc: r.read_u32()?,
        }),
        _ => Err(CodecError::UnknownTag {
            offset: off,
            what: "stream_stage_kind",
            tag,
        }),
    }
}

fn read_fused_stage_kind(r: &mut BinReader<'_>) -> Result<StreamStageKind, CodecError> {
    let input = StreamStageId(r.read_u32()?);
    let count = r.read_count(3)?;
    let mut steps = Vec::with_capacity(count);
    for _ in 0..count {
        let s_off = r.pos;
        let step = match r.read_u8()? {
            0 => FusedChainStep::Map {
                op: read_map_op(r)?,
                effect: read_effect(r)?,
            },
            1 => FusedChainStep::Where {
                pred: read_pred_op(r)?,
                effect: read_effect(r)?,
            },
            tag => {
                return Err(CodecError::UnknownTag {
                    offset: s_off,
                    what: "fused_chain_step",
                    tag,
                });
            }
        };
        steps.push(step);
    }
    let f_off = r.pos;
    let terminal_fold = match r.read_u8()? {
        0 => None,
        1 => Some(FusedTerminalFold {
            op: read_fold_op(r)?,
            effect: read_effect(r)?,
        }),
        tag => {
            return Err(CodecError::UnknownTag {
                offset: f_off,
                what: "opt_fused_fold",
                tag,
            });
        }
    };
    Ok(StreamStageKind::FusedPushPull {
        input,
        steps,
        terminal_fold,
    })
}
