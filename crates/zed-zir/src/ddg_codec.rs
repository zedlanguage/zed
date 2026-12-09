//! Versioned binary encoder and bounds-checked anti-OOM decoder for
//! [`ZirModule::ddg_ranks`] and attached specialized ZIR plans (`F-13`).

#![forbid(unsafe_code)]

use zed_intern::Interner;

use crate::codec_bin_dec_reader::BinReader;
use crate::codec_bin_nodes::{
    write_bytes_prefixed, write_len, write_opt_u32, write_u16, write_u32, write_u64,
};
use crate::ddg_rank::{DdgEdgeRank, ValueDdgRank, VersionRank};
use crate::error::{CodecError, ZirError};
use crate::frames_codec::{decode_frame_window_plan, encode_frame_window_plan};
use crate::ir::{ValueId, ZirModule};
use crate::patch_codec::{
    decode_patch_plan, decode_splice_plan, encode_patch_plan, encode_splice_plan,
};
use crate::stream_ir_codec::{decode_stream_plan, encode_stream_plan};
use crate::theta_codec::{decode_theta_plan, encode_theta_plan};

/// Appends the binary `ddg_ranks` section to `out`.
pub(crate) fn write_ddg_ranks(out: &mut Vec<u8>, module: &ZirModule) {
    write_len(out, module.ddg_ranks.len());
    for entry in &module.ddg_ranks {
        write_u32(out, entry.value.0);
        write_opt_u32(out, entry.source.map(|v| v.0));
        out.push(entry.edge_rank.tag());
        match entry.edge_rank {
            DdgEdgeRank::Tier1Static | DdgEdgeRank::Tier2BranchInduced => {}
            DdgEdgeRank::Tier2VersionedRead { ver_epoch } => write_u64(out, ver_epoch),
            DdgEdgeRank::Tier2DisjointWrite { witness_id } => write_u32(out, witness_id),
            DdgEdgeRank::Tier3GenLag {
                min_lag,
                max_window,
            } => {
                write_u32(out, min_lag);
                write_u32(out, max_window);
            }
            DdgEdgeRank::Tier3Hyperplane { schedule_id } => write_u32(out, schedule_id),
            DdgEdgeRank::Tier3RecCall { scc_id } => write_u32(out, scc_id),
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope,
                min_delay,
            } => {
                write_u16(out, delta_scope);
                write_u32(out, min_delay);
            }
        }
        write_u64(out, entry.version_rank.epoch);
        write_u64(out, entry.version_rank.step);
    }
}

/// Decodes the bounds-checked binary `ddg_ranks` section into `module.ddg_ranks`.
pub(crate) fn read_ddg_ranks(
    r: &mut BinReader<'_>,
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let count = r.read_count(22)?;
    module.ddg_ranks.reserve(count);
    for _ in 0..count {
        let value = ValueId(r.read_u32()?);
        let source = r.read_opt_u32()?.map(ValueId);
        let off = r.pos;
        let edge_rank = match r.read_u8()? {
            0 => DdgEdgeRank::Tier1Static,
            1 => DdgEdgeRank::Tier2BranchInduced,
            2 => DdgEdgeRank::Tier2VersionedRead {
                ver_epoch: r.read_u64()?,
            },
            3 => DdgEdgeRank::Tier2DisjointWrite {
                witness_id: r.read_u32()?,
            },
            4 => DdgEdgeRank::Tier3GenLag {
                min_lag: r.read_u32()?,
                max_window: r.read_u32()?,
            },
            5 => DdgEdgeRank::Tier3Hyperplane {
                schedule_id: r.read_u32()?,
            },
            6 => DdgEdgeRank::Tier3RecCall {
                scc_id: r.read_u32()?,
            },
            7 => DdgEdgeRank::Tier3WaveDelay {
                delta_scope: r.read_u16()?,
                min_delay: r.read_u32()?,
            },
            tag => {
                return Err(CodecError::UnknownTag {
                    offset: off,
                    what: "ddg_edge_rank",
                    tag,
                });
            }
        };
        let epoch = r.read_u64()?;
        let step = r.read_u64()?;
        module.ddg_ranks.push(ValueDdgRank {
            value,
            source,
            edge_rank,
            version_rank: VersionRank::new(epoch, step),
        });
    }
    Ok(())
}

/// Appends all 5 attached plan tables (`theta`, `frame`, `patch`, `splice`, `stream`).
pub(crate) fn write_attached_plans(out: &mut Vec<u8>, module: &ZirModule, interner: &Interner) {
    write_len(out, module.theta_plans.len());
    for p in &module.theta_plans {
        write_bytes_prefixed(out, &encode_theta_plan(p, interner));
    }
    write_len(out, module.frame_plans.len());
    for p in &module.frame_plans {
        write_bytes_prefixed(out, &encode_frame_window_plan(p, interner));
    }
    write_len(out, module.patch_plans.len());
    for p in &module.patch_plans {
        write_bytes_prefixed(out, &encode_patch_plan(p, interner));
    }
    write_len(out, module.splice_plans.len());
    for p in &module.splice_plans {
        write_bytes_prefixed(out, &encode_splice_plan(p, interner));
    }
    write_len(out, module.stream_plans.len());
    for p in &module.stream_plans {
        write_bytes_prefixed(out, &encode_stream_plan(p));
    }
}

/// Decodes all 5 attached plan tables into `module` with anti-OOM bounds checks.
pub(crate) fn read_attached_plans(
    r: &mut BinReader<'_>,
    interner: &mut Interner,
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let t_count = r.read_count(8)?;
    module.theta_plans.reserve(t_count);
    for idx in 0..t_count {
        let raw = read_plan_bytes(r)?;
        let plan = decode_theta_plan(raw, interner).map_err(|e| plan_err("theta_plan", idx, e))?;
        module.theta_plans.push(plan);
    }

    let f_count = r.read_count(8)?;
    module.frame_plans.reserve(f_count);
    for idx in 0..f_count {
        let raw = read_plan_bytes(r)?;
        let plan =
            decode_frame_window_plan(raw, interner).map_err(|e| plan_err("frame_plan", idx, e))?;
        module.frame_plans.push(plan);
    }

    let p_count = r.read_count(8)?;
    module.patch_plans.reserve(p_count);
    for idx in 0..p_count {
        let raw = read_plan_bytes(r)?;
        let plan = decode_patch_plan(raw, interner).map_err(|e| plan_err("patch_plan", idx, e))?;
        module.patch_plans.push(plan);
    }

    let s_count = r.read_count(8)?;
    module.splice_plans.reserve(s_count);
    for idx in 0..s_count {
        let raw = read_plan_bytes(r)?;
        let plan =
            decode_splice_plan(raw, interner).map_err(|e| plan_err("splice_plan", idx, e))?;
        module.splice_plans.push(plan);
    }

    let st_count = r.read_count(8)?;
    module.stream_plans.reserve(st_count);
    for idx in 0..st_count {
        let raw = read_plan_bytes(r)?;
        module
            .stream_plans
            .push(decode_stream_plan(raw).map_err(|error| match error {
                CodecError::Validation(ZirError::InvalidAttachedPlan { detail, .. }) => {
                    CodecError::Validation(ZirError::InvalidAttachedPlan {
                        kind: "stream_plan",
                        index: idx,
                        detail,
                    })
                }
                other => plan_err("stream_plan", idx, other),
            })?);
    }
    Ok(())
}

fn read_plan_bytes<'a>(r: &mut BinReader<'a>) -> Result<&'a [u8], CodecError> {
    let len = r.read_count(1)?;
    r.read_slice(len)
}

fn plan_err(kind: &'static str, index: usize, err: impl std::fmt::Display) -> CodecError {
    CodecError::Validation(ZirError::InvalidAttachedPlan {
        kind,
        index,
        detail: err.to_string(),
    })
}
