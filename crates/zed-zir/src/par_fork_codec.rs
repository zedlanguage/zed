//! Lossless binary and S-expression text codecs for [`NodeKind::ParFork`],
//! [`NodeKind::DagSchedule`], [`ParForkPlan`], and [`DagSchedulePlan`]
//! (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use crate::codec_bin_dec_reader::BinReader;
use crate::codec_bin_nodes::{
    write_bytes_prefixed, write_len, write_opt_u32, write_u32, write_u64,
};
use crate::codec_text_lex::TextLexer;
use crate::error::{CodecError, ZirError};
use crate::ir::{IdSpan, NodeId, NodeKind, RegionId, ValueId, ZirModule, checked_u32};
use crate::par_fork::{
    DagChunkEdge, DagChunkMeta, DagInputSource, DagSchedulePlan, ForkMode, JoinMode, ParForkPlan,
    WorkQuantum,
};

/// Binary-encodes [`NodeKind::ParFork`] under tag `12`.
pub(crate) fn write_par_fork_bin(
    out: &mut Vec<u8>,
    module: &ZirModule,
    join_mode: JoinMode,
    fork_mode: ForkMode,
    spec_arm_mask: u32,
    branches: IdSpan,
) -> Result<(), CodecError> {
    let slice = module
        .par_fork_branches(branches)
        .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        }))?;
    out.push(12);
    out.push(join_mode.to_tag());
    out.push(fork_mode.to_tag());
    write_u32(out, spec_arm_mask);
    write_len(out, slice.len());
    for &br in slice {
        write_u32(out, br.0);
    }
    Ok(())
}

/// Binary-decodes [`NodeKind::ParFork`] payload after tag `12`.
pub(crate) fn read_par_fork_bin(
    r: &mut BinReader<'_>,
    module: &mut ZirModule,
) -> Result<NodeKind, CodecError> {
    let jm_off = r.pos;
    let jm_tag = r.read_u8()?;
    let join_mode = JoinMode::from_tag(jm_tag).ok_or(CodecError::UnknownTag {
        offset: jm_off,
        what: "join_mode",
        tag: jm_tag,
    })?;
    let fm_off = r.pos;
    let fm_tag = r.read_u8()?;
    let fork_mode = ForkMode::from_tag(fm_tag).ok_or(CodecError::UnknownTag {
        offset: fm_off,
        what: "fork_mode",
        tag: fm_tag,
    })?;
    let spec_arm_mask = r.read_u32()?;
    let count = r.read_count(4)?;
    let start = checked_u32(module.region_pool.len(), "region_pool")?;
    let len = checked_u32(count, "region_pool")?;
    module.region_pool.reserve(count);
    for _ in 0..count {
        module.region_pool.push(RegionId(r.read_u32()?));
    }
    Ok(NodeKind::ParFork {
        join_mode,
        fork_mode,
        spec_arm_mask,
        branches: IdSpan::new(start, len),
    })
}

/// Binary-encodes [`NodeKind::DagSchedule`] under tag `13`.
pub(crate) fn write_dag_schedule_bin(
    out: &mut Vec<u8>,
    module: &ZirModule,
    fork_mode: ForkMode,
    chunks: IdSpan,
    schedule_idx: u32,
) -> Result<(), CodecError> {
    let slice = module
        .dag_schedule_chunks(chunks)
        .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: chunks.start,
            len: chunks.len,
            pool_len: module.region_pool.len(),
        }))?;
    out.push(13);
    out.push(fork_mode.to_tag());
    write_u32(out, schedule_idx);
    write_len(out, slice.len());
    for &ch in slice {
        write_u32(out, ch.0);
    }
    Ok(())
}

/// Binary-decodes [`NodeKind::DagSchedule`] payload after tag `13`.
pub(crate) fn read_dag_schedule_bin(
    r: &mut BinReader<'_>,
    module: &mut ZirModule,
) -> Result<NodeKind, CodecError> {
    let fm_off = r.pos;
    let fm_tag = r.read_u8()?;
    let fork_mode = ForkMode::from_tag(fm_tag).ok_or(CodecError::UnknownTag {
        offset: fm_off,
        what: "fork_mode",
        tag: fm_tag,
    })?;
    let schedule_idx = r.read_u32()?;
    let count = r.read_count(4)?;
    let start = checked_u32(module.region_pool.len(), "region_pool")?;
    let len = checked_u32(count, "region_pool")?;
    module.region_pool.reserve(count);
    for _ in 0..count {
        module.region_pool.push(RegionId(r.read_u32()?));
    }
    Ok(NodeKind::DagSchedule {
        fork_mode,
        chunks: IdSpan::new(start, len),
        schedule_idx,
    })
}

fn write_quantum_bin(out: &mut Vec<u8>, q: WorkQuantum) {
    write_u32(out, q.work_lb_us);
    write_u32(out, q.work_ub_us);
    write_u32(out, q.depth_ub_us);
    write_u64(out, q.alloc_bytes_ub);
    out.push(u8::from(q.super_constant));
}

fn read_quantum_bin(r: &mut BinReader<'_>) -> Result<WorkQuantum, CodecError> {
    Ok(WorkQuantum {
        work_lb_us: r.read_u32()?,
        work_ub_us: r.read_u32()?,
        depth_ub_us: r.read_u32()?,
        alloc_bytes_ub: r.read_u64()?,
        super_constant: r.read_bool()?,
    })
}

/// Encodes one [`ParForkPlan`] into a self-contained byte vector.
#[must_use]
pub fn encode_par_fork_plan(plan: &ParForkPlan) -> Vec<u8> {
    let mut out = Vec::new();
    write_u32(&mut out, plan.node.0);
    write_len(&mut out, plan.branch_quanta.len());
    for &q in &plan.branch_quanta {
        write_quantum_bin(&mut out, q);
    }
    write_opt_u32(&mut out, plan.guard.map(|v| v.0));
    out.push(plan.spec_mem_headroom_pct);
    out.push(u8::from(plan.cryptosafe));
    out
}

/// Decodes one [`ParForkPlan`] with strict anti-OOM bounds checks.
pub fn decode_par_fork_plan(raw: &[u8]) -> Result<ParForkPlan, CodecError> {
    let mut r = BinReader::new(raw);
    let node = NodeId(r.read_u32()?);
    let q_count = r.read_count(21)?;
    let mut branch_quanta = Vec::with_capacity(q_count);
    for _ in 0..q_count {
        branch_quanta.push(read_quantum_bin(&mut r)?);
    }
    let guard = r.read_opt_u32()?.map(ValueId);
    let spec_mem_headroom_pct = r.read_u8()?;
    let cryptosafe = r.read_bool()?;
    if r.remaining() != 0 {
        return Err(CodecError::TrailingBytes {
            remaining: r.remaining(),
        });
    }
    Ok(ParForkPlan {
        node,
        branch_quanta,
        guard,
        spec_mem_headroom_pct,
        cryptosafe,
    })
}

/// Encodes one [`DagSchedulePlan`] into a self-contained byte vector.
#[must_use]
pub fn encode_dag_schedule_plan(plan: &DagSchedulePlan) -> Vec<u8> {
    let mut out = Vec::new();
    write_u32(&mut out, plan.node.0);
    out.push(plan.fork_mode.to_tag());
    write_len(&mut out, plan.chunks.len());
    for ch in &plan.chunks {
        write_u32(&mut out, ch.region.0);
        write_quantum_bin(&mut out, ch.quantum);
        write_u64(&mut out, ch.heft_rank);
        write_u64(&mut out, ch.lpt_rank);
        write_u32(&mut out, ch.heft_lane);
        write_u32(&mut out, ch.result_count);
        write_len(&mut out, ch.input_sources.len());
        for &src in &ch.input_sources {
            match src {
                DagInputSource::OuterInput(slot) => {
                    out.push(0);
                    write_u32(&mut out, slot);
                }
                DagInputSource::ChunkOutput { chunk, result_idx } => {
                    out.push(1);
                    write_u32(&mut out, chunk);
                    write_u32(&mut out, result_idx);
                }
            }
        }
    }
    write_len(&mut out, plan.edges.len());
    for &e in &plan.edges {
        write_u32(&mut out, e.from_chunk);
        write_u32(&mut out, e.to_chunk);
    }
    write_len(&mut out, plan.output_sources.len());
    for &(c, ridx) in &plan.output_sources {
        write_u32(&mut out, c);
        write_u32(&mut out, ridx);
    }
    out
}

fn read_dag_chunk_meta(r: &mut BinReader<'_>) -> Result<DagChunkMeta, CodecError> {
    let region = RegionId(r.read_u32()?);
    let quantum = read_quantum_bin(r)?;
    let heft_rank = r.read_u64()?;
    let lpt_rank = r.read_u64()?;
    let heft_lane = r.read_u32()?;
    let result_count = r.read_u32()?;
    let s_count = r.read_count(5)?;
    let mut input_sources = Vec::with_capacity(s_count);
    for _ in 0..s_count {
        let so = r.pos;
        match r.read_u8()? {
            0 => input_sources.push(DagInputSource::OuterInput(r.read_u32()?)),
            1 => input_sources.push(DagInputSource::ChunkOutput {
                chunk: r.read_u32()?,
                result_idx: r.read_u32()?,
            }),
            tag => {
                return Err(CodecError::UnknownTag {
                    offset: so,
                    what: "dag_input_source",
                    tag,
                });
            }
        }
    }
    Ok(DagChunkMeta {
        region,
        quantum,
        heft_rank,
        lpt_rank,
        heft_lane,
        input_sources,
        result_count,
    })
}

/// Decodes one [`DagSchedulePlan`] with strict anti-OOM bounds checks.
pub fn decode_dag_schedule_plan(raw: &[u8]) -> Result<DagSchedulePlan, CodecError> {
    let mut r = BinReader::new(raw);
    let node = NodeId(r.read_u32()?);
    let fm_off = r.pos;
    let fm_tag = r.read_u8()?;
    let fork_mode = ForkMode::from_tag(fm_tag).ok_or(CodecError::UnknownTag {
        offset: fm_off,
        what: "fork_mode",
        tag: fm_tag,
    })?;
    let c_count = r.read_count(44)?;
    let mut chunks = Vec::with_capacity(c_count);
    for _ in 0..c_count {
        chunks.push(read_dag_chunk_meta(&mut r)?);
    }
    let e_count = r.read_count(8)?;
    let mut edges = Vec::with_capacity(e_count);
    for _ in 0..e_count {
        edges.push(DagChunkEdge {
            from_chunk: r.read_u32()?,
            to_chunk: r.read_u32()?,
        });
    }
    let o_count = r.read_count(8)?;
    let mut output_sources = Vec::with_capacity(o_count);
    for _ in 0..o_count {
        output_sources.push((r.read_u32()?, r.read_u32()?));
    }
    if r.remaining() != 0 {
        return Err(CodecError::TrailingBytes {
            remaining: r.remaining(),
        });
    }
    Ok(DagSchedulePlan {
        node,
        fork_mode,
        chunks,
        edges,
        output_sources,
    })
}

/// Appends the binary `par_fork_plans` and `dag_schedules` section to `out`.
pub(crate) fn write_par_fork_section_bin(out: &mut Vec<u8>, module: &ZirModule) {
    write_len(out, module.par_fork_plans.len());
    for p in &module.par_fork_plans {
        write_bytes_prefixed(out, &encode_par_fork_plan(p));
    }
    write_len(out, module.dag_schedules.len());
    for p in &module.dag_schedules {
        write_bytes_prefixed(out, &encode_dag_schedule_plan(p));
    }
}

/// Decodes the binary `par_fork_plans` and `dag_schedules` section into `module`.
pub(crate) fn read_par_fork_section_bin(
    r: &mut BinReader<'_>,
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let pf_count = r.read_count(8)?;
    module.par_fork_plans.reserve(pf_count);
    for _ in 0..pf_count {
        let len = r.read_count(1)?;
        let raw = r.read_slice(len)?;
        module.par_fork_plans.push(decode_par_fork_plan(raw)?);
    }
    let ds_count = r.read_count(8)?;
    module.dag_schedules.reserve(ds_count);
    for _ in 0..ds_count {
        let len = r.read_count(1)?;
        let raw = r.read_slice(len)?;
        module.dag_schedules.push(decode_dag_schedule_plan(raw)?);
    }
    Ok(())
}

/// Formats [`NodeKind::ParFork`] as `(par-fork <join> <mode> <mask> r0 r1 ...)`.
pub(crate) fn write_par_fork_text(
    out: &mut String,
    module: &ZirModule,
    join_mode: JoinMode,
    fork_mode: ForkMode,
    spec_arm_mask: u32,
    branches: IdSpan,
) -> Result<(), CodecError> {
    let slice = module
        .par_fork_branches(branches)
        .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        }))?;
    let _ = write!(
        out,
        "(par-fork {} {} {spec_arm_mask}",
        join_mode.as_str(),
        fork_mode.as_str()
    );
    for &br in slice {
        let _ = write!(out, " r{}", br.0);
    }
    out.push(')');
    Ok(())
}

/// Parses `(par-fork <join> <mode> <mask> r0 r1 ...)` body after `par-fork`.
pub(crate) fn parse_par_fork_text(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
) -> Result<NodeKind, CodecError> {
    let jm_tok = lex.next_atom()?;
    let join_mode = JoinMode::from_text(jm_tok)
        .ok_or_else(|| lex.err(format!("unknown par-fork join mode `{jm_tok}`")))?;
    let fm_tok = lex.next_atom()?;
    let fork_mode = ForkMode::from_text(fm_tok)
        .ok_or_else(|| lex.err(format!("unknown par-fork mode `{fm_tok}`")))?;
    let spec_arm_mask = lex.parse_u32()?;
    let start = checked_u32(module.region_pool.len(), "region_pool")?;
    let mut len = 0u32;
    while !lex.peek_rparen() {
        module
            .region_pool
            .push(RegionId(lex.parse_prefixed_id('r')?));
        len += 1;
    }
    Ok(NodeKind::ParFork {
        join_mode,
        fork_mode,
        spec_arm_mask,
        branches: IdSpan::new(start, len),
    })
}

/// Formats [`NodeKind::DagSchedule`] as `(dag-schedule <mode> <idx> r0 r1 ...)`.
pub(crate) fn write_dag_schedule_text(
    out: &mut String,
    module: &ZirModule,
    fork_mode: ForkMode,
    chunks: IdSpan,
    schedule_idx: u32,
) -> Result<(), CodecError> {
    let slice = module
        .dag_schedule_chunks(chunks)
        .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: chunks.start,
            len: chunks.len,
            pool_len: module.region_pool.len(),
        }))?;
    let _ = write!(out, "(dag-schedule {} {schedule_idx}", fork_mode.as_str());
    for &ch in slice {
        let _ = write!(out, " r{}", ch.0);
    }
    out.push(')');
    Ok(())
}

/// Parses `(dag-schedule <mode> <idx> r0 r1 ...)` body after `dag-schedule`.
pub(crate) fn parse_dag_schedule_text(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
) -> Result<NodeKind, CodecError> {
    let fm_tok = lex.next_atom()?;
    let fork_mode = ForkMode::from_text(fm_tok)
        .ok_or_else(|| lex.err(format!("unknown dag-schedule mode `{fm_tok}`")))?;
    let schedule_idx = lex.parse_u32()?;
    let start = checked_u32(module.region_pool.len(), "region_pool")?;
    let mut len = 0u32;
    while !lex.peek_rparen() {
        module
            .region_pool
            .push(RegionId(lex.parse_prefixed_id('r')?));
        len += 1;
    }
    Ok(NodeKind::DagSchedule {
        fork_mode,
        chunks: IdSpan::new(start, len),
        schedule_idx,
    })
}
