//! Binary encoder helpers for nodes, primitives, regions, functions, and integer framing.

use zed_num::Int;
use zed_span::Span;

use crate::codec_bin::SymEncoder;
use crate::error::{CodecError, ZirError};
use crate::ir::{ApplyTarget, IdSpan, NodeKind, PortOp, PrimOp, RegionId, RegionKind, ZirModule};

pub(crate) fn write_nodes(
    out: &mut Vec<u8>,
    module: &ZirModule,
    syms: &SymEncoder,
) -> Result<(), CodecError> {
    write_len(out, module.nodes.len());
    for (nid, node) in module.nodes.iter_enumerated() {
        write_u32(out, node.region.0);
        write_span(out, module.node_span(nid).unwrap_or_else(Span::synthetic));
        let inputs = module.node_inputs(nid).ok_or(CodecError::Validation(
            ZirError::PoolRangeOutOfBounds {
                pool: "value_pool",
                start: node.inputs.start,
                len: node.inputs.len,
                pool_len: module.value_pool.len(),
            },
        ))?;
        write_len(out, inputs.len());
        for &v in inputs {
            write_u32(out, v.0);
        }
        let outputs = module.node_outputs(nid).ok_or(CodecError::Validation(
            ZirError::PoolRangeOutOfBounds {
                pool: "value_pool",
                start: node.outputs.start,
                len: node.outputs.len,
                pool_len: module.value_pool.len(),
            },
        ))?;
        write_len(out, outputs.len());
        for &v in outputs {
            write_u32(out, v.0);
        }
        write_node_kind(out, module, node.kind, syms)?;
    }
    Ok(())
}

fn write_node_kind(
    out: &mut Vec<u8>,
    module: &ZirModule,
    kind: NodeKind,
    syms: &SymEncoder,
) -> Result<(), CodecError> {
    match kind {
        NodeKind::Const(cid) => {
            out.push(0);
            write_u32(out, cid.0);
        }
        NodeKind::Prim(op) => {
            out.push(1);
            write_prim_op(out, op, syms);
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            out.push(2);
            write_u32(out, body.0);
            write_u32(out, param_count);
            write_u32(out, result_count);
        }
        NodeKind::Apply { target } => match target {
            ApplyTarget::Direct(fid) => {
                out.push(3);
                write_u32(out, fid.0);
            }
            ApplyTarget::Indirect => out.push(4),
        },
        NodeKind::Gamma { branches } => write_gamma_kind(out, module, branches)?,
        NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            write_par_node_kind(out, module, kind)?
        }
        NodeKind::Theta { body } => {
            out.push(6);
            write_u32(out, body.0);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => write_else_handle_kind(out, module, body, arms, default_arm, syms)?,
        NodeKind::PortCall { port, op } => {
            out.push(8);
            write_u32(out, syms.lookup(port));
            out.push(match op {
                PortOp::Read => 0,
                PortOp::Push => 1,
                PortOp::Sync => 2,
            });
        }
        NodeKind::LoadParam { index } => {
            out.push(9);
            write_u32(out, index);
        }
        NodeKind::Return => out.push(10),
    }
    Ok(())
}

fn write_par_node_kind(
    out: &mut Vec<u8>,
    module: &ZirModule,
    kind: NodeKind,
) -> Result<(), CodecError> {
    match kind {
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => crate::par_bool::write_par_bool_bin(out, module, op, full_scan, branches),
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => crate::par_fork_codec::write_par_fork_bin(
            out,
            module,
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => crate::par_fork_codec::write_dag_schedule_bin(
            out,
            module,
            fork_mode,
            chunks,
            schedule_idx,
        ),
        _ => Ok(()),
    }
}

fn write_gamma_kind(
    out: &mut Vec<u8>,
    module: &ZirModule,
    branches: IdSpan,
) -> Result<(), CodecError> {
    let slice = module
        .gamma_branches(branches)
        .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        }))?;
    out.push(5);
    write_len(out, slice.len());
    for &br in slice {
        write_u32(out, br.0);
    }
    Ok(())
}

fn write_else_handle_kind(
    out: &mut Vec<u8>,
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    syms: &SymEncoder,
) -> Result<(), CodecError> {
    let slice =
        module
            .else_arms(arms)
            .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
                pool: "else_arm_pool",
                start: arms.start,
                len: arms.len,
                pool_len: module.else_arm_pool.len(),
            }))?;
    out.push(7);
    write_u32(out, body.0);
    write_len(out, slice.len());
    for arm in slice {
        write_u32(out, syms.lookup(arm.atom));
        write_u32(out, arm.handler.0);
    }
    write_opt_u32(out, default_arm.map(|r| r.0));
    Ok(())
}

fn write_prim_op(out: &mut Vec<u8>, op: PrimOp, syms: &SymEncoder) {
    if let Some((tag, _)) = crate::prim_meta::prim_simple_meta(op) {
        out.push(tag);
        return;
    }
    match op {
        PrimOp::TupleGet(idx) => {
            out.push(25);
            write_u32(out, idx);
        }
        PrimOp::AtomWrap(s) => {
            out.push(30);
            write_u32(out, syms.lookup(s));
        }
        PrimOp::AtomIs(s) => {
            out.push(33);
            write_u32(out, syms.lookup(s));
        }
        PrimOp::RecordGet(s) => {
            out.push(35);
            write_u32(out, syms.lookup(s));
        }
        PrimOp::RecordWith(s) => {
            out.push(36);
            write_u32(out, syms.lookup(s));
        }
        PrimOp::TargetHasIntrinsic(id) => {
            out.push(90);
            write_u32(out, u32::from(id.to_u16()));
        }
        _ => {}
    }
}

pub(crate) fn write_regions(out: &mut Vec<u8>, module: &ZirModule) {
    write_len(out, module.regions.len());
    for (_, reg) in module.regions.iter_enumerated() {
        out.push(match reg.kind {
            RegionKind::Function => 0,
            RegionKind::Lambda => 1,
            RegionKind::GammaBranch => 2,
            RegionKind::ThetaBody => 3,
            RegionKind::ElseBody => 4,
            RegionKind::ElseHandler => 5,
            RegionKind::ParBoolBranch => 6,
            RegionKind::ParForkBranch => 7,
            RegionKind::DagChunk => 8,
        });
        write_len(out, reg.params.len());
        for &p in &reg.params {
            write_u32(out, p.0);
        }
        write_len(out, reg.nodes.len());
        for &n in &reg.nodes {
            write_u32(out, n.0);
        }
        write_len(out, reg.results.len());
        for &r in &reg.results {
            write_u32(out, r.0);
        }
    }
}

pub(crate) fn write_funcs(out: &mut Vec<u8>, module: &ZirModule, syms: &SymEncoder) {
    write_len(out, module.funcs.len());
    for (_, func) in module.funcs.iter_enumerated() {
        write_u32(out, syms.lookup(func.name));
        write_u32(out, func.body.0);
        out.push(u8::from(func.exported));
        write_span(out, func.span);
    }
}

pub(crate) fn write_span(out: &mut Vec<u8>, span: Span) {
    if span.is_synthetic() {
        out.push(0);
    } else {
        out.push(1);
        write_u32(out, span.file.0);
        write_u32(out, span.start.0);
        write_u32(out, span.end.0);
    }
}

pub(crate) fn write_int(out: &mut Vec<u8>, value: &Int) {
    if let Some(small) = value.as_small() {
        out.push(0);
        out.extend_from_slice(&small.to_le_bytes());
    } else {
        out.push(1);
        let bytes = value.to_bigint().to_signed_bytes_le();
        write_bytes_prefixed(out, &bytes);
    }
}

pub(crate) fn write_opt_int(out: &mut Vec<u8>, value: Option<&Int>) {
    match value {
        None => out.push(0),
        Some(v) => {
            out.push(1);
            write_int(out, v);
        }
    }
}

pub(crate) fn write_opt_u32(out: &mut Vec<u8>, value: Option<u32>) {
    match value {
        None => out.push(0),
        Some(v) => {
            out.push(1);
            write_u32(out, v);
        }
    }
}

pub(crate) fn write_bytes_prefixed(out: &mut Vec<u8>, bytes: &[u8]) {
    write_len(out, bytes.len());
    out.extend_from_slice(bytes);
}

pub(crate) fn write_len(out: &mut Vec<u8>, len: usize) {
    write_u32(out, u32::try_from(len).unwrap_or(u32::MAX));
}

pub(crate) fn write_u16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn write_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}
