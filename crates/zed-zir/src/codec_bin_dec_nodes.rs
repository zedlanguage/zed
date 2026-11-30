//! Binary decoder helpers for nodes, primitives, regions, and functions.

use zed_intern::SymId;

use crate::codec_bin_dec_reader::BinReader;
use crate::error::CodecError;
use crate::ir::{
    ApplyTarget, ConstId, ElseArm, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, PortOp, PrimOp,
    Region, RegionId, RegionKind, ValueId, ZirModule, checked_u32,
};

pub(crate) fn read_nodes(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let count = r.read_count(14)?;
    for _ in 0..count {
        let region = RegionId(r.read_u32()?);
        let span = r.read_span()?;
        let inputs = read_value_span(r, &mut module.value_pool)?;
        let outputs = read_value_span(r, &mut module.value_pool)?;
        let kind = read_node_kind(r, syms, module)?;
        module.nodes.push(Node {
            region,
            kind,
            inputs,
            outputs,
        });
        module.node_spans.push(span);
    }
    Ok(())
}

fn read_value_span(r: &mut BinReader<'_>, pool: &mut Vec<ValueId>) -> Result<IdSpan, CodecError> {
    let count = r.read_count(4)?;
    let start = checked_u32(pool.len(), "value_pool")?;
    let len = checked_u32(count, "value_pool")?;
    pool.reserve(count);
    for _ in 0..count {
        pool.push(ValueId(r.read_u32()?));
    }
    Ok(IdSpan::new(start, len))
}

fn read_node_kind(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    module: &mut ZirModule,
) -> Result<NodeKind, CodecError> {
    let offset = r.pos;
    match r.read_u8()? {
        0 => Ok(NodeKind::Const(ConstId(r.read_u32()?))),
        1 => Ok(NodeKind::Prim(read_prim_op(r, syms)?)),
        2 => Ok(NodeKind::Lambda {
            body: RegionId(r.read_u32()?),
            param_count: r.read_u32()?,
            result_count: r.read_u32()?,
        }),
        3 => Ok(NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(r.read_u32()?)),
        }),
        4 => Ok(NodeKind::Apply {
            target: ApplyTarget::Indirect,
        }),
        5 => read_gamma_kind(r, module),
        6 => Ok(NodeKind::Theta {
            body: RegionId(r.read_u32()?),
        }),
        7 => read_else_handle_kind(r, syms, module),
        8 => {
            let port = r.read_sym(syms)?;
            let op_off = r.pos;
            let op = match r.read_u8()? {
                0 => PortOp::Read,
                1 => PortOp::Push,
                2 => PortOp::Sync,
                tag => {
                    return Err(CodecError::UnknownTag {
                        offset: op_off,
                        what: "port_op",
                        tag,
                    });
                }
            };
            Ok(NodeKind::PortCall { port, op })
        }
        9 => Ok(NodeKind::LoadParam {
            index: r.read_u32()?,
        }),
        10 => Ok(NodeKind::Return),
        tag => Err(CodecError::UnknownTag {
            offset,
            what: "node_kind",
            tag,
        }),
    }
}

fn read_gamma_kind(r: &mut BinReader<'_>, module: &mut ZirModule) -> Result<NodeKind, CodecError> {
    let count = r.read_count(4)?;
    let start = checked_u32(module.region_pool.len(), "region_pool")?;
    let len = checked_u32(count, "region_pool")?;
    module.region_pool.reserve(count);
    for _ in 0..count {
        module.region_pool.push(RegionId(r.read_u32()?));
    }
    Ok(NodeKind::Gamma {
        branches: IdSpan::new(start, len),
    })
}

fn read_else_handle_kind(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    module: &mut ZirModule,
) -> Result<NodeKind, CodecError> {
    let body = RegionId(r.read_u32()?);
    let count = r.read_count(8)?;
    let start = checked_u32(module.else_arm_pool.len(), "else_arm_pool")?;
    let len = checked_u32(count, "else_arm_pool")?;
    module.else_arm_pool.reserve(count);
    for _ in 0..count {
        let atom = r.read_sym(syms)?;
        let handler = RegionId(r.read_u32()?);
        module.else_arm_pool.push(ElseArm { atom, handler });
    }
    let default_arm = r.read_opt_u32()?.map(RegionId);
    Ok(NodeKind::ElseHandle {
        body,
        arms: IdSpan::new(start, len),
        default_arm,
    })
}

fn read_prim_op(r: &mut BinReader<'_>, syms: &[SymId]) -> Result<PrimOp, CodecError> {
    let offset = r.pos;
    match r.read_u8()? {
        0 => Ok(PrimOp::Add),
        1 => Ok(PrimOp::Sub),
        2 => Ok(PrimOp::Mul),
        3 => Ok(PrimOp::Div),
        4 => Ok(PrimOp::Mod),
        5 => Ok(PrimOp::Neg),
        6 => Ok(PrimOp::Abs),
        7 => Ok(PrimOp::Pow),
        8 => Ok(PrimOp::Eq),
        9 => Ok(PrimOp::Ne),
        10 => Ok(PrimOp::Lt),
        11 => Ok(PrimOp::Le),
        12 => Ok(PrimOp::Gt),
        13 => Ok(PrimOp::Ge),
        14 => Ok(PrimOp::And),
        15 => Ok(PrimOp::Or),
        16 => Ok(PrimOp::Not),
        17 => Ok(PrimOp::Xor),
        18 => Ok(PrimOp::BitAnd),
        19 => Ok(PrimOp::BitOr),
        20 => Ok(PrimOp::BitXor),
        21 => Ok(PrimOp::BitNot),
        22 => Ok(PrimOp::Shl),
        23 => Ok(PrimOp::Shr),
        24 => Ok(PrimOp::TupleMake),
        25 => Ok(PrimOp::TupleGet(r.read_u32()?)),
        26 => Ok(PrimOp::ArrayMake),
        27 => Ok(PrimOp::ArrayGet),
        28 => Ok(PrimOp::ArrayLen),
        29 => Ok(PrimOp::ArraySlice),
        30 => Ok(PrimOp::AtomWrap(r.read_sym(syms)?)),
        31 => Ok(PrimOp::AtomTag),
        32 => Ok(PrimOp::AtomPayload),
        33 => Ok(PrimOp::AtomIs(r.read_sym(syms)?)),
        34 => Ok(PrimOp::RecordMake),
        35 => Ok(PrimOp::RecordGet(r.read_sym(syms)?)),
        36 => Ok(PrimOp::RecordWith(r.read_sym(syms)?)),
        37 => Ok(PrimOp::IsAnyAtom),
        tag => Err(CodecError::UnknownTag {
            offset,
            what: "prim_op",
            tag,
        }),
    }
}

pub(crate) fn read_regions(
    r: &mut BinReader<'_>,
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let count = r.read_count(13)?;
    for _ in 0..count {
        let kind_off = r.pos;
        let kind = match r.read_u8()? {
            0 => RegionKind::Function,
            1 => RegionKind::Lambda,
            2 => RegionKind::GammaBranch,
            3 => RegionKind::ThetaBody,
            4 => RegionKind::ElseBody,
            5 => RegionKind::ElseHandler,
            tag => {
                return Err(CodecError::UnknownTag {
                    offset: kind_off,
                    what: "region_kind",
                    tag,
                });
            }
        };
        let params = read_u32_list(r)?.into_iter().map(ValueId).collect();
        let nodes = read_u32_list(r)?.into_iter().map(NodeId).collect();
        let results = read_u32_list(r)?.into_iter().map(ValueId).collect();
        module.regions.push(Region {
            kind,
            params,
            nodes,
            results,
        });
    }
    Ok(())
}

fn read_u32_list(r: &mut BinReader<'_>) -> Result<Vec<u32>, CodecError> {
    let len = r.read_count(4)?;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        out.push(r.read_u32()?);
    }
    Ok(out)
}

pub(crate) fn read_funcs(
    r: &mut BinReader<'_>,
    syms: &[SymId],
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    let count = r.read_count(10)?;
    for _ in 0..count {
        let name = r.read_sym(syms)?;
        let body = RegionId(r.read_u32()?);
        let exported = r.read_bool()?;
        let span = r.read_span()?;
        module.funcs.push(FuncDef {
            name,
            body,
            exported,
            span,
        });
    }
    Ok(())
}
