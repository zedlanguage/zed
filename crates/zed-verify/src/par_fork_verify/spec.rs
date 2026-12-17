//! Speculative-arm pure-total allowlist verifier for [`crate::par_fork_verify`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PortOp, PrimOp, RegionId, ZirModule, ZirType,
};

use super::ParForkVerifyError;

enum SpecFrame {
    Region(RegionId),
    LeaveRegion(RegionId),
    EnterFunc(FuncId, NodeId),
    LeaveFunc(FuncId),
}

pub(super) fn verify_speculative_arms(
    module: &ZirModule,
    nid: NodeId,
    spec_arm_mask: u32,
    branches: zed_zir::IdSpan,
) -> Result<(), ParForkVerifyError> {
    let br_ids = module.par_fork_branches(branches).unwrap_or(&[]);
    let mut stack: Vec<SpecFrame> = Vec::new();
    let mut colors: FastHashMap<FuncId, u8> = FastHashMap::default();
    for (arm_idx, &br_id) in br_ids.iter().skip(1).enumerate() {
        if arm_idx >= 32 || (spec_arm_mask & (1u32 << arm_idx)) == 0 {
            continue;
        }
        let mut active = FastHashSet::default();
        let mut visited = FastHashSet::default();
        stack.clear();
        colors.clear();
        stack.push(SpecFrame::Region(br_id));
        while let Some(frame) = stack.pop() {
            match frame {
                SpecFrame::LeaveFunc(fid) => {
                    colors.insert(fid, 2);
                }
                SpecFrame::EnterFunc(fid, call_nid) => match colors.get(&fid).copied().unwrap_or(0)
                {
                    1 => {
                        return Err(spec_arm_err(
                            nid,
                            br_id,
                            call_nid,
                            "recursive call cycle forbidden in speculative arm",
                        ));
                    }
                    2 => {}
                    _ => {
                        let Some(f) = module.funcs.get(fid) else {
                            return Err(spec_arm_err(
                                nid,
                                br_id,
                                call_nid,
                                "missing direct callee in speculative arm",
                            ));
                        };
                        colors.insert(fid, 1);
                        stack.push(SpecFrame::LeaveFunc(fid));
                        stack.push(SpecFrame::Region(f.body));
                    }
                },
                SpecFrame::LeaveRegion(rid) => {
                    active.remove(&rid);
                    visited.insert(rid);
                }
                SpecFrame::Region(rid) => {
                    if visited.contains(&rid) {
                        continue;
                    }
                    if !active.insert(rid) {
                        return Err(spec_arm_err(
                            nid,
                            br_id,
                            nid,
                            "region cycle in speculative arm",
                        ));
                    }
                    stack.push(SpecFrame::LeaveRegion(rid));
                    if let Some(reg) = module.regions.get(rid) {
                        for &inner_id in &reg.nodes {
                            if let Some(inner) = module.nodes.get(inner_id) {
                                check_speculative_inner_node(
                                    module, nid, br_id, inner_id, inner.kind, &mut stack,
                                )?;
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn spec_arm_err(
    node: NodeId,
    branch: RegionId,
    inner: NodeId,
    reason: &'static str,
) -> ParForkVerifyError {
    ParForkVerifyError::SpeculativeArmViolation {
        node,
        branch,
        inner,
        reason,
    }
}

fn check_speculative_inner_node(
    module: &ZirModule,
    fork_nid: NodeId,
    arm_br: RegionId,
    inner_id: NodeId,
    kind: NodeKind,
    stack: &mut Vec<SpecFrame>,
) -> Result<(), ParForkVerifyError> {
    let err = |reason| spec_arm_err(fork_nid, arm_br, inner_id, reason);
    match kind {
        NodeKind::PortCall { op, .. } => Err(err(if matches!(op, PortOp::Read) {
            "order-dependent port read forbidden in speculative arm"
        } else {
            "unbuffered observable port write forbidden in speculative arm"
        })),
        NodeKind::Theta { .. } => Err(err("unbounded Theta loop forbidden in speculative arm")),
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => Err(err("indirect call forbidden in speculative arm")),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            stack.push(SpecFrame::EnterFunc(fid, inner_id));
            Ok(())
        }
        NodeKind::Prim(op) => check_speculative_prim(module, fork_nid, arm_br, inner_id, op),
        NodeKind::Gamma { .. }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::ElseHandle { .. }
        | NodeKind::Lambda { .. } => {
            push_nested_spec_regions(module, kind, stack);
            Ok(())
        }
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return => Ok(()),
    }
}

const fn is_pure_total_spec_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Not
            | PrimOp::Xor
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::TupleMake
            | PrimOp::ArrayMake
            | PrimOp::ArrayLen
            | PrimOp::ArrayPush
            | PrimOp::ArrayConcat
            | PrimOp::AtomWrap(_)
            | PrimOp::AtomIs(_)
            | PrimOp::IsAnyAtom
            | PrimOp::RecordMake
            | PrimOp::MapMake
            | PrimOp::MapSet
            | PrimOp::MapRemove
            | PrimOp::MapLen
            | PrimOp::MapContains
            | PrimOp::MapKeys
            | PrimOp::MapValues
            | PrimOp::MapImage
            | PrimOp::SetMake
            | PrimOp::SetInsert
            | PrimOp::SetRemove
            | PrimOp::SetContains
            | PrimOp::SetLen
            | PrimOp::SetUnion
            | PrimOp::SetInter
            | PrimOp::SetDiff
            | PrimOp::BytesMake
            | PrimOp::BytesLen
            | PrimOp::BytesConcat
            | PrimOp::StrLen
            | PrimOp::StrByteLen
            | PrimOp::StrBytes
            | PrimOp::StrSlice
            | PrimOp::CastToF64
            | PrimOp::CastToF32
            | PrimOp::CastFloatFormat
            | PrimOp::CastToStr
            | PrimOp::CastF32ToStr
            | PrimOp::StrCodepoints
            | PrimOp::StrSplit
            | PrimOp::StrJoin
            | PrimOp::StrLower
            | PrimOp::StrUpper
            | PrimOp::StrTrim
            | PrimOp::StrNfc
            | PrimOp::StrNfd
            | PrimOp::StrNfkc
            | PrimOp::StrNfkd
            | PrimOp::RangeMake { .. }
            | PrimOp::RangeMakeOpen
            | PrimOp::RangeLen
            | PrimOp::RangeContains
            | PrimOp::SeqMake
            | PrimOp::SeqConcat
            | PrimOp::SeqOrderedValues
    )
}

fn check_speculative_prim(
    module: &ZirModule,
    fork_nid: NodeId,
    arm_br: RegionId,
    inner_id: NodeId,
    op: PrimOp,
) -> Result<(), ParForkVerifyError> {
    if is_pure_total_spec_prim(op) {
        return Ok(());
    }
    let err = |reason| spec_arm_err(fork_nid, arm_br, inner_id, reason);
    match op {
        PrimOp::Div => {
            let safe = module
                .node_inputs(inner_id)
                .and_then(|ins| ins.get(1).copied())
                .is_some_and(|d| crate::domain_fact::proved_nonzero_int_value(module, d).is_some());
            safe.then_some(())
                .ok_or_else(|| err("partial Div requires guard-independent non-zero divisor proof"))
        }
        PrimOp::Mod => {
            let safe = module
                .node_inputs(inner_id)
                .and_then(|ins| ins.get(1).copied())
                .is_some_and(|d| crate::domain_fact::proved_positive_int_value(module, d));
            safe.then_some(()).ok_or_else(|| {
                err("partial Mod requires guard-independent strictly positive divisor proof")
            })
        }
        PrimOp::TupleGet(idx) => {
            let safe = module
                .node_inputs(inner_id)
                .and_then(|ins| ins.first().copied())
                .and_then(|v| module.edge_fact(v))
                .is_some_and(|f| matches!(&f.ty, ZirType::Tuple(es) if (idx as usize) < es.len()));
            safe.then_some(())
                .ok_or_else(|| err("TupleGet requires statically proved in-bounds tuple type"))
        }
        PrimOp::RecordGet(field) | PrimOp::RecordWith(field) => {
            let safe = module
                .node_inputs(inner_id)
                .and_then(|ins| ins.first().copied())
                .and_then(|v| module.edge_fact(v))
                .is_some_and(
                    |f| matches!(&f.ty, ZirType::Record(fs) if fs.iter().any(|(k, _)| *k == field)),
                );
            safe.then_some(())
                .ok_or_else(|| err("record access requires statically proved field presence"))
        }
        PrimOp::BoxAllocZeroed | PrimOp::WriteHoleSlot => {
            Err(err("mutating hole primitive forbidden in speculative arm"))
        }
        PrimOp::Reindex
        | PrimOp::Group
        | PrimOp::Discard
        | PrimOp::SeqSliceByKey
        | PrimOp::SeqSort
        | PrimOp::SeqChunkBy
        | PrimOp::PrefixScan
        | PrimOp::Join3 => Err(err(
            "higher-order callback primitive forbidden in speculative arm",
        )),
        _ => Err(err(
            "unchecked partial primitive forbidden in speculative arm",
        )),
    }
}

fn push_nested_spec_regions(module: &ZirModule, kind: NodeKind, stack: &mut Vec<SpecFrame>) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                stack.push(SpecFrame::Region(br));
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(SpecFrame::Region(body));
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push(SpecFrame::Region(arm.handler));
            }
            if let Some(def) = default_arm {
                stack.push(SpecFrame::Region(def));
            }
        }
        NodeKind::Lambda { body, .. } => stack.push(SpecFrame::Region(body)),
        _ => {}
    }
}

/// Returns `true` when `op` mutates state, runs external runtime/store/codec
/// hooks, or invokes higher-order callbacks that may carry external effects.
const fn is_forbidden_cancellable_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::BoxAllocZeroed
            | PrimOp::WriteHoleSlot
            | PrimOp::StoreOp
            | PrimOp::RtCompile
            | PrimOp::DbspApply
            | PrimOp::CodecApply
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::Reindex
            | PrimOp::Group
            | PrimOp::Discard
            | PrimOp::Classes
            | PrimOp::SeqSliceByKey
            | PrimOp::SeqSort
            | PrimOp::SeqChunkBy
            | PrimOp::PrefixScan
            | PrimOp::Join3
            | PrimOp::JoinDiff
            | PrimOp::JoinNWay
            | PrimOp::CollPartWin
            | PrimOp::CollPatch
            | PrimOp::ParFold
    )
}

/// A cancelled operand may trap or loop, but cannot perform external effects,
/// mutate hole slots, or invoke opaque callbacks.
pub(super) fn verify_cancellable_arms(
    module: &ZirModule,
    nid: NodeId,
    branches: &[RegionId],
) -> Result<(), ParForkVerifyError> {
    let mut visited = FastHashSet::default();
    let mut stack = Vec::new();
    for &branch in branches {
        stack.push(branch);
        while let Some(rid) = stack.pop() {
            if !visited.insert(rid) {
                continue;
            }
            if let Some(region) = module.regions.get(rid) {
                for &inner in &region.nodes {
                    let Some(node) = module.nodes.get(inner) else {
                        continue;
                    };
                    match node.kind {
                        NodeKind::PortCall { .. }
                        | NodeKind::Apply {
                            target: ApplyTarget::Indirect,
                        } => {
                            return Err(spec_arm_err(
                                nid,
                                branch,
                                inner,
                                "external effect or indirect call in cancellable arm",
                            ));
                        }
                        NodeKind::Prim(op) if is_forbidden_cancellable_prim(op) => {
                            return Err(spec_arm_err(
                                nid,
                                branch,
                                inner,
                                "mutating, runtime-effect, or callback primitive in cancellable arm",
                            ));
                        }
                        NodeKind::Apply {
                            target: ApplyTarget::Direct(fid),
                        } => {
                            if let Some(func) = module.funcs.get(fid) {
                                stack.push(func.body);
                            }
                        }
                        kind => super::crypto::push_child_regions(module, kind, &mut stack),
                    }
                }
            }
        }
    }
    Ok(())
}
