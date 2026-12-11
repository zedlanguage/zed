//! Four-condition `JoinMode::SpeculativeSelect` admission and per-arm
//! `spec_arm_mask` computation (`R7-02b/par-fork-plan`, `design/05-05 §3.5(3)`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, ForkMode, FuncId, NodeId, NodeKind, PortOp, PrimOp, RegionId, ValueOrigin,
    WorkQuantum, ZirModule, ZirType,
};

use super::{ForkPlanConfig, quantum::classify_fork_mode};

/// Fail-closed reason why a candidate `Gamma` (`if` / bounded `match`) stays
/// sequential instead of lowering to `JoinMode::SpeculativeSelect`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpecAdmitReject {
    /// Disabled via `--no-speculate`, `@hint(speculate: #off)`, or unsupported target.
    DisabledOrUnsupported,
    /// Enclosing region is `@cryptosafe` or touches `#secret` values.
    ForbiddenUnderCryptosafe,
    /// Arm count falls outside `2..=max_spec_arms`.
    ArmCountOutOfRange,
    /// Condition work quantum falls below `tau_spec_cond_us`.
    ConditionBelowQuantum,
    /// No arm passed effect-freedom, guard-independent trap-freedom, and `tau_spec_arm_us`.
    NoEligibleArm,
}

/// Per-arm rejection detail explaining why a specific arm's mask bit stayed `0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpecArmReject {
    /// Arm's backward demand cone writes or reads order-dependent external ports,
    /// or contains an unbounded `Theta` / indirect apply.
    ImpureOrUnbounded,
    /// Arm contains a guard-dependent trap (unproved divisor or unchecked `ArrayGet`).
    GuardDependentTrapHazard,
    /// Arm work quantum fell below `tau_spec_arm_us`.
    BelowArmQuantum,
    /// Arm estimated heap allocation exceeded speculative headroom budget.
    ExceedsHeadroomBudget,
}

/// Admitted speculative-select decision returned by [`admit_speculative_select`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecAdmitDecision {
    /// Execution mode (`Always` or `Guarded`).
    pub fork_mode: ForkMode,
    /// Per-arm bitmask: bit `i` is `1` iff arm `i` (`0`-indexed) is admitted for speculation.
    pub spec_arm_mask: u32,
    /// Speculative heap headroom percentage (`1..=50`).
    pub spec_mem_headroom_pct: u8,
    /// Rejection reasons for arms whose mask bit was left `0`.
    pub excluded_arms: Vec<(usize, SpecArmReject)>,
}

/// Evaluates all four normative `SpeculativeSelect` admission conditions for a
/// `Gamma` (`if` / bounded `match`) site (`design/05-05 §3.5(3)`).
///
/// Crucially, Condition 4 is evaluated **per arm** (`spec_arm_mask`), so an
/// asymmetric branch such as `if slow_cond { heavy() } else { 0 }` speculates
/// ONLY the eligible `heavy()` arm while leaving the trivial `0` arm unmasked.
pub fn admit_speculative_select(
    module: &ZirModule,
    nid: NodeId,
    cond_quantum: WorkQuantum,
    arm_regions: &[RegionId],
    arm_quanta: &[WorkQuantum],
    cfg: &ForkPlanConfig,
    in_cryptosafe: bool,
) -> Result<SpecAdmitDecision, SpecAdmitReject> {
    if in_cryptosafe {
        return Err(SpecAdmitReject::ForbiddenUnderCryptosafe);
    }
    if cfg.no_speculate || !cfg.target.speculation_supported || cfg.hint_inline_nodes.contains(&nid)
    {
        return Err(SpecAdmitReject::DisabledOrUnsupported);
    }
    let max_arms = usize::from(cfg.target.max_spec_arms);
    if arm_regions.len() < 2 || arm_regions.len() > max_arms || arm_regions.len() > 32 {
        return Err(SpecAdmitReject::ArmCountOutOfRange);
    }
    if cond_quantum.work_ub_us < cfg.target.tau_spec_cond_us && !cond_quantum.super_constant {
        return Err(SpecAdmitReject::ConditionBelowQuantum);
    }

    let mut mask = 0u32;
    let mut excluded_arms = Vec::new();
    let mut active_quanta = vec![cond_quantum];
    for (arm_idx, (&arm_rid, &aq)) in arm_regions.iter().zip(arm_quanta).enumerate() {
        match check_single_spec_arm(module, arm_rid, aq, cfg) {
            Ok(()) => {
                mask |= 1u32 << arm_idx;
                active_quanta.push(aq);
            }
            Err(reason) => excluded_arms.push((arm_idx, reason)),
        }
    }
    if mask == 0 {
        return Err(SpecAdmitReject::NoEligibleArm);
    }
    let fork_mode = classify_fork_mode(&active_quanta, cfg.target.tau_fork_us, false);
    if matches!(fork_mode, ForkMode::Inline) {
        return Err(SpecAdmitReject::NoEligibleArm);
    }
    Ok(SpecAdmitDecision {
        fork_mode,
        spec_arm_mask: mask,
        spec_mem_headroom_pct: cfg.target.spec_mem_headroom_pct,
        excluded_arms,
    })
}

fn check_single_spec_arm(
    module: &ZirModule,
    arm_rid: RegionId,
    aq: WorkQuantum,
    cfg: &ForkPlanConfig,
) -> Result<(), SpecArmReject> {
    if aq.work_ub_us < cfg.target.tau_spec_arm_us && !aq.super_constant {
        return Err(SpecArmReject::BelowArmQuantum);
    }
    if cfg.max_spec_alloc_bytes > 0 && aq.alloc_bytes_ub > cfg.max_spec_alloc_bytes {
        return Err(SpecArmReject::ExceedsHeadroomBudget);
    }
    if cfg.cryptosafe_regions.contains(&arm_rid) {
        return Err(SpecArmReject::ImpureOrUnbounded);
    }
    audit_arm_demand_cone(module, arm_rid, cfg)
}

enum AuditFrame {
    Region(RegionId),
    EnterFunc(FuncId),
    LeaveFunc(FuncId),
}

/// Iteratively audits every node reachable inside `arm_rid` via 3-color DFS
/// (`O(V + E)`) for Condition 1 (DemandCone effect/recursion freedom) and
/// Condition 3 (guard-independent trap/bounds freedom).
fn audit_arm_demand_cone(
    module: &ZirModule,
    arm_rid: RegionId,
    cfg: &ForkPlanConfig,
) -> Result<(), SpecArmReject> {
    let mut stack = vec![AuditFrame::Region(arm_rid)];
    let mut func_color: FastHashMap<FuncId, u8> = FastHashMap::default();
    while let Some(frame) = stack.pop() {
        match frame {
            AuditFrame::LeaveFunc(fid) => {
                func_color.insert(fid, 2);
            }
            AuditFrame::EnterFunc(fid) => match func_color.get(&fid).copied().unwrap_or(0) {
                1 => return Err(SpecArmReject::ImpureOrUnbounded),
                2 => {}
                _ => {
                    let Some(f) = module.funcs.get(fid) else {
                        return Err(SpecArmReject::ImpureOrUnbounded);
                    };
                    func_color.insert(fid, 1);
                    stack.push(AuditFrame::LeaveFunc(fid));
                    stack.push(AuditFrame::Region(f.body));
                }
            },
            AuditFrame::Region(rid) => {
                if cfg.cryptosafe_regions.contains(&rid) {
                    return Err(SpecArmReject::ImpureOrUnbounded);
                }
                let Some(reg) = module.regions.get(rid) else {
                    continue;
                };
                for &inner_nid in &reg.nodes {
                    let Some(node) = module.nodes.get(inner_nid) else {
                        continue;
                    };
                    check_spec_node(module, inner_nid, node.kind, &mut stack)?;
                }
            }
        }
    }
    Ok(())
}

fn check_spec_node(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    stack: &mut Vec<AuditFrame>,
) -> Result<(), SpecArmReject> {
    match kind {
        NodeKind::PortCall {
            op: PortOp::Push | PortOp::Sync | PortOp::Read,
            ..
        }
        | NodeKind::Theta { .. }
        | NodeKind::Apply {
            target: zed_zir::ApplyTarget::Indirect,
        } => Err(SpecArmReject::ImpureOrUnbounded),
        NodeKind::Apply {
            target: zed_zir::ApplyTarget::Direct(fid),
        } => {
            stack.push(AuditFrame::EnterFunc(fid));
            Ok(())
        }
        NodeKind::Prim(op) => check_spec_prim(module, nid, op),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                stack.push(AuditFrame::Region(br));
            }
            Ok(())
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(AuditFrame::Region(body));
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push(AuditFrame::Region(arm.handler));
            }
            if let Some(def) = default_arm {
                stack.push(AuditFrame::Region(def));
            }
            Ok(())
        }
        NodeKind::Lambda { body, .. } => {
            stack.push(AuditFrame::Region(body));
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
            | PrimOp::CastToStr
            | PrimOp::CastF32ToStr
            | PrimOp::StrCodepoints
            | PrimOp::StrSplit
            | PrimOp::StrLower
            | PrimOp::StrUpper
            | PrimOp::StrTrim
            | PrimOp::RangeMake { .. }
            | PrimOp::RangeMakeOpen
            | PrimOp::RangeLen
            | PrimOp::RangeContains
            | PrimOp::SeqMake
            | PrimOp::SeqConcat
            | PrimOp::SeqOrderedValues
    )
}

const fn is_impure_or_callback_spec_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::BoxAllocZeroed
            | PrimOp::WriteHoleSlot
            | PrimOp::Reindex
            | PrimOp::Group
            | PrimOp::Discard
            | PrimOp::SeqSliceByKey
            | PrimOp::SeqSort
            | PrimOp::SeqChunkBy
            | PrimOp::PrefixScan
            | PrimOp::Join3
            | PrimOp::CollPatch
    )
}

/// Fail-closed allowlist of pure, total, non-mutating, non-callback [`PrimOp`]s
/// permitted inside `JoinMode::SpeculativeSelect` arms (`design/05-05 §3.5(3)`).
fn check_spec_prim(module: &ZirModule, nid: NodeId, op: PrimOp) -> Result<(), SpecArmReject> {
    if is_pure_total_spec_prim(op) {
        return Ok(());
    }
    if is_impure_or_callback_spec_prim(op) {
        return Err(SpecArmReject::ImpureOrUnbounded);
    }
    match op {
        PrimOp::Div => {
            let safe = module
                .node_inputs(nid)
                .and_then(|ins| ins.get(1).copied())
                .is_some_and(|v| value_statically_nonzero(module, v));
            safe.then_some(())
                .ok_or(SpecArmReject::GuardDependentTrapHazard)
        }
        PrimOp::Mod => {
            let safe = module
                .node_inputs(nid)
                .and_then(|ins| ins.get(1).copied())
                .is_some_and(|v| value_statically_positive(module, v));
            safe.then_some(())
                .ok_or(SpecArmReject::GuardDependentTrapHazard)
        }
        PrimOp::TupleGet(idx) => {
            let safe = module
                .node_inputs(nid)
                .and_then(|ins| ins.first().copied())
                .and_then(|v| module.edge_fact(v))
                .is_some_and(|f| matches!(&f.ty, ZirType::Tuple(es) if (idx as usize) < es.len()));
            safe.then_some(())
                .ok_or(SpecArmReject::GuardDependentTrapHazard)
        }
        PrimOp::RecordGet(field) | PrimOp::RecordWith(field) => {
            let safe = module
                .node_inputs(nid)
                .and_then(|ins| ins.first().copied())
                .and_then(|v| module.edge_fact(v))
                .is_some_and(
                    |f| matches!(&f.ty, ZirType::Record(fs) if fs.iter().any(|(k, _)| *k == field)),
                );
            safe.then_some(())
                .ok_or(SpecArmReject::GuardDependentTrapHazard)
        }
        _ => Err(SpecArmReject::GuardDependentTrapHazard),
    }
}

fn value_statically_positive(module: &ZirModule, vid: zed_zir::ValueId) -> bool {
    if let Some(fact) = module.edge_fact(vid)
        && let Some(dom) = &fact.domain
        && let Some(iv) = &dom.interval
        && iv.lo.as_ref().is_some_and(|l| l.is_positive())
    {
        return true;
    }
    if let Some(def) = module.values.get(vid)
        && let ValueOrigin::NodeOutput { node, .. } = def.origin
        && let Some(n) = module.nodes.get(node)
        && let NodeKind::Const(cid) = n.kind
        && let Some(ConstVal::Int(i)) = module.const_val(cid)
    {
        return i.is_positive();
    }
    false
}

fn value_statically_nonzero(module: &ZirModule, vid: zed_zir::ValueId) -> bool {
    if let Some(fact) = module.edge_fact(vid)
        && let Some(dom) = &fact.domain
        && let Some(iv) = &dom.interval
        && (iv.lo.as_ref().is_some_and(|l| l.is_positive())
            || iv.hi.as_ref().is_some_and(|h| h.is_negative()))
    {
        return true;
    }
    if let Some(def) = module.values.get(vid)
        && let ValueOrigin::NodeOutput { node, .. } = def.origin
        && let Some(n) = module.nodes.get(node)
        && let NodeKind::Const(cid) = n.kind
        && let Some(ConstVal::Int(i)) = module.const_val(cid)
    {
        return !i.is_zero();
    }
    false
}
