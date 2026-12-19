//! Strictly `O(V + E)` flat-arena use-def indexing, non-escape verification,
//! ASCII/UTF-8 boundary safety predicates, and purity checks for UMP-8A.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::{CarrierFuseReport, CarrierKind, SkipReason, SkippedCarrierSite};

/// One consumer occurrence of a [`ValueId`] inside a region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct UseSite {
    /// Node consuming the value.
    pub node: NodeId,
    /// Zero-based input slot on `node`.
    pub slot: usize,
}

/// Flat `O(V + E)` use-def index scoped to a single function's region tree.
pub(super) struct UseDefIndex {
    def_node: Vec<Option<NodeId>>,
    uses: Vec<Vec<UseSite>>,
    region_result: Vec<bool>,
}

impl UseDefIndex {
    /// Builds the use-def index over `root_region` and all nested child regions.
    pub(super) fn build(module: &ZirModule, root_region: RegionId) -> Self {
        let vlen = module.values.len();
        let mut idx = Self {
            def_node: vec![None; vlen],
            uses: vec![Vec::new(); vlen],
            region_result: vec![false; vlen],
        };
        for (raw, slot) in idx.def_node.iter_mut().enumerate() {
            if let Ok(raw_u32) = u32::try_from(raw)
                && let Some(vdef) = module.values.get(ValueId::from_u32(raw_u32))
                && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
            {
                *slot = Some(node);
            }
        }
        idx.visit_region(module, root_region);
        idx.mark_metadata_refs(module);
        idx
    }

    fn mark_metadata_refs(&mut self, module: &ZirModule) {
        let mut deps = Vec::new();
        zed_zir::collect_metadata_value_deps(module, &mut deps);
        for rank in &module.ddg_ranks {
            deps.extend(rank.source);
        }
        for pf in &module.par_fork_plans {
            deps.extend(pf.guard);
        }
        for val in deps {
            if let Some(flag) = self.region_result.get_mut(val.to_u32() as usize) {
                *flag = true;
            }
        }
    }

    fn visit_region(&mut self, module: &ZirModule, rid: RegionId) {
        if let Some(region) = module.regions.get(rid) {
            for &res in &region.results {
                if let Some(flag) = self.region_result.get_mut(res.to_u32() as usize) {
                    *flag = true;
                }
            }
            for &nid in &region.nodes {
                for (slot, &val) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
                    if let Some(list) = self.uses.get_mut(val.to_u32() as usize) {
                        list.push(UseSite { node: nid, slot });
                    }
                }
                for child in child_regions(module, nid) {
                    self.visit_region(module, child);
                }
            }
        }
    }

    /// Returns the defining [`NodeId`] of `val`, if any.
    pub(super) fn def_of(&self, val: ValueId) -> Option<NodeId> {
        self.def_node.get(val.to_u32() as usize).copied().flatten()
    }

    /// Returns all node-input use sites of `val`.
    pub(super) fn uses_of(&self, val: ValueId) -> &[UseSite] {
        self.uses
            .get(val.to_u32() as usize)
            .map_or(&[], Vec::as_slice)
    }

    /// Returns `true` iff `val` is yielded as any region's result.
    pub(super) fn is_region_result(&self, val: ValueId) -> bool {
        self.region_result
            .get(val.to_u32() as usize)
            .copied()
            .unwrap_or(true)
    }
}

/// Collects direct child regions owned by `nid`.
pub(super) fn child_regions(module: &ZirModule, nid: NodeId) -> Vec<RegionId> {
    let mut out = Vec::new();
    if let Some(node) = module.nodes.get(nid) {
        match node.kind {
            NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => out.push(body),
            NodeKind::Gamma { branches }
            | NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                out.push(body);
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    out.push(arm.handler);
                }
                if let Some(def_r) = default_arm {
                    out.push(def_r);
                }
            }
            _ => {}
        }
    }
    out
}

/// Verdict of non-escape analysis on an intermediate carrier value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EscapeVerdict {
    /// Carrier never escapes and is only consumed by approved pure sites.
    NonEscaping,
    /// Carrier escapes or hits an impure/unknown use (fail-closed).
    Escapes(SkipReason),
}

/// Verifies fail-closed that `val` is neither yielded as a region result nor
/// used by any node outside `allowed_nodes`.
pub(super) fn check_non_escaping(
    module: &ZirModule,
    idx: &UseDefIndex,
    val: ValueId,
    allowed_nodes: &[NodeId],
) -> EscapeVerdict {
    if idx.is_region_result(val) {
        return EscapeVerdict::Escapes(SkipReason::CarrierEscapes);
    }
    for u in idx.uses_of(val) {
        if allowed_nodes.contains(&u.node) {
            continue;
        }
        return match module.nodes.get(u.node).map(|n| n.kind) {
            Some(NodeKind::Apply { .. } | NodeKind::PortCall { .. } | NodeKind::Lambda { .. }) => {
                EscapeVerdict::Escapes(SkipReason::ImpureOrUnknownUse)
            }
            _ => EscapeVerdict::Escapes(SkipReason::CarrierEscapes),
        };
    }
    EscapeVerdict::NonEscaping
}

/// Returns `true` iff `region` (and nested regions) contains no impure side effects.
pub(super) fn is_pure_region(module: &ZirModule, rid: RegionId) -> bool {
    let nodes = module
        .regions
        .get(rid)
        .map_or(&[][..], |r| r.nodes.as_slice());
    for &nid in nodes {
        if matches!(
            module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::PortCall { .. } | NodeKind::Apply { .. })
        ) || !child_regions(module, nid)
            .into_iter()
            .all(|c| is_pure_region(module, c))
        {
            return false;
        }
    }
    true
}

/// Extracts a constant integer from `val` if defined by `NodeKind::Const(ConstVal::Int)`.
pub(super) fn const_int_of(module: &ZirModule, idx: &UseDefIndex, val: ValueId) -> Option<Int> {
    let Some(NodeKind::Const(cid)) = node_kind(module, idx.def_of(val)?) else {
        return None;
    };
    match module.const_val(cid) {
        Some(ConstVal::Int(n)) => Some(n.clone()),
        _ => None,
    }
}

/// Returns `true` iff `val` is statically known to contain only ASCII (`0..=127`) bytes.
pub(super) fn is_ascii_known(module: &ZirModule, idx: &UseDefIndex, val: ValueId) -> bool {
    is_ascii_known_rec(module, idx, val, 0)
}

fn is_ascii_known_rec(module: &ZirModule, idx: &UseDefIndex, val: ValueId, depth: usize) -> bool {
    let Some(nid) = (depth < 16).then(|| idx.def_of(val)).flatten() else {
        return false;
    };
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Const(cid)) => {
            matches!(module.const_val(cid), Some(ConstVal::Str(s)) if s.is_ascii())
        }
        Some(NodeKind::Prim(PrimOp::Add)) if is_str_edge(module, val) && ins.len() == 2 => {
            is_ascii_known_rec(module, idx, ins[0], depth + 1)
                && is_ascii_known_rec(module, idx, ins[1], depth + 1)
        }
        Some(NodeKind::Prim(PrimOp::StrFromCodepoint)) => ins
            .first()
            .is_some_and(|&cp| is_ascii_codepoint_expr(module, idx, cp)),
        Some(NodeKind::Prim(
            PrimOp::StrLower | PrimOp::StrUpper | PrimOp::StrTrim | PrimOp::StrSlice,
        )) => ins
            .first()
            .is_some_and(|&s| is_ascii_known_rec(module, idx, s, depth + 1)),
        _ => false,
    }
}

/// Returns `true` iff integer expression `val` is statically proven in `0..=127`.
pub(super) fn is_ascii_codepoint_expr(module: &ZirModule, idx: &UseDefIndex, val: ValueId) -> bool {
    if let Some((lo, hi)) = bounded_int_range(module, idx, val) {
        return lo >= 0 && hi <= 127;
    }
    let Some(nid) = idx.def_of(val) else {
        return false;
    };
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    matches!(
        module.nodes.get(nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::Add))
    ) && ins.len() == 2
        && bounded_int_range(module, idx, ins[0])
            .zip(bounded_int_range(module, idx, ins[1]))
            .is_some_and(|(a, b)| a.0 >= 0 && b.0 >= 0 && a.1 + b.1 <= 127)
}

pub(super) fn bounded_int_range(
    module: &ZirModule,
    idx: &UseDefIndex,
    val: ValueId,
) -> Option<(i64, i64)> {
    if let Some(v) = const_int_of(module, idx, val).and_then(|n| n.to_i64()) {
        return Some((v, v));
    }
    if let Some(iv) = module
        .edge_fact(val)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref())
        && let (Some(lo), Some(hi)) = (
            iv.lo.as_ref().and_then(Int::to_i64),
            iv.hi.as_ref().and_then(Int::to_i64),
        )
    {
        return Some((lo, hi));
    }
    let nid = idx.def_of(val)?;
    if node_kind(module, nid) == Some(NodeKind::Prim(PrimOp::Mod)) {
        let ins = node_ins(module, nid);
        if let Some(m) = ins
            .get(1)
            .and_then(|&v| const_int_of(module, idx, v))
            .and_then(|n| n.to_i64())
        {
            let lhs_nonneg = ins
                .first()
                .and_then(|&v| module.edge_fact(v))
                .and_then(|f| f.domain.as_ref())
                .and_then(|d| d.interval.as_ref())
                .and_then(|iv| iv.lo.as_ref())
                .is_some_and(|lo| *lo >= Int::from(0));
            if m > 0 && m <= 127 && lhs_nonneg {
                return Some((0, m - 1));
            }
        }
    }
    None
}

/// Returns `true` iff `val` has exact non-atom `ZirType::Int`.
pub(super) fn is_int_edge(module: &ZirModule, val: ValueId) -> bool {
    module
        .edge_fact(val)
        .is_some_and(|f| matches!(f.ty, ZirType::Int))
}

/// Returns `true` iff `val` has exact non-atom `ZirType::Str`.
pub(super) fn is_str_edge(module: &ZirModule, val: ValueId) -> bool {
    module
        .edge_fact(val)
        .is_some_and(|f| matches!(f.ty, ZirType::Str))
}

/// Returns `true` iff `val` has exact non-atom `ZirType::Bytes`.
pub(super) fn is_bytes_edge(module: &ZirModule, val: ValueId) -> bool {
    module
        .edge_fact(val)
        .is_some_and(|f| matches!(f.ty, ZirType::Bytes))
}

/// Returns `true` iff `val` has `ZirType::Array(_)`.
pub(super) fn is_array_edge(module: &ZirModule, val: ValueId) -> bool {
    module
        .edge_fact(val)
        .is_some_and(|f| matches!(f.ty, ZirType::Array(_)))
}

/// Classifies a ZIR node as belonging to a UMP-8A carrier family (for skip reporting).
pub(super) fn classify_carrier_op(module: &ZirModule, nid: NodeId) -> Option<CarrierKind> {
    match node_kind(module, nid) {
        Some(NodeKind::Prim(
            PrimOp::BytesMake
            | PrimOp::BytesLen
            | PrimOp::BytesGet
            | PrimOp::BytesSlice
            | PrimOp::BytesConcat,
        )) => Some(CarrierKind::Bytes),
        Some(NodeKind::Prim(
            PrimOp::StrSlice
            | PrimOp::StrByteLen
            | PrimOp::StrLen
            | PrimOp::StrByteAt
            | PrimOp::StrCharAt
            | PrimOp::StrFromBytes
            | PrimOp::StrFromCodepoint
            | PrimOp::StrLower
            | PrimOp::StrUpper
            | PrimOp::StrTrim
            | PrimOp::StrBytes
            | PrimOp::StrCodepoints
            | PrimOp::StrSplit,
        )) => Some(CarrierKind::Utf8String),
        Some(NodeKind::Prim(PrimOp::Add)) => {
            let out = node_out0(module, nid)?;
            is_str_edge(module, out).then_some(CarrierKind::Utf8String)
        }
        Some(NodeKind::Prim(
            PrimOp::ArrayMake
            | PrimOp::ArrayLen
            | PrimOp::ArrayGet
            | PrimOp::ArraySlice
            | PrimOp::ArrayPush
            | PrimOp::ArrayConcat,
        )) => Some(CarrierKind::Array),
        Some(NodeKind::Prim(PrimOp::SeqMake | PrimOp::SeqConcat | PrimOp::SeqSlice)) => {
            Some(CarrierKind::Seq)
        }
        _ => None,
    }
}

/// Records all candidate carrier ops in `rid` (and children) as skipped with `reason`.
pub(super) fn record_skipped_in_region_tree(
    module: &ZirModule,
    func: FuncId,
    rid: RegionId,
    reason: SkipReason,
    report: &mut CarrierFuseReport,
) {
    let nodes = module
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    for nid in nodes {
        if let Some(carrier) = classify_carrier_op(module, nid) {
            report.stats.sites_skipped += 1;
            report.skipped.push(SkippedCarrierSite {
                func,
                node: nid,
                carrier,
                reason,
            });
        }
        for child in child_regions(module, nid) {
            record_skipped_in_region_tree(module, func, child, reason, report);
        }
    }
}

/// Returns the [`NodeKind`] of `nid` if present in the arena.
#[inline]
pub(super) fn node_kind(module: &ZirModule, nid: NodeId) -> Option<NodeKind> {
    module.nodes.get(nid).map(|n| n.kind)
}

/// Returns the input slice of `nid` (empty if absent).
#[inline]
pub(super) fn node_ins(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_inputs(nid).unwrap_or(&[])
}

/// Returns the [`CarrierKind`] if `val` is an empty carrier constructor or constant.
pub(super) fn is_empty_carrier(
    module: &ZirModule,
    idx: &UseDefIndex,
    val: ValueId,
) -> Option<CarrierKind> {
    let nid = idx.def_of(val)?;
    let empty_ins = module.node_inputs(nid).is_some_and(<[ValueId]>::is_empty);
    match node_kind(module, nid) {
        Some(NodeKind::Prim(PrimOp::BytesMake)) if empty_ins => Some(CarrierKind::Bytes),
        Some(NodeKind::Prim(PrimOp::ArrayMake)) if empty_ins => Some(CarrierKind::Array),
        Some(NodeKind::Prim(PrimOp::SeqMake)) if empty_ins => Some(CarrierKind::Seq),
        Some(NodeKind::Const(cid)) => match module.const_val(cid) {
            Some(ConstVal::Bytes(bs)) if bs.is_empty() => Some(CarrierKind::Bytes),
            Some(ConstVal::Str(s)) if s.is_empty() => Some(CarrierKind::Utf8String),
            _ => None,
        },
        _ => None,
    }
}

/// Returns the first output [`ValueId`] of `nid`, if any.
#[inline]
pub(super) fn node_out0(module: &ZirModule, nid: NodeId) -> Option<ValueId> {
    module.node_outputs(nid).and_then(|o| o.first().copied())
}
