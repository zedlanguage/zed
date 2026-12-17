//! `O(V + E)` bottom-up memoized region/function purity cache attached to
//! [`super::index::ReplayIndex`].

use zed_ds::Id;
use zed_zir::{NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirModule};

use super::guards::{
    POLICY_ASSERT_EMPTY, decode_join3_flags, lambda_body_of, proved_nonzero_int,
    static_failure_atom, type_admits_atom,
};
use super::index::ReplayIndex;
use super::monoid::const_i64;

/// Precomputed `O(1)`-query region purity tables built in `O(V + E)`.
pub(crate) struct ReplayPurityCache {
    pub(crate) node_pure: Vec<bool>,
    pub(crate) region_pure_total: Vec<bool>,
    pub(crate) region_impure_count: Vec<u32>,
}

impl ReplayPurityCache {
    pub(crate) fn empty() -> Self {
        Self {
            node_pure: Vec::new(),
            region_pure_total: Vec::new(),
            region_impure_count: Vec::new(),
        }
    }

    /// Computes bottom-up `node_pure`, `region_pure_total`, and
    /// `region_impure_count` in a single iterative `O(V + E)` pass.
    pub(crate) fn build(module: &ZirModule, idx: &ReplayIndex) -> Self {
        let r_len = module.regions.len();
        let postorder = compute_postorder(module, idx);
        let mut node_pure = vec![true; module.nodes.len()];
        let mut region_pure_total = vec![false; r_len];
        let mut region_impure_count = vec![0u32; r_len];

        for &rid in &postorder {
            let mut bad = 0u32;
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    let ok = node_pure_total_with_table(module, idx, nid, &region_pure_total);
                    if let Some(slot) = node_pure.get_mut(nid.index()) {
                        *slot = ok;
                    }
                    if !ok {
                        bad = bad.saturating_add(1);
                    }
                }
            } else {
                bad = 1;
            }
            region_impure_count[rid.index()] = bad;
            region_pure_total[rid.index()] = bad == 0;
        }
        Self {
            node_pure,
            region_pure_total,
            region_impure_count,
        }
    }

    /// Updates one node's cached purity and its region's impurity counter in `O(1)`.
    pub(crate) fn update_node_purity(&mut self, rid: RegionId, nid: NodeId, new_pure: bool) {
        let old_pure = self.node_pure.get(nid.index()).copied().unwrap_or(true);
        if old_pure == new_pure {
            return;
        }
        if let Some(slot) = self.node_pure.get_mut(nid.index()) {
            *slot = new_pure;
        }
        if let Some(cnt) = self.region_impure_count.get_mut(rid.index()) {
            if new_pure {
                *cnt = cnt.saturating_sub(1);
            } else {
                *cnt = cnt.saturating_add(1);
            }
            if let Some(rp) = self.region_pure_total.get_mut(rid.index()) {
                *rp = *cnt == 0;
            }
        }
    }

    /// Recomputes cached purity for a single function's reachable regions in `O(|F_fid|)`.
    pub(crate) fn refresh_func(&mut self, module: &ZirModule, idx: &ReplayIndex, root: RegionId) {
        if self.node_pure.len() < module.nodes.len() {
            self.node_pure.resize(module.nodes.len(), true);
        }
        if self.region_pure_total.len() < module.regions.len() {
            self.region_pure_total.resize(module.regions.len(), false);
            self.region_impure_count.resize(module.regions.len(), 0);
        }
        let mut seen = zed_hash::FxHashSet::default();
        let mut postorder = Vec::new();
        let mut stack = vec![(root, false)];
        while let Some((rid, expanded)) = stack.pop() {
            if expanded {
                postorder.push(rid);
                continue;
            }
            if !seen.insert(rid) {
                continue;
            }
            stack.push((rid, true));
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    for_each_child_region(module, nid, |c| {
                        if !seen.contains(&c) {
                            stack.push((c, false));
                        }
                    });
                    for_each_outer_lambda_body(module, idx, nid, |b| {
                        if !seen.contains(&b) {
                            stack.push((b, false));
                        }
                    });
                }
            }
        }
        for rid in postorder {
            let mut bad = 0u32;
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    let ok = node_pure_total_with_table(module, idx, nid, &self.region_pure_total);
                    if let Some(slot) = self.node_pure.get_mut(nid.index()) {
                        *slot = ok;
                    }
                    if !ok {
                        bad = bad.saturating_add(1);
                    }
                }
            }
            self.region_impure_count[rid.index()] = bad;
            self.region_pure_total[rid.index()] = bad == 0;
        }
    }
}

fn compute_postorder(module: &ZirModule, idx: &ReplayIndex) -> Vec<RegionId> {
    let r_len = module.regions.len();
    let mut state = vec![0u8; r_len];
    let mut postorder = Vec::with_capacity(r_len);
    let mut stack: Vec<(RegionId, bool)> = Vec::new();
    for (root, _) in module.regions.iter_enumerated() {
        if state[root.index()] != 0 {
            continue;
        }
        stack.push((root, false));
        while let Some((rid, expanded)) = stack.pop() {
            if expanded {
                if state[rid.index()] == 1 {
                    state[rid.index()] = 2;
                    postorder.push(rid);
                }
                continue;
            }
            if state[rid.index()] != 0 {
                continue;
            }
            state[rid.index()] = 1;
            stack.push((rid, true));
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    for_each_child_region(module, nid, |child| {
                        if state.get(child.index()).copied() == Some(0) {
                            stack.push((child, false));
                        }
                    });
                    for_each_outer_lambda_body(module, idx, nid, |body| {
                        if state.get(body.index()).copied() == Some(0) {
                            stack.push((body, false));
                        }
                    });
                }
            }
        }
    }
    postorder
}

/// Checks single-node purity in `O(deg(nid))` using memoized `region_pure`.
pub(crate) fn node_pure_total_with_table(
    module: &ZirModule,
    idx: &ReplayIndex,
    nid: NodeId,
    region_pure: &[bool],
) -> bool {
    let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    if matches!(kind, NodeKind::Return) {
        return true;
    }
    if !outputs_pure(module, nid) {
        return false;
    }
    match kind {
        NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Lambda { body, .. } => region_pure.get(body.index()).copied().unwrap_or(false),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => module
            .gamma_branches(branches)
            .unwrap_or(&[])
            .iter()
            .all(|&br| region_pure.get(br.index()).copied().unwrap_or(false)),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            region_pure.get(body.index()).copied().unwrap_or(false)
                && module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .all(|a| region_pure.get(a.handler.index()).copied().unwrap_or(false))
                && default_arm.is_none_or(|d| region_pure.get(d.index()).copied().unwrap_or(false))
        }
        NodeKind::Prim(op) => prim_pure_total_with_table(module, idx, nid, op, region_pure),
        NodeKind::Apply { .. } | NodeKind::Theta { .. } | NodeKind::PortCall { .. } => false,
    }
}

fn prim_pure_total_with_table(
    module: &ZirModule,
    idx: &ReplayIndex,
    nid: NodeId,
    op: PrimOp,
    region_pure: &[bool],
) -> bool {
    use PrimOp as P;
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    match op {
        P::Add | P::Sub | P::Mul | P::Neg | P::Abs => true,
        P::Eq | P::Ne | P::Lt | P::Le | P::Gt | P::Ge => true,
        P::And | P::Or | P::Not | P::Xor => true,
        P::BitAnd | P::BitOr | P::BitXor | P::BitNot => true,
        P::TupleMake | P::TupleGet(_) | P::RecordMake | P::RecordGet(_) | P::RecordWith(_) => true,
        P::AtomWrap(_) | P::AtomTag | P::AtomPayload | P::AtomIs(_) | P::IsAnyAtom => true,
        P::ArrayMake | P::ArrayLen | P::ArrayPush | P::ArrayConcat => true,
        P::MapMake | P::MapSet | P::MapRemove | P::MapLen | P::MapContains => true,
        P::MapKeys | P::MapValues | P::MapImage => true,
        P::SetMake | P::SetInsert | P::SetRemove | P::SetContains | P::SetLen => true,
        P::SetUnion | P::SetInter | P::SetDiff | P::BytesLen | P::BytesConcat => true,
        P::RangeMake { .. } | P::RangeMakeOpen | P::RangeLen | P::RangeContains => true,
        P::SeqMake | P::SeqConcat | P::SeqOrderedValues => true,
        P::KeypathShow
        | P::KeypathOrigin
        | P::KeypathOriginShow
        | P::KeypathShard
        | P::StrLen
        | P::StrByteLen
        | P::StrBytes
        | P::StrSlice
        | P::StrCodepoints
        | P::StrSplit
        | P::StrJoin
        | P::StrLower
        | P::StrUpper
        | P::StrTrim
        | P::StrNfc
        | P::StrNfd
        | P::StrNfkc
        | P::StrNfkd
        | P::CastToF64
        | P::CastToF32
        | P::CastFloatFormat
        | P::CastToStr
        | P::CastF32ToStr
        | P::TargetHasIntrinsic(_) => true,
        P::Div => inputs
            .get(1)
            .is_some_and(|&d| proved_nonzero_int(module, idx, d).is_some()),
        P::Mod => inputs
            .get(1)
            .is_some_and(|&d| crate::domain_fact::proved_positive_int_value(module, d)),
        P::Reindex | P::Group | P::Discard | P::Classes => {
            remap_pure_total(module, idx, nid, inputs, region_pure)
        }
        P::Join3 => join3_pure_total(module, idx, inputs),
        P::SeqSort => inputs.get(2).is_none_or(|&kf| {
            lambda_body_of(module, idx, kf)
                .and_then(|b| region_pure.get(b.index()).copied())
                .unwrap_or(false)
        }),
        P::Pow | P::Shl | P::Shr | P::BytesMake | P::BytesGet | P::BytesSlice => false,
        P::ArrayGet | P::ArrayPop | P::ArraySet | P::ArraySlice => false,
        P::MapGet | P::MapInverse | P::RangeGet | P::RangeSlice => false,
        P::SeqSlice | P::SeqSliceByKey | P::SeqChunkBy | P::SeqRangeSummary | P::ParFold => false,
        P::PrefixScan | P::JoinDiff | P::JoinNWay | P::CollPatch | P::CollPartWin => false,
        P::BoxAllocZeroed | P::WriteHoleSlot => false,
        P::StrFromCodepoint
        | P::StrCharAt
        | P::StrByteAt
        | P::CodecApply
        | P::DbspApply
        | P::KeypathEntries
        | P::RtCompile
        | P::GrammarParse
        | P::GrammarSerialize
        | P::GrammarParseRecover
        | P::StoreOp
        | P::StrFromBytes
        | P::CastToInt => false,
    }
}

fn remap_pure_total(
    module: &ZirModule,
    idx: &ReplayIndex,
    nid: NodeId,
    inputs: &[ValueId],
    region_pure: &[bool],
) -> bool {
    idx.remap_of(module, nid)
        .is_some_and(|info| !info.may_collide)
        && inputs.iter().skip(1).all(|&f| {
            lambda_body_of(module, idx, f)
                .and_then(|b| region_pure.get(b.index()).copied())
                .unwrap_or(false)
        })
}

fn join3_pure_total(module: &ZirModule, idx: &ReplayIndex, inputs: &[ValueId]) -> bool {
    inputs
        .get(2)
        .and_then(|&fv| const_i64(module, idx, fv))
        .is_some_and(|raw| {
            let f = decode_join3_flags(raw);
            f.lp != POLICY_ASSERT_EMPTY
                && f.bp != POLICY_ASSERT_EMPTY
                && f.rp != POLICY_ASSERT_EMPTY
                && !f.has_handlers
        })
}

/// Checks `region_cannot_fail` in `O(|results|)` via memoized `region_pure_total`.
pub(crate) fn region_cannot_fail_cached(
    module: &ZirModule,
    idx: &ReplayIndex,
    root: RegionId,
) -> bool {
    idx.purity
        .region_pure_total
        .get(root.index())
        .copied()
        .unwrap_or(false)
        && module.regions.get(root).is_some_and(|reg| {
            reg.results.iter().all(|&v| {
                static_failure_atom(module, idx, v).is_none()
                    && module
                        .edge_fact(v)
                        .is_some_and(|f| !type_admits_atom(&f.ty))
            })
        })
}

fn outputs_pure(module: &ZirModule, nid: NodeId) -> bool {
    module.node_outputs(nid).unwrap_or(&[]).iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    })
}

pub(crate) fn for_each_child_region(module: &ZirModule, nid: NodeId, mut f: impl FnMut(RegionId)) {
    let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
        return;
    };
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => f(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                f(br);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            f(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                f(arm.handler);
            }
            if let Some(d) = default_arm {
                f(d);
            }
        }
        _ => {}
    }
}

fn for_each_outer_lambda_body(
    module: &ZirModule,
    idx: &ReplayIndex,
    nid: NodeId,
    mut f: impl FnMut(RegionId),
) {
    let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
        return;
    };
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let args: &[zed_zir::ValueId] = match op {
        PrimOp::Reindex | PrimOp::Group | PrimOp::Discard | PrimOp::Classes => {
            ins.get(1..).unwrap_or(&[])
        }
        PrimOp::SeqSort => ins.get(2..3).unwrap_or(&[]),
        _ => return,
    };
    for &arg in args {
        if let Some(body) = lambda_body_of(module, idx, arg) {
            f(body);
        }
    }
}
