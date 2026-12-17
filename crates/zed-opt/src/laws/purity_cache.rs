//! `O(V + E)` bottom-up memoized region/function purity and fuse-safety cache
//! attached to [`super::index::ModuleIndex`].

use zed_ds::Id;
use zed_zir::{ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ZirModule};

/// Operation presence bitmask constants for `O(1)` law fast-skipping.
pub(crate) mod op_mask {
    pub(crate) const REINDEX: u64 = 1 << 0;
    pub(crate) const DISCARD: u64 = 1 << 1;
    pub(crate) const GROUP: u64 = 1 << 2;
    pub(crate) const PREFIX_SCAN: u64 = 1 << 3;
    pub(crate) const THETA: u64 = 1 << 4;
    pub(crate) const GAMMA: u64 = 1 << 5;
    pub(crate) const ELSE_HANDLE: u64 = 1 << 6;
    pub(crate) const PORT_CALL: u64 = 1 << 7;
    pub(crate) const LOOKUP: u64 = 1 << 8;
    pub(crate) const COLL_LEN: u64 = 1 << 9;
    pub(crate) const UNION: u64 = 1 << 10;
    pub(crate) const JOIN: u64 = 1 << 11;
    pub(crate) const SEQ_SORT: u64 = 1 << 12;
    pub(crate) const ATOM: u64 = 1 << 13;
}

pub(crate) fn classify_node_mask(module: &ZirModule, kind: NodeKind) -> u64 {
    use op_mask as m;
    match kind {
        NodeKind::Const(cid) => {
            if matches!(module.const_val(cid), Some(ConstVal::Atom(_))) {
                m::ATOM
            } else {
                0
            }
        }
        NodeKind::Theta { .. } => m::THETA,
        NodeKind::Gamma { .. } => m::GAMMA,
        NodeKind::ElseHandle { .. } => m::ELSE_HANDLE,
        NodeKind::PortCall { .. } => m::PORT_CALL,
        NodeKind::Prim(op) => match op {
            PrimOp::Reindex => m::REINDEX,
            PrimOp::Discard => m::DISCARD,
            PrimOp::Group => m::GROUP,
            PrimOp::PrefixScan => m::PREFIX_SCAN,
            PrimOp::MapGet | PrimOp::ArrayGet | PrimOp::RangeGet => m::LOOKUP,
            PrimOp::ArrayLen | PrimOp::MapLen | PrimOp::SetLen | PrimOp::RangeLen => m::COLL_LEN,
            PrimOp::ArrayConcat | PrimOp::SeqConcat | PrimOp::SetUnion => m::UNION,
            PrimOp::Join3 | PrimOp::JoinDiff | PrimOp::JoinNWay | PrimOp::CollPartWin => m::JOIN,
            PrimOp::SeqSort => m::SEQ_SORT,
            PrimOp::AtomWrap(_) => m::ATOM,
            _ => 0,
        },
        _ => 0,
    }
}

use super::guards::{lambda_body_of, proved_nonzero_int, static_failure_atom, type_admits_atom};
use super::index::ModuleIndex;
use super::linear::{POLICY_ASSERT_EMPTY, decode_join3_flags};

/// Precomputed `O(1)`-query region purity and fuse-safety tables built in `O(V + E)`.
pub(crate) struct PurityCache {
    pub(crate) region_pure_total: Vec<bool>,
    pub(crate) region_cannot_fail: Vec<bool>,
    pub(crate) fuse_region_cannot_fail: Vec<bool>,
    pub(crate) region_plain_fuse_safe: Vec<bool>,
}

impl PurityCache {
    /// Builds all memoized region/function purity tables in one iterative `O(V + E)` pass.
    pub(crate) fn build(module: &ZirModule, idx: &ModuleIndex) -> Self {
        let postorder = compute_region_postorder(module, idx);
        let (region_pure_total, region_cannot_fail, fuse_region_cannot_fail) =
            compute_region_tables(module, idx, &postorder);
        let mut func_fuse_cannot_fail = vec![false; module.funcs.len()];
        for (fid, func) in module.funcs.iter_enumerated() {
            func_fuse_cannot_fail[fid.index()] = fuse_region_cannot_fail
                .get(func.body.index())
                .copied()
                .unwrap_or(false);
        }
        let mut region_plain_fuse_safe = vec![false; module.regions.len()];
        for &rid in &postorder {
            let safe = module.regions.get(rid).is_some_and(|reg| {
                reg.nodes.iter().all(|&nid| {
                    node_plain_fuse_safe(
                        module,
                        idx,
                        nid,
                        &region_pure_total,
                        &fuse_region_cannot_fail,
                        &func_fuse_cannot_fail,
                        &region_plain_fuse_safe,
                    )
                })
            });
            region_plain_fuse_safe[rid.index()] = safe;
        }
        Self {
            region_pure_total,
            region_cannot_fail,
            fuse_region_cannot_fail,
            region_plain_fuse_safe,
        }
    }

    pub(crate) fn empty() -> Self {
        Self {
            region_pure_total: Vec::new(),
            region_cannot_fail: Vec::new(),
            fuse_region_cannot_fail: Vec::new(),
            region_plain_fuse_safe: Vec::new(),
        }
    }
}

fn compute_region_tables(
    module: &ZirModule,
    idx: &ModuleIndex,
    postorder: &[RegionId],
) -> (Vec<bool>, Vec<bool>, Vec<bool>) {
    let r_len = module.regions.len();
    let mut region_pure_total = vec![false; r_len];
    let mut region_cannot_fail = vec![false; r_len];
    let mut subtree_outer_ok = vec![false; r_len];
    let mut fuse_region_cannot_fail = vec![false; r_len];

    for &rid in postorder {
        let pure = module.regions.get(rid).is_some_and(|reg| {
            reg.nodes
                .iter()
                .all(|&nid| node_pure_total_with_table(module, idx, nid, &region_pure_total))
        });
        region_pure_total[rid.index()] = pure;

        let no_fail = pure
            && module.regions.get(rid).is_some_and(|reg| {
                reg.results.iter().all(|&v| {
                    static_failure_atom(module, idx, v).is_none()
                        && module
                            .edge_fact(v)
                            .is_some_and(|f| !type_admits_atom(&f.ty))
                })
            });
        region_cannot_fail[rid.index()] = no_fail;

        let outer_ok = module.regions.get(rid).is_some_and(|reg| {
            reg.nodes.iter().all(|&nid| {
                let mut ok = true;
                for_each_child_region(module, nid, |c| {
                    ok &= subtree_outer_ok.get(c.index()).copied().unwrap_or(false);
                });
                for_each_outer_lambda_body(module, idx, nid, |b| {
                    ok &= fuse_region_cannot_fail
                        .get(b.index())
                        .copied()
                        .unwrap_or(false);
                });
                ok
            })
        });
        subtree_outer_ok[rid.index()] = outer_ok;
        fuse_region_cannot_fail[rid.index()] = no_fail && outer_ok;
    }
    (
        region_pure_total,
        region_cannot_fail,
        fuse_region_cannot_fail,
    )
}

fn compute_region_postorder(module: &ZirModule, idx: &ModuleIndex) -> Vec<RegionId> {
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

/// Checks single-node purity in `O(deg(nid))` using memoized `region_pure_total`.
pub(crate) fn node_pure_total_with_table(
    module: &ZirModule,
    idx: &ModuleIndex,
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
    idx: &ModuleIndex,
    nid: NodeId,
    op: PrimOp,
    region_pure: &[bool],
) -> bool {
    use PrimOp as P;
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
        P::KeypathShow | P::KeypathOrigin | P::KeypathOriginShow | P::KeypathShard => true,
        P::StrLen | P::StrByteLen | P::StrBytes | P::StrSlice | P::StrCodepoints => true,
        P::StrSplit | P::StrJoin | P::StrLower | P::StrUpper | P::StrTrim => true,
        P::StrNfc | P::StrNfd | P::StrNfkc | P::StrNfkd => true,
        P::CastToF64 | P::CastToF32 | P::CastFloatFormat | P::CastToStr | P::CastF32ToStr => true,
        P::TargetHasIntrinsic(_) => true,
        P::Div
        | P::Mod
        | P::Reindex
        | P::Group
        | P::Discard
        | P::Classes
        | P::Join3
        | P::SeqSort => prim_dynamic_pure_total(module, idx, nid, op, region_pure),
        P::Pow | P::Shl | P::Shr | P::BytesMake | P::BytesGet | P::BytesSlice => false,
        P::ArrayGet | P::ArrayPop | P::ArraySet | P::ArraySlice => false,
        P::MapGet | P::MapInverse | P::RangeGet | P::RangeSlice => false,
        P::SeqSlice | P::SeqSliceByKey | P::SeqChunkBy | P::SeqRangeSummary | P::ParFold => false,
        P::PrefixScan | P::JoinDiff | P::JoinNWay | P::CollPatch | P::CollPartWin => false,
        P::BoxAllocZeroed | P::WriteHoleSlot | P::KeypathEntries => false,
        P::StrFromCodepoint | P::StrCharAt | P::StrByteAt | P::StrFromBytes => false,
        P::CodecApply | P::DbspApply | P::RtCompile | P::StoreOp | P::CastToInt => false,
        P::GrammarParse | P::GrammarSerialize | P::GrammarParseRecover => false,
    }
}

fn prim_dynamic_pure_total(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    op: PrimOp,
    region_pure: &[bool],
) -> bool {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    match op {
        PrimOp::Div => inputs
            .get(1)
            .is_some_and(|&d| proved_nonzero_int(module, idx, d).is_some()),
        PrimOp::Mod => inputs
            .get(1)
            .is_some_and(|&d| zed_verify::proved_positive_int_value(module, d)),
        PrimOp::Reindex | PrimOp::Group | PrimOp::Discard | PrimOp::Classes => {
            idx.remap_of(module, nid)
                .is_some_and(|info| !info.may_collide)
                && inputs.iter().skip(1).all(|&f| {
                    lambda_body_of(module, idx, f)
                        .and_then(|b| region_pure.get(b.index()).copied())
                        .unwrap_or(false)
                })
        }
        PrimOp::Join3 => inputs
            .get(2)
            .and_then(|&fv| super::group_b2::const_i64(module, idx, fv))
            .is_some_and(|raw| {
                let f = decode_join3_flags(raw);
                f.lp != POLICY_ASSERT_EMPTY
                    && f.bp != POLICY_ASSERT_EMPTY
                    && f.rp != POLICY_ASSERT_EMPTY
                    && !f.has_handlers
            }),
        PrimOp::SeqSort => inputs.get(2).is_none_or(|&kf| {
            lambda_body_of(module, idx, kf)
                .and_then(|b| region_pure.get(b.index()).copied())
                .unwrap_or(false)
        }),
        _ => false,
    }
}

fn node_plain_fuse_safe(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    region_pure: &[bool],
    fuse_no_fail: &[bool],
    func_no_fail: &[bool],
    plain_safe: &[bool],
) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    for &out_v in module.node_outputs(nid).unwrap_or(&[]) {
        let Some(fact) = module.edge_fact(out_v) else {
            return false;
        };
        if fact.purity != Purity::Pure
            || static_failure_atom(module, idx, out_v).is_some()
            || type_admits_atom(&fact.ty)
        {
            return false;
        }
    }
    match node.kind {
        NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::PortCall { .. } | NodeKind::Theta { .. } | NodeKind::ElseHandle { .. } => false,
        NodeKind::Lambda { body, .. } => plain_safe.get(body.index()).copied().unwrap_or(false),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => module
            .gamma_branches(branches)
            .unwrap_or(&[])
            .iter()
            .all(|&br| plain_safe.get(br.index()).copied().unwrap_or(false)),
        NodeKind::Apply { target } => match target {
            ApplyTarget::Direct(fid) => func_no_fail.get(fid.index()).copied().unwrap_or(false),
            ApplyTarget::Indirect => module
                .node_inputs(nid)
                .and_then(|ins| ins.first().copied())
                .and_then(|callee| lambda_body_of(module, idx, callee))
                .and_then(|b| fuse_no_fail.get(b.index()).copied())
                .unwrap_or(false),
        },
        NodeKind::Prim(op) => prim_plain_fuse_safe(module, idx, nid, op, region_pure, fuse_no_fail),
    }
}

fn prim_plain_fuse_safe(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    op: PrimOp,
    region_pure: &[bool],
    fuse_no_fail: &[bool],
) -> bool {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    if matches!(
        op,
        PrimOp::Reindex | PrimOp::Group | PrimOp::Discard | PrimOp::Classes
    ) {
        return idx
            .remap_of(module, nid)
            .is_some_and(|info| !info.may_collide)
            && inputs.iter().skip(1).all(|&f| {
                lambda_body_of(module, idx, f)
                    .and_then(|b| fuse_no_fail.get(b.index()).copied())
                    .unwrap_or(false)
            });
    }
    if op == PrimOp::SeqSort {
        return inputs.get(2).is_none_or(|&kf| {
            lambda_body_of(module, idx, kf)
                .and_then(|b| fuse_no_fail.get(b.index()).copied())
                .unwrap_or(false)
        });
    }
    node_pure_total_with_table(module, idx, nid, region_pure)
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
    idx: &ModuleIndex,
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
