//! `O(V + E)` bottom-up memoized region purity and fuse-safety cache attached
//! to [`super::index::VerifyIndex`].

use zed_ds::Id;
use zed_zir::{ApplyTarget, NodeId, NodeKind, PrimOp, Purity, RegionId, ZirModule};

use super::guards::{
    const_i64_val, lambda_body_of, proved_nonzero_int, proved_positive_int, static_failure_atom,
    type_admits_atom,
};
use super::index::{VerifyIndex, collect_child_regions, gamma_brs, node_ins, node_outs};

/// Precomputed `O(1)`-query region purity and plain fuse-safety tables.
pub(crate) struct VerifyPurityCache {
    pub(crate) region_pure_total: Vec<bool>,
    pub(crate) region_cannot_fail: Vec<bool>,
    pub(crate) region_plain_fuse_safe: Vec<bool>,
}

impl VerifyPurityCache {
    pub(crate) fn empty() -> Self {
        Self {
            region_pure_total: Vec::new(),
            region_cannot_fail: Vec::new(),
            region_plain_fuse_safe: Vec::new(),
        }
    }

    /// Computes bottom-up purity and plain fuse-safety tables in `O(V + E)`.
    pub(crate) fn build(module: &ZirModule, idx: &VerifyIndex) -> Self {
        let r_len = module.regions.len();
        let f_len = module.funcs.len();
        let postorder = compute_postorder(module, idx);
        let mut region_pure_total = vec![false; r_len];
        let mut region_cannot_fail = vec![false; r_len];

        for &rid in &postorder {
            let pure = module.regions.get(rid).is_some_and(|reg| {
                reg.nodes.iter().all(|&nid| {
                    node_pure_total_with_tables(
                        module,
                        idx,
                        nid,
                        &region_pure_total,
                        &region_cannot_fail,
                    )
                })
            });
            region_pure_total[rid.index()] = pure;
            region_cannot_fail[rid.index()] = pure
                && module.regions.get(rid).is_some_and(|reg| {
                    reg.results.iter().all(|&v| {
                        static_failure_atom(module, idx, v).is_none()
                            && module
                                .edge_fact(v)
                                .is_some_and(|f| !type_admits_atom(&f.ty))
                    })
                });
        }

        let mut func_pure_total = vec![false; f_len];
        for (fid, func) in module.funcs.iter_enumerated() {
            func_pure_total[fid.index()] = region_cannot_fail
                .get(func.body.index())
                .copied()
                .unwrap_or(false);
        }

        let mut region_plain_fuse_safe = vec![false; r_len];
        for &rid in &postorder {
            let safe = module.regions.get(rid).is_some_and(|reg| {
                reg.nodes.iter().all(|&nid| {
                    node_plain_fuse_safe(
                        module,
                        idx,
                        nid,
                        &region_pure_total,
                        &region_cannot_fail,
                        &func_pure_total,
                        &region_plain_fuse_safe,
                    )
                })
            });
            region_plain_fuse_safe[rid.index()] = safe;
        }

        Self {
            region_pure_total,
            region_cannot_fail,
            region_plain_fuse_safe,
        }
    }
}

fn compute_postorder(module: &ZirModule, idx: &VerifyIndex) -> Vec<RegionId> {
    let r_len = module.regions.len();
    let mut state = vec![0u8; r_len];
    let mut postorder = Vec::with_capacity(r_len);
    let mut stack: Vec<(RegionId, bool)> = Vec::new();
    let mut child_buf = Vec::new();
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
                    child_buf.clear();
                    collect_child_regions(module, nid, &mut child_buf);
                    for &c in &child_buf {
                        if state.get(c.index()).copied() == Some(0) {
                            stack.push((c, false));
                        }
                    }
                    for_each_outer_lambda(module, idx, nid, |body| {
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

/// Checks single-node purity in `O(deg(nid))` using memoized tables.
pub(crate) fn node_pure_total_with_tables(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    region_pure: &[bool],
    region_no_fail: &[bool],
) -> bool {
    let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    if matches!(kind, NodeKind::Return) {
        return true;
    }
    if !node_outs(module, nid).iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    }) {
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
        } => gamma_brs(module, branches)
            .iter()
            .all(|&br| region_pure.get(br.index()).copied().unwrap_or(false)),
        NodeKind::ElseHandle { .. } => {
            let mut cs = Vec::new();
            collect_child_regions(module, nid, &mut cs);
            cs.iter()
                .all(|&c| region_pure.get(c.index()).copied().unwrap_or(false))
        }
        NodeKind::Prim(op) => prim_pure_total(module, idx, nid, op, region_no_fail),
        NodeKind::Apply { .. } | NodeKind::Theta { .. } | NodeKind::PortCall { .. } => false,
    }
}

fn is_always_total_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::Add
            | P::Sub
            | P::Mul
            | P::Neg
            | P::Abs
            | P::Eq
            | P::Ne
            | P::Lt
            | P::Le
            | P::Gt
            | P::Ge
            | P::And
            | P::Or
            | P::Not
            | P::Xor
            | P::BitAnd
            | P::BitOr
            | P::BitXor
            | P::BitNot
            | P::TupleMake
            | P::TupleGet(_)
            | P::RecordMake
            | P::RecordGet(_)
            | P::RecordWith(_)
            | P::AtomWrap(_)
            | P::AtomTag
            | P::AtomPayload
            | P::AtomIs(_)
            | P::IsAnyAtom
            | P::ArrayMake
            | P::ArrayLen
            | P::ArrayPush
            | P::ArrayConcat
            | P::MapMake
            | P::MapSet
            | P::MapRemove
            | P::MapLen
            | P::MapContains
            | P::MapKeys
            | P::MapValues
            | P::MapImage
            | P::SetMake
            | P::SetInsert
            | P::SetRemove
            | P::SetContains
            | P::SetLen
            | P::SetUnion
            | P::SetInter
            | P::SetDiff
            | P::BytesLen
            | P::BytesConcat
            | P::RangeMake { .. }
            | P::RangeMakeOpen
            | P::RangeLen
            | P::RangeContains
            | P::SeqMake
            | P::SeqConcat
            | P::SeqOrderedValues
    )
}

fn prim_pure_total(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    op: PrimOp,
    region_no_fail: &[bool],
) -> bool {
    use PrimOp as P;
    if is_always_total_prim(op) {
        return true;
    }
    let inputs = node_ins(module, nid);
    match op {
        P::Div => inputs
            .get(1)
            .is_some_and(|&d| proved_nonzero_int(module, idx, d)),
        P::Mod => inputs
            .get(1)
            .is_some_and(|&d| proved_positive_int(module, idx, d)),
        P::Reindex | P::Group | P::Discard | P::Classes => {
            idx.remap_of(module, nid)
                .is_some_and(|info| !info.may_collide)
                && inputs.iter().skip(1).all(|&f| {
                    lambda_body_of(module, idx, f)
                        .and_then(|b| region_no_fail.get(b.index()).copied())
                        .unwrap_or(false)
                })
        }
        P::Join3 => inputs
            .get(2)
            .and_then(|&fv| const_i64_val(module, idx, fv))
            .is_some_and(|raw| {
                let lp = (raw & 3) as u8;
                let bp = ((raw >> 2) & 3) as u8;
                let rp = ((raw >> 4) & 3) as u8;
                lp != 2 && bp != 2 && rp != 2 && (raw & 1024) == 0
            }),
        P::SeqSort => inputs.get(2).is_none_or(|&kf| {
            lambda_body_of(module, idx, kf)
                .and_then(|b| region_no_fail.get(b.index()).copied())
                .unwrap_or(false)
        }),
        _ => false,
    }
}

fn node_plain_fuse_safe(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    region_pure: &[bool],
    region_no_fail: &[bool],
    func_no_fail: &[bool],
    plain_safe: &[bool],
) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    for &out_v in node_outs(module, nid) {
        let Some(fact) = module.edge_fact(out_v) else {
            return false;
        };
        if static_failure_atom(module, idx, out_v).is_some() || type_admits_atom(&fact.ty) {
            return false;
        }
    }
    match node.kind {
        NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Lambda { body, .. } => plain_safe.get(body.index()).copied().unwrap_or(false),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => gamma_brs(module, branches)
            .iter()
            .all(|&br| plain_safe.get(br.index()).copied().unwrap_or(false)),
        NodeKind::Apply { target } => match target {
            ApplyTarget::Direct(fid) => func_no_fail.get(fid.index()).copied().unwrap_or(false),
            ApplyTarget::Indirect => node_ins(module, nid)
                .first()
                .copied()
                .and_then(|callee| lambda_body_of(module, idx, callee))
                .and_then(|b| region_no_fail.get(b.index()).copied())
                .unwrap_or(false),
        },
        NodeKind::Prim(_) => {
            node_pure_total_with_tables(module, idx, nid, region_pure, region_no_fail)
        }
        _ => false,
    }
}

fn for_each_outer_lambda(
    module: &ZirModule,
    idx: &VerifyIndex,
    nid: NodeId,
    mut f: impl FnMut(RegionId),
) {
    let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
        return;
    };
    let ins = node_ins(module, nid);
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
