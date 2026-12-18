//! Iterative RVSDG region tree construction, `Theta` invariant parameter mapping,
//! per-region topological sorting, fallibility classification, and report hashing.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_zir::{
    NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::model::{DOM_HOIST_REPORT_V1, HoistRefusal, HoistWitness};

pub(super) struct RegionTree {
    pub(super) parent_region: Vec<Option<RegionId>>,
    pub(super) owner_node: Vec<Option<NodeId>>,
    pub(super) loop_depth: Vec<u16>,
    pub(super) in_cond: Vec<bool>,
    pub(super) in_crypto: Vec<bool>,
    pub(super) preorder: Vec<RegionId>,
}

struct WalkFrame {
    rid: RegionId,
    parent: Option<RegionId>,
    owner: Option<NodeId>,
    depth: u16,
    crypto: bool,
}

/// Builds the iterative RVSDG region hierarchy and outermost-first preorder list.
pub(super) fn build_region_tree(module: &ZirModule) -> RegionTree {
    let r_len = module.regions.len();
    let mut parent_region = vec![None; r_len];
    let mut owner_node = vec![None; r_len];
    let mut loop_depth = vec![0u16; r_len];
    let mut in_cond = vec![false; r_len];
    let mut in_crypto = vec![false; r_len];
    let mut preorder = Vec::with_capacity(r_len);

    let mut crypto_par_forks = zed_hash::FastHashSet::default();
    for plan in &module.par_fork_plans {
        if plan.cryptosafe {
            crypto_par_forks.insert(plan.node);
        }
    }
    let mut stack: Vec<WalkFrame> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.push(WalkFrame {
            rid: func.body,
            parent: None,
            owner: None,
            depth: 0,
            crypto: module.is_cryptosafe_func(fid),
        });
    }
    while let Some(fr) = stack.pop() {
        let Some(reg) = module.regions.get(fr.rid) else {
            continue;
        };
        let my_depth = if reg.kind == RegionKind::ThetaBody {
            fr.depth.saturating_add(1)
        } else {
            fr.depth
        };
        let my_cond = matches!(
            reg.kind,
            RegionKind::GammaBranch
                | RegionKind::ElseHandler
                | RegionKind::ParBoolBranch
                | RegionKind::ParForkBranch
        );
        parent_region[fr.rid.index()] = fr.parent;
        owner_node[fr.rid.index()] = fr.owner;
        loop_depth[fr.rid.index()] = my_depth;
        in_cond[fr.rid.index()] = my_cond;
        in_crypto[fr.rid.index()] = fr.crypto;
        preorder.push(fr.rid);

        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let child_crypto = fr.crypto || crypto_par_forks.contains(&nid);
                push_children(
                    module,
                    fr.rid,
                    nid,
                    node.kind,
                    my_depth,
                    child_crypto,
                    &mut stack,
                );
            }
        }
    }
    RegionTree {
        parent_region,
        owner_node,
        loop_depth,
        in_cond,
        in_crypto,
        preorder,
    }
}

fn push_children(
    module: &ZirModule,
    parent: RegionId,
    nid: NodeId,
    kind: NodeKind,
    depth: u16,
    crypto: bool,
    stack: &mut Vec<WalkFrame>,
) {
    let mut push = |rid, c_crypto| {
        stack.push(WalkFrame {
            rid,
            parent: Some(parent),
            owner: Some(nid),
            depth,
            crypto: c_crypto,
        });
    };
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => push(body, crypto),
        NodeKind::Gamma { branches }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, crypto);
            }
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => {
            let c_crypto = crypto || full_scan;
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, c_crypto);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push(body, crypto);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                push(arm.handler, crypto);
            }
            if let Some(def) = default_arm {
                push(def, crypto);
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

/// Maps each loop-invariant `Theta` body parameter (`results[k + 1] == params[k]`)
/// directly to its corresponding outer `Theta` input value.
pub(super) fn build_theta_invariant_param_map(module: &ZirModule) -> FastHashMap<ValueId, ValueId> {
    let mut map = FastHashMap::default();
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Theta { body } = node.kind
            && let Some(breg) = module.regions.get(body)
        {
            let inputs = module.node_inputs(nid).unwrap_or(&[]);
            for (slot, &pvid) in breg.params.iter().enumerate() {
                if breg.results.get(slot + 1).copied() == Some(pvid)
                    && let Some(&outer_v) = inputs.get(slot)
                {
                    map.insert(pvid, outer_v);
                }
            }
        }
    }
    map
}

/// Computes intra-region topological node orders in linear `O(V + E)` time.
pub(super) fn compute_region_topo_orders(module: &ZirModule) -> Vec<Vec<NodeId>> {
    let mut local_pos = vec![u32::MAX; module.nodes.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for (i, &nid) in reg.nodes.iter().enumerate() {
            local_pos[nid.index()] = i as u32;
        }
    }
    let mut orders = Vec::with_capacity(module.regions.len());
    for (rid, reg) in module.regions.iter_enumerated() {
        let mut gb = DiGraphBuilder::with_nodes(reg.nodes.len());
        for (u_pos, &nid) in reg.nodes.iter().enumerate() {
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(def) = module.values.get(inp)
                    && def.region == rid
                    && let ValueOrigin::NodeOutput { node: src, .. } = def.origin
                {
                    let sp = local_pos[src.index()];
                    if sp != u32::MAX {
                        gb.add_edge(DsNodeId(sp), DsNodeId(u_pos as u32));
                    }
                }
            }
        }
        let sorted = topo_sort(&gb.build()).unwrap_or_default();
        if sorted.len() == reg.nodes.len() {
            orders.push(sorted.into_iter().map(|d| reg.nodes[d.index()]).collect());
        } else {
            orders.push(reg.nodes.clone());
        }
    }
    orders
}

/// Returns `true` when `ancestor` dominates (is equal to or encloses) `descendant`.
pub(super) fn region_dominates(
    ancestor: RegionId,
    descendant: RegionId,
    tree: &RegionTree,
) -> bool {
    let mut cur = Some(descendant);
    while let Some(r) = cur {
        if r == ancestor {
            return true;
        }
        cur = tree.parent_region[r.index()];
    }
    false
}

/// Exhaustively classifies whether `kind` can emit a runtime failure atom or
/// trap if executed speculatively (fail-closed allowlist of unconditionally
/// total pure primitives; zero wildcard arms on [`PrimOp`]).
const fn is_total_scalar_or_agg_prim(op: PrimOp) -> bool {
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
            | P::ArrayMake
            | P::ArrayLen
            | P::ArrayPush
            | P::ArrayConcat
            | P::AtomWrap(_)
            | P::AtomIs(_)
            | P::IsAnyAtom
            | P::RecordMake
            | P::RecordWith(_)
            | P::CastToF64
            | P::CastToF32
            | P::CastFloatFormat
            | P::CastToStr
            | P::CastF32ToStr
            | P::KeypathShow
            | P::KeypathOrigin
            | P::KeypathOriginShow
            | P::KeypathShard
            | P::TargetHasIntrinsic(_)
    )
}

const fn is_total_coll_or_str_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::MapMake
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
            | P::BytesMake
            | P::BytesLen
            | P::BytesConcat
            | P::RangeMakeOpen
            | P::RangeLen
            | P::RangeContains
            | P::SeqMake
            | P::SeqConcat
            | P::SeqOrderedValues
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
    )
}

pub(crate) const fn is_fallible_kind(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Const(_) => false,
        NodeKind::Prim(op) => !(is_total_scalar_or_agg_prim(op) || is_total_coll_or_str_prim(op)),
        _ => true,
    }
}

/// Context-aware totality check: returns `false` for `Const`, unconditionally
/// total pure primitives, and statically proven `TupleGet`/`RecordGet`
/// projections whose input `EdgeFact` guarantees the index or field exists.
pub(super) fn is_node_fallible(module: &ZirModule, nid: NodeId, kind: NodeKind) -> bool {
    match kind {
        NodeKind::Const(_) => false,
        NodeKind::Prim(PrimOp::TupleGet(idx)) => {
            let inputs = module.node_inputs(nid).unwrap_or(&[]);
            !matches!(
                inputs,
                [v] if module.edge_fact(*v).is_some_and(|f| {
                    matches!(&f.ty, ZirType::Tuple(elems) if (idx as usize) < elems.len())
                })
            )
        }
        NodeKind::Prim(PrimOp::RecordGet(field)) => {
            let inputs = module.node_inputs(nid).unwrap_or(&[]);
            !matches!(
                inputs,
                [v] if module.edge_fact(*v).is_some_and(|f| {
                    matches!(
                        &f.ty,
                        ZirType::Record(fields) if fields.iter().any(|(sym, _)| *sym == field)
                    )
                })
            )
        }
        _ => is_fallible_kind(kind),
    }
}

/// Computes the canonical domain-separated BLAKE3 digest for a hoisting report.
pub(super) fn compute_hoist_digest(
    witnesses: &[HoistWitness],
    lazy_guarded: &[NodeId],
    refusals: &[HoistRefusal],
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(DOM_HOIST_REPORT_V1);
    h.write_u64(witnesses.len() as u64);
    for w in witnesses {
        h.write_u64(u64::from(w.node.0));
        h.write_u64(u64::from(w.from_region.0));
        h.write_u64(u64::from(w.to_region.0));
        h.write_u64(u64::from(w.from_depth));
        h.write_u64(u64::from(w.to_depth));
        h.write_u64(w.remapped_inputs as u64);
    }
    h.write_u64(lazy_guarded.len() as u64);
    for &n in lazy_guarded {
        h.write_u64(u64::from(n.0));
    }
    h.write_u64(refusals.len() as u64);
    for r in refusals {
        h.write_u64(u64::from(r.node.0));
        h.write_tag(r.reason as u8);
    }
    h.finish()
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParBoolOp, ParForkPlan, RegionKind, ZirType};

    use super::*;

    #[test]
    fn region_tree_covers_par_bool_else_default_crypto_and_digest_lazy_guarded() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let fb = EdgeFact::typed(ZirType::Bool);
        let mut b = ModuleBuilder::new();
        let (fid, r_fn, _) = b
            .begin_function(interner.intern("f"), &[], true, sp)
            .expect("fn");
        b.set_entry(fid);
        let (r_pb, _) = b.create_region(RegionKind::ParBoolBranch, &[]).expect("pb");
        let (_, pb_t) = b
            .emit_const(r_pb, ConstVal::Bool(true), fb.clone(), sp)
            .expect("c");
        b.set_region_results(r_pb, &[pb_t]).expect("res");
        let (n_pb, v_pb) = b
            .emit_par_bool(r_fn, ParBoolOp::And, true, &[], &[r_pb], fb.clone(), sp)
            .expect("par_bool");
        let (r_eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
        b.set_region_results(r_eb, &[v_pb]).expect("res");
        let (r_ed, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed");
        b.set_region_results(r_ed, &[v_pb]).expect("res");
        let (_, outs) = b
            .emit_else_handle(r_fn, r_eb, &[], Some(r_ed), &[], &[fb], sp)
            .expect("else");
        b.set_region_results(r_fn, &outs).expect("fn res");
        let mut module = b.finish();
        module.par_fork_plans.push(ParForkPlan {
            node: n_pb,
            branch_quanta: vec![],
            guard: None,
            spec_mem_headroom_pct: 0,
            cryptosafe: true,
        });
        let tree = build_region_tree(&module);
        assert!(tree.in_crypto[r_pb.index()]);
        assert!(region_dominates(r_fn, r_ed, &tree));
        assert!(!region_dominates(r_pb, r_ed, &tree));
        let d0 = compute_hoist_digest(&[], &[], &[]);
        let d1 = compute_hoist_digest(&[], &[n_pb], &[]);
        assert_ne!(d0, d1);
        assert!(!is_fallible_kind(NodeKind::Const(zed_zir::ConstId(0))));
        assert!(is_fallible_kind(NodeKind::Return));
        let sym = zed_intern::Interner::new().intern("f");
        assert!(!is_fallible_kind(NodeKind::Prim(PrimOp::RecordWith(sym))));
        assert!(!is_fallible_kind(NodeKind::Prim(PrimOp::BytesMake)));
        assert!(is_fallible_kind(NodeKind::Prim(PrimOp::BoxAllocZeroed)));
        assert!(is_fallible_kind(NodeKind::Prim(PrimOp::WriteHoleSlot)));
    }
}
