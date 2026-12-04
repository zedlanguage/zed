//! Runtime `Map(_, Int)` value and initial-accumulator totality verifier
//! for [`super::ContainerFuseSubKind::ReindexMapFold`].
//!
//! Rejects forged `EdgeFact::typed(Map(_, Int))` or `EdgeFact::typed(Int)`
//! annotations that hide failure atoms (`ConstVal::Atom`) or `MayFailPure`
//! expressions inside `MapMake`, `MapSet`, `Theta`, `Gamma`, or `init_acc`.

use zed_ds::Id;
use zed_hash::{FastHashSet, FxHashMap};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule,
    ZirRemapOp, ZirType,
};

use super::emit::collect_kind_children;
use super::precond::type_contains_state;

/// Verifies that `src_map_val` contains ONLY non-atom total-pure `Int` values
/// and that `init_acc` is a non-atom total-pure `Int`.
#[must_use]
pub fn verify_reindex_map_and_init_pure_int(
    module: &ZirModule,
    caller_region: RegionId,
    src_map_val: ValueId,
    init_acc: ValueId,
    remap_index: &[Option<usize>],
) -> bool {
    let mut owners: Option<FxHashMap<RegionId, NodeId>> = None;
    verify_map_values_pure_int(module, caller_region, src_map_val, remap_index, &mut owners)
        && verify_val_pure_int(module, caller_region, init_acc, &mut owners)
}

fn ensure_owners<'a>(
    module: &ZirModule,
    caller_region: RegionId,
    slot: &'a mut Option<FxHashMap<RegionId, NodeId>>,
) -> &'a FxHashMap<RegionId, NodeId> {
    slot.get_or_insert_with(|| {
        let mut owners = FxHashMap::default();
        let mut stack = vec![caller_region];
        let mut child_buf = Vec::new();
        while let Some(rid) = stack.pop() {
            for &nid in &module.regions.as_slice()[rid.index()].nodes {
                child_buf.clear();
                collect_kind_children(
                    module,
                    module.nodes.as_slice()[nid.index()].kind,
                    &mut child_buf,
                );
                for &c in &child_buf {
                    owners.insert(c, nid);
                    stack.push(c);
                }
            }
        }
        owners
    })
}

fn verify_map_values_pure_int(
    module: &ZirModule,
    caller_region: RegionId,
    root_map: ValueId,
    remap_index: &[Option<usize>],
    owners: &mut Option<FxHashMap<RegionId, NodeId>>,
) -> bool {
    let mut visited = FastHashSet::default();
    let mut work = vec![root_map];
    while let Some(val) = work.pop() {
        if !visited.insert(val) {
            continue;
        }
        let Some(ZirType::Map(kt, vt)) = module.edge_fact(val).map(|ef| &ef.ty) else {
            return false;
        };
        if **vt != ZirType::Int || type_contains_state(kt) {
            return false;
        }
        match module.values.as_slice()[val.index()].origin {
            ValueOrigin::RegionParam { region, index } => {
                if !push_param_predecessors(module, caller_region, region, index, owners, &mut work)
                {
                    return false;
                }
            }
            ValueOrigin::NodeOutput { node, index } => {
                if !step_map_node(
                    module,
                    caller_region,
                    node,
                    index,
                    remap_index,
                    owners,
                    &mut work,
                ) {
                    return false;
                }
            }
        }
    }
    true
}

fn step_map_node(
    module: &ZirModule,
    caller_region: RegionId,
    node: NodeId,
    index: u32,
    remap_index: &[Option<usize>],
    owners: &mut Option<FxHashMap<RegionId, NodeId>>,
    work: &mut Vec<ValueId>,
) -> bool {
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match module.nodes.as_slice()[node.index()].kind {
        NodeKind::Prim(PrimOp::MapMake) => {
            let (pairs, rem) = ins.as_chunks::<2>();
            rem.is_empty()
                && pairs
                    .iter()
                    .all(|&[_, v]| verify_val_pure_int(module, caller_region, v, owners))
        }
        NodeKind::Prim(PrimOp::MapSet) if ins.len() == 3 => {
            work.push(ins[0]);
            verify_val_pure_int(module, caller_region, ins[2], owners)
        }
        NodeKind::Prim(PrimOp::MapRemove) if ins.len() == 2 => {
            work.push(ins[0]);
            true
        }
        NodeKind::Prim(PrimOp::Reindex) if !ins.is_empty() => {
            let preserves_vals = remap_index
                .get(node.index())
                .copied()
                .flatten()
                .and_then(|i| module.remaps.get(i))
                .is_some_and(|info| {
                    matches!(
                        info.op,
                        ZirRemapOp::Reindex {
                            has_val_fn: false,
                            ..
                        }
                    )
                });
            if preserves_vals {
                work.push(ins[0]);
            }
            preserves_vals
        }
        NodeKind::Theta { body } => {
            let slot = index as usize;
            let breg = &module.regions.as_slice()[body.index()];
            let (Some(&init), Some(&next)) = (ins.get(slot), breg.results.get(1 + slot)) else {
                return false;
            };
            work.push(init);
            work.push(next);
            true
        }
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            for &br in brs {
                let Some(&res) = module.regions.as_slice()[br.index()]
                    .results
                    .get(index as usize)
                else {
                    return false;
                };
                work.push(res);
            }
            !brs.is_empty()
        }
        _ => false,
    }
}

fn verify_val_pure_int(
    module: &ZirModule,
    caller_region: RegionId,
    root: ValueId,
    owners: &mut Option<FxHashMap<RegionId, NodeId>>,
) -> bool {
    let mut visited = FastHashSet::default();
    let mut work = vec![root];
    while let Some(val) = work.pop() {
        if !visited.insert(val) {
            continue;
        }
        if module.edge_fact(val).map(|ef| &ef.ty) != Some(&ZirType::Int) {
            return false;
        }
        match module.values.as_slice()[val.index()].origin {
            ValueOrigin::RegionParam { region, index } => {
                if !push_param_predecessors(module, caller_region, region, index, owners, &mut work)
                {
                    return false;
                }
            }
            ValueOrigin::NodeOutput { node, index } => {
                let ins = module.node_inputs(node).unwrap_or(&[]);
                match module.nodes.as_slice()[node.index()].kind {
                    NodeKind::Const(cid) => {
                        if !matches!(module.consts.as_slice()[cid.index()], ConstVal::Int(_)) {
                            return false;
                        }
                    }
                    NodeKind::Prim(
                        PrimOp::Add
                        | PrimOp::Sub
                        | PrimOp::Mul
                        | PrimOp::Neg
                        | PrimOp::Abs
                        | PrimOp::BitAnd
                        | PrimOp::BitOr
                        | PrimOp::BitXor
                        | PrimOp::BitNot,
                    ) => work.extend_from_slice(ins),
                    NodeKind::Theta { body } => {
                        let slot = index as usize;
                        let breg = &module.regions.as_slice()[body.index()];
                        let (Some(&init), Some(&next)) =
                            (ins.get(slot), breg.results.get(1 + slot))
                        else {
                            return false;
                        };
                        work.push(init);
                        work.push(next);
                    }
                    _ => return false,
                }
            }
        }
    }
    true
}

fn push_param_predecessors(
    module: &ZirModule,
    caller_region: RegionId,
    region: RegionId,
    index: u32,
    owners: &mut Option<FxHashMap<RegionId, NodeId>>,
    work: &mut Vec<ValueId>,
) -> bool {
    let reg = &module.regions.as_slice()[region.index()];
    let slot = index as usize;
    match reg.kind {
        RegionKind::Function => true,
        RegionKind::ThetaBody => {
            let Some(&owner) = ensure_owners(module, caller_region, owners).get(&region) else {
                return false;
            };
            let ins = module.node_inputs(owner).unwrap_or(&[]);
            let (Some(&init), Some(&next)) = (ins.get(slot), reg.results.get(1 + slot)) else {
                return false;
            };
            work.push(init);
            work.push(next);
            true
        }
        RegionKind::GammaBranch => {
            let Some(&owner) = ensure_owners(module, caller_region, owners).get(&region) else {
                return false;
            };
            let Some(&fwd) = module.node_inputs(owner).unwrap_or(&[]).get(1 + slot) else {
                return false;
            };
            work.push(fwd);
            true
        }
        _ => false,
    }
}
