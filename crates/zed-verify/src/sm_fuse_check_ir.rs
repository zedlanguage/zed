//! Non-escape and collection-op accounting helpers for [`super::verify_sm_fuse_cert`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType};

use super::{SmFuseCertError, collect_node_subtree_regions, push_node_child_regions};

fn is_collection_type(ty: &ZirType) -> bool {
    matches!(ty, ZirType::Array(_) | ZirType::Map(_, _) | ZirType::Set(_))
}

struct FuncUseGraph {
    allowed_nodes: FastHashSet<NodeId>,
    value_users: FastHashMap<ValueId, Vec<NodeId>>,
    result_escaped: FastHashSet<ValueId>,
}

fn build_func_use_graph(module: &ZirModule, body: RegionId, cons_nid: NodeId) -> FuncUseGraph {
    let cons_regions: FastHashSet<RegionId> = collect_node_subtree_regions(module, cons_nid)
        .into_iter()
        .collect();
    let mut allowed_nodes: FastHashSet<NodeId> = FastHashSet::default();
    allowed_nodes.insert(cons_nid);
    let mut value_users: FastHashMap<ValueId, Vec<NodeId>> = FastHashMap::default();
    let mut result_escaped: FastHashSet<ValueId> = FastHashSet::default();
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if !cons_regions.contains(&rid) {
            result_escaped.extend(&reg.results);
        }
        for &nid in &reg.nodes {
            if cons_regions.contains(&rid) {
                allowed_nodes.insert(nid);
            }
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                value_users.entry(inp).or_default().push(nid);
            }
            if let Some(n) = module.nodes.get(nid) {
                push_node_child_regions(module, n.kind, &mut stack);
            }
        }
    }
    FuncUseGraph {
        allowed_nodes,
        value_users,
        result_escaped,
    }
}

pub(super) fn verify_non_escape_in_func(
    module: &ZirModule,
    fid: FuncId,
    prod_nid: NodeId,
    cons_nid: NodeId,
) -> Result<(), SmFuseCertError> {
    let prod_outs = module.node_outputs(prod_nid).unwrap_or(&[]);
    let coll_vals: Vec<ValueId> = prod_outs
        .iter()
        .copied()
        .filter(|&v| {
            module
                .edge_fact(v)
                .is_some_and(|f| is_collection_type(&f.ty))
        })
        .collect();
    if coll_vals.is_empty() {
        return Ok(());
    }
    let Some(func) = module.funcs.get(fid) else {
        return Err(SmFuseCertError::InvalidProducerNode(prod_nid));
    };
    let g = build_func_use_graph(module, func.body, cons_nid);
    for mid in coll_vals {
        if g.result_escaped.contains(&mid) {
            return Err(SmFuseCertError::EscapingIntermediateCollection(mid));
        }
        for &user in g.value_users.get(&mid).map_or(&[][..], Vec::as_slice) {
            if g.allowed_nodes.contains(&user) {
                continue;
            }
            let is_len = matches!(
                module.nodes.get(user).map(|n| n.kind),
                Some(NodeKind::Prim(
                    PrimOp::ArrayLen | PrimOp::MapLen | PrimOp::SetLen
                ))
            );
            let len_escapes = !is_len
                || module.node_outputs(user).unwrap_or(&[]).iter().any(|lv| {
                    g.result_escaped.contains(lv)
                        || g.value_users.get(lv).is_some_and(|us| {
                            us.iter().any(|u| {
                                !g.allowed_nodes.contains(u) && !is_guard_cmp(module, *u, &g, 0)
                            })
                        })
                });
            if len_escapes {
                return Err(SmFuseCertError::EscapingIntermediateCollection(mid));
            }
        }
    }
    Ok(())
}

fn is_guard_cmp(module: &ZirModule, nid: NodeId, g: &FuncUseGraph, depth: u8) -> bool {
    if depth > 3 {
        return false;
    }
    use PrimOp::{And, Eq, Ge, Gt, Le, Lt, Ne};
    let is_guard = matches!(
        module.nodes.get(nid).map(|n| n.kind),
        Some(NodeKind::Prim(Lt | Gt | Le | Ge | Eq | Ne | And) | NodeKind::Gamma { .. })
    );
    is_guard
        && module.node_outputs(nid).unwrap_or(&[]).iter().all(|v| {
            !g.result_escaped.contains(v)
                && g.value_users.get(v).is_some_and(|us| {
                    us.iter().all(|u| {
                        g.allowed_nodes.contains(u) || is_guard_cmp(module, *u, g, depth + 1)
                    })
                })
        })
}

pub(super) fn count_module_collection_ops(module: &ZirModule) -> usize {
    use PrimOp::{ArrayMake, ArrayPush, MapMake, MapSet, SetInsert, SetMake};
    module
        .nodes
        .values()
        .filter(|n| {
            matches!(
                n.kind,
                NodeKind::Prim(ArrayMake | ArrayPush | MapMake | MapSet | SetMake | SetInsert)
            )
        })
        .count()
}
