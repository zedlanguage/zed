//! Strictly iterative pure scalar sub-DAG lowering to [`EGraph`] and in-place
//! `O(V + E)` splicing into [`ZirModule`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

use super::super::core::EGraph;
use super::super::node::{EAcOp, EClassId, ENode};
use super::ZirBridgeError;
use super::emit::emit_extracted_nodes_for_region;
use super::lower::{
    LowerEnv, ScalarTy, checked_scalar_ty, classify_pure_ac_op, collect_maximal_ac_leaves,
    lower_const_node, lower_prim_node,
};
use super::subdag::{PureSubdag, SubdagReplacement};

type SubdagAcAnalysis = (
    Vec<(NodeId, NodeKind)>,
    FastHashMap<ValueId, u32>,
    FastHashMap<ValueId, (EAcOp, [ValueId; 2])>,
    FastHashMap<ValueId, u32>,
);

fn analyze_subdag_ac_trees(
    module: &ZirModule,
    subdag: &PureSubdag,
    val_tys: &mut FastHashMap<ValueId, ScalarTy>,
) -> Result<SubdagAcAnalysis, ZirBridgeError> {
    let mut resolved = Vec::with_capacity(subdag.node_ids.len());
    let mut uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    let mut ac_defs: FastHashMap<ValueId, (EAcOp, [ValueId; 2])> = FastHashMap::default();
    let mut same_op_uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    for &nid in &subdag.node_ids {
        let Some(node) = module.nodes.get(nid) else {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "missing node",
            });
        };
        resolved.push((nid, node.kind));
        let out_vid = module.node_outputs(nid).unwrap_or(&[])[0];
        let out_ty = checked_scalar_ty(module, out_vid)?;
        val_tys.insert(out_vid, out_ty);
        if let NodeKind::Prim(op) = node.kind {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            for &iv in ins {
                *uses.entry(iv).or_insert(0) += 1;
            }
            if let &[a, b] = ins
                && let (Some(&ta), Some(&tb)) = (val_tys.get(&a), val_tys.get(&b))
                && let Some(ac_op) = classify_pure_ac_op(op, ta, tb, out_ty)
            {
                ac_defs.insert(out_vid, (ac_op, [a, b]));
                if ac_defs.get(&a).is_some_and(|&(co, _)| co == ac_op) {
                    *same_op_uses.entry(a).or_insert(0) += 1;
                }
                if ac_defs.get(&b).is_some_and(|&(co, _)| co == ac_op) {
                    *same_op_uses.entry(b).or_insert(0) += 1;
                }
            }
        }
    }
    *uses.entry(subdag.root_value).or_insert(0) += 1;
    Ok((resolved, uses, ac_defs, same_op_uses))
}

/// Lowers `subdag` strictly iteratively into `eg`, returning the root [`EClassId`].
/// When `all_secret` is `true` (`@cryptosafe`), every external leaf variable is marked secret.
pub fn lower_pure_subdag_to_egraph(
    module: &ZirModule,
    subdag: &PureSubdag,
    eg: &mut EGraph,
    all_secret: bool,
) -> Result<EClassId, ZirBridgeError> {
    let mut env = LowerEnv::default();
    let mut val_tys: FastHashMap<ValueId, ScalarTy> = FastHashMap::default();
    for (idx, &vv) in subdag.var_values.iter().enumerate() {
        let ty = checked_scalar_ty(module, vv)?;
        let slot = u32::try_from(idx).unwrap_or(u32::MAX);
        let cls = eg.add(ENode::Var(slot))?;
        if all_secret {
            eg.mark_secret(cls)?;
        }
        env.vals.insert(vv, (cls, ty));
        val_tys.insert(vv, ty);
    }
    let (resolved, uses, ac_defs, same_op_uses) =
        analyze_subdag_ac_trees(module, subdag, &mut val_tys)?;
    let is_internal_ac = |vid: ValueId, op: EAcOp| -> bool {
        ac_defs.get(&vid).is_some_and(|&(def_op, _)| def_op == op)
            && uses.get(&vid).copied() == Some(1)
            && same_op_uses.get(&vid).copied() == Some(1)
    };

    for (nid, kind) in resolved {
        let out_vid = module.node_outputs(nid).unwrap_or(&[])[0];
        let out_ty = val_tys[&out_vid];
        if let Some(&(op, _)) = ac_defs.get(&out_vid) {
            if is_internal_ac(out_vid, op) {
                continue;
            }
            let leaves = collect_maximal_ac_leaves(
                out_vid,
                op,
                &ac_defs,
                &is_internal_ac,
                &env,
                eg.limits().max_ac_arity,
            )?;
            let cls = eg.add(ENode::AcMulti(op, leaves))?;
            env.vals.insert(out_vid, (cls, out_ty));
            continue;
        }
        let enode = match kind {
            NodeKind::Const(cid) => lower_const_node(module, cid, out_vid, out_ty, &mut env)?,
            NodeKind::Prim(op) => {
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                lower_prim_node(op, ins, out_ty, &env)?
            }
            _ => {
                return Err(ZirBridgeError::UnsupportedNode {
                    detail: "non-pure node kind in sub-DAG",
                });
            }
        };
        let cls = eg.add(enode)?;
        env.vals.insert(out_vid, (cls, out_ty));
    }

    let Some(&(cls, _)) = env.vals.get(&subdag.root_value) else {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "missing sub-DAG root value",
        });
    };
    Ok(cls)
}

/// Splices verified extracted sub-DAGs in-place at each `root_node`'s position
/// in its owning region and compacts dead replaced nodes in one `O(V + E)` pass.
pub fn splice_extracted_subdags_into_module(
    module: &ZirModule,
    replacements: &[SubdagReplacement<'_>],
    interner: &Interner,
) -> Result<ZirModule, ZirBridgeError> {
    if replacements.is_empty() {
        return Ok(module.clone());
    }
    let mut working = module.clone();
    let mut by_region: FastHashMap<RegionId, FastHashMap<NodeId, Vec<NodeId>>> =
        FastHashMap::default();
    let mut subst_pairs: Vec<(ValueId, ValueId)> = Vec::with_capacity(replacements.len());

    for rep in replacements {
        let (new_root, new_nodes) = emit_extracted_nodes_for_region(
            &mut working,
            rep.region,
            &rep.var_values,
            &rep.var_types,
            &rep.root_type,
            rep.extracted,
            interner,
            rep.span,
        )?;
        by_region
            .entry(rep.region)
            .or_default()
            .insert(rep.root_node, new_nodes);
        if rep.root_value != new_root {
            subst_pairs.push((rep.root_value, new_root));
        }
    }

    for (rid, mut repl_map) in by_region {
        if let Some(reg) = working.regions.get_mut(rid) {
            let old_nodes = std::mem::take(&mut reg.nodes);
            let mut rebuilt = Vec::with_capacity(old_nodes.len());
            for nid in old_nodes {
                if let Some(new_nodes) = repl_map.remove(&nid) {
                    rebuilt.extend(new_nodes);
                } else {
                    rebuilt.push(nid);
                }
            }
            reg.nodes = rebuilt;
        }
    }

    let mut batch = RewriteBatch::new(&working, subst_pairs.len().max(1));
    for (old_v, new_v) in subst_pairs {
        batch.substitute(old_v, new_v);
    }
    let Ok(compacted) = compact_module(&mut working, &mut batch) else {
        return Err(ZirBridgeError::Reconstruct {
            detail: "compaction failed after sub-DAG e-graph splice",
        });
    };
    Ok(compacted)
}
