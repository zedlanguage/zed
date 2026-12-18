//! General pure `Theta` Loop-Invariant Code Motion (`Wave O8`, `O(V + E)`).
//!
//! Hoists pure, non-failing, non-allocating loop-invariant computations out of
//! `NodeKind::Theta` bodies to the enclosing region in `O(V + E)` time.
//!
//! Soundness: skips `@cryptosafe`, `Apply`/`PortCall`/allocating ops, `Rat` `Div`,
//! unproved integer `Div`/`Mod`/`Shl`/`Shr`, and untyped projections/`*Len`/`Map*`/`Set*`.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirError, ZirModule, ZirType,
    validate_module,
};

use crate::wave_o8_util::{
    alloc_value, collect_used_values_in_region_tree, compute_region_preorder_and_crypto,
    domain_i128_bounds_of, push_value_pool, rewrite_uses_map_in_region_tree,
};

/// Summary metrics returned by [`hoist_pure_theta_invariants`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThetaLicmReport {
    /// `Theta` loops inspected.
    pub thetas_inspected: usize,
    /// `Theta` loops skipped for `@cryptosafe`.
    pub cryptosafe_skipped: usize,
    /// Loop-invariant pure nodes hoisted.
    pub nodes_hoisted: usize,
    /// Invariant `Theta` slots wired.
    pub invariant_slots_added: usize,
}

/// Hoists pure, non-failing, non-allocating loop-invariant nodes out of every
/// non-`@cryptosafe` `NodeKind::Theta` body into its enclosing region before
/// the `Theta`, wiring hoisted outputs in as invariant `Theta` inputs.
///
/// # Errors
/// Returns [`ZirError`] on invalid ZIR.
pub fn hoist_pure_theta_invariants(module: &mut ZirModule) -> Result<ThetaLicmReport, ZirError> {
    validate_module(module)?;
    let report = hoist_pure_theta_invariants_validated(module);
    if report.nodes_hoisted > 0 {
        validate_module(module)?;
    }
    Ok(report)
}

pub(crate) fn hoist_pure_theta_invariants_validated(module: &mut ZirModule) -> ThetaLicmReport {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut report = ThetaLicmReport::default();
    for &parent_rid in preorder.iter().rev() {
        let node_ids = module
            .regions
            .get(parent_rid)
            .map_or(Vec::new(), |r| r.nodes.clone());
        let mut rebuilt: Option<Vec<NodeId>> = None;
        for (idx, &theta_nid) in node_ids.iter().enumerate() {
            let hoisted = match module.nodes.get(theta_nid).map(|n| n.kind) {
                Some(NodeKind::Theta { body }) => {
                    if in_crypto[parent_rid.index()] || in_crypto[body.index()] {
                        report.cryptosafe_skipped += 1;
                        Vec::new()
                    } else if theta_contains_direct_apply(module, body) {
                        Vec::new()
                    } else {
                        report.thetas_inspected += 1;
                        hoist_single_theta(module, parent_rid, theta_nid, body, &mut report)
                    }
                }
                _ => Vec::new(),
            };
            if !hoisted.is_empty() {
                rebuilt
                    .get_or_insert_with(|| node_ids[..idx].to_vec())
                    .extend_from_slice(&hoisted);
            }
            if let Some(out) = &mut rebuilt {
                out.push(theta_nid);
            }
        }
        if let (Some(new_nodes), Some(preg)) = (rebuilt, module.regions.get_mut(parent_rid)) {
            preg.nodes = new_nodes;
        }
    }
    report
}

fn hoist_single_theta(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    report: &mut ThetaLicmReport,
) -> Vec<NodeId> {
    let inv_param_to_outer = build_invariant_param_map(module, theta_nid, body_rid);
    let topo = compute_region_topo(module, body_rid);
    let hoisted = select_hoistable_nodes(module, body_rid, &topo, &inv_param_to_outer);
    if hoisted.is_empty() {
        return Vec::new();
    }
    let hoisted_set: FastHashSet<NodeId> = hoisted.iter().copied().collect();
    let mut hoisted_outputs = Vec::new();
    for &nid in &hoisted {
        if let Some(node) = module.nodes.get_mut(nid) {
            node.region = parent_rid;
            if let Some(range) = node.inputs.checked_range(module.value_pool.len()) {
                for slot in &mut module.value_pool[range] {
                    if let Some(&outer_v) = inv_param_to_outer.get(slot) {
                        *slot = outer_v;
                    }
                }
            }
        }
        for out_v in module.node_outputs(nid).unwrap_or(&[]).to_vec() {
            if let Some(vdef) = module.values.get_mut(out_v) {
                vdef.region = parent_rid;
            }
            hoisted_outputs.push(out_v);
        }
    }
    if let Some(breg) = module.regions.get_mut(body_rid) {
        breg.nodes.retain(|n| !hoisted_set.contains(n));
    }
    report.nodes_hoisted += hoisted.len();
    wire_hoisted_theta_slots(
        module,
        parent_rid,
        theta_nid,
        body_rid,
        &hoisted_outputs,
        report,
    );
    hoisted
}

fn select_hoistable_nodes(
    module: &ZirModule,
    body_rid: RegionId,
    topo: &[NodeId],
    inv_param_to_outer: &FastHashMap<ValueId, ValueId>,
) -> Vec<NodeId> {
    let mut inv_vals: FastHashSet<ValueId> = inv_param_to_outer.keys().copied().collect();
    let mut const_in_body: FastHashSet<NodeId> = FastHashSet::default();
    let mut prim_candidates: Vec<NodeId> = Vec::new();
    let mut val_producer_const: FastHashMap<ValueId, NodeId> = FastHashMap::default();
    for &nid in topo {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let outputs = module.node_outputs(nid).unwrap_or(&[]);
        if outputs.is_empty()
            || !outputs.iter().all(|&v| {
                module
                    .edge_fact(v)
                    .is_some_and(|f| f.purity == Purity::Pure && !matches!(f.ty, ZirType::State(_)))
            })
        {
            continue;
        }
        let all_inv = inputs.iter().all(|&inp| {
            inv_vals.contains(&inp) || module.values.get(inp).is_some_and(|d| d.region != body_rid)
        });
        if !all_inv {
            continue;
        }
        if matches!(node.kind, NodeKind::Const(_)) {
            const_in_body.insert(nid);
            for &o in outputs {
                inv_vals.insert(o);
                val_producer_const.insert(o, nid);
            }
        } else if is_safe_licm_prim(module, node.kind, inputs) {
            prim_candidates.push(nid);
            inv_vals.extend(outputs.iter().copied());
        }
    }
    if prim_candidates.is_empty() {
        return Vec::new();
    }
    let mut needed_consts: FastHashSet<NodeId> = FastHashSet::default();
    for &nid in &prim_candidates {
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(&cnid) = val_producer_const.get(&inp)
                && const_in_body.contains(&cnid)
            {
                needed_consts.insert(cnid);
            }
        }
    }
    let prim_set: FastHashSet<NodeId> = prim_candidates.into_iter().collect();
    topo.iter()
        .copied()
        .filter(|nid| prim_set.contains(nid) || needed_consts.contains(nid))
        .collect()
}

fn wire_hoisted_theta_slots(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    hoisted_outputs: &[ValueId],
    report: &mut ThetaLicmReport,
) {
    let used = collect_used_values_in_region_tree(module, body_rid);
    let needed: Vec<_> = hoisted_outputs
        .iter()
        .copied()
        .filter(|v| used.contains(v))
        .collect();
    if needed.is_empty() {
        return;
    }
    let mut theta_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let mut theta_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let mut rewrite_map: FastHashMap<ValueId, ValueId> =
        FastHashMap::with_capacity_and_hasher(needed.len(), Default::default());
    for out_v in needed {
        let Some(fact) = module.edge_fact(out_v).cloned() else {
            continue;
        };
        let slot = u32::try_from(theta_ins.len()).unwrap_or(u32::MAX);
        theta_ins.push(out_v);
        let o = ValueOrigin::NodeOutput {
            node: theta_nid,
            index: slot,
        };
        theta_outs.push(alloc_value(module, parent_rid, o, fact.clone()));
        let p = ValueOrigin::RegionParam {
            region: body_rid,
            index: slot,
        };
        let body_param_v = alloc_value(module, body_rid, p, fact);
        if let Some(breg) = module.regions.get_mut(body_rid) {
            breg.params.push(body_param_v);
            breg.results.push(body_param_v);
        }
        rewrite_map.insert(out_v, body_param_v);
        report.invariant_slots_added += 1;
    }
    let in_span = push_value_pool(module, &theta_ins);
    let out_span = push_value_pool(module, &theta_outs);
    if let Some(tnode) = module.nodes.get_mut(theta_nid) {
        (tnode.inputs, tnode.outputs) = (in_span, out_span);
    }
    sync_return_node_inputs(module, body_rid);
    rewrite_uses_map_in_region_tree(module, body_rid, &rewrite_map);
}

fn sync_return_node_inputs(m: &mut ZirModule, rid: RegionId) {
    let Some((nodes, res)) = m
        .regions
        .get(rid)
        .map(|r| (r.nodes.clone(), r.results.clone()))
    else {
        return;
    };
    for nid in nodes {
        if m.nodes.get(nid).map(|n| n.kind) == Some(NodeKind::Return) {
            let span = push_value_pool(m, &res);
            if let Some(node) = m.nodes.get_mut(nid) {
                node.inputs = span;
            }
        }
    }
}

fn build_invariant_param_map(
    module: &ZirModule,
    theta_nid: NodeId,
    body_rid: RegionId,
) -> FastHashMap<ValueId, ValueId> {
    let mut map = FastHashMap::default();
    let inputs = module.node_inputs(theta_nid).unwrap_or(&[]);
    if let Some(breg) = module.regions.get(body_rid) {
        for (slot, &pvid) in breg.params.iter().enumerate() {
            if breg.results.get(slot + 1).copied() == Some(pvid)
                && let Some(&outer_v) = inputs.get(slot)
            {
                map.insert(pvid, outer_v);
            }
        }
    }
    map
}

fn compute_region_topo(module: &ZirModule, rid: RegionId) -> Vec<NodeId> {
    let Some(reg) = module.regions.get(rid) else {
        return Vec::new();
    };
    let mut local_pos: FastHashMap<NodeId, u32> = FastHashMap::default();
    for (i, &nid) in reg.nodes.iter().enumerate() {
        local_pos.insert(nid, i as u32);
    }
    let mut gb = DiGraphBuilder::with_nodes(reg.nodes.len());
    for (u_pos, &nid) in reg.nodes.iter().enumerate() {
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(def) = module.values.get(inp)
                && def.region == rid
                && let ValueOrigin::NodeOutput { node: src, .. } = def.origin
                && let Some(&sp) = local_pos.get(&src)
            {
                gb.add_edge(DsNodeId(sp), DsNodeId(u_pos as u32));
            }
        }
    }
    let sorted = topo_sort(&gb.build()).unwrap_or_default();
    if sorted.len() == reg.nodes.len() {
        sorted.into_iter().map(|d| reg.nodes[d.index()]).collect()
    } else {
        reg.nodes.clone()
    }
}

fn has_ty(m: &ZirModule, ins: &[ValueId], idx: usize, p: impl Fn(&ZirType) -> bool) -> bool {
    ins.get(idx)
        .and_then(|&v| m.edge_fact(v))
        .is_some_and(|f| p(&f.ty))
}

fn is_safe_licm_prim(m: &ZirModule, kind: NodeKind, ins: &[ValueId]) -> bool {
    use PrimOp as P;
    let NodeKind::Prim(op) = kind else {
        return false;
    };
    match op {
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
        | P::AtomIs(_)
        | P::IsAnyAtom
        | P::TargetHasIntrinsic(_) => true,
        P::ArrayLen => has_ty(m, ins, 0, |t| matches!(t, ZirType::Array(_))),
        P::BytesLen => has_ty(m, ins, 0, |t| matches!(t, ZirType::Bytes)),
        P::StrLen | P::StrByteLen => has_ty(m, ins, 0, |t| matches!(t, ZirType::Str)),
        P::MapLen => has_ty(m, ins, 0, |t| matches!(t, ZirType::Map(_, _))),
        P::SetLen => has_ty(m, ins, 0, |t| matches!(t, ZirType::Set(_))),
        P::RangeLen => has_ty(m, ins, 0, |t| matches!(t, ZirType::Range(_))),
        P::AtomTag => has_ty(m, ins, 0, |t| matches!(t, ZirType::Atom(_))),
        P::MapContains | P::MapGet => {
            ins.len() == 2 && has_ty(m, ins, 0, |t| matches!(t, ZirType::Map(_, _)))
        }
        P::SetContains => ins.len() == 2 && has_ty(m, ins, 0, |t| matches!(t, ZirType::Set(_))),
        P::CastToF64 | P::CastToF32 => has_ty(m, ins, 0, |t| {
            matches!(t, ZirType::Int | ZirType::F32 | ZirType::F64 | ZirType::Rat)
        }),
        P::CastToInt => has_ty(m, ins, 0, |t| matches!(t, ZirType::Int | ZirType::Bool)),
        P::RangeContains => {
            ins.len() == 2
                && has_ty(m, ins, 0, |t| matches!(t, ZirType::Range(_)))
                && has_ty(m, ins, 1, |t| matches!(t, ZirType::Int))
        }
        P::TupleGet(i) => has_ty(
            m,
            ins,
            0,
            |t| matches!(t, ZirType::Tuple(ts) if (i as usize) < ts.len()),
        ),
        P::RecordGet(s) => has_ty(
            m,
            ins,
            0,
            |t| matches!(t, ZirType::Record(fs) if fs.iter().any(|(k, _)| *k == s)),
        ),
        P::Div => div_is_proved_safe(m, ins),
        P::Mod => matches!(
            ins,
            [_, b] if domain_i128_bounds_of(m, *b).is_some_and(|(lo, _)| lo >= 1)
        ),
        P::Shl | P::Shr => matches!(
            ins,
            [_, b] if domain_i128_bounds_of(m, *b).is_some_and(|(lo, hi)| lo >= 0 && hi <= 63)
        ),
        _ => false,
    }
}

fn div_is_proved_safe(m: &ZirModule, ins: &[ValueId]) -> bool {
    let [a, b] = ins else {
        return false;
    };
    if matches!(
        (
            m.edge_fact(*a).map(|f| &f.ty),
            m.edge_fact(*b).map(|f| &f.ty)
        ),
        (Some(ZirType::F64), Some(ZirType::F64)) | (Some(ZirType::F32), Some(ZirType::F32))
    ) {
        return true;
    }
    domain_i128_bounds_of(m, *b).is_some_and(|(blo, bhi)| {
        (blo > 0 || bhi < 0)
            && (blo > -1
                || bhi < -1
                || domain_i128_bounds_of(m, *a).is_some_and(|(alo, _)| alo > i128::from(i64::MIN)))
    })
}

fn theta_contains_direct_apply(m: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for &nid in m.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            if let Some(kind) = m.nodes.get(nid).map(|n| n.kind) {
                if matches!(
                    kind,
                    NodeKind::Apply {
                        target: zed_zir::ApplyTarget::Direct(_),
                    }
                ) {
                    return true;
                }
                crate::wave_o8_util::push_child_regions(m, kind, false, &mut stack);
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use {
        zed_intern::Interner,
        zed_span::Span,
        zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind},
    };

    #[test]
    fn licm_float_div_map_set_len_and_soundness_guards() -> Result<(), Box<dyn std::error::Error>> {
        use {PrimOp as P, ZirType as T};
        let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
        let (err, bi) = (it.intern("err"), || Box::new(T::Int));
        let u = T::Union(vec![T::Array(bi()), T::Atom(Some(err))]);
        let tys = [
            T::Int,
            T::F64,
            T::F32,
            T::Rat,
            T::Map(bi(), bi()),
            T::Set(bi()),
            T::Bytes,
            T::Str,
            T::Range(bi()),
            T::Atom(Some(err)),
            u,
        ];
        let fs: Vec<_> = tys.into_iter().map(EdgeFact::typed).collect();
        let ps: Vec<_> = fs
            .iter()
            .cloned()
            .map(|fact| ParamSpec { name: None, fact })
            .collect();
        let (fid, root, pv) = b.begin_function(it.intern("f"), &ps, true, sp)?;
        b.set_entry(fid);
        let (body, bp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let mut e = |op, ins: &[ValueId], r: usize| b.emit_prim(body, op, ins, fs[r].clone(), sp);
        e(P::Div, &[bp[1], bp[1]], 1)?;
        e(P::Div, &[bp[2], bp[2]], 2)?;
        e(P::Div, &[bp[3], bp[3]], 3)?;
        e(P::MapGet, &[bp[4], bp[0]], 0)?;
        e(P::MapContains, &[bp[4], bp[0]], 0)?;
        e(P::SetContains, &[bp[5], bp[0]], 0)?;
        e(P::MapLen, &[bp[4]], 0)?;
        e(P::SetLen, &[bp[5]], 0)?;
        e(P::BytesLen, &[bp[6]], 0)?;
        e(P::StrLen, &[bp[7]], 0)?;
        e(P::RangeLen, &[bp[8]], 0)?;
        e(P::AtomTag, &[bp[9]], 0)?;
        e(P::ArrayLen, &[bp[10]], 0)?;
        let (_, c0) = b.emit_const(body, ConstVal::Bool(false), EdgeFact::typed(T::Bool), sp)?;
        b.set_region_results(body, &std::iter::once(c0).chain(bp).collect::<Vec<_>>())?;
        let (_, outs) = b.emit_theta(root, body, &pv, &fs, sp)?;
        b.set_region_results(root, &[outs[0]])?;
        let mut m = b.finish();
        assert_eq!(hoist_pure_theta_invariants(&mut m)?.nodes_hoisted, 11);
        assert!(m.regions.get(body).is_some_and(|r| r.nodes.len() == 3));
        Ok(())
    }
}
