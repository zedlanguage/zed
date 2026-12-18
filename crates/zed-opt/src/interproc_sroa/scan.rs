//! Single-pass `O(V + E)` module scanner and shape/fact helpers for UMP-3A
//! inter-procedural SROA.

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};
use zed_verify::{SroaAggShape, SroaMapKey, extract_const_scalar_key};
use zed_zir::{
    ApplyTarget, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueRepr, ZirModule,
    ZirType,
};

use crate::wave_o8_util::push_child_regions;

#[derive(Clone, Copy)]
pub(crate) enum ValUse {
    NodeInput {
        region: RegionId,
        node: NodeId,
        input_idx: usize,
    },
    RegionResult {
        region: RegionId,
        result_idx: usize,
    },
}

pub(crate) struct ModuleScan {
    pub(crate) in_crypto: Vec<bool>,
    pub(crate) val_uses: Vec<Vec<ValUse>>,
    pub(crate) calls_to: Vec<Vec<NodeId>>,
    pub(crate) isolated: BitSet,
}

pub(crate) fn scan_module(module: &ZirModule, closed_world: bool) -> ModuleScan {
    let (nf, nr) = (module.funcs.len(), module.regions.len());
    let mut in_crypto = vec![false; nr];
    let mut stack = Vec::with_capacity(nr);
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.push((func.body, module.is_cryptosafe_func(fid)));
    }
    while let Some((rid, crypto)) = stack.pop() {
        in_crypto[rid.index()] = crypto;
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    push_child_regions(module, node.kind, crypto, &mut stack);
                }
            }
        }
    }
    let mut val_uses = vec![Vec::new(); module.values.len()];
    let mut calls_to = vec![Vec::new(); nf];
    for (rid, reg) in module.regions.iter_enumerated() {
        for (result_idx, &rv) in reg.results.iter().enumerate() {
            val_uses[rv.index()].push(ValUse::RegionResult {
                region: rid,
                result_idx,
            });
        }
        for &nid in &reg.nodes {
            for (input_idx, &iv) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
                val_uses[iv.index()].push(ValUse::NodeInput {
                    region: rid,
                    node: nid,
                    input_idx,
                });
            }
            if let Some(node) = module.nodes.get(nid)
                && let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
            {
                calls_to[callee.index()].push(nid);
            }
        }
    }
    ModuleScan {
        in_crypto,
        val_uses,
        calls_to,
        isolated: compute_isolated(module, closed_world),
    }
}

fn compute_isolated(module: &ZirModule, closed_world: bool) -> BitSet {
    let mut mask = BitSet::with_capacity(module.funcs.len());
    let cw = closed_world && module.entry.is_some();
    for (fid, func) in module.funcs.iter_enumerated() {
        if (!cw && func.exported) || module.entry == Some(fid) {
            mask.insert(fid.index());
        }
    }
    let extra = module
        .cryptosafe_funcs
        .iter()
        .chain(&module.memoized_funcs)
        .copied()
        .chain(
            module
                .tier_variants
                .iter()
                .flat_map(|t| [t.base_func, t.variant_func]),
        )
        .chain(module.intrinsics.iter().map(|t| t.func))
        .chain(module.c_exports.iter().map(|c| c.func))
        .chain(module.foreign_imports.iter().map(|f| f.func))
        .chain(module.linalg_tags.iter().map(|l| l.func))
        .chain(module.ad_sites.iter().flat_map(|a| [a.func, a.primal_func]));
    for fid in extra {
        mask.insert(fid.index());
    }
    mask
}

pub(crate) fn merge_field_fact(slot: &mut Option<EdgeFact>, incoming: EdgeFact) -> Option<()> {
    match slot {
        None => {
            *slot = Some(incoming);
            Some(())
        }
        Some(existing) => {
            if repr_conflict(existing.value_repr(), incoming.value_repr()) {
                return None;
            }
            if existing.ty != incoming.ty {
                existing.ty = ZirType::Union(vec![existing.ty.clone(), incoming.ty]);
                existing.domain = None;
            } else if existing.domain != incoming.domain {
                existing.domain = None;
            }
            Some(())
        }
    }
}

pub(crate) fn extract_canonical_field_vals(
    module: &ZirModule,
    make_nid: NodeId,
    shape: &SroaAggShape,
) -> Vec<ValueId> {
    let ins = module.node_inputs(make_nid).unwrap_or(&[]);
    match shape {
        SroaAggShape::Record(fields) => {
            let mut pairs = Vec::with_capacity(fields.len());
            for &[k, v] in ins.as_chunks::<2>().0 {
                if let Some(SroaMapKey::Atom(sym)) = extract_const_scalar_key(module, k) {
                    pairs.push((sym, v));
                }
            }
            pairs.sort_by_key(|&(sym, _)| sym.raw());
            pairs.into_iter().map(|(_, v)| v).collect()
        }
        SroaAggShape::Tuple(_) => ins.to_vec(),
        SroaAggShape::Map(keys) => {
            let mut pairs = Vec::with_capacity(keys.len());
            for &[k, v] in ins.as_chunks::<2>().0 {
                for key in extract_const_scalar_key(module, k).as_slice() {
                    pairs.push((key.clone(), v));
                }
            }
            pairs.sort_by(|(a, _), (b, _)| a.cmp(b));
            pairs.into_iter().map(|(_, v)| v).collect()
        }
    }
}

pub(crate) fn projection_field_index(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    agg_vid: ValueId,
    shape: &SroaAggShape,
) -> Option<usize> {
    match (kind, shape) {
        (NodeKind::Prim(PrimOp::RecordGet(sym)), SroaAggShape::Record(fields)) => (ins
            == [agg_vid])
        .then(|| fields.binary_search(&sym).ok())
        .flatten(),
        (NodeKind::Prim(PrimOp::TupleGet(idx)), SroaAggShape::Tuple(arity)) => {
            (ins == [agg_vid] && idx < *arity).then_some(idx as usize)
        }
        (NodeKind::Prim(PrimOp::MapGet), SroaAggShape::Map(keys)) => {
            if ins.len() != 2 || ins[0] != agg_vid {
                return None;
            }
            let k = extract_const_scalar_key(module, ins[1])?;
            keys.binary_search(&k).ok()
        }
        _ => None,
    }
}

pub(crate) const fn repr_conflict(a: ValueRepr, b: ValueRepr) -> bool {
    matches!(
        (a, b),
        (ValueRepr::HeapRc, ValueRepr::UnboxedScalar)
            | (ValueRepr::UnboxedScalar, ValueRepr::HeapRc)
    )
}

pub(crate) fn val_repr(module: &ZirModule, vid: ValueId) -> ValueRepr {
    module
        .edge_fact(vid)
        .map_or(ValueRepr::Mixed, EdgeFact::value_repr)
}
