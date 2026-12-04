//! Group B1 law replay (Laws 7–9): `EmptyFold`, `SingletonFold`, and
//! `FoldDisjointUnion` (strictly guarded against IEEE-754 float reassociation).

use std::hash::{Hash, Hasher};

use zed_hash::FxHashSet;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
};

use super::LawReplayContext;
use super::clone::inline_region_into;
use super::group_b1_scan::{SCAN_FLAG_EXCLUSIVE, StepSimplify, simplify_step, singleton_step_fact};
use super::guards::{
    is_float_type, is_pure_total_node, static_failure_atom, type_admits_atom, value_non_atom_pure,
};
use super::index::{
    EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, collect_theta_nodes, node_span,
};
use super::monoid::{
    Carrier, MonoidKind, classify_scan_monoid, const_i64, init_is_identity, is_collection_type,
    static_empty_collection, static_singleton_collection,
};

const SCAN_FLAG_HAS_INIT: i64 = 16;

/// Returns `true` iff `ty` is a concrete non-atom type (cannot carry a failure atom or `Unknown`).
pub(crate) const fn is_concrete_non_atom_type(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::Rat
            | ZirType::F64
            | ZirType::F32
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Array(_)
            | ZirType::Map(_, _)
            | ZirType::Set(_)
            | ZirType::Range(_)
            | ZirType::Tuple(_)
            | ZirType::Record(_)
            | ZirType::Function { .. }
    )
}

/// Law 7 (`EmptyFold`): `fold(∅, ⊕, z) ≡ z` (and empty `PrefixScan` -> empty seq).
pub(crate) fn replay_empty_fold(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::PrefixScan) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let Some(empty_op) = (inputs.len() >= 3
            && outputs.len() == 1
            && value_non_atom_pure(module, idx, inputs[2])
            && inputs
                .get(3)
                .is_none_or(|&iv| value_non_atom_pure(module, idx, iv)))
        .then(|| static_empty_collection(module, idx, inputs[0]))
        .flatten() else {
            continue;
        };
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        let site = EmitSite::before(rid, nid, node_span(module, nid));
        let Some(repl) = (if is_collection_type(&out_fact.ty) {
            let make_op = if empty_op == PrimOp::SeqMake {
                PrimOp::SeqMake
            } else {
                PrimOp::ArrayMake
            };
            Some(batch.emit_prim(module, site, make_op, &[], out_fact).1)
        } else if is_concrete_non_atom_type(&out_fact.ty) {
            inputs.get(3).map(|&init_val| batch.resolve(init_val))
        } else {
            None
        }) else {
            continue;
        };
        batch.substitute(outputs[0], repl);
        batch.mark_dead(nid);
        batch.mark_covered(nid);
    }
}

/// Law 8 (`SingletonFold`): `fold([x], ⊕, z) ≡ z ⊕ x` (and single-trip `Theta` inline).
pub(crate) fn replay_singleton_fold(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::PrefixScan) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_singleton_scan_one(module, idx, batch, rid, nid);
    }
    replay_singleton_theta(module, idx, batch);
}

fn try_singleton_scan_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((make_op, elem)) = ((inputs.len() == 3 || inputs.len() == 4) && outputs.len() == 1)
        .then(|| static_singleton_collection(module, idx, inputs[0]))
        .flatten()
    else {
        return;
    };
    let Some(flags) = const_i64(module, idx, inputs[1]) else {
        return;
    };
    let exclusive = (flags & 3) == SCAN_FLAG_EXCLUSIVE;
    let has_init = (flags & SCAN_FLAG_HAS_INIT) != 0;
    if has_init != (inputs.len() == 4) || (exclusive && !has_init) {
        return;
    }
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let is_coll = is_collection_type(&out_fact.ty);
    if exclusive && !is_coll {
        return;
    }
    let elem_fact = module.edge_fact(elem).cloned().unwrap_or_default();
    let non_atom = |v: ValueId| {
        static_failure_atom(module, idx, v).is_none()
            && module
                .edge_fact(v)
                .is_some_and(|f| !type_admits_atom(&f.ty))
    };
    if !non_atom(elem)
        || (exclusive && !value_non_atom_pure(module, idx, elem))
        || !non_atom(inputs[2])
        || !inputs.get(3).is_none_or(|&iv| non_atom(iv))
    {
        return;
    }
    let Some(step_fact) = singleton_step_fact(&out_fact, &elem_fact, is_coll) else {
        return;
    };
    let x = batch.resolve(elem);
    let site = EmitSite::before(rid, nid, node_span(module, nid));
    let Some(val) = simplify_step(
        module,
        idx,
        batch,
        site,
        StepSimplify {
            step_fn: inputs[2],
            flags,
            init_opt: inputs.get(3).copied(),
            elem: x,
            elem_ty: elem_fact.ty,
            out_fact: step_fact,
            forbid_float: is_float_type(&out_fact.ty),
        },
    ) else {
        return;
    };
    let repl = if is_coll {
        batch.emit_prim(module, site, make_op, &[val], out_fact).1
    } else {
        val
    };
    batch.substitute(outputs[0], repl);
    batch.mark_dead(nid);
    batch.mark_covered(nid);
}

fn replay_singleton_theta(module: &mut ZirModule, idx: &ReplayIndex, batch: &mut ReplayBatch) {
    for (rid, nid, body) in collect_theta_nodes(module, batch) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let ready = module
            .regions
            .get(body)
            .and_then(|r| r.results.first())
            .is_some_and(|&c| idx.const_of(module, c) == Some(&ConstVal::Bool(false)));
        if !ready {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let inlined = inline_region_into(batch, module, idx, body, rid, Some(nid), &inputs);
        if inlined.len() == outputs.len() + 1 {
            for (&old_out, &new_out) in outputs.iter().zip(inlined.iter().skip(1)) {
                batch.substitute(old_out, new_out);
            }
            batch.mark_dead(nid);
            batch.mark_covered(nid);
        }
    }
}

/// Law 9 (`FoldDisjointUnion`): `fold(A ⊔ B, ⊕, z) ≡ fold(A, ⊕, z) ⊕ fold(B, ⊕, z)`.
///
/// Strictly refuses IEEE-754 float reassociation unless `ctx.determinism_relaxed`.
pub(crate) fn replay_fold_disjoint_union(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::PrefixScan) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_fold_disjoint_one(module, idx, ctx, batch, rid, nid);
    }
}

fn try_fold_disjoint_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((out_fact, comb_prim, idempotent, u_nid)) =
        match_fold_disjoint(module, idx, ctx, &inputs, &outputs)
    else {
        return;
    };
    let u_in = module.node_inputs(u_nid).unwrap_or(&[]).to_vec();
    let Some(NodeKind::Prim(u_op @ (PrimOp::ArrayConcat | PrimOp::SeqConcat | PrimOp::SetUnion))) =
        module.nodes.get(u_nid).map(|n| n.kind)
    else {
        return;
    };
    if u_in.len() != 2
        || !batch.can_fire_pair(nid, u_nid)
        || !is_pure_total_node(module, idx, u_nid)
    {
        return;
    }
    let set_safe = u_op != PrimOp::SetUnion
        || idempotent
        || static_disjoint_sets(module, idx, u_in[0], u_in[1]);
    if !set_safe {
        return;
    }
    let site = EmitSite::before(rid, nid, node_span(module, nid));
    let (fv, sv, iv, ua, ub) = (
        batch.resolve(inputs[1]),
        batch.resolve(inputs[2]),
        batch.resolve(inputs[3]),
        batch.resolve(u_in[0]),
        batch.resolve(u_in[1]),
    );
    for v in [fv, sv, iv] {
        batch.downgrade_unique(module, v);
    }
    if !idx.is_single_use(inputs[0]) {
        batch.downgrade_unique(module, ua);
        batch.downgrade_unique(module, ub);
    }
    let (_, fa) = batch.emit_prim(
        module,
        site,
        PrimOp::PrefixScan,
        &[ua, fv, sv, iv],
        out_fact.clone(),
    );
    let (_, fb) = batch.emit_prim(
        module,
        site,
        PrimOp::PrefixScan,
        &[ub, fv, sv, iv],
        out_fact.clone(),
    );
    let (_, comb) = batch.emit_prim(module, site, comb_prim, &[fa, fb], out_fact);
    batch.substitute(outputs[0], comb);
    batch.mark_dead(nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(u_nid);
    }
    batch.mark_covered_pair(nid, u_nid);
}

fn match_fold_disjoint(
    module: &ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Option<(EdgeFact, PrimOp, bool, NodeId)> {
    if inputs.len() != 4 || outputs.len() != 1 {
        return None;
    }
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let flags = const_i64(module, idx, inputs[1]).unwrap_or(0);
    if !is_concrete_non_atom_type(&out_fact.ty)
        || is_collection_type(&out_fact.ty)
        || (flags & SCAN_FLAG_HAS_INIT) == 0
    {
        return None;
    }
    let (spec, comb_prim) = classify_scan_monoid(module, idx, inputs[2], flags, &out_fact.ty)?;
    let exact_ok = !is_float_type(&out_fact.ty) && spec.props.associative && spec.props.exact;
    let relaxed_float_ok = ctx.determinism_relaxed
        && matches!(spec.carrier, Carrier::F64 | Carrier::F32)
        && matches!(spec.op, MonoidKind::Add | MonoidKind::Mul);
    let ok =
        (exact_ok || relaxed_float_ok) && init_is_identity(module, idx, inputs[3], spec.identity);
    ok.then(|| idx.producer(inputs[0]))
        .flatten()
        .map(|u_nid| (out_fact, comb_prim, spec.props.idempotent, u_nid))
}

#[derive(PartialEq, Eq)]
pub(crate) struct ConstKey<'a>(pub(crate) &'a ConstVal);

impl Hash for ConstKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        core::mem::discriminant(self.0).hash(state);
        match self.0 {
            ConstVal::Unit => {}
            ConstVal::Bool(b) => b.hash(state),
            ConstVal::Int(i) => i.hash(state),
            ConstVal::Rat(r) => r.hash(state),
            ConstVal::F64(f) => f.to_bits().hash(state),
            ConstVal::F32(f) => f.to_bits().hash(state),
            ConstVal::Str(s) => s.hash(state),
            ConstVal::Bytes(b) => b.hash(state),
            ConstVal::Atom(sym) => sym.hash(state),
        }
    }
}

fn static_disjoint_sets(module: &ZirModule, idx: &ReplayIndex, a: ValueId, b: ValueId) -> bool {
    let const_elems = |vid: ValueId| -> Option<Vec<&ConstVal>> {
        let p = idx.producer(vid)?;
        let NodeKind::Prim(PrimOp::SetMake) = module.nodes.get(p)?.kind else {
            return None;
        };
        let mut vals = Vec::new();
        for &e in module.node_inputs(p)? {
            vals.push(idx.const_of(module, e)?);
        }
        Some(vals)
    };
    let (Some(sa), Some(sb)) = (const_elems(a), const_elems(b)) else {
        return false;
    };
    let sb_set: FxHashSet<ConstKey<'_>> = sb.into_iter().map(ConstKey).collect();
    sa.into_iter().all(|ca| !sb_set.contains(&ConstKey(ca)))
}
