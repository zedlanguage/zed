//! Group B1 law replay (Laws 7–9): `EmptyFold`, `SingletonFold`, and
//! `FoldDisjointUnion` (strictly guarded against IEEE-754 float reassociation).

use std::hash::{Hash, Hasher};

use zed_hash::FxHashSet;
use zed_zir::{ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::LawReplayContext;
use super::clone::inline_region_into;
use super::guards::{is_float_type, is_pure_total_node};
use super::index::{
    EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, collect_theta_nodes, node_span,
};
use super::monoid::{
    Carrier, MonoidKind, classify_scan_monoid, const_i64, init_is_identity, is_collection_type,
    static_empty_collection, static_singleton_collection,
};

const SCAN_FLAG_EXCLUSIVE: i64 = 1;
const SCAN_FLAG_HAS_INIT: i64 = 16;

/// Law 7 (`EmptyFold`): `fold(∅, ⊕, z) ≡ z` (and empty `PrefixScan` -> empty seq).
pub(crate) fn replay_empty_fold(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let Some(empty_op) = (inputs.len() >= 3 && outputs.len() == 1)
            .then(|| static_empty_collection(module, idx, inputs[0]))
            .flatten()
        else {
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
        } else {
            inputs.get(3).map(|&init_val| batch.resolve(init_val))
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
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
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
    let Some((make_op, elem)) = (inputs.len() >= 3 && outputs.len() == 1)
        .then(|| static_singleton_collection(module, idx, inputs[0]))
        .flatten()
    else {
        return;
    };
    let flags = const_i64(module, idx, inputs[1]).unwrap_or(0);
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let x = batch.resolve(elem);
    let outer_is_float = is_float_type(&out_fact.ty);
    let is_coll = is_collection_type(&out_fact.ty);
    let step_fact = if is_coll {
        module.edge_fact(x).cloned().unwrap_or_default()
    } else {
        out_fact.clone()
    };
    let site = EmitSite::before(rid, nid, node_span(module, nid));
    let item = if is_coll && (flags & 3) == SCAN_FLAG_EXCLUSIVE {
        inputs.get(3).map(|&iv| batch.resolve(iv))
    } else if let Some(&init_v) = inputs.get(3) {
        Some(simplify_step(
            module,
            idx,
            batch,
            site,
            StepSimplify {
                step_fn: inputs[2],
                flags,
                init_v,
                elem: x,
                out_fact: step_fact,
                forbid_float: outer_is_float,
            },
        ))
    } else {
        Some(x)
    };
    let Some(val) = item else {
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

struct StepSimplify {
    step_fn: ValueId,
    flags: i64,
    init_v: ValueId,
    elem: ValueId,
    out_fact: EdgeFact,
    forbid_float: bool,
}

fn simplify_step(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    s: StepSimplify,
) -> ValueId {
    if !s.forbid_float
        && !is_float_type(&s.out_fact.ty)
        && let Some((spec, _)) =
            classify_scan_monoid(module, idx, s.step_fn, s.flags, &s.out_fact.ty)
        && spec.props.exact
        && init_is_identity(module, idx, s.init_v, spec.identity)
    {
        return s.elem;
    }
    batch
        .emit_apply_indirect(
            module,
            site,
            &[batch.resolve(s.step_fn), batch.resolve(s.init_v), s.elem],
            s.out_fact,
        )
        .1
}

fn replay_singleton_theta(module: &mut ZirModule, idx: &ReplayIndex, batch: &mut ReplayBatch) {
    for (rid, nid, body) in collect_theta_nodes(module) {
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
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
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
    let (fv, sv, iv) = (
        batch.resolve(inputs[1]),
        batch.resolve(inputs[2]),
        batch.resolve(inputs[3]),
    );
    let (_, fa) = batch.emit_prim(
        module,
        site,
        PrimOp::PrefixScan,
        &[batch.resolve(u_in[0]), fv, sv, iv],
        out_fact.clone(),
    );
    let (_, fb) = batch.emit_prim(
        module,
        site,
        PrimOp::PrefixScan,
        &[batch.resolve(u_in[1]), fv, sv, iv],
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
    if is_collection_type(&out_fact.ty) || (flags & SCAN_FLAG_HAS_INIT) == 0 {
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
