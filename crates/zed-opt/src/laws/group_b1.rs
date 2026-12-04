//! Group B1 laws (Laws 7–9): `EmptyFold`, `SingletonFold`, and `FoldDisjointUnion`
//! (strictly guarded against IEEE-754 float reassociation).

use std::hash::{Hash, Hasher};

use zed_hash::FxHashSet;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::fold_plan::{Determinism, FoldCarrier};
use crate::fold_plan_zir_map::init_is_identity;

use super::clone::{inline_region_into, node_span};
use super::group_a1::collect_prim_nodes;
use super::group_b1_scan::{simplify_singleton_step, singleton_step_fact};
use super::group_b2::{
    classify_scan_monoid, collect_theta_nodes, const_i64, is_collection_type,
    is_concrete_non_atom_type, static_empty_collection,
};
use super::guards::{
    debug_filter_allows, is_float_type, is_pure_total_node, static_failure_atom, type_admits_atom,
    value_non_atom_pure,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

const SCAN_FLAG_EXCLUSIVE: i64 = 1;
const SCAN_FLAG_HAS_INIT: i64 = 16;

/// Law 7 (`EmptyFold`): `fold(∅, ⊕, z) ≡ z` (and empty `PrefixScan` -> empty seq).
pub(crate) fn apply_empty_fold(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
        if !batch.can_visit(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let sp = node_span(module, nid);
        let Some(empty_op) = (inputs.len() >= 3
            && outputs.len() == 1
            && value_non_atom_pure(module, idx, inputs[2])
            && inputs
                .get(3)
                .is_none_or(|&init_v| value_non_atom_pure(module, idx, init_v))
            && debug_filter_allows(AlgebraLawId::EmptyFold, &[sp], config))
        .then(|| static_empty_collection(module, idx, inputs[0]))
        .flatten() else {
            continue;
        };
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        let Some(repl) = (if is_collection_type(&out_fact.ty) {
            let make_op = if empty_op == PrimOp::SeqMake {
                PrimOp::SeqMake
            } else {
                PrimOp::ArrayMake
            };
            Some(
                batch
                    .emit_prim(module, rid, Some(nid), make_op, &[], out_fact, sp)
                    .1,
            )
        } else if is_concrete_non_atom_type(&out_fact.ty) {
            inputs.get(3).map(|&init_val| batch.resolve(init_val))
        } else {
            None
        }) else {
            continue;
        };
        batch.substitute(outputs[0], repl);
        batch.mark_dead(nid);
        batch.record_fire(
            nid,
            AlgebraLawId::EmptyFold,
            LawWitnessDetail::Substitute {
                node: nid.0,
                replacement: repl.0,
            },
            None,
        );
    }
}

/// Law 8 (`SingletonFold`): `fold([x], ⊕, z) ≡ z ⊕ x` (and single-trip `Theta` inline).
pub(crate) fn apply_singleton_fold(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_singleton_scan_one(module, idx, config, batch, rid, nid);
    }
    apply_singleton_theta(module, idx, config, batch);
}

fn try_singleton_scan_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let sp = node_span(module, nid);
    let Some((make_op, elem)) = ((inputs.len() == 3 || inputs.len() == 4)
        && outputs.len() == 1
        && debug_filter_allows(AlgebraLawId::SingletonFold, &[sp], config))
    .then(|| static_singleton_collection(module, idx, inputs[0]))
    .flatten() else {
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
    if !singleton_inputs_non_atom(module, idx, elem, &elem_fact, &inputs, exclusive) {
        return;
    }
    let Some(step_fact) = singleton_step_fact(&out_fact, &elem_fact, is_coll) else {
        return;
    };
    let x = batch.resolve(elem);
    let Some(val) = simplify_singleton_step(
        module,
        idx,
        batch,
        rid,
        nid,
        &inputs,
        flags,
        x,
        &elem_fact.ty,
        step_fact,
        is_float_type(&out_fact.ty),
        sp,
    ) else {
        return;
    };
    let repl = if is_coll {
        batch
            .emit_prim(module, rid, Some(nid), make_op, &[val], out_fact, sp)
            .1
    } else {
        val
    };
    batch.substitute(outputs[0], repl);
    batch.mark_dead(nid);
    batch.record_fire(
        nid,
        AlgebraLawId::SingletonFold,
        LawWitnessDetail::Substitute {
            node: nid.0,
            replacement: repl.0,
        },
        None,
    );
}

fn singleton_inputs_non_atom(
    module: &ZirModule,
    idx: &ModuleIndex,
    elem: ValueId,
    elem_fact: &EdgeFact,
    inputs: &[ValueId],
    exclusive: bool,
) -> bool {
    static_failure_atom(module, idx, elem).is_none()
        && !type_admits_atom(&elem_fact.ty)
        && (!exclusive || value_non_atom_pure(module, idx, elem))
        && static_failure_atom(module, idx, inputs[2]).is_none()
        && module
            .edge_fact(inputs[2])
            .is_some_and(|f| !type_admits_atom(&f.ty))
        && inputs.get(3).is_none_or(|&iv| {
            static_failure_atom(module, idx, iv).is_none()
                && module
                    .edge_fact(iv)
                    .is_some_and(|f| !type_admits_atom(&f.ty))
        })
}

fn apply_singleton_theta(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid, body) in collect_theta_nodes(module) {
        if !batch.can_visit(nid) {
            continue;
        }
        let sp = node_span(module, nid);
        let ready = module
            .regions
            .get(body)
            .and_then(|r| r.results.first())
            .is_some_and(|&c| idx.const_of(module, c) == Some(&ConstVal::Bool(false)))
            && debug_filter_allows(AlgebraLawId::SingletonFold, &[sp], config);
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
            batch.record_fire(
                nid,
                AlgebraLawId::SingletonFold,
                LawWitnessDetail::ControlRewrite {
                    node: nid.0,
                    partner: None,
                },
                None,
            );
        }
    }
}

/// Law 9 (`FoldDisjointUnion`): `fold(A ⊔ B, ⊕, z) ≡ fold(A, ⊕, z) ⊕ fold(B, ⊕, z)`
/// for exact associative monoids ONLY (NEVER reassociates IEEE `f64`/`f32`).
pub(crate) fn apply_fold_disjoint_union(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_fold_disjoint_one(module, idx, config, batch, rid, nid);
    }
}

fn try_fold_disjoint_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((out_fact, comb_prim, idempotent, u_nid)) =
        match_fold_disjoint(module, idx, config, &inputs, &outputs)
    else {
        return;
    };
    let u_in = module.node_inputs(u_nid).unwrap_or(&[]).to_vec();
    let sp_n = node_span(module, nid);
    let Some(NodeKind::Prim(u_op @ (PrimOp::ArrayConcat | PrimOp::SeqConcat | PrimOp::SetUnion))) =
        module.nodes.get(u_nid).map(|n| n.kind)
    else {
        return;
    };
    if batch.is_dead(u_nid)
        || u_in.len() != 2
        || !is_pure_total_node(module, idx, u_nid)
        || !debug_filter_allows(
            AlgebraLawId::FoldDisjointUnion,
            &[node_span(module, u_nid), sp_n],
            config,
        )
    {
        return;
    }
    let set_safe = u_op != PrimOp::SetUnion
        || idempotent
        || static_disjoint_sets(module, idx, u_in[0], u_in[1]);
    if !set_safe {
        return;
    }
    emit_split_fold(
        module, idx, batch, rid, nid, u_nid, &inputs, &u_in, outputs[0], out_fact, comb_prim, sp_n,
    );
}

fn match_fold_disjoint(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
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
        || is_float_type(&out_fact.ty)
        || (flags & SCAN_FLAG_HAS_INIT) == 0
    {
        return None;
    }
    let (spec, comb_prim) = classify_scan_monoid(module, idx, inputs[2], flags, &out_fact.ty)?;
    let ok = spec.props.associative
        && spec.props.exact
        && !(matches!(config.determinism, Determinism::BitIdentical)
            && matches!(spec.carrier, FoldCarrier::F64 | FoldCarrier::F32))
        && init_is_identity(module, inputs[3], spec.identity);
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

fn static_disjoint_sets(module: &ZirModule, idx: &ModuleIndex, a: ValueId, b: ValueId) -> bool {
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

#[expect(
    clippy::too_many_arguments,
    reason = "emits split PrefixScan pair and exact monoid combiner for Law 9"
)]
fn emit_split_fold(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
    u_nid: NodeId,
    inputs: &[ValueId],
    u_in: &[ValueId],
    out_v: ValueId,
    out_fact: EdgeFact,
    comb_prim: PrimOp,
    sp_n: Span,
) {
    let (fv, sv, iv) = (
        batch.resolve(inputs[1]),
        batch.resolve(inputs[2]),
        batch.resolve(inputs[3]),
    );
    let (ua, ub) = (batch.resolve(u_in[0]), batch.resolve(u_in[1]));
    for v in [fv, sv, iv] {
        batch.downgrade_unique(module, v);
    }
    if !idx.is_single_use(inputs[0]) {
        batch.downgrade_unique(module, ua);
        batch.downgrade_unique(module, ub);
    }
    let (_, fa) = batch.emit_prim(
        module,
        rid,
        Some(nid),
        PrimOp::PrefixScan,
        &[ua, fv, sv, iv],
        out_fact.clone(),
        sp_n,
    );
    let (_, fb) = batch.emit_prim(
        module,
        rid,
        Some(nid),
        PrimOp::PrefixScan,
        &[ub, fv, sv, iv],
        out_fact.clone(),
        sp_n,
    );
    let (_, comb) = batch.emit_prim(module, rid, Some(nid), comb_prim, &[fa, fb], out_fact, sp_n);
    batch.substitute(out_v, comb);
    batch.mark_dead(nid);
    batch.add_matched(u_nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(u_nid);
    }
    batch.record_fire(
        nid,
        AlgebraLawId::FoldDisjointUnion,
        LawWitnessDetail::Distribute {
            root: nid.0,
            child: u_nid.0,
        },
        None,
    );
}

fn static_singleton_collection(
    module: &ZirModule,
    idx: &ModuleIndex,
    vid: ValueId,
) -> Option<(PrimOp, ValueId)> {
    let prod = idx.producer(vid)?;
    let NodeKind::Prim(op @ (PrimOp::ArrayMake | PrimOp::SeqMake)) = module.nodes.get(prod)?.kind
    else {
        return None;
    };
    let inputs = module.node_inputs(prod)?;
    (inputs.len() == 1).then(|| (op, inputs[0]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::SymId;
    use zed_num::{CanonF32, CanonF64, Int, Rat};

    #[test]
    fn const_key_hashes_all_const_val_variants() {
        let vals = [
            ConstVal::Unit,
            ConstVal::Bool(true),
            ConstVal::Int(Int::from(7)),
            ConstVal::Rat(Rat::from_int(Int::from(3))),
            ConstVal::F64(CanonF64::new(1.5)),
            ConstVal::F32(CanonF32::new(2.5)),
            ConstVal::Str("hi".to_owned()),
            ConstVal::Bytes(vec![1, 2]),
            ConstVal::Atom(SymId(4)),
        ];
        let set: FxHashSet<ConstKey<'_>> = vals.iter().map(ConstKey).collect();
        assert_eq!(set.len(), vals.len());
    }
}
