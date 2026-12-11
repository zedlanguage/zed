//! Group D1b law (Law 21): `JoinEquivalence` (`Join3`, `JoinDiff`, `JoinNWay`).

use zed_verify::AlgebraLawId;
use zed_zir::{NodeId, NodeKind, PrimOp, ValueId, ZirModule, ZirType};

use super::clone::node_span;
use super::group_a1::collect_prim_nodes;
use super::group_b2::{const_i64, static_empty_collection};
use super::guards::{debug_filter_allows, value_non_atom_pure};
use super::index::{ModuleIndex, RewriteBatch};
use super::linear::{POLICY_ASSERT_EMPTY, POLICY_DROP, POLICY_KEEP, decode_join3_flags};
use super::{LawConfig, LawWitnessDetail};

/// Law 21 (`JoinEquivalence`): Canonical `Join3` empty-side elimination (respecting
/// `#assertEmpty`), self `JoinDiff(A, A) ≡ ∅`, and `JoinNWay` unary/self laws.
pub(crate) fn apply_join_equivalence(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    apply_join3_equiv(module, idx, config, batch);
    apply_join_diff_equiv(module, idx, config, batch);
    apply_join_nway_equiv(module, idx, config, batch);
}

fn apply_join3_equiv(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::Join3) {
        if !batch.can_visit(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let sp = node_span(module, nid);
        let Some(f) = (inputs.len() >= 3
            && outputs.len() == 1
            && debug_filter_allows(AlgebraLawId::JoinEquivalence, &[sp], config))
        .then(|| const_i64(module, idx, inputs[2]).map(decode_join3_flags))
        .flatten()
        .filter(|f| !f.has_handlers && !f.left_semi) else {
            continue;
        };
        let l_empty = static_empty_collection(module, idx, inputs[0]).is_some();
        let r_empty = static_empty_collection(module, idx, inputs[1]).is_some();
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        let empty_drop = (l_empty
            && f.rp == POLICY_DROP
            && f.lp != POLICY_ASSERT_EMPTY
            && is_non_atom_collection(module, idx, inputs[1]))
            || (r_empty
                && f.lp == POLICY_DROP
                && f.rp != POLICY_ASSERT_EMPTY
                && is_non_atom_collection(module, idx, inputs[0]));
        let repl = if empty_drop {
            Some(
                batch
                    .emit_prim(module, rid, Some(nid), PrimOp::MapMake, &[], out_fact, sp)
                    .1,
            )
        } else if l_empty
            && f.rp == POLICY_KEEP
            && f.bp == POLICY_DROP
            && f.lp == POLICY_DROP
            && f.ra == 0
            && is_non_atom_map(module, idx, inputs[1])
        {
            Some(batch.resolve(inputs[1]))
        } else if r_empty
            && f.lp == POLICY_KEEP
            && f.bp == POLICY_DROP
            && f.rp == POLICY_DROP
            && f.la == 0
            && is_non_atom_map(module, idx, inputs[0])
        {
            Some(batch.resolve(inputs[0]))
        } else {
            None
        };
        if let Some(new_v) = repl {
            finish_join_subst(batch, nid, outputs[0], new_v);
        }
    }
}

fn apply_join_diff_equiv(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::JoinDiff) {
        if !batch.can_visit(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let sp = node_span(module, nid);
        if inputs.len() < 2
            || outputs.len() != 1
            || inputs[0] != inputs[1]
            || !is_non_atom_map_or_set(module, idx, inputs[0])
            || !inputs
                .get(2)
                .is_none_or(|&m| value_non_atom_pure(module, idx, m))
            || !debug_filter_allows(AlgebraLawId::JoinEquivalence, &[sp], config)
        {
            continue;
        }
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        let (_, empty) =
            batch.emit_prim(module, rid, Some(nid), PrimOp::MapMake, &[], out_fact, sp);
        finish_join_subst(batch, nid, outputs[0], empty);
    }
}

fn apply_join_nway_equiv(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::JoinNWay) {
        if !batch.can_visit(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let sp = node_span(module, nid);
        let Some(mode) = (outputs.len() == 1
            && debug_filter_allows(AlgebraLawId::JoinEquivalence, &[sp], config))
        .then(|| inputs.first().and_then(|&v| const_i64(module, idx, v)))
        .flatten() else {
            continue;
        };
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        let same_operands = inputs.len() == 3 && inputs[1] == inputs[2];
        let repl = if same_operands
            && matches!(mode, 4 | 5)
            && is_canonical_range_seq(module, idx, inputs[1])
        {
            Some(batch.resolve(inputs[1]))
        } else if same_operands && mode == 6 && is_non_atom_collection(module, idx, inputs[1]) {
            Some(
                batch
                    .emit_prim(module, rid, Some(nid), PrimOp::SeqMake, &[], out_fact, sp)
                    .1,
            )
        } else {
            None
        };
        if let Some(new_v) = repl {
            finish_join_subst(batch, nid, outputs[0], new_v);
        }
    }
}

fn is_non_atom_collection(module: &ZirModule, idx: &ModuleIndex, v: ValueId) -> bool {
    value_non_atom_pure(module, idx, v)
        && module.edge_fact(v).is_some_and(|f| {
            matches!(
                f.ty,
                ZirType::Map(_, _) | ZirType::Set(_) | ZirType::Array(_) | ZirType::Range(_)
            )
        })
}

fn is_non_atom_map(module: &ZirModule, idx: &ModuleIndex, v: ValueId) -> bool {
    value_non_atom_pure(module, idx, v)
        && module
            .edge_fact(v)
            .is_some_and(|f| matches!(f.ty, ZirType::Map(_, _)))
}

fn is_non_atom_map_or_set(module: &ZirModule, idx: &ModuleIndex, v: ValueId) -> bool {
    value_non_atom_pure(module, idx, v)
        && module
            .edge_fact(v)
            .is_some_and(|f| matches!(f.ty, ZirType::Map(_, _) | ZirType::Set(_)))
}

fn is_canonical_range_seq(module: &ZirModule, idx: &ModuleIndex, v: ValueId) -> bool {
    idx.producer(v)
        .is_some_and(|p| match module.nodes.get(p).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::SeqMake)) => {
                module.node_inputs(p).is_some_and(<[ValueId]>::is_empty)
            }
            Some(NodeKind::Prim(PrimOp::JoinNWay)) => module
                .node_inputs(p)
                .and_then(|ins| ins.first())
                .and_then(|&mv| const_i64(module, idx, mv))
                .is_some_and(|m| matches!(m, 4..=6)),
            _ => false,
        })
}

fn finish_join_subst(batch: &mut RewriteBatch, nid: NodeId, old_out: ValueId, new_v: ValueId) {
    batch.substitute(old_out, new_v);
    batch.mark_dead(nid);
    batch.record_fire(
        nid,
        AlgebraLawId::JoinEquivalence,
        LawWitnessDetail::Substitute {
            node: nid.0,
            replacement: new_v.0,
        },
        None,
    );
}
