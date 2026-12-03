//! Group D1b law replay (Law 21): `JoinEquivalence` (`Join3`, `JoinDiff`, `JoinNWay`).

use zed_zir::{NodeKind, PrimOp, ValueId, ZirModule, ZirType};

use super::guards::{
    POLICY_ASSERT_EMPTY, POLICY_DROP, POLICY_KEEP, decode_join3_flags, value_non_atom_pure,
};
use super::index::{EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, node_span};
use super::monoid::{const_i64, static_empty_collection};

/// Law 21 (`JoinEquivalence`): Canonical `Join3`, `JoinDiff`, and `JoinNWay` laws.
pub(crate) fn replay_join_equivalence(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    replay_join3_equiv(module, idx, batch);
    replay_join_diff_equiv(module, idx, batch);
    replay_join_nway_equiv(module, idx, batch);
}

fn replay_join3_equiv(module: &mut ZirModule, idx: &ReplayIndex, batch: &mut ReplayBatch) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::Join3) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let Some(f) = (inputs.len() >= 3 && outputs.len() == 1)
            .then(|| const_i64(module, idx, inputs[2]).map(decode_join3_flags))
            .flatten()
            .filter(|f| !f.has_handlers && !f.left_semi)
        else {
            continue;
        };
        let l_empty = static_empty_collection(module, idx, inputs[0]).is_some();
        let r_empty = static_empty_collection(module, idx, inputs[1]).is_some();
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        let empty_drop = (l_empty
            && f.rp == POLICY_DROP
            && f.lp != POLICY_ASSERT_EMPTY
            && value_non_atom_pure(module, idx, inputs[1]))
            || (r_empty
                && f.lp == POLICY_DROP
                && f.rp != POLICY_ASSERT_EMPTY
                && value_non_atom_pure(module, idx, inputs[0]));
        let site = EmitSite::before(rid, nid, node_span(module, nid));
        let repl = if empty_drop {
            Some(
                batch
                    .emit_prim(module, site, PrimOp::MapMake, &[], out_fact)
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
            batch.substitute(outputs[0], new_v);
            batch.mark_dead(nid);
            batch.mark_covered(nid);
        }
    }
}

fn replay_join_diff_equiv(module: &mut ZirModule, idx: &ReplayIndex, batch: &mut ReplayBatch) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::JoinDiff) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        if inputs.len() < 2
            || outputs.len() != 1
            || inputs[0] != inputs[1]
            || !is_non_atom_map_or_set(module, idx, inputs[0])
            || !inputs
                .get(2)
                .is_none_or(|&m| value_non_atom_pure(module, idx, m))
        {
            continue;
        }
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        let site = EmitSite::before(rid, nid, node_span(module, nid));
        let (_, empty) = batch.emit_prim(module, site, PrimOp::MapMake, &[], out_fact);
        batch.substitute(outputs[0], empty);
        batch.mark_dead(nid);
        batch.mark_covered(nid);
    }
}

fn replay_join_nway_equiv(module: &mut ZirModule, idx: &ReplayIndex, batch: &mut ReplayBatch) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::JoinNWay) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let Some(mode) = (outputs.len() == 1)
            .then(|| inputs.first().and_then(|&v| const_i64(module, idx, v)))
            .flatten()
        else {
            continue;
        };
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        let same_operands = inputs.len() == 3 && inputs[1] == inputs[2];
        let site = EmitSite::before(rid, nid, node_span(module, nid));
        let repl = if same_operands
            && matches!(mode, 4 | 5)
            && is_canonical_range_seq(module, idx, inputs[1])
        {
            Some(batch.resolve(inputs[1]))
        } else if same_operands && mode == 6 && value_non_atom_pure(module, idx, inputs[1]) {
            Some(
                batch
                    .emit_prim(module, site, PrimOp::SeqMake, &[], out_fact)
                    .1,
            )
        } else {
            None
        };
        if let Some(new_v) = repl {
            batch.substitute(outputs[0], new_v);
            batch.mark_dead(nid);
            batch.mark_covered(nid);
        }
    }
}

fn is_non_atom_map(module: &ZirModule, idx: &ReplayIndex, v: ValueId) -> bool {
    value_non_atom_pure(module, idx, v)
        && module
            .edge_fact(v)
            .is_some_and(|f| matches!(f.ty, ZirType::Map(_, _)))
}

fn is_non_atom_map_or_set(module: &ZirModule, idx: &ReplayIndex, v: ValueId) -> bool {
    value_non_atom_pure(module, idx, v)
        && module
            .edge_fact(v)
            .is_some_and(|f| matches!(f.ty, ZirType::Map(_, _) | ZirType::Set(_)))
}

fn is_canonical_range_seq(module: &ZirModule, idx: &ReplayIndex, v: ValueId) -> bool {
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
