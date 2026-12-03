//! Group D1 laws (Laws 19–21): `EmptySingletonFam`, `DiscardFamFusion`, and `JoinEquivalence`.

use zed_hash::FxHashSet;
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
};

use super::clone::node_span;
use super::group_a1::collect_prim_nodes;
use super::group_b1::ConstKey;
use super::group_b2::{const_i64, static_empty_collection};
use super::guards::{
    debug_filter_allows, is_pure_total_region, static_failure_atom, value_non_atom_pure,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

/// Law 19 (`EmptySingletonFam`): Empty and singleton family length, lookup, and
/// union/concat identity simplifications.
pub(crate) fn apply_empty_singleton_fam(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let ops = [
        PrimOp::ArrayLen,
        PrimOp::MapLen,
        PrimOp::SetLen,
        PrimOp::ArrayConcat,
        PrimOp::SeqConcat,
        PrimOp::SetUnion,
        PrimOp::MapGet,
        PrimOp::ArrayGet,
    ];
    for op in ops {
        for (rid, nid) in collect_prim_nodes(module, op) {
            if !batch.can_visit(nid) {
                continue;
            }
            let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
            let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
            let sp = node_span(module, nid);
            let Some(repl) = (outputs.len() == 1
                && debug_filter_allows(AlgebraLawId::EmptySingletonFam, &[sp], config))
            .then(|| {
                simplify_empty_singleton(module, idx, config, batch, rid, nid, op, &inputs, sp)
            })
            .flatten() else {
                continue;
            };
            batch.substitute(outputs[0], repl);
            batch.mark_dead(nid);
            batch.record_fire(
                nid,
                AlgebraLawId::EmptySingletonFam,
                LawWitnessDetail::Substitute {
                    node: nid.0,
                    replacement: repl.0,
                },
                None,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "empty/singleton family simplifier dispatches across len, concat, and get ops"
)]
fn simplify_empty_singleton(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    op: PrimOp,
    inputs: &[ValueId],
    span: Span,
) -> Option<ValueId> {
    match op {
        PrimOp::ArrayLen | PrimOp::MapLen | PrimOp::SetLen if inputs.len() == 1 => {
            simplify_small_len(module, idx, batch, rid, anchor, op, inputs[0], span)
        }
        PrimOp::ArrayConcat | PrimOp::SeqConcat | PrimOp::SetUnion if inputs.len() == 2 => {
            simplify_empty_binary_coll(module, idx, batch, op, inputs[0], inputs[1])
        }
        PrimOp::MapGet if inputs.len() == 2 => simplify_small_map_get(
            module, idx, config, batch, rid, anchor, inputs[0], inputs[1], span,
        ),
        PrimOp::ArrayGet if inputs.len() == 2 => {
            let prod = idx.producer(inputs[0])?;
            let elems = matches!(
                module.nodes.get(prod)?.kind,
                NodeKind::Prim(PrimOp::ArrayMake)
            )
            .then(|| module.node_inputs(prod))
            .flatten()?;
            (elems.len() == 1 && const_i64(module, idx, inputs[1]) == Some(0))
                .then(|| batch.resolve(elems[0]))
        }
        _ => None,
    }
}

fn simplify_empty_binary_coll(
    module: &ZirModule,
    idx: &ModuleIndex,
    batch: &RewriteBatch,
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
) -> Option<ValueId> {
    let expected_empty = match op {
        PrimOp::ArrayConcat => PrimOp::ArrayMake,
        PrimOp::SeqConcat => PrimOp::SeqMake,
        _ => PrimOp::SetMake,
    };
    let surviving_ok = |vid: ValueId| {
        static_failure_atom(module, idx, vid).is_none()
            && module.edge_fact(vid).is_some_and(|f| match op {
                PrimOp::ArrayConcat | PrimOp::SeqConcat => matches!(f.ty, ZirType::Array(_)),
                _ => matches!(f.ty, ZirType::Set(_)),
            })
    };
    if static_empty_collection(module, idx, lhs) == Some(expected_empty) && surviving_ok(rhs) {
        Some(batch.resolve(rhs))
    } else if static_empty_collection(module, idx, rhs) == Some(expected_empty) && surviving_ok(lhs)
    {
        Some(batch.resolve(lhs))
    } else {
        None
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "small-collection length helper takes producer op and emission context"
)]
fn simplify_small_len(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    op: PrimOp,
    coll: ValueId,
    span: Span,
) -> Option<ValueId> {
    let prod = idx.producer(coll)?;
    let p_in = module.node_inputs(prod)?;
    let count = match (op, module.nodes.get(prod)?.kind) {
        (PrimOp::ArrayLen, NodeKind::Prim(PrimOp::ArrayMake))
        | (PrimOp::SetLen, NodeKind::Prim(PrimOp::SetMake))
            if p_in.len() <= 1 =>
        {
            p_in.len()
        }
        (PrimOp::MapLen, NodeKind::Prim(PrimOp::MapMake))
            if p_in.len() <= 2 && p_in.len() % 2 == 0 =>
        {
            p_in.len() / 2
        }
        _ => return None,
    };
    p_in.iter()
        .all(|&v| value_non_atom_pure(module, idx, v))
        .then(|| {
            batch
                .emit_const(
                    module,
                    rid,
                    Some(anchor),
                    ConstVal::Int(Int::from(count as i64)),
                    EdgeFact::typed(ZirType::Int),
                    span,
                )
                .1
        })
}

#[expect(
    clippy::too_many_arguments,
    reason = "empty/singleton map lookup helper needs config not_found_atom and emission context"
)]
fn simplify_small_map_get(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    map_val: ValueId,
    key: ValueId,
    span: Span,
) -> Option<ValueId> {
    let prod = idx.producer(map_val)?;
    let pairs = matches!(
        module.nodes.get(prod)?.kind,
        NodeKind::Prim(PrimOp::MapMake)
    )
    .then(|| module.node_inputs(prod))
    .flatten()?;
    if pairs.is_empty() {
        let sym = config.not_found_atom?;
        return value_non_atom_pure(module, idx, key).then(|| {
            batch
                .emit_const(
                    module,
                    rid,
                    Some(anchor),
                    ConstVal::Atom(sym),
                    EdgeFact::typed(ZirType::Atom(Some(sym))),
                    span,
                )
                .1
        });
    }
    (pairs.len() == 2
        && value_non_atom_pure(module, idx, key)
        && value_non_atom_pure(module, idx, pairs[0])
        && same_key_value(module, idx, pairs[0], key))
    .then(|| batch.resolve(pairs[1]))
}

/// Law 20 (`DiscardFamFusion`): `discard(fam(D, g), p) ≡ fam({k ∈ D | p(k)}, g)`.
pub(crate) fn apply_discard_fam_fusion(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::Discard) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_discard_fam_one(module, idx, config, batch, rid, nid);
    }
}

fn try_discard_fam_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((pred, fam_nid)) = (inputs.len() == 2
        && outputs.len() == 1
        && !idx.remap_of(module, nid).is_some_and(|i| i.may_collide))
    .then(|| {
        Some((
            analyze_static_int_pred(module, idx, inputs[1])?,
            idx.producer(inputs[0])?,
        ))
    })
    .flatten() else {
        return;
    };
    let (sp_d, sp_f) = (node_span(module, nid), node_span(module, fam_nid));
    let fam_in = module.node_inputs(fam_nid).unwrap_or(&[]).to_vec();
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let Some(repl) = (!batch.is_dead(fam_nid)
        && debug_filter_allows(AlgebraLawId::DiscardFamFusion, &[sp_f, sp_d], config)
        && fam_in.iter().all(|&v| value_non_atom_pure(module, idx, v)))
    .then(|| {
        filter_static_fam(
            module, idx, batch, rid, nid, fam_nid, &fam_in, pred, out_fact, sp_d,
        )
    })
    .flatten() else {
        return;
    };
    batch.substitute(outputs[0], repl);
    batch.mark_dead(nid);
    batch.add_matched(fam_nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(fam_nid);
    }
    batch.record_fire(
        nid,
        AlgebraLawId::DiscardFamFusion,
        LawWitnessDetail::Fuse {
            outer: nid.0,
            inner: fam_nid.0,
        },
        None,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "static family filtering handles MapMake and ArrayMake/SeqMake cleanly"
)]
fn filter_static_fam(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    fam_nid: NodeId,
    fam_in: &[ValueId],
    pred: StaticIntPred,
    out_fact: EdgeFact,
    span: Span,
) -> Option<ValueId> {
    if !matches!(out_fact.ty, ZirType::Map(_, _) | ZirType::Unknown) {
        return None;
    }
    let key_only = pred.arity == 2 && pred.arg_idx == 0;
    let mut kept = Vec::new();
    match module.nodes.get(fam_nid)?.kind {
        NodeKind::Prim(PrimOp::MapMake) if fam_in.len() % 2 == 0 => {
            let value_dep = !key_only && matches!(pred.kind, StaticPredKind::Cmp(..));
            if fam_in.len() >= 4 && value_dep && !map_keys_statically_distinct(module, idx, fam_in)
            {
                return None;
            }
            for &[k_vid, v_vid] in fam_in.as_chunks::<2>().0 {
                let target = if key_only { k_vid } else { v_vid };
                if eval_static_pred(module, idx, &pred, target)? {
                    kept.push(batch.resolve(k_vid));
                    kept.push(batch.resolve(v_vid));
                }
            }
        }
        NodeKind::Prim(PrimOp::ArrayMake | PrimOp::SeqMake) => {
            for (i, &elem) in fam_in.iter().enumerate() {
                let keep = if key_only {
                    eval_static_int_val(&pred, &Int::from(i as i64))
                } else {
                    eval_static_pred(module, idx, &pred, elem)?
                };
                if keep {
                    let (_, k_vid) = batch.emit_const(
                        module,
                        rid,
                        Some(anchor),
                        ConstVal::Int(Int::from(i as i64)),
                        EdgeFact::typed(ZirType::Int),
                        span,
                    );
                    kept.push(k_vid);
                    kept.push(batch.resolve(elem));
                }
            }
        }
        _ => return None,
    }
    Some(
        batch
            .emit_prim(
                module,
                rid,
                Some(anchor),
                PrimOp::MapMake,
                &kept,
                out_fact,
                span,
            )
            .1,
    )
}

fn map_keys_statically_distinct(module: &ZirModule, idx: &ModuleIndex, fam_in: &[ValueId]) -> bool {
    let mut seen = FxHashSet::default();
    for &[k_vid, _] in fam_in.as_chunks::<2>().0 {
        let Some(k_const) = idx.const_of(module, k_vid) else {
            return false;
        };
        if !seen.insert(ConstKey(k_const)) {
            return false;
        }
    }
    true
}

fn same_key_value(module: &ZirModule, idx: &ModuleIndex, a: ValueId, b: ValueId) -> bool {
    a == b
        || matches!(
            (idx.const_of(module, a), idx.const_of(module, b)),
            (Some(ca), Some(cb)) if ca == cb
        )
}

enum StaticPredKind {
    Const(bool),
    Cmp(PrimOp, Int),
}

struct StaticIntPred {
    arity: usize,
    arg_idx: usize,
    kind: StaticPredKind,
}

fn analyze_static_int_pred(
    module: &ZirModule,
    idx: &ModuleIndex,
    pred_val: ValueId,
) -> Option<StaticIntPred> {
    let NodeKind::Lambda {
        body,
        param_count,
        result_count: 1,
    } = module.nodes.get(idx.producer(pred_val)?)?.kind
    else {
        return None;
    };
    let reg = is_pure_total_region(module, idx, body)
        .then(|| module.regions.get(body))
        .flatten()?;
    let arity = param_count as usize;
    let res = ((arity == 1 || arity == 2) && reg.params.len() == arity && reg.results.len() == 1)
        .then(|| reg.results[0])?;
    if let Some(ConstVal::Bool(b)) = idx.const_of(module, res) {
        return Some(StaticIntPred {
            arity,
            arg_idx: 0,
            kind: StaticPredKind::Const(*b),
        });
    }
    let r_prod = idx.producer(res)?;
    let NodeKind::Prim(
        op @ (PrimOp::Eq | PrimOp::Ne | PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge),
    ) = module.nodes.get(r_prod)?.kind
    else {
        return None;
    };
    let r_in = module.node_inputs(r_prod)?;
    let arg_idx = (r_in.len() == 2)
        .then(|| reg.params.iter().position(|&p| p == r_in[0]))
        .flatten()?;
    match idx.const_of(module, r_in[1])? {
        ConstVal::Int(c) => Some(StaticIntPred {
            arity,
            arg_idx,
            kind: StaticPredKind::Cmp(op, c.clone()),
        }),
        _ => None,
    }
}

fn eval_static_int_val(pred: &StaticIntPred, lhs: &Int) -> bool {
    match &pred.kind {
        StaticPredKind::Const(b) => *b,
        StaticPredKind::Cmp(op, rhs) => match op {
            PrimOp::Eq => lhs == rhs,
            PrimOp::Ne => lhs != rhs,
            PrimOp::Lt => lhs < rhs,
            PrimOp::Le => lhs <= rhs,
            PrimOp::Gt => lhs > rhs,
            _ => lhs >= rhs,
        },
    }
}

fn eval_static_pred(
    module: &ZirModule,
    idx: &ModuleIndex,
    pred: &StaticIntPred,
    val: ValueId,
) -> Option<bool> {
    match &pred.kind {
        StaticPredKind::Const(b) => Some(*b),
        StaticPredKind::Cmp(..) => match idx.const_of(module, val)? {
            ConstVal::Int(lhs) => Some(eval_static_int_val(pred, lhs)),
            _ => None,
        },
    }
}
