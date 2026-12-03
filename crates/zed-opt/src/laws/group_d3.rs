//! Law 24 (`LookupThroughFam`): direct lookup elimination through literal
//! ranges, arrays, maps, lambdas, and guarded value-remapping `Reindex`.

use zed_num::Int;
use zed_span::Span;
use zed_verify::{AlgebraLawId, LinearWitness};
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use super::clone::{node_span, set_region_results};
use super::group_a1::{collect_prim_nodes, is_identity_lambda};
use super::guards::{
    debug_filter_allows, is_pure_total_lambda_val, lambda_body_of, type_admits_atom,
    value_non_atom_pure,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::linear::prove_in_half_open_range;
use super::{LawConfig, LawWitnessDetail};

/// Law 24 (`LookupThroughFam`): `fam(D, g)[k] ≡ g(k)` when `k ∈ D` (emitting
/// exact Farkas [`LinearWitness`] bounds proofs for `RangeGet` and `ArrayGet`).
pub(crate) fn apply_lookup_through_fam(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for op in [PrimOp::RangeGet, PrimOp::ArrayGet, PrimOp::MapGet] {
        for (rid, nid) in collect_prim_nodes(module, op) {
            if !batch.can_visit(nid) {
                continue;
            }
            let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
            let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
            let sp = node_span(module, nid);
            let out_fact = outputs
                .first()
                .and_then(|&v| module.edge_fact(v))
                .cloned()
                .unwrap_or_default();
            let Some((repl, linear)) = (inputs.len() == 2
                && outputs.len() == 1
                && debug_filter_allows(AlgebraLawId::LookupThroughFam, &[sp], config))
            .then(|| {
                resolve_fam_lookup(
                    module, idx, batch, rid, nid, op, inputs[0], inputs[1], out_fact, sp,
                )
            })
            .flatten() else {
                continue;
            };
            batch.substitute(outputs[0], repl);
            batch.mark_dead(nid);
            batch.record_fire(
                nid,
                AlgebraLawId::LookupThroughFam,
                LawWitnessDetail::Substitute {
                    node: nid.0,
                    replacement: repl.0,
                },
                linear,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lookup dispatch handles RangeGet, ArrayGet, MapGet, Lambda, and Reindex"
)]
fn resolve_fam_lookup(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    op: PrimOp,
    fam: ValueId,
    key: ValueId,
    out_fact: EdgeFact,
    span: Span,
) -> Option<(ValueId, Option<LinearWitness>)> {
    let prod = idx.producer(fam)?;
    match (op, module.nodes.get(prod)?.kind) {
        (PrimOp::RangeGet, NodeKind::Prim(PrimOp::RangeMake { inclusive })) => {
            lookup_range_make(module, idx, batch, rid, anchor, prod, key, inclusive, span)
        }
        (PrimOp::ArrayGet, NodeKind::Prim(PrimOp::ArrayMake)) => {
            lookup_array_make(module, idx, batch, prod, key)
        }
        (PrimOp::MapGet, NodeKind::Prim(PrimOp::MapMake)) => {
            lookup_map_make(module, idx, batch, prod, key)
        }
        (PrimOp::MapGet, NodeKind::Lambda { .. }) => (is_pure_total_lambda_val(module, idx, fam)
            && value_non_atom_pure(module, idx, key))
        .then(|| {
            let (_, res) = batch.emit_apply_indirect(
                module,
                rid,
                Some(anchor),
                &[batch.resolve(fam), batch.resolve(key)],
                out_fact,
                span,
            );
            (res, None)
        }),
        (PrimOp::MapGet, NodeKind::Prim(PrimOp::Reindex)) => {
            lookup_reindex_val(module, idx, batch, rid, anchor, prod, key, out_fact, span)
        }
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "range lookup verifies ordinal bounds and emits exact constant lo + k"
)]
fn lookup_range_make(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    prod: NodeId,
    key: ValueId,
    inclusive: bool,
    span: Span,
) -> Option<(ValueId, Option<LinearWitness>)> {
    let r_in = module.node_inputs(prod)?;
    let (ConstVal::Int(lo), ConstVal::Int(hi), ConstVal::Int(k)) = (r_in.len() == 2)
        .then(|| {
            Some((
                idx.const_of(module, r_in[0])?.clone(),
                idx.const_of(module, r_in[1])?.clone(),
                idx.const_of(module, key)?.clone(),
            ))
        })
        .flatten()?
    else {
        return None;
    };
    lo.to_i64()?;
    hi.to_i64()?;
    let hi_excl = if inclusive {
        hi.add(&Int::one())
    } else {
        hi.clone()
    };
    let len = hi_excl.sub(&lo);
    if !len.is_positive() {
        return None;
    }
    let lw = prove_in_half_open_range(&k, &Int::zero(), &len)?;
    if !batch.can_accept_linear(&lw) {
        return None;
    }
    let (_, val) = batch.emit_const(
        module,
        rid,
        Some(anchor),
        ConstVal::Int(lo.add(&k)),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    Some((val, Some(lw)))
}

fn lookup_array_make(
    module: &ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    prod: NodeId,
    key: ValueId,
) -> Option<(ValueId, Option<LinearWitness>)> {
    let elems = module.node_inputs(prod)?;
    let ConstVal::Int(k) = idx.const_of(module, key)? else {
        return None;
    };
    let lw = prove_in_half_open_range(k, &Int::zero(), &Int::from(elems.len() as i64))?;
    let k_usize = usize::try_from(k.to_i64()?).ok()?;
    let ok = elems
        .iter()
        .enumerate()
        .all(|(i, &e)| i == k_usize || value_non_atom_pure(module, idx, e));
    (ok && batch.can_accept_linear(&lw)).then(|| (batch.resolve(elems[k_usize]), Some(lw)))
}

fn lookup_map_make(
    module: &ZirModule,
    idx: &ModuleIndex,
    batch: &RewriteBatch,
    prod: NodeId,
    key: ValueId,
) -> Option<(ValueId, Option<LinearWitness>)> {
    let pairs = module.node_inputs(prod)?;
    if pairs.len() % 2 != 0 || pairs.len() < 4 || !value_non_atom_pure(module, idx, key) {
        return None;
    }
    let k_const = idx.const_of(module, key)?;
    let mut matched_val = None;
    for &[k_vid, v_vid] in pairs.as_chunks::<2>().0 {
        let pk = idx.const_of(module, k_vid)?;
        if pk == k_const {
            if matched_val.is_some() {
                return None;
            }
            matched_val = Some(v_vid);
        } else if !value_non_atom_pure(module, idx, v_vid) {
            return None;
        }
    }
    matched_val.map(|v| (batch.resolve(v), None))
}

fn reindex_val_lookup_eligible(
    module: &ZirModule,
    idx: &ModuleIndex,
    prod: NodeId,
    r_in: &[ValueId],
    key: ValueId,
) -> bool {
    let Some(info) = idx.remap_of(module, prod) else {
        return false;
    };
    let src_non_atom_map = r_in.first().is_some_and(|&src| {
        matches!(
            module.edge_fact(src).map(|f| &f.ty),
            Some(ZirType::Map(_, v)) if !type_admits_atom(v)
        )
    });
    let strict_val_fn = r_in.get(2).is_some_and(|&vf| {
        is_pure_total_lambda_val(module, idx, vf)
            && lambda_body_of(module, idx, vf)
                .and_then(|b| module.regions.get(b))
                .is_some_and(|reg| {
                    reg.params.len() == 1
                        && reg.results.len() == 1
                        && module
                            .edge_fact(reg.params[0])
                            .is_some_and(|f| !type_admits_atom(&f.ty))
                })
    });
    !info.may_collide
        && r_in.len() == 3
        && src_non_atom_map
        && is_identity_lambda(module, idx, r_in[1])
        && strict_val_fn
        && value_non_atom_pure(module, idx, key)
}

#[expect(
    clippy::too_many_arguments,
    reason = "reindex lookup helper emits atom-guarded MapGet before Apply(val_fn)"
)]
fn lookup_reindex_val(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    prod: NodeId,
    key: ValueId,
    out_fact: EdgeFact,
    span: Span,
) -> Option<(ValueId, Option<LinearWitness>)> {
    let r_in = module.node_inputs(prod)?.to_vec();
    reindex_val_lookup_eligible(module, idx, prod, &r_in, key).then(|| {
        let (_, raw_get) = batch.emit_prim(
            module,
            rid,
            Some(anchor),
            PrimOp::MapGet,
            &[batch.resolve(r_in[0]), batch.resolve(key)],
            EdgeFact::default(),
            span,
        );
        let (_, is_atom) = batch.emit_prim(
            module,
            rid,
            Some(anchor),
            PrimOp::IsAnyAtom,
            &[raw_get],
            EdgeFact::typed(ZirType::Bool),
            span,
        );
        let (false_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
        let (_, applied) = batch.emit_apply_indirect(
            module,
            false_br,
            None,
            &[batch.resolve(r_in[2]), raw_get],
            out_fact.clone(),
            span,
        );
        set_region_results(module, false_br, vec![applied]);
        let (true_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
        set_region_results(module, true_br, vec![raw_get]);
        let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
        module.region_pool.push(false_br);
        module.region_pool.push(true_br);
        let (_, g_outs) = batch.emit_node(
            module,
            rid,
            Some(anchor),
            NodeKind::Gamma {
                branches: IdSpan::new(br_start, 2),
            },
            &[is_atom],
            &[out_fact],
            span,
        );
        (g_outs[0], None)
    })
}
