//! Law 25 (`LookupThroughGroup`): empty-guarded `group(f, g)[k]` fusion into
//! `discard(f, λx. g(x) == k)` returning `#notFound` on empty buckets.

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, IdSpan, LineageTransform, NodeId, NodeKind,
    NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirRemapOp, ZirType,
};

use super::clone::{node_span, set_region_results};
use super::group_a1::collect_prim_nodes;
use super::guards::{
    debug_filter_allows, is_pure_total_lambda_val, lambda_arity, type_admits_atom,
    value_non_atom_pure,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

/// Law 25 (`LookupThroughGroup`): `group(f, g)[k] ≡ empty-guarded discard(f, λx. g(x) == k)`.
pub(crate) fn apply_lookup_through_group(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::MapGet) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_lookup_group_one(module, idx, config, batch, rid, nid);
    }
}

fn try_lookup_group_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some(grp_nid) = (inputs.len() == 2 && outputs.len() == 1 && idx.is_single_use(inputs[0]))
        .then(|| idx.producer(inputs[0]))
        .flatten()
    else {
        return;
    };
    let Some(nf_sym) = config.not_found_atom else {
        return;
    };
    let g_in = module.node_inputs(grp_nid).unwrap_or(&[]).to_vec();
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let (sp_get, sp_grp) = (node_span(module, nid), node_span(module, grp_nid));
    let Some(src_bucket_ty) = (g_in.len() == 2)
        .then(|| group_source_bucket_type(module.edge_fact(g_in[0])))
        .flatten()
    else {
        return;
    };
    let key_float = group_key_may_be_float(module, inputs[1], g_in[1]);
    let eligible = !batch.is_dead(grp_nid)
        && !key_float
        && module
            .nodes
            .get(grp_nid)
            .is_some_and(|n| n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Group)))
        && !idx.remap_of(module, grp_nid).is_some_and(|i| i.may_collide)
        && is_pure_total_lambda_val(module, idx, g_in[1])
        && lambda_arity(module, idx, g_in[1]) == Some((1, 1))
        && value_non_atom_pure(module, idx, inputs[1])
        && debug_filter_allows(AlgebraLawId::LookupThroughGroup, &[sp_grp, sp_get], config);
    if !eligible {
        return;
    }
    let disc_fact = group_bucket_fact(&out_fact, src_bucket_ty);
    let pred_lam = emit_group_eq_pred(module, batch, rid, nid, g_in[1], inputs[1], sp_grp, sp_get);
    let (d_nid, d_val) = batch.emit_prim(
        module,
        rid,
        Some(nid),
        PrimOp::Discard,
        &[batch.resolve(g_in[0]), pred_lam],
        disc_fact,
        sp_get,
    );
    module.remaps.push(NodeRemapInfo {
        node: d_nid,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let guarded =
        emit_empty_guarded_discard(module, batch, rid, nid, d_val, out_fact, nf_sym, sp_get);
    batch.substitute(outputs[0], guarded);
    batch.mark_dead(nid);
    batch.mark_dead(grp_nid);
    batch.add_matched(grp_nid);
    batch.record_fire(
        nid,
        AlgebraLawId::LookupThroughGroup,
        LawWitnessDetail::Fuse {
            outer: nid.0,
            inner: grp_nid.0,
        },
        None,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits empty-length guard Gamma returning #notFound on empty Discard buckets"
)]
fn emit_empty_guarded_discard(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    d_val: ValueId,
    out_fact: EdgeFact,
    nf_sym: SymId,
    span: Span,
) -> ValueId {
    let (_, d_len) = batch.emit_prim(
        module,
        rid,
        Some(anchor),
        PrimOp::MapLen,
        &[d_val],
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let (_, zero) = batch.emit_const(
        module,
        rid,
        Some(anchor),
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let (_, is_empty) = batch.emit_prim(
        module,
        rid,
        Some(anchor),
        PrimOp::Eq,
        &[d_len, zero],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (false_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    set_region_results(module, false_br, vec![d_val]);
    let (true_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let (_, nf_val) = batch.emit_const(
        module,
        true_br,
        None,
        ConstVal::Atom(nf_sym),
        EdgeFact::typed(ZirType::Atom(Some(nf_sym))),
        span,
    );
    set_region_results(module, true_br, vec![nf_val]);
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.push(false_br);
    module.region_pool.push(true_br);
    let gamma_fact = if out_fact.value_repr() == zed_zir::ValueRepr::Mixed {
        out_fact
    } else {
        EdgeFact::unknown()
    };
    batch
        .emit_node(
            module,
            rid,
            Some(anchor),
            NodeKind::Gamma {
                branches: IdSpan::new(br_start, 2),
            },
            &[is_empty],
            &[gamma_fact],
            span,
        )
        .1[0]
}

fn group_source_bucket_type(src_fact: Option<&EdgeFact>) -> Option<ZirType> {
    match src_fact.map(|f| &f.ty) {
        Some(ZirType::Map(k, v)) => Some(ZirType::Map(k.clone(), v.clone())),
        Some(ZirType::Array(v) | ZirType::Range(v)) => {
            Some(ZirType::Map(Box::new(ZirType::Int), v.clone()))
        }
        _ => None,
    }
}

fn group_bucket_fact(out_fact: &EdgeFact, src_bucket_ty: ZirType) -> EdgeFact {
    if let ZirType::Union(arms) = &out_fact.ty {
        let non_atoms: Vec<&ZirType> = arms.iter().filter(|t| !type_admits_atom(t)).collect();
        if non_atoms.len() == 1 {
            return EdgeFact::typed(non_atoms[0].clone());
        }
    }
    if !type_admits_atom(&out_fact.ty) {
        let mut fact = out_fact.clone();
        if matches!(fact.alias, AliasClass::Unique) {
            fact.alias = AliasClass::Shared;
        }
        return fact;
    }
    EdgeFact::typed(src_bucket_ty)
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits `λx. g(x) == k` predicate lambda for Law 25"
)]
fn emit_group_eq_pred(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    key_fn: ValueId,
    key_val: ValueId,
    sp_grp: Span,
    sp_get: Span,
) -> ValueId {
    let (g_cap, k_cap) = (batch.resolve(key_fn), batch.resolve(key_val));
    let g_fact = module.edge_fact(g_cap).cloned().unwrap_or_default();
    let k_fact = module.edge_fact(k_cap).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::default(), g_fact, k_fact],
    );
    let (_, gk) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &[params[1], params[0]],
        EdgeFact::default(),
        sp_grp,
    );
    let (_, eq) = batch.emit_prim(
        module,
        body,
        None,
        PrimOp::Eq,
        &[gk, params[2]],
        EdgeFact::typed(ZirType::Bool),
        sp_get,
    );
    set_region_results(module, body, vec![eq]);
    batch
        .emit_lambda(
            module,
            rid,
            Some(anchor),
            body,
            &[g_cap, k_cap],
            vec![ZirType::Unknown],
            vec![ZirType::Bool],
            sp_get,
        )
        .1
}

fn type_may_contain_float(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::F64 | ZirType::F32 | ZirType::Unknown => return true,
            ZirType::Tuple(es) | ZirType::Union(es) => stack.extend(es.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(e) | ZirType::Set(e) | ZirType::Range(e) => stack.push(e),
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            _ => {}
        }
    }
    false
}

fn group_key_may_be_float(module: &ZirModule, key: ValueId, lam: ValueId) -> bool {
    module
        .edge_fact(key)
        .is_some_and(|f| type_may_contain_float(&f.ty))
        || module.edge_fact(lam).is_some_and(|f| match &f.ty {
            ZirType::Function { results, .. } => {
                results.first().is_some_and(type_may_contain_float)
            }
            _ => false,
        })
}
