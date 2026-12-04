//! Group B1 laws (Laws 7–9): `EmptyFold`, `SingletonFold`, and `FoldDisjointUnion`
//! (strictly guarded against IEEE-754 float reassociation and never treating
//! `PrimOp::PrefixScan` as a scalar fold).

use std::hash::{Hash, Hasher};

use zed_num::Int;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use crate::fold_plan::{Determinism, FoldCarrier};
use crate::fold_plan_zir_map::init_is_identity;

use super::clone::{inline_region_into, node_span, set_region_results};
use super::group_a1::collect_prim_nodes;
use super::group_b1_scan::{simplify_singleton_step, singleton_step_fact};
use super::group_b2::{
    classify_prim_monoid, collect_theta_nodes, const_i64, is_collection_type,
    is_concrete_non_atom_type, is_nonempty_array_cond, prim_inputs, static_empty_collection,
};
use super::group_c1b::{emit_fold_loop_branch, match_fold_branches};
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
        if !is_collection_type(&out_fact.ty) {
            continue;
        }
        let make_op = if empty_op == PrimOp::SeqMake {
            PrimOp::SeqMake
        } else {
            PrimOp::ArrayMake
        };
        let repl = batch
            .emit_prim(module, rid, Some(nid), make_op, &[], out_fact, sp)
            .1;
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
    if !is_collection_type(&out_fact.ty) {
        return;
    }
    let elem_fact = module.edge_fact(elem).cloned().unwrap_or_default();
    if !singleton_inputs_non_atom(module, idx, elem, &elem_fact, &inputs, exclusive) {
        return;
    }
    let Some(step_fact) = singleton_step_fact(&out_fact, &elem_fact, true) else {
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
    let repl = batch
        .emit_prim(module, rid, Some(nid), make_op, &[val], out_fact, sp)
        .1;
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
/// over genuine `Gamma`+`Theta` array folds for exact associative monoids ONLY
/// (NEVER reassociates IEEE `f64`/`f32` and NEVER matches `PrimOp::PrefixScan`).
pub(crate) fn apply_fold_disjoint_union(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let mut gammas = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) {
                gammas.push((rid, nid, branches));
            }
        }
    }
    for (rid, nid, branches) in gammas {
        if !batch.can_visit(nid) {
            continue;
        }
        try_fold_disjoint_one(module, idx, config, batch, rid, nid, branches);
    }
}

fn try_fold_disjoint_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
    branches: IdSpan,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((out_fact, comb_prim, u_nid)) =
        match_gamma_theta_fold(module, idx, config, branches, &inputs, &outputs)
    else {
        return;
    };
    let u_in = module.node_inputs(u_nid).unwrap_or(&[]).to_vec();
    let sp_n = node_span(module, nid);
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
    let arr_ty = EdgeFact::typed(ZirType::Array(Box::new(out_fact.ty.clone())));
    let res_ty = EdgeFact::typed(out_fact.ty.clone());
    let ctx = FoldEmitCtx {
        rid,
        anchor: nid,
        comb_prim,
        arr_fact: &arr_ty,
        res_fact: &res_ty,
        sp: sp_n,
    };
    emit_split_fold(
        module,
        batch,
        &ctx,
        u_nid,
        &out_fact,
        (inputs[2], u_in[0], u_in[1], outputs[0]),
    );
}

fn match_gamma_theta_fold(
    m: &ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Option<(EdgeFact, PrimOp, NodeId)> {
    if inputs.len() != 3 || outputs.len() != 1 {
        return None;
    }
    let (cond, src, z) = (inputs[0], inputs[1], inputs[2]);
    let brs = m.gamma_branches(branches)?;
    let out_fact = m.edge_fact(outputs[0]).cloned().unwrap_or_default();
    if brs.len() != 2 || !is_concrete_non_atom_type(&out_fact.ty) || is_float_type(&out_fact.ty) {
        return None;
    }
    if !matches!(m.edge_fact(src).map(|f| &f.ty), Some(ZirType::Array(inner)) if **inner == out_fact.ty)
    {
        return None;
    }
    let u_nid = idx.producer(src)?;
    if prim_inputs(m, u_nid, PrimOp::ArrayConcat).is_none()
        || !is_nonempty_array_cond(m, idx, cond, src)
    {
        return None;
    }
    let comb_prim = match_fold_branches(m, idx, brs[0], brs[1])?;
    let (spec, prim) = classify_prim_monoid(comb_prim, &out_fact.ty)?;
    let ok = spec.props.associative
        && spec.props.exact
        && !(matches!(config.determinism, Determinism::BitIdentical)
            && matches!(spec.carrier, FoldCarrier::F64 | FoldCarrier::F32))
        && init_is_identity(m, z, spec.identity);
    ok.then_some((out_fact, prim, u_nid))
}

pub(crate) struct FoldEmitCtx<'a> {
    pub(crate) rid: RegionId,
    pub(crate) anchor: NodeId,
    pub(crate) comb_prim: PrimOp,
    pub(crate) arr_fact: &'a EdgeFact,
    pub(crate) res_fact: &'a EdgeFact,
    pub(crate) sp: zed_span::Span,
}

fn emit_split_fold(
    m: &mut ZirModule,
    b: &mut RewriteBatch,
    ctx: &FoldEmitCtx<'_>,
    u_nid: NodeId,
    out_fact: &EdgeFact,
    vals: (ValueId, ValueId, ValueId, ValueId),
) {
    let (z_raw, u0, u1, out_v) = vals;
    let (z_v, ua, ub) = (b.resolve(z_raw), b.resolve(u0), b.resolve(u1));
    b.downgrade_unique(m, z_v);
    b.downgrade_unique(m, ua);
    b.downgrade_unique(m, ub);
    let fa = emit_gamma_theta_fold(m, b, ctx, ua, z_v);
    let fb = emit_gamma_theta_fold(m, b, ctx, ub, z_v);
    let (_, comb) = b.emit_prim(
        m,
        ctx.rid,
        Some(ctx.anchor),
        ctx.comb_prim,
        &[fa, fb],
        out_fact.clone(),
        ctx.sp,
    );
    b.substitute(out_v, comb);
    b.mark_dead(ctx.anchor);
    b.add_matched(u_nid);
    let detail = LawWitnessDetail::Distribute {
        root: ctx.anchor.0,
        child: u_nid.0,
    };
    b.record_fire(ctx.anchor, AlgebraLawId::FoldDisjointUnion, detail, None);
}

fn emit_gamma_theta_fold(
    m: &mut ZirModule,
    b: &mut RewriteBatch,
    ctx: &FoldEmitCtx<'_>,
    arr: ValueId,
    z_v: ValueId,
) -> ValueId {
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let (r, a, sp) = (ctx.rid, Some(ctx.anchor), ctx.sp);
    let (_, len_v) = b.emit_prim(m, r, a, PrimOp::ArrayLen, &[arr], int_f.clone(), sp);
    let (_, c0) = b.emit_const(m, r, a, ConstVal::Int(Int::zero()), int_f.clone(), sp);
    let (_, cond) = b.emit_prim(m, r, a, PrimOp::Lt, &[c0, len_v], bool_f.clone(), sp);
    let (br_empty, pe) = b.create_region(
        m,
        RegionKind::GammaBranch,
        &[ctx.arr_fact.clone(), ctx.res_fact.clone()],
    );
    set_region_results(m, br_empty, vec![pe[1]]);
    let br_loop = emit_fold_loop_branch(m, b, ctx, &int_f, &bool_f);
    let br_start = u32::try_from(m.region_pool.len()).unwrap_or(u32::MAX);
    m.region_pool.extend([br_empty, br_loop]);
    let kind = NodeKind::Gamma {
        branches: IdSpan::new(br_start, 2),
    };
    b.emit_node(
        m,
        r,
        a,
        kind,
        &[cond, arr, z_v],
        std::slice::from_ref(ctx.res_fact),
        sp,
    )
    .1[0]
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
