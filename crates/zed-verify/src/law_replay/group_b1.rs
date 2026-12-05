//! Group B1 law replay (Laws 7–9): `EmptyFold`, `SingletonFold`, and
//! `FoldDisjointUnion` (strictly guarded against IEEE-754 float reassociation
//! and never treating `PrimOp::PrefixScan` as a scalar fold).

use std::hash::{Hash, Hasher};

use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use super::LawReplayContext;
use super::clone::inline_region_into;
use super::group_b1_scan::{SCAN_FLAG_EXCLUSIVE, StepSimplify, simplify_step, singleton_step_fact};
use super::guards::{
    is_float_type, is_pure_total_node, static_failure_atom, type_admits_atom, value_non_atom_pure,
};
use super::index::{
    EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, collect_theta_nodes, node_span,
    set_region_results,
};
use super::monoid::{
    Carrier, MonoidKind, classify_prim_monoid, const_i64, init_is_identity, is_collection_type,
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
        let Some(empty_op) = ((inputs.len() == 3 || inputs.len() == 4)
            && outputs.len() == 1
            && const_i64(module, idx, inputs[1]).is_some()
            && value_non_atom_pure(module, idx, inputs[2])
            && inputs
                .get(3)
                .is_none_or(|&iv| value_non_atom_pure(module, idx, iv)))
        .then(|| static_empty_collection(module, idx, inputs[0]))
        .flatten() else {
            continue;
        };
        let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
        if !is_collection_type(&out_fact.ty) {
            continue;
        }
        let site = EmitSite::before(rid, nid, node_span(module, nid));
        let make_op = if empty_op == PrimOp::SeqMake {
            PrimOp::SeqMake
        } else {
            PrimOp::ArrayMake
        };
        let repl = batch.emit_prim(module, site, make_op, &[], out_fact).1;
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
    if !is_collection_type(&out_fact.ty) {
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
    let Some(step_fact) = singleton_step_fact(&out_fact, &elem_fact) else {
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
    let repl = batch.emit_prim(module, site, make_op, &[val], out_fact).1;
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

/// Law 9 (`FoldDisjointUnion`): `fold(A ⊔ B, ⊕, z) ≡ fold(A, ⊕, z) ⊕ fold(B, ⊕, z)`
/// over genuine `Gamma`+`Theta` array folds (NEVER `PrimOp::PrefixScan`, and
/// strictly refusing IEEE-754 float reassociation unless `ctx.determinism_relaxed`).
pub(crate) fn replay_fold_disjoint_union(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
) {
    let gammas: Vec<(RegionId, NodeId, IdSpan)> = batch
        .matched_nodes
        .iter()
        .filter_map(|&nid| {
            let n = module.nodes.get(nid)?;
            match n.kind {
                NodeKind::Gamma { branches } => Some((n.region, nid, branches)),
                _ => None,
            }
        })
        .collect();
    for (rid, nid, branches) in gammas {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_fold_disjoint_one(module, idx, ctx, batch, rid, nid, branches);
    }
}

fn try_fold_disjoint_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nid: NodeId,
    branches: IdSpan,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((out_fact, comb_prim, u_nid)) =
        match_gamma_theta_fold(module, idx, ctx, branches, &inputs, &outputs)
    else {
        return;
    };
    let u_in = module.node_inputs(u_nid).unwrap_or(&[]).to_vec();
    if u_in.len() != 2
        || !batch.can_fire_pair(nid, u_nid)
        || !is_pure_total_node(module, idx, u_nid)
    {
        return;
    }
    let site = EmitSite::before(rid, nid, node_span(module, nid));
    let (z_v, ua, ub) = (
        batch.resolve(inputs[2]),
        batch.resolve(u_in[0]),
        batch.resolve(u_in[1]),
    );
    batch.downgrade_unique(module, z_v);
    batch.downgrade_unique(module, ua);
    batch.downgrade_unique(module, ub);
    let arr_ty = EdgeFact::typed(ZirType::Array(Box::new(out_fact.ty.clone())));
    let res_ty = EdgeFact::typed(out_fact.ty.clone());
    let fa = emit_gamma_theta_fold(module, batch, site, ua, z_v, comb_prim, &arr_ty, &res_ty);
    let fb = emit_gamma_theta_fold(module, batch, site, ub, z_v, comb_prim, &arr_ty, &res_ty);
    let (_, comb) = batch.emit_prim(module, site, comb_prim, &[fa, fb], out_fact);
    batch.substitute(outputs[0], comb);
    batch.mark_dead(nid);
    batch.mark_covered_pair(nid, u_nid);
}

fn match_gamma_theta_fold(
    module: &ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    branches: IdSpan,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Option<(EdgeFact, PrimOp, NodeId)> {
    if inputs.len() != 3 || outputs.len() != 1 {
        return None;
    }
    let (cond, src, z) = (inputs[0], inputs[1], inputs[2]);
    let brs = module.gamma_branches(branches)?;
    if brs.len() != 2 {
        return None;
    }
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    // Redundant early refusal of strict-mode float splits; `exact_ok` and
    // `relaxed_float_ok` below enforce exact non-float or relaxed F64/F32 Add/Mul.
    if !is_concrete_non_atom_type(&out_fact.ty)
        || (!ctx.determinism_relaxed && is_float_type(&out_fact.ty))
    {
        return None;
    }
    match &module.edge_fact(src)?.ty {
        ZirType::Array(inner) if **inner == out_fact.ty => {}
        _ => return None,
    }
    let u_nid = idx.producer(src)?;
    if !matches!(
        module.nodes.get(u_nid)?.kind,
        NodeKind::Prim(PrimOp::ArrayConcat)
    ) || !is_nonempty_array_cond(module, idx, cond, src)
    {
        return None;
    }
    let comb_prim = match_fold_branches(module, idx, brs[0], brs[1])?;
    let (spec, prim) = classify_prim_monoid(comb_prim, &out_fact.ty)?;
    let exact_ok = !is_float_type(&out_fact.ty) && spec.props.associative && spec.props.exact;
    let relaxed_float_ok = ctx.determinism_relaxed
        && matches!(spec.carrier, Carrier::F64 | Carrier::F32)
        && matches!(spec.op, MonoidKind::Add | MonoidKind::Mul);
    let ok = (exact_ok || relaxed_float_ok) && init_is_identity(module, idx, z, spec.identity);
    ok.then_some((out_fact, prim, u_nid))
}

fn prim_inputs(m: &ZirModule, nid: NodeId, op: PrimOp) -> Option<&[ValueId]> {
    (m.nodes.get(nid)?.kind == NodeKind::Prim(op))
        .then(|| m.node_inputs(nid))
        .flatten()
}

fn is_nonempty_array_cond(m: &ZirModule, idx: &ReplayIndex, cond: ValueId, src: ValueId) -> bool {
    let Some([c0, len_v]) = idx
        .producer(cond)
        .and_then(|n| prim_inputs(m, n, PrimOp::Lt))
        .and_then(|s| <[ValueId; 2]>::try_from(s).ok())
    else {
        return false;
    };
    const_i64(m, idx, c0) == Some(0)
        && idx
            .producer(len_v)
            .is_some_and(|ln| prim_inputs(m, ln, PrimOp::ArrayLen) == Some(&[src]))
}

fn out0(m: &ZirModule, nid: NodeId) -> ValueId {
    m.node_outputs(nid)
        .and_then(|o| o.first())
        .copied()
        .unwrap_or(ValueId(u32::MAX))
}

fn match_fold_branches(
    m: &ZirModule,
    idx: &ReplayIndex,
    br_empty: RegionId,
    br_loop: RegionId,
) -> Option<PrimOp> {
    let (Some(r0), Some(r1)) = (m.regions.get(br_empty), m.regions.get(br_loop)) else {
        return None;
    };
    if r0.params.len() != 2
        || !r0.nodes.is_empty()
        || r0.results != [r0.params[1]]
        || r1.params.len() != 2
        || r1.nodes.len() != 3
        || r1.results.len() != 1
    {
        return None;
    }
    let ((pl_s, pl_z), (n_len, n_zero, n_th)) = (
        (r1.params[0], r1.params[1]),
        (r1.nodes[0], r1.nodes[1], r1.nodes[2]),
    );
    if prim_inputs(m, n_len, PrimOp::ArrayLen) != Some(&[pl_s]) {
        return None;
    }
    let (l_len, l_0) = (out0(m, n_len), out0(m, n_zero));
    let Some(NodeKind::Theta { body }) = m.nodes.get(n_th).map(|n| n.kind) else {
        return None;
    };
    if const_i64(m, idx, l_0) != Some(0)
        || m.node_inputs(n_th) != Some(&[l_0, pl_z])
        || m.node_outputs(n_th).and_then(|o| o.get(1)).copied() != Some(r1.results[0])
    {
        return None;
    }
    let tb = m.regions.get(body)?;
    if tb.params.len() != 2 || tb.nodes.len() != 5 || tb.results.len() != 3 {
        return None;
    }
    let ((ti, tacc), ns) = ((tb.params[0], tb.params[1]), tb.nodes.as_slice());
    if prim_inputs(m, ns[0], PrimOp::ArrayGet) != Some(&[pl_s, ti]) {
        return None;
    }
    let Some(NodeKind::Prim(comb_prim)) = m.nodes.get(ns[1]).map(|n| n.kind) else {
        return None;
    };
    let (elem, acc1, one, i1, cont) = (
        out0(m, ns[0]),
        out0(m, ns[1]),
        out0(m, ns[2]),
        out0(m, ns[3]),
        out0(m, ns[4]),
    );
    let ok = m.node_inputs(ns[1]) == Some(&[tacc, elem])
        && const_i64(m, idx, one) == Some(1)
        && prim_inputs(m, ns[3], PrimOp::Add) == Some(&[ti, one])
        && prim_inputs(m, ns[4], PrimOp::Lt) == Some(&[i1, l_len])
        && tb.results == [cont, i1, acc1];
    ok.then_some(comb_prim)
}

#[expect(
    clippy::too_many_arguments,
    reason = "replays canonical Gamma+Theta array fold over one half of an ArrayConcat"
)]
fn emit_gamma_theta_fold(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
    site: EmitSite,
    arr: ValueId,
    z_v: ValueId,
    comb_prim: PrimOp,
    arr_fact: &EdgeFact,
    res_fact: &EdgeFact,
) -> ValueId {
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let (_, len_v) = batch.emit_prim(module, site, PrimOp::ArrayLen, &[arr], int_f.clone());
    let (_, c0) = batch.emit_const(module, site, ConstVal::Int(Int::zero()), int_f.clone());
    let (_, cond) = batch.emit_prim(module, site, PrimOp::Lt, &[c0, len_v], bool_f.clone());
    let (br_empty, pe) = batch.create_region(
        module,
        RegionKind::GammaBranch,
        &[arr_fact.clone(), res_fact.clone()],
    );
    set_region_results(module, br_empty, vec![pe[1]]);
    let (br_loop, pl) = batch.create_region(
        module,
        RegionKind::GammaBranch,
        &[arr_fact.clone(), res_fact.clone()],
    );
    let s_loop = EmitSite::append(br_loop, site.span);
    let (_, l_len) = batch.emit_prim(module, s_loop, PrimOp::ArrayLen, &[pl[0]], int_f.clone());
    let (_, l_0) = batch.emit_const(module, s_loop, ConstVal::Int(Int::zero()), int_f.clone());
    let (tbody, tp) = batch.create_region(
        module,
        RegionKind::ThetaBody,
        &[int_f.clone(), res_fact.clone()],
    );
    let s_body = EmitSite::append(tbody, site.span);
    let (_, elem) = batch.emit_prim(
        module,
        s_body,
        PrimOp::ArrayGet,
        &[pl[0], tp[0]],
        res_fact.clone(),
    );
    let (_, acc1) = batch.emit_prim(module, s_body, comb_prim, &[tp[1], elem], res_fact.clone());
    let (_, c1) = batch.emit_const(module, s_body, ConstVal::Int(Int::one()), int_f.clone());
    let (_, i1) = batch.emit_prim(module, s_body, PrimOp::Add, &[tp[0], c1], int_f.clone());
    let (_, tcont) = batch.emit_prim(module, s_body, PrimOp::Lt, &[i1, l_len], bool_f);
    set_region_results(module, tbody, vec![tcont, i1, acc1]);
    let (_, th_outs) = batch.emit_node(
        module,
        s_loop,
        NodeKind::Theta { body: tbody },
        &[l_0, pl[1]],
        &[int_f, res_fact.clone()],
    );
    set_region_results(module, br_loop, vec![th_outs[1]]);
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.extend([br_empty, br_loop]);
    let branches = IdSpan::new(br_start, 2);
    batch
        .emit_node(
            module,
            site,
            NodeKind::Gamma { branches },
            &[cond, arr, z_v],
            std::slice::from_ref(res_fact),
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
