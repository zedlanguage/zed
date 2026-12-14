//! Shared purity, trap, invariance, and accumulator helpers for [`super`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::laws::clone::set_region_results;
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::LoopEmit;
use super::signs::{
    const_int_i64, int_interval_fact, is_float_carrier, is_int_or_atom_carrier,
    is_unit_increment_of, peel_load_param,
};

pub(super) fn push_owned_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    out: &mut Vec<RegionId>,
) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            out.extend(
                module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.handler),
            );
            out.extend(default_arm);
        }
        _ => {}
    }
}

pub(super) fn region_subtree_is_pure(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![root];
    let bad_edge = |v: ValueId| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity != Purity::Pure || matches!(f.ty, ZirType::State(_)))
    };
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        if reg.params.iter().copied().any(bad_edge) {
            return false;
        }
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                return false;
            };
            let impure_kind = matches!(
                node.kind,
                NodeKind::PortCall { .. } | NodeKind::Apply { .. } | NodeKind::Lambda { .. }
            );
            if impure_kind
                || module
                    .node_outputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .copied()
                    .any(bad_edge)
            {
                return false;
            }
            push_owned_child_regions(module, node.kind, &mut stack);
        }
    }
    true
}

fn type_has_atom(ty: &ZirType) -> bool {
    match ty {
        ZirType::Atom(_) => true,
        ZirType::Union(arms) => arms.iter().any(|a| matches!(a, ZirType::Atom(_))),
        _ => false,
    }
}

pub(super) fn region_subtree_may_trap(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    if matches!(
                        node.kind,
                        NodeKind::Prim(
                            PrimOp::Div
                                | PrimOp::Mod
                                | PrimOp::Pow
                                | PrimOp::ArrayGet
                                | PrimOp::ArraySet
                                | PrimOp::ArraySlice
                                | PrimOp::MapGet
                        )
                    ) {
                        return true;
                    }
                    let outs = module.node_outputs(nid).unwrap_or(&[]);
                    if outs
                        .iter()
                        .any(|&ov| module.edge_fact(ov).is_some_and(|f| type_has_atom(&f.ty)))
                    {
                        return true;
                    }
                    push_owned_child_regions(module, node.kind, &mut stack);
                }
            }
        }
    }
    false
}

pub(super) fn collect_subtree_regions(module: &ZirModule, root: RegionId) -> FastHashSet<RegionId> {
    let (mut set, mut stack) = (FastHashSet::default(), vec![root]);
    while let Some(rid) = stack.pop() {
        if set.insert(rid)
            && let Some(reg) = module.regions.get(rid)
        {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    push_owned_child_regions(module, node.kind, &mut stack);
                }
            }
        }
    }
    set
}

pub(super) fn collect_external_values(module: &ZirModule, root: RegionId) -> Vec<ValueId> {
    let sub = collect_subtree_regions(module, root);
    let (mut seen, mut out) = (FastHashSet::default(), Vec::new());
    for &rid in &sub {
        for reg in module.regions.get(rid).as_slice() {
            let vals = reg
                .nodes
                .iter()
                .flat_map(|&n| module.node_inputs(n).unwrap_or(&[]).iter().copied())
                .chain(reg.results.iter().copied());
            for v in vals {
                if module
                    .values
                    .get(v)
                    .is_some_and(|d| !sub.contains(&d.region))
                    && seen.insert(v)
                {
                    out.push(v);
                }
            }
        }
    }
    out
}

pub(super) fn sole_used_slot(idx: &ModuleIndex, outs: &[ValueId]) -> Option<usize> {
    if outs.len() == 1 {
        return Some(0);
    }
    let mut found = None;
    for (s, &ov) in outs.iter().enumerate() {
        if idx.use_counts.get(ov.index()).copied().unwrap_or(0) > 0 && found.replace(s).is_some() {
            return None;
        }
    }
    found
}

const fn is_pure_hoist_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::Add
            | P::Sub
            | P::Mul
            | P::Neg
            | P::Abs
            | P::Eq
            | P::Ne
            | P::Lt
            | P::Le
            | P::Gt
            | P::Ge
            | P::And
            | P::Or
            | P::Not
            | P::Xor
            | P::BitAnd
            | P::BitOr
            | P::BitXor
            | P::BitNot
            | P::Shl
            | P::Shr
            | P::ArrayLen
            | P::BytesLen
            | P::StrLen
            | P::StrByteLen
            | P::MapLen
            | P::SetLen
            | P::RangeLen
    )
}

pub(super) struct MatScope<'a> {
    pub(super) ctx: (RegionId, NodeId, RegionId),
    pub(super) site_region: RegionId,
    pub(super) subtree: &'a FastHashSet<RegionId>,
    pub(super) fwd_map: &'a FastHashMap<ValueId, ValueId>,
    pub(super) map: &'a FastHashMap<ValueId, ValueId>,
}

fn peel_site(module: &ZirModule, fwd_map: &FastHashMap<ValueId, ValueId>, v: ValueId) -> ValueId {
    let pv = peel_load_param(module, v);
    fwd_map
        .get(&pv)
        .map_or(pv, |&fv| peel_load_param(module, fv))
}

pub(super) fn can_materialize_outer(module: &ZirModule, sc: &MatScope<'_>, root: ValueId) -> bool {
    let (mut stack, mut seen) = (vec![root], FastHashSet::default());
    while let Some(v) = stack.pop() {
        let pv = peel_site(module, sc.fwd_map, v);
        if !seen.insert(pv) || sc.map.contains_key(&pv) {
            continue;
        }
        let Some(def) = module.values.get(pv) else {
            return false;
        };
        if !sc.subtree.contains(&def.region) {
            continue;
        }
        if def.region != sc.ctx.2 && def.region != sc.site_region {
            return false;
        }
        let ValueOrigin::NodeOutput { node, index: 0 } = def.origin else {
            return false;
        };
        if module.edge_fact(pv).is_some_and(|f| type_has_atom(&f.ty)) {
            return false;
        }
        match module.nodes.get(node).map(|n| n.kind) {
            Some(NodeKind::Const(_)) => {}
            Some(NodeKind::Prim(op)) if is_pure_hoist_prim(op) => {
                stack.extend_from_slice(module.node_inputs(node).unwrap_or(&[]));
            }
            _ => return false,
        }
    }
    true
}

pub(super) fn materialize_outer_val(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    sc: &MatScope<'_>,
    memo: &mut FastHashMap<ValueId, ValueId>,
    vid: ValueId,
) -> ValueId {
    let pv = peel_site(module, sc.fwd_map, vid);
    if let Some(&v) = memo.get(&pv).or_else(|| sc.map.get(&pv)) {
        return v;
    }
    let Some(node) = module.values.get(pv).and_then(|def| {
        let ok = sc.subtree.contains(&def.region)
            && (def.region == sc.ctx.2 || def.region == sc.site_region);
        match (ok, def.origin) {
            (true, ValueOrigin::NodeOutput { node, .. }) => Some(node),
            _ => None,
        }
    }) else {
        return pv;
    };
    let sp = module.node_span(node).unwrap_or_else(Span::synthetic);
    let fact = module.edge_fact(pv).cloned().unwrap_or_default();
    let (pr, anc) = (sc.ctx.0, Some(sc.ctx.1));
    let out = match module.nodes.get(node).map(|n| n.kind) {
        Some(NodeKind::Const(cid)) => {
            let cv = module.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
            batch.emit_const(module, pr, anc, cv, fact, sp).1
        }
        Some(NodeKind::Prim(op)) => {
            let ins: Vec<ValueId> = module
                .node_inputs(node)
                .unwrap_or(&[])
                .to_vec()
                .into_iter()
                .map(|iv| materialize_outer_val(module, batch, sc, memo, iv))
                .collect();
            batch.emit_prim(module, pr, anc, op, &ins, fact, sp).1
        }
        _ => pv,
    };
    memo.insert(pv, out);
    out
}

pub(super) fn emit_zero_const(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    (rid, anc): (RegionId, Option<NodeId>),
    ty: &ZirType,
    sp: Span,
) -> ValueId {
    let is_f64 = matches!(ty, ZirType::F64)
        || matches!(ty, ZirType::Union(a) if a.iter().any(|x| matches!(x, ZirType::F64)));
    let is_f32 = matches!(ty, ZirType::F32)
        || matches!(ty, ZirType::Union(a) if a.iter().any(|x| matches!(x, ZirType::F32)));
    let (cv, f) = if is_f64 {
        (
            ConstVal::F64(CanonF64::new(0.0)),
            EdgeFact::typed(ZirType::F64),
        )
    } else if is_f32 {
        (
            ConstVal::F32(CanonF32::new(0.0)),
            EdgeFact::typed(ZirType::F32),
        )
    } else {
        (ConstVal::Int(Int::from(0)), int_interval_fact(0, Some(0)))
    };
    batch.emit_const(module, rid, anc, cv, f, sp).1
}

pub(super) fn is_additive_acc(
    module: &ZirModule,
    body_rid: RegionId,
    acc_p: ValueId,
    acc_next: ValueId,
) -> bool {
    let Some(ValueOrigin::NodeOutput { node: add_nid, .. }) =
        module.values.get(acc_next).map(|d| d.origin)
    else {
        return false;
    };
    if module.nodes.get(add_nid).map(|n| (n.region, n.kind))
        != Some((body_rid, NodeKind::Prim(PrimOp::Add)))
    {
        return false;
    }
    let Some(&[a, b]) = module.node_inputs(add_nid) else {
        return false;
    };
    if (peel_load_param(module, a) == acc_p) == (peel_load_param(module, b) == acc_p) {
        return false;
    }
    let (mut uses, mut stack) = (0usize, vec![body_rid]);
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    if !matches!(node.kind, NodeKind::Return | NodeKind::LoadParam { .. }) {
                        uses += module
                            .node_inputs(nid)
                            .unwrap_or(&[])
                            .iter()
                            .filter(|&&v| peel_load_param(module, v) == acc_p)
                            .count();
                    }
                    push_owned_child_regions(module, node.kind, &mut stack);
                }
            }
        }
    }
    uses == 1
}

pub(super) fn is_wrap_rem_slot(
    module: &ZirModule,
    body_rid: RegionId,
    rem_p: ValueId,
    rem_next: ValueId,
) -> bool {
    let Some(ValueOrigin::NodeOutput { node: g_nid, .. }) =
        module.values.get(rem_next).map(|d| d.origin)
    else {
        return false;
    };
    let Some(NodeKind::Gamma { branches }) = module
        .nodes
        .get(g_nid)
        .filter(|n| n.region == body_rid)
        .map(|n| n.kind)
    else {
        return false;
    };
    let (Some(&[br_k, br_z]), Some(&[sel, fwd_r])) =
        (module.gamma_branches(branches), module.node_inputs(g_nid))
    else {
        return false;
    };
    let keep_ok = module.regions.get(br_k).is_some_and(|r| {
        r.results
            .first()
            .zip(r.params.first())
            .is_some_and(|(&x, &p)| peel_load_param(module, x) == p)
    });
    let zero_ok = module
        .regions
        .get(br_z)
        .and_then(|r| r.results.first().copied())
        .is_some_and(|x| const_int_i64(module, x) == Some(0));
    let eq_ok = matches!(
        module.values.get(sel).and_then(|d| match d.origin {
            ValueOrigin::NodeOutput { node, .. } => module.nodes.get(node),
            ValueOrigin::RegionParam { .. } => None,
        }),
        Some(n) if n.kind == NodeKind::Prim(PrimOp::Eq)
    );
    is_unit_increment_of(module, body_rid, rem_p, fwd_r) && keep_ok && zero_ok && eq_ok
}

pub(super) fn check_inner_reduction(
    module: &ZirModule,
    inner_body: RegionId,
    acc_slot: usize,
    approx_float: bool,
) -> Option<()> {
    let breg = module.regions.get(inner_body)?;
    let (acc_p, acc_next) = (
        *breg.params.get(acc_slot)?,
        *breg.results.get(1 + acc_slot)?,
    );
    let acc_ty = &module.edge_fact(acc_p)?.ty;
    let carrier_ok = is_int_or_atom_carrier(acc_ty) || (approx_float && is_float_carrier(acc_ty));
    if !carrier_ok
        || !region_subtree_is_pure(module, inner_body)
        || !is_additive_acc(module, inner_body, acc_p, acc_next)
    {
        return None;
    }
    let other_uses = breg
        .results
        .iter()
        .enumerate()
        .any(|(i, &rv)| i != 1 + acc_slot && peel_load_param(module, rv) == acc_p);
    (!other_uses).then_some(())
}

pub(super) type GuardedHoistSpec<'a> = (
    RegionId,
    usize,
    &'a mut [ValueId],
    &'a [EdgeFact],
    &'a EdgeFact,
);

pub(super) fn emit_guarded_hoisted_theta(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    init_sc: &MatScope<'_>,
    (gsel, run_t): (ValueId, bool),
    (hb, acc_slot, m_ins, t_ofacts, sum_f): GuardedHoistSpec<'_>,
) -> ValueId {
    let (parent_rid, outer_nid, _) = init_sc.ctx;
    let sp = module.node_span(outer_nid).unwrap_or_else(Span::synthetic);
    let mut im = FastHashMap::default();
    let p0 = materialize_outer_val(module, batch, init_sc, &mut im, gsel);
    let (br_skip, _) = batch.create_region(module, zed_zir::RegionKind::GammaBranch, &[]);
    let z_skip = emit_zero_const(module, batch, (br_skip, None), &sum_f.ty, sp);
    set_region_results(module, br_skip, vec![z_skip]);
    let (br_run, _) = batch.create_region(module, zed_zir::RegionKind::GammaBranch, &[]);
    m_ins[acc_slot] = emit_zero_const(module, batch, (br_run, None), &sum_f.ty, sp);
    let ho = LoopEmit::new(module, batch, sp).theta(br_run, None, hb, m_ins, t_ofacts);
    set_region_results(module, br_run, vec![ho[acc_slot]]);
    let brs = if run_t {
        (br_skip, br_run)
    } else {
        (br_run, br_skip)
    };
    let sf = std::slice::from_ref(sum_f);
    LoopEmit::new(module, batch, sp).gamma2(parent_rid, Some(outer_nid), brs, &[p0], sf)[0]
}
