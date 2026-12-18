//! `Gamma` branch-predicate `EdgeFact` domain refinement (`Wave O8`, `O(V + E)`).
//!
//! When a pure [`NodeKind::Gamma`] branches on a comparison (`x == k`, `x != k`,
//! `x < k`, `x <= k`, `x > k`, `x >= k`, `x < y`, `a && b`, `a || b`, `!c`),
//! this pass narrows [`DomainSummary`] (`IntInterval`, exact singleton
//! [`Congruence`], `finite_set`, and `non_zero` tracking) on branch-local
//! parameters inside the true (`branch 1`) and false (`branch 0`) arms.
//!
//! Fails closed on `@cryptosafe` functions/regions and preserves
//! [`validate_module`] and α-invariant module digests.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, NodeId, NodeKind, PrimOp,
    Purity, RegionId, ValueId, ValueOrigin, ZirError, ZirModule, ZirType, validate_module,
};

use crate::wave_o8_util::{
    CmpOp, PredConstraint, alloc_value, compute_region_preorder_and_crypto, domain_singleton,
    push_value_pool, rewrite_uses_in_region_tree, value_i128_interval, value_used_in_region_tree,
};

/// Summary metrics returned by [`refine_gamma_predicates`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GammaRefineReport {
    /// Number of `Gamma` nodes inspected outside `@cryptosafe` regions.
    pub gammas_inspected: usize,
    /// Number of `Gamma` nodes skipped due to `@cryptosafe` constant-time rules.
    pub cryptosafe_skipped: usize,
    /// Number of branch-local value `EdgeFact`s tightened.
    pub facts_refined: usize,
    /// Number of exact singleton constants (`x == k`) proved inside arms.
    pub exact_consts_proved: usize,
    /// Number of non-zero refinements (`x != 0` / `lo >= 1` / `hi <= -1`) proved.
    pub non_zero_proved: usize,
    /// Number of newly forwarded `Gamma` parameters materialized to isolate arm facts.
    pub params_forwarded: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ValuePred {
    target: ValueId,
    constraint: PredConstraint,
}

struct ScalarTables<'a> {
    const_ints: &'a [Option<i128>],
    array_lens: &'a [Option<i128>],
}

/// Refines [`zed_zir::EdgeFact`] domains inside `NodeKind::Gamma` branch arms
/// in strictly iterative `O(V + E)` time, failing closed on `@cryptosafe` regions.
///
/// # Errors
/// Returns [`ZirError`] if the input module fails structural validation.
pub fn refine_gamma_predicates(module: &mut ZirModule) -> Result<GammaRefineReport, ZirError> {
    validate_module(module)?;
    let report = refine_gamma_predicates_validated(module);
    if report.facts_refined > 0 {
        validate_module(module)?;
    }
    Ok(report)
}

pub(crate) fn refine_gamma_predicates_validated(module: &mut ZirModule) -> GammaRefineReport {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let (mut const_ints, array_lens) = collect_scalar_facts(module, &preorder);
    let mut report = GammaRefineReport::default();

    for &rid in &preorder {
        let node_ids = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in node_ids {
            let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if in_crypto[rid.index()] {
                report.cryptosafe_skipped += 1;
            } else {
                refine_single_gamma(
                    module,
                    nid,
                    branches,
                    &mut const_ints,
                    &array_lens,
                    &mut report,
                );
            }
        }
    }
    report
}

fn collect_scalar_facts(
    module: &ZirModule,
    preorder: &[RegionId],
) -> (Vec<Option<i128>>, Vec<Option<i128>>) {
    let v_len = module.values.len();
    let mut const_ints = vec![None; v_len];
    let mut array_lens = vec![None; v_len];

    for (vid, _) in module.values.iter_enumerated() {
        if let Some(dom) = module.edge_fact(vid).and_then(|f| f.domain.as_ref()) {
            const_ints[vid.index()] = domain_singleton(dom);
        }
    }
    for &rid in preorder {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    let inputs = module.node_inputs(nid).unwrap_or(&[]);
                    for &out in module.node_outputs(nid).unwrap_or(&[]).first().as_slice() {
                        match node.kind {
                            NodeKind::Const(cid) => {
                                if let Some(ConstVal::Int(n)) = module.const_val(cid) {
                                    const_ints[out.index()] = n.to_i128();
                                }
                            }
                            NodeKind::Prim(PrimOp::ArrayMake) => {
                                array_lens[out.index()] = Some(inputs.len() as i128);
                            }
                            NodeKind::Prim(PrimOp::ArrayLen) if inputs.len() == 1 => {
                                if let Some(len) = array_lens[inputs[0].index()] {
                                    const_ints[out.index()] = Some(len);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    (const_ints, array_lens)
}

fn refine_single_gamma(
    module: &mut ZirModule,
    gamma_nid: NodeId,
    branches: IdSpan,
    const_ints: &mut Vec<Option<i128>>,
    array_lens: &[Option<i128>],
    report: &mut GammaRefineReport,
) {
    let br_ids = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    if br_ids.len() != 2 {
        return;
    }
    let inputs = module.node_inputs(gamma_nid).unwrap_or(&[]).to_vec();
    for &&sel in inputs.first().as_slice() {
        if module
            .edge_fact(sel)
            .is_some_and(|f| f.purity != Purity::Pure)
        {
            return;
        }
        report.gammas_inspected += 1;

        let mut true_preds = Vec::new();
        let mut false_preds = Vec::new();
        let tables = ScalarTables {
            const_ints,
            array_lens,
        };
        extract_branch_preds(module, sel, &tables, &mut true_preds, &mut false_preds);

        // Branch 1 = true arm, Branch 0 = false arm (matching `static_gamma_choice`).
        apply_arm_preds(
            module,
            gamma_nid,
            &br_ids,
            1,
            &true_preds,
            const_ints,
            report,
        );
        apply_arm_preds(
            module,
            gamma_nid,
            &br_ids,
            0,
            &false_preds,
            const_ints,
            report,
        );
    }
}

fn extract_branch_preds(
    module: &ZirModule,
    sel: ValueId,
    tables: &ScalarTables<'_>,
    true_out: &mut Vec<ValuePred>,
    false_out: &mut Vec<ValuePred>,
) {
    let mut work: Vec<(ValueId, bool, bool)> = vec![(sel, true, true), (sel, false, false)];
    let mut steps = 0usize;
    while let Some((val, pol, into_true)) = work.pop() {
        steps += 1;
        if steps > 64 {
            break;
        }
        let Some(ValueOrigin::NodeOutput { node: nid, .. }) =
            module.values.get(val).map(|d| d.origin)
        else {
            continue;
        };
        let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        match (op, ins, pol) {
            (PrimOp::Not, [c], _) => work.push((*c, !pol, into_true)),
            (PrimOp::And, [a, b], true) => {
                work.push((*b, true, into_true));
                work.push((*a, true, into_true));
            }
            (PrimOp::Or, [a, b], false) => {
                work.push((*b, false, into_true));
                work.push((*a, false, into_true));
            }
            (op, [a, b], _) if CmpOp::from_prim(op).is_some() => {
                let dst = if into_true {
                    &mut *true_out
                } else {
                    &mut *false_out
                };
                if let Some(cmp) = CmpOp::from_prim(op) {
                    extract_cmp_preds(module, cmp, (*a, *b), pol, tables, dst);
                }
            }
            _ => {}
        }
    }
}

fn extract_cmp_preds(
    module: &ZirModule,
    cmp: CmpOp,
    pair: (ValueId, ValueId),
    polarity: bool,
    tables: &ScalarTables<'_>,
    out: &mut Vec<ValuePred>,
) {
    let (lhs, rhs) = pair;
    let eff = if polarity { cmp } else { cmp.negate() };
    let l_const = tables.const_ints.get(lhs.index()).copied().flatten();
    let r_const = tables.const_ints.get(rhs.index()).copied().flatten();
    if let Some(k) = r_const
        && is_pure_int(module, lhs)
    {
        if let Some(c) = eff.to_const_constraint(k) {
            out.push(ValuePred {
                target: lhs,
                constraint: c,
            });
        }
        return;
    }
    if let Some(k) = l_const
        && is_pure_int(module, rhs)
    {
        if let Some(c) = eff.flip().to_const_constraint(k) {
            out.push(ValuePred {
                target: rhs,
                constraint: c,
            });
        }
        return;
    }
    let l_iv = value_i128_interval(module, lhs, tables.array_lens);
    let r_iv = value_i128_interval(module, rhs, tables.array_lens);
    if is_pure_int(module, lhs)
        && let Some((rlo, rhi)) = r_iv
    {
        push_rel_constraint(eff, lhs, rlo, rhi, out);
    }
    if is_pure_int(module, rhs)
        && let Some((llo, lhi)) = l_iv
    {
        push_rel_constraint(eff.flip(), rhs, llo, lhi, out);
    }
}

fn push_rel_constraint(
    op: CmpOp,
    target: ValueId,
    other_lo: Option<i128>,
    other_hi: Option<i128>,
    out: &mut Vec<ValuePred>,
) {
    let c = match op {
        CmpOp::Lt => other_hi
            .and_then(|v| v.checked_sub(1))
            .map(PredConstraint::Le),
        CmpOp::Le => other_hi.map(PredConstraint::Le),
        CmpOp::Gt => other_lo
            .and_then(|v| v.checked_add(1))
            .map(PredConstraint::Ge),
        CmpOp::Ge => other_lo.map(PredConstraint::Ge),
        CmpOp::Eq | CmpOp::Ne => None,
    };
    if let Some(constraint) = c {
        out.push(ValuePred { target, constraint });
    }
}

fn apply_arm_preds(
    module: &mut ZirModule,
    gamma_nid: NodeId,
    br_ids: &[RegionId],
    arm_idx: usize,
    preds: &[ValuePred],
    const_ints: &mut Vec<Option<i128>>,
    report: &mut GammaRefineReport,
) {
    if preds.is_empty() {
        return;
    }
    let mut grouped: FastHashMap<ValueId, Vec<PredConstraint>> = FastHashMap::default();
    let mut order: Vec<ValueId> = Vec::new();
    for &vp in preds {
        let entry = grouped.entry(vp.target).or_insert_with(|| {
            order.push(vp.target);
            Vec::new()
        });
        entry.push(vp.constraint);
    }
    let arm_rid = br_ids[arm_idx];
    for orig_v in order {
        let cs = &grouped[&orig_v];
        for base_fact in module.edge_fact(orig_v).cloned().as_slice() {
            let Some((refined_dom, is_exact, is_nz)) = refine_domain(base_fact.domain.as_ref(), cs)
            else {
                continue;
            };
            let Some(arm_val) = ensure_arm_param(
                module, gamma_nid, br_ids, arm_idx, orig_v, base_fact, report,
            ) else {
                continue;
            };
            if is_exact && let Some(k) = domain_singleton(&refined_dom) {
                const_ints.resize(const_ints.len().max(arm_val.index() + 1), None);
                const_ints[arm_val.index()] = Some(k);
            }
            for fact in module.edge_facts.get_mut(arm_val.index()).as_mut_slice() {
                fact.domain = Some(refined_dom.clone());
                report.facts_refined += 1;
                report.exact_consts_proved += usize::from(is_exact);
                report.non_zero_proved += usize::from(is_nz);
            }
            rewrite_uses_in_region_tree(module, arm_rid, orig_v, arm_val);
        }
    }
}

fn ensure_arm_param(
    module: &mut ZirModule,
    gamma_nid: NodeId,
    br_ids: &[RegionId],
    arm_idx: usize,
    orig_v: ValueId,
    base_fact: &EdgeFact,
    report: &mut GammaRefineReport,
) -> Option<ValueId> {
    let inputs = module.node_inputs(gamma_nid).unwrap_or(&[]).to_vec();
    if let Some(slot) = inputs.iter().skip(1).position(|&v| v == orig_v) {
        return module
            .regions
            .get(br_ids[arm_idx])
            .and_then(|r| r.params.get(slot).copied());
    }
    if !value_used_in_region_tree(module, br_ids[arm_idx], orig_v) {
        return None;
    }
    let new_slot = inputs.len() - 1;
    let mut new_inputs = inputs;
    new_inputs.push(orig_v);
    let new_span = push_value_pool(module, &new_inputs);
    for gnode in module.nodes.get_mut(gamma_nid).as_mut_slice() {
        gnode.inputs = new_span;
    }
    let mut arm_param = None;
    for (idx, &br_rid) in br_ids.iter().enumerate() {
        let origin = ValueOrigin::RegionParam {
            region: br_rid,
            index: new_slot as u32,
        };
        let pvid = alloc_value(module, br_rid, origin, base_fact.clone());
        for reg in module.regions.get_mut(br_rid).as_mut_slice() {
            reg.params.push(pvid);
        }
        if idx == arm_idx {
            arm_param = Some(pvid);
        }
    }
    report.params_forwarded += 1;
    arm_param
}

struct DomAcc {
    lo: Option<i128>,
    hi: Option<i128>,
    cong: Option<Congruence>,
    fset: Option<Vec<Int>>,
    nz: bool,
    empty: bool,
}

fn apply_pred_constraint(c: PredConstraint, a: &mut DomAcc) {
    match c {
        PredConstraint::Eq(k) => {
            a.lo = Some(a.lo.map_or(k, |cur| cur.max(k)));
            a.hi = Some(a.hi.map_or(k, |cur| cur.min(k)));
            a.cong = Congruence::new(Int::from(k), Int::zero());
            a.nz |= k != 0;
        }
        PredConstraint::Ge(k) => a.lo = Some(a.lo.map_or(k, |cur| cur.max(k))),
        PredConstraint::Le(k) => a.hi = Some(a.hi.map_or(k, |cur| cur.min(k))),
        PredConstraint::Ne(k) => {
            if a.lo == Some(k) {
                a.lo = k.checked_add(1);
                a.empty |= a.lo.is_none();
            }
            if a.hi == Some(k) {
                a.hi = k.checked_sub(1);
                a.empty |= a.hi.is_none();
            }
            if let Some(vals) = &mut a.fset {
                let target = Int::from(k);
                vals.retain(|v| v != &target);
            }
            a.nz |= k == 0;
        }
    }
}

fn refine_domain(
    existing: Option<&DomainSummary>,
    constraints: &[PredConstraint],
) -> Option<(DomainSummary, bool, bool)> {
    if existing.is_some_and(|d| d.is_bottom) {
        return None;
    }
    let iv = existing.and_then(|d| d.interval.as_ref());
    let mut a = DomAcc {
        lo: iv.and_then(|i| i.lo.as_ref()).and_then(Int::to_i128),
        hi: iv.and_then(|i| i.hi.as_ref()).and_then(Int::to_i128),
        cong: existing.and_then(|d| d.congruence.clone()),
        fset: existing.and_then(|d| d.finite_set.clone()),
        nz: false,
        empty: false,
    };
    for &c in constraints {
        apply_pred_constraint(c, &mut a);
    }
    if let Some(vals) = &mut a.fset {
        vals.retain(|v| {
            v.to_i128()
                .is_none_or(|n| a.lo.is_none_or(|l| n >= l) && a.hi.is_none_or(|h| n <= h))
        });
        a.empty |= vals.is_empty();
    }
    if a.empty || a.lo.zip(a.hi).is_some_and(|(l, h)| l > h) {
        return Some((DomainSummary::bottom(), false, false));
    }
    let is_exact = a.lo.is_some() && a.lo == a.hi;
    if is_exact && let Some(k) = a.lo {
        a.cong = Congruence::new(Int::from(k), Int::zero());
    }
    a.nz |= a.lo.is_some_and(|l| l > 0) || a.hi.is_some_and(|h| h < 0);
    let interval = (a.lo.is_some() || a.hi.is_some()).then(|| IntInterval {
        lo: a.lo.map(Int::from),
        hi: a.hi.map(Int::from),
    });
    let next = DomainSummary {
        interval,
        congruence: a.cong,
        finite_set: a.fset,
        is_bottom: false,
    };
    let unchanged = existing.is_some_and(|e| e == &next);
    let empty = next.interval.is_none() && next.congruence.is_none() && next.finite_set.is_none();
    (!unchanged && !empty).then_some((next, is_exact, a.nz))
}

fn is_pure_int(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| f.purity == Purity::Pure && f.ty == ZirType::Int)
}
