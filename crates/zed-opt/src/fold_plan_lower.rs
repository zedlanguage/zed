//! Active [`FoldPlan`] middle-end pass: validates/normalizes [`PrimOp::ParFold`]
//! nodes against [`Determinism`] contracts and upgrades eligible non-`@cryptosafe`
//! `Gamma`-guarded `Theta` array-reduction loops into [`PrimOp::ParFold`] (`R3-04`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_span::Span;
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::validate::validate_module;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType,
};

use crate::OptError;
use crate::fold_plan::{
    Determinism, FoldCarrier, FoldPlan, FoldPlanError, FoldPolicy, MonoidOp, PolicyRequest,
};
use crate::fold_plan_zir::{ExtractedFold, extract_fold_plans, prim_op_of};
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};

/// Summary of one [`apply_fold_plans`] pass over a [`ZirModule`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FoldPlanApplyReport {
    /// Existing [`PrimOp::ParFold`] nodes validated through [`FoldPlan::new`].
    pub validated_par_folds: usize,
    /// Existing [`PrimOp::ParFold`] nodes whose flag descriptors were canonicalized.
    pub normalized_par_folds: usize,
    /// Pure exact-monoid `Theta` array-reduction loops upgraded into [`PrimOp::ParFold`].
    pub rewritten_thetas: usize,
    /// Total fold plans accounted for (`validated_par_folds + extracted_theta_plans`).
    pub total_plans: usize,
    /// `true` when the module was rewritten and compacted.
    pub changed: bool,
}

const OP_MAP: [(u8, MonoidOp); 11] = [
    (pf::op::ADD, MonoidOp::Add),
    (pf::op::MUL, MonoidOp::Mul),
    (pf::op::MIN, MonoidOp::Min),
    (pf::op::MAX, MonoidOp::Max),
    (pf::op::AND, MonoidOp::And),
    (pf::op::OR, MonoidOp::Or),
    (pf::op::BIT_AND, MonoidOp::BitAnd),
    (pf::op::BIT_OR, MonoidOp::BitOr),
    (pf::op::BIT_XOR, MonoidOp::BitXor),
    (pf::op::PAR_AND, MonoidOp::And),
    (pf::op::PAR_OR, MonoidOp::Or),
];

/// Validates every [`PrimOp::ParFold`] node in `module` against `determinism`,
/// canonicalizes its flags from [`FoldPlan`], and upgrades eligible non-`@cryptosafe`
/// `Gamma`-guarded exact-monoid `Theta` array-reduction loops into [`PrimOp::ParFold`].
pub fn apply_fold_plans(
    module: &mut ZirModule,
    determinism: Determinism,
) -> Result<FoldPlanApplyReport, OptError> {
    validate_module(module)?;
    let extracted = extract_fold_plans(module, determinism)?;
    let idx = ModuleIndex::build(module);
    let crypto_roots: Vec<RegionId> = module
        .cryptosafe_funcs
        .iter()
        .filter_map(|&fid| module.funcs.get(fid).map(|f| f.body))
        .collect();
    let mut batch = RewriteBatch::new(module, usize::MAX);
    let mut report = FoldPlanApplyReport::default();

    let par_nodes: Vec<NodeId> = module
        .nodes
        .iter_enumerated()
        .filter_map(|(nid, n)| matches!(n.kind, NodeKind::Prim(PrimOp::ParFold)).then_some(nid))
        .collect();
    for nid in par_nodes {
        validate_and_normalize_par_fold(module, &idx, &mut batch, nid, determinism, &mut report)?;
    }
    for ef in &extracted {
        if try_rewrite_theta_to_par_fold(module, &idx, &crypto_roots, &mut batch, ef) {
            report.rewritten_thetas += 1;
        }
    }

    report.total_plans = report.validated_par_folds + extracted.len();
    report.changed = report.normalized_par_folds > 0 || report.rewritten_thetas > 0;
    if report.changed {
        let compacted = compact_module(module, &mut batch)?;
        validate_module(&compacted)?;
        *module = compacted;
    }
    Ok(report)
}

fn bad_par_fold(reason: &'static str) -> OptError {
    FoldPlanError::PolicyRejected {
        policy: FoldPolicy::CanonicalTree,
        op: MonoidOp::Add,
        carrier: FoldCarrier::Int,
        reason,
    }
    .into()
}

fn emit_par_fold_node(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    site: (RegionId, NodeId, Span),
    coll: ValueId,
    flags: ParFoldFlags,
    out_fact: EdgeFact,
) -> ValueId {
    let (region, anchor, span) = site;
    let cid = module.consts.push(ConstVal::Int(Int::from(flags.encode())));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, f_out) = batch.emit_node(
        module,
        region,
        Some(anchor),
        NodeKind::Const(cid),
        &[],
        &[int_f],
        span,
    );
    batch
        .emit_node(
            module,
            region,
            Some(anchor),
            NodeKind::Prim(PrimOp::ParFold),
            &[coll, f_out[0]],
            &[out_fact],
            span,
        )
        .1[0]
}

fn validate_and_normalize_par_fold(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    nid: NodeId,
    determinism: Determinism,
    report: &mut FoldPlanApplyReport,
) -> Result<(), OptError> {
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    let (coll, flags_vid, out_vid) = (inputs[0], inputs[1], outputs[0]);
    let flags = const_i64(module, idx, flags_vid)
        .and_then(ParFoldFlags::decode)
        .ok_or_else(|| bad_par_fold("ParFold flags operand must be a valid ParFoldFlags const"))?;
    let Some(op) = OP_MAP
        .iter()
        .find_map(|&(code, m)| (code == flags.op).then_some(m))
    else {
        return Err(bad_par_fold("ParFold combiner opcode out of range"));
    };
    let carrier = match flags.carrier {
        pf::carrier::INT => Some(FoldCarrier::Int),
        pf::carrier::F64 => Some(FoldCarrier::F64),
        pf::carrier::BOOL => Some(FoldCarrier::Bool),
        _ => infer_par_fold_carrier(module, coll, out_vid),
    }
    .unwrap_or(match (flags.policy, op) {
        (pf::policy::COMPENSATED_F64 | pf::policy::EXACT_F64, _) => FoldCarrier::F64,
        (_, MonoidOp::And | MonoidOp::Or) => FoldCarrier::Bool,
        _ => FoldCarrier::Int,
    });
    let req = PolicyRequest::Explicit(match flags.policy {
        pf::policy::COMPENSATED_F64 => FoldPolicy::CompensatedFloat,
        pf::policy::EXACT_F64 => FoldPolicy::ExactAccumulator,
        _ => FoldPolicy::CanonicalTree,
    });
    let plan = FoldPlan::new(op, carrier, req, determinism)?;
    report.validated_par_folds += 1;

    let canonical = ParFoldFlags {
        op: flags.op,
        policy: match plan.policy {
            FoldPolicy::CompensatedFloat => pf::policy::COMPENSATED_F64,
            FoldPolicy::ExactAccumulator => pf::policy::EXACT_F64,
            _ => pf::policy::CANONICAL_TREE,
        },
        carrier: match plan.spec.carrier {
            FoldCarrier::Int => pf::carrier::INT,
            FoldCarrier::F64 => pf::carrier::F64,
            FoldCarrier::Bool => pf::carrier::BOOL,
            _ => pf::carrier::AUTO,
        },
        empty_returns_atom: flags.empty_returns_atom,
    };
    if canonical != flags
        && let Some(region) = module.nodes.get(nid).map(|n| n.region)
    {
        let span = module.node_span(nid).unwrap_or_else(Span::synthetic);
        let fact = fact_or_unknown(module, out_vid);
        let new_out = emit_par_fold_node(module, batch, (region, nid, span), coll, canonical, fact);
        batch.substitute(out_vid, new_out);
        batch.mark_dead(nid);
        report.normalized_par_folds += 1;
    }
    Ok(())
}

fn try_rewrite_theta_to_par_fold(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    crypto_roots: &[RegionId],
    batch: &mut RewriteBatch,
    ef: &ExtractedFold,
) -> bool {
    if !matches!(
        ef.plan.policy,
        FoldPolicy::CanonicalTree | FoldPolicy::UnorderedAssociative
    ) {
        return false;
    }
    let Some(flag_op) = OP_MAP.iter().find_map(|&(code, m)| {
        (m == ef.plan.spec.op && !matches!(m, MonoidOp::Min | MonoidOp::Max)).then_some(code)
    }) else {
        return false;
    };
    let flag_carrier = match ef.plan.spec.carrier {
        FoldCarrier::Int => pf::carrier::INT,
        FoldCarrier::Bool => pf::carrier::BOOL,
        _ => return false,
    };
    let comb_prim = if ef.plan.init_is_identity {
        None
    } else {
        let Some(p) = prim_op_of(ef.plan.spec.op, ef.plan.spec.carrier) else {
            return false;
        };
        Some(p)
    };
    let Some((theta_region, arr, len_val, acc_out)) = match_array_reduce_theta(module, idx, ef)
    else {
        return false;
    };
    if region_in_cryptosafe_func(idx, crypto_roots, theta_region)
        || !theta_region_guards_non_empty(module, idx, theta_region, len_val)
    {
        return false;
    }
    let flags = ParFoldFlags {
        op: flag_op,
        policy: pf::policy::CANONICAL_TREE,
        carrier: flag_carrier,
        empty_returns_atom: false,
    };
    let span = module.node_span(ef.theta).unwrap_or_else(Span::synthetic);
    let acc_fact = fact_or_unknown(module, acc_out);
    let site = (theta_region, ef.theta, span);
    let red_val = emit_par_fold_node(module, batch, site, arr, flags, acc_fact.clone());
    let final_val = match comb_prim {
        None => red_val,
        Some(prim) => {
            batch
                .emit_node(
                    module,
                    theta_region,
                    Some(ef.theta),
                    NodeKind::Prim(prim),
                    &[ef.init, red_val],
                    &[acc_fact],
                    span,
                )
                .1[0]
        }
    };
    batch.substitute(acc_out, final_val);
    batch.mark_dead(ef.theta);
    true
}

fn region_in_cryptosafe_func(
    idx: &ModuleIndex,
    crypto_roots: &[RegionId],
    mut rid: RegionId,
) -> bool {
    if crypto_roots.is_empty() {
        return false;
    }
    while let Some(parent) = idx.region_parent.get(rid.index()).copied().flatten() {
        rid = parent;
    }
    crypto_roots.contains(&rid)
}

fn match_array_reduce_theta(
    module: &ZirModule,
    idx: &ModuleIndex,
    ef: &ExtractedFold,
) -> Option<(RegionId, ValueId, ValueId, ValueId)> {
    let theta_node = module.nodes.get(ef.theta)?;
    let NodeKind::Theta { body } = theta_node.kind else {
        return None;
    };
    let (t_in, t_out) = (
        module.node_inputs(ef.theta).unwrap_or(&[]),
        module.node_outputs(ef.theta).unwrap_or(&[]),
    );
    let breg = module.regions.get(body)?;
    if t_in.len() != 2
        || t_out.len() != 2
        || ef.slot > 1
        || breg.params.len() != 2
        || breg.results.len() != 3
    {
        return None;
    }
    let (acc_slot, idx_slot) = (ef.slot as usize, 1 - ef.slot as usize);
    if idx.use_counts.get(t_out[idx_slot].index()).copied() != Some(0)
        || const_i64(module, idx, t_in[idx_slot]) != Some(0)
    {
        return None;
    }
    let (idx_param, acc_param, next_idx) = (
        breg.params[idx_slot],
        breg.params[acc_slot],
        breg.results[1 + idx_slot],
    );
    let inc_ok = idx
        .producer(next_idx)
        .and_then(|nid| module.nodes.get(nid).map(|n| (nid, n)))
        .is_some_and(|(nid, n)| {
            n.region == body
                && n.kind == NodeKind::Prim(PrimOp::Add)
                && matches!(
                    module.node_inputs(nid),
                    Some([a, b])
                        if (*a == idx_param && const_i64(module, idx, *b) == Some(1))
                            || (*b == idx_param && const_i64(module, idx, *a) == Some(1))
                )
        });
    if !inc_ok {
        return None;
    }
    let elem = match module.node_inputs(ef.update)? {
        [a, b] if *a == acc_param => *b,
        [a, b] if *b == acc_param => *a,
        _ => return None,
    };
    let elem_nid = idx.producer(elem)?;
    let elem_node = module.nodes.get(elem_nid)?;
    let [arr, get_idx] = module.node_inputs(elem_nid).unwrap_or(&[]) else {
        return None;
    };
    let arr_ok = matches!(
        (module.edge_fact(*arr).map(|f| &f.ty), ef.plan.spec.carrier),
        (Some(ZirType::Array(e)), FoldCarrier::Int) if matches!(e.as_ref(), ZirType::Int)
    ) || matches!(
        (module.edge_fact(*arr).map(|f| &f.ty), ef.plan.spec.carrier),
        (Some(ZirType::Array(e)), FoldCarrier::Bool) if matches!(e.as_ref(), ZirType::Bool)
    );
    if elem_node.region != body
        || elem_node.kind != NodeKind::Prim(PrimOp::ArrayGet)
        || *get_idx != idx_param
        || value_defined_in_region(module, *arr, body)
        || !arr_ok
    {
        return None;
    }
    let len_val = match_lt_array_len(module, idx, body, breg.results[0], next_idx, *arr)?;
    Some((theta_node.region, *arr, len_val, t_out[acc_slot]))
}

fn match_lt_array_len(
    module: &ZirModule,
    idx: &ModuleIndex,
    body: RegionId,
    cont: ValueId,
    next_idx: ValueId,
    arr: ValueId,
) -> Option<ValueId> {
    let cont_nid = idx.producer(cont)?;
    let [lt_a, lt_b] = module.node_inputs(cont_nid).unwrap_or(&[]) else {
        return None;
    };
    let is_lt = module.nodes.get(cont_nid)?.kind == NodeKind::Prim(PrimOp::Lt);
    if !is_lt || *lt_a != next_idx || value_defined_in_region(module, *lt_b, body) {
        return None;
    }
    let len_nid = idx.producer(*lt_b)?;
    let is_len = module.nodes.get(len_nid)?.kind == NodeKind::Prim(PrimOp::ArrayLen);
    (is_len && module.node_inputs(len_nid).unwrap_or(&[]) == [arr]).then_some(*lt_b)
}

fn theta_region_guards_non_empty(
    module: &ZirModule,
    idx: &ModuleIndex,
    theta_region: RegionId,
    len_val: ValueId,
) -> bool {
    let parent_id = idx
        .region_parent
        .get(theta_region.index())
        .copied()
        .flatten();
    let Some(parent) = parent_id.and_then(|rid| module.regions.get(rid)) else {
        return false;
    };
    let is_zero = |v: ValueId| const_i64(module, idx, v) == Some(0);
    let eq_zero = |a, b| (a == len_val && is_zero(b)) || (b == len_val && is_zero(a));
    parent.nodes.iter().any(|&nid| {
        let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) else {
            return false;
        };
        let brs = module.gamma_branches(branches).unwrap_or(&[]);
        let pnid = module
            .node_inputs(nid)
            .and_then(|s| s.first())
            .and_then(|&p| idx.producer(p));
        let Some((pnid, pnode)) = pnid.and_then(|id| Some((id, module.nodes.get(id)?))) else {
            return false;
        };
        if brs.len() != 2 {
            return false;
        }
        let pin = module.node_inputs(pnid).unwrap_or(&[]);
        let ne_true = match (pnode.kind, pin) {
            (NodeKind::Prim(PrimOp::Lt), [a, b]) => *b == len_val && is_zero(*a),
            (NodeKind::Prim(PrimOp::Gt), [a, b]) => *a == len_val && is_zero(*b),
            (NodeKind::Prim(PrimOp::Ne), [a, b]) => eq_zero(*a, *b),
            _ => false,
        };
        let eq_true = matches!(
            (pnode.kind, pin),
            (NodeKind::Prim(PrimOp::Eq), [a, b]) if eq_zero(*a, *b)
        );
        (ne_true && brs[1] == theta_region) || (eq_true && brs[0] == theta_region)
    })
}

fn value_defined_in_region(module: &ZirModule, vid: ValueId, region: RegionId) -> bool {
    match module.values.get(vid).map(|v| v.origin) {
        Some(ValueOrigin::RegionParam { region: r, .. }) => r == region,
        Some(ValueOrigin::NodeOutput { node, .. }) => {
            module.nodes.get(node).is_some_and(|n| n.region == region)
        }
        None => false,
    }
}

fn const_i64(module: &ZirModule, idx: &ModuleIndex, vid: ValueId) -> Option<i64> {
    if let ConstVal::Int(n) = idx.const_of(module, vid)? {
        n.to_i64()
    } else {
        None
    }
}

fn infer_par_fold_carrier(module: &ZirModule, coll: ValueId, out: ValueId) -> Option<FoldCarrier> {
    let elem = match module.edge_fact(coll).map(|f| &f.ty) {
        Some(ZirType::Array(e) | ZirType::Set(e) | ZirType::Range(e)) => Some(e.as_ref()),
        Some(ZirType::Map(_, v)) => Some(v.as_ref()),
        _ => None,
    };
    if let Some(c) = elem.and_then(zir_scalar_carrier) {
        return Some(c);
    }
    match &module.edge_fact(out)?.ty {
        ZirType::Union(ms) => {
            let mut found = None;
            for m in ms.iter().filter(|m| !matches!(m, ZirType::Atom(_))) {
                let c = zir_scalar_carrier(m)?;
                if found.is_some_and(|p| p != c) {
                    return None;
                }
                found = Some(c);
            }
            found
        }
        other => zir_scalar_carrier(other),
    }
}

const fn zir_scalar_carrier(ty: &ZirType) -> Option<FoldCarrier> {
    match ty {
        ZirType::Int => Some(FoldCarrier::Int),
        ZirType::F64 => Some(FoldCarrier::F64),
        ZirType::Bool => Some(FoldCarrier::Bool),
        _ => None,
    }
}

fn fact_or_unknown(module: &ZirModule, vid: ValueId) -> EdgeFact {
    module
        .edge_fact(vid)
        .cloned()
        .unwrap_or_else(|| EdgeFact::typed(ZirType::Unknown))
}

#[cfg(test)]
#[path = "fold_plan_lower_cov_tests.rs"]
mod cov_tests;
