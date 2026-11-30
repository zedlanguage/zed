//! `ResidualZir` folding and parallel [`StageSideTable`] keeping `PreSpecZir`
//! α-invariant BLAKE3 hashes 100% invariant.

use zed_ds::DenseMap;
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_num::DEFAULT_POW_MAX_BITS;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleRcPlan, NodeKind,
    Purity, ValueId, ValueRepr, ZirModule, ZirType, alpha_hash_module, apply_alias_facts,
    plan_module_rc, validate_module, verify_rc_balance,
};

use crate::StageError;
use crate::eval_ops::eval_zir_prim_const;

/// Staging classification recorded per [`ValueId`] outside the canonical
/// `ZirModule` hash payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StageTag {
    /// Value folded to an exact compile-time constant.
    StaticConst(ConstVal),
    /// Value depends on runtime inputs and remains dynamic.
    Dynamic,
    /// Value belongs to a statically pruned branch region.
    Pruned,
}

/// Parallel staging side-table keyed by [`ValueId`].
pub type StageSideTable = DenseMap<ValueId, StageTag>;

/// Result of folding settled compile-time constants and singleton intervals into
/// a residual [`ZirModule`] without altering the original `PreSpecZir`.
#[derive(Clone, Debug)]
pub struct ResidualZir {
    /// α-invariant BLAKE3 hash of the unmodified `PreSpecZir`.
    pub pre_spec_hash: Digest,
    /// Residualized, validated, and RC-verified [`ZirModule`].
    pub residual_module: ZirModule,
    /// Perceus RC plan verified against `residual_module`.
    pub residual_rc_plan: ModuleRcPlan,
    /// Parallel side-table of static/dynamic/pruned tags (outside ZIR hash).
    pub side_table: StageSideTable,
    /// Count of constant values folded into `residual_module`.
    pub folded_values: usize,
    /// Count of statically decided `Gamma` branches marked pruned.
    pub pruned_branches: usize,
}

/// Produces a validated, RC-verified [`ResidualZir`] from an immutable
/// `pre_spec` module and settled compile-time constants, leaving `pre_spec` and
/// its [`zed_zir::alpha_hash_module`] digest untouched.
pub fn build_residual_zir(
    pre_spec: &ZirModule,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    interner: &Interner,
) -> Result<ResidualZir, StageError> {
    let pre_spec_hash = alpha_hash_module(pre_spec, interner)?;
    let mut residual = pre_spec.clone();
    let mut side_table: StageSideTable = DenseMap::new();
    let mut val_consts: DenseMap<ValueId, ConstVal> = DenseMap::new();
    let mut folded_values = 0usize;

    fold_settled_fn_results(
        &mut residual,
        settled_fn_consts,
        &mut val_consts,
        &mut side_table,
        &mut folded_values,
    );
    propagate_region_consts(
        &mut residual,
        settled_fn_consts,
        &mut val_consts,
        &mut side_table,
        &mut folded_values,
    );
    let pruned_branches = mark_pruned_gamma_branches(&residual, &val_consts, &mut side_table);

    for (vid, _) in residual.values.iter_enumerated() {
        if side_table.get(vid).is_none() {
            let _ = side_table.insert(vid, StageTag::Dynamic);
        }
    }

    validate_module(&residual)?;
    let residual_rc_plan =
        plan_and_verify_rc(&mut residual).map_err(|e| StageError::RcPlan(e.to_string()))?;

    Ok(ResidualZir {
        pre_spec_hash,
        residual_module: residual,
        residual_rc_plan,
        side_table,
        folded_values,
        pruned_branches,
    })
}

fn plan_and_verify_rc(residual: &mut ZirModule) -> Result<ModuleRcPlan, zed_zir::RcPlanError> {
    let plan = plan_module_rc(residual)?;
    apply_alias_facts(residual, &plan);
    verify_rc_balance(residual, &plan)?;
    Ok(plan)
}

fn fold_settled_fn_results(
    residual: &mut ZirModule,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    val_consts: &mut DenseMap<ValueId, ConstVal>,
    side_table: &mut StageSideTable,
    folded_values: &mut usize,
) {
    for (&fid, cval) in settled_fn_consts {
        if let Some(body_rid) = residual.funcs.get(fid).map(|f| f.body)
            && let Some(reg) = residual.regions.get(body_rid)
            && let [only_res] = reg.results.as_slice()
        {
            let only_res = *only_res;
            upgrade_value_fact_to_const(residual, only_res, cval);
            let _ = val_consts.insert(only_res, cval.clone());
            let _ = side_table.insert(only_res, StageTag::StaticConst(cval.clone()));
            *folded_values += 1;
        }
    }
}

fn propagate_region_consts(
    residual: &mut ZirModule,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    val_consts: &mut DenseMap<ValueId, ConstVal>,
    side_table: &mut StageSideTable,
    folded_values: &mut usize,
) {
    let nodes: Vec<(zed_zir::NodeId, NodeKind)> = residual
        .nodes
        .iter_enumerated()
        .map(|(nid, n)| (nid, n.kind))
        .collect();
    for (nid, kind) in nodes {
        let outs: Vec<ValueId> = residual.node_outputs(nid).unwrap_or(&[]).to_vec();
        let ins: Vec<ValueId> = residual.node_inputs(nid).unwrap_or(&[]).to_vec();
        match kind {
            NodeKind::Const(cid) => {
                if let Some(cval) = residual.consts.get(cid).cloned() {
                    for &vid in &outs {
                        let _ = val_consts.insert(vid, cval.clone());
                        let _ = side_table.insert(vid, StageTag::StaticConst(cval.clone()));
                    }
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => {
                let folded = if ins.is_empty() {
                    settled_fn_consts.get(&fid).cloned()
                } else {
                    fold_direct_pure_call(residual, fid, &ins, val_consts)
                };
                if let ([only_out], Some(cval)) = (outs.as_slice(), folded) {
                    upgrade_value_fact_to_const(residual, *only_out, &cval);
                    let _ = val_consts.insert(*only_out, cval.clone());
                    let _ = side_table.insert(*only_out, StageTag::StaticConst(cval));
                    *folded_values += 1;
                }
            }
            NodeKind::Prim(op) => {
                if let [only_out] = outs.as_slice()
                    && let Some(cval) =
                        eval_zir_prim_const(op, &ins, |v| val_consts.get(v), DEFAULT_POW_MAX_BITS)
                {
                    upgrade_value_fact_to_const(residual, *only_out, &cval);
                    let _ = val_consts.insert(*only_out, cval.clone());
                    let _ = side_table.insert(*only_out, StageTag::StaticConst(cval));
                    *folded_values += 1;
                }
            }
            _ => {}
        }
    }
}

fn fold_direct_pure_call(
    module: &ZirModule,
    fid: FuncId,
    ins: &[ValueId],
    val_consts: &DenseMap<ValueId, ConstVal>,
) -> Option<ConstVal> {
    let args: Vec<ConstVal> = ins
        .iter()
        .map(|&v| val_consts.get(v).cloned())
        .collect::<Option<_>>()?;
    let body_rid = module.funcs.get(fid)?.body;
    let region = module.regions.get(body_rid)?;
    if region.params.len() != args.len() || region.results.len() != 1 {
        return None;
    }
    let mut local: FastHashMap<ValueId, ConstVal> = FastHashMap::with_capacity_and_hasher(
        region.params.len() + region.nodes.len(),
        Default::default(),
    );
    for (&pid, aval) in region.params.iter().zip(args.iter()) {
        local.insert(pid, aval.clone());
    }
    let in_body = |v: ValueId| module.values.get(v).is_some_and(|vd| vd.region == body_rid);
    for &nid in &region.nodes {
        let n_outs = module.node_outputs(nid).unwrap_or(&[]);
        let n_ins = module.node_inputs(nid).unwrap_or(&[]);
        if !n_ins.iter().all(|&v| in_body(v)) || n_outs.len() != 1 {
            return None;
        }
        let res_val = match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Const(cid)) => module.consts.get(cid).cloned()?,
            Some(NodeKind::Prim(op)) => {
                eval_zir_prim_const(op, n_ins, |v| local.get(&v), DEFAULT_POW_MAX_BITS)?
            }
            _ => return None,
        };
        local.insert(n_outs[0], res_val);
    }
    let res_vid = region.results[0];
    in_body(res_vid)
        .then(|| local.get(&res_vid).cloned())
        .flatten()
}

fn mark_pruned_gamma_branches(
    residual: &ZirModule,
    val_consts: &DenseMap<ValueId, ConstVal>,
    side_table: &mut StageSideTable,
) -> usize {
    let mut pruned_branches = 0usize;
    for (nid, node) in residual.nodes.iter_enumerated() {
        if let NodeKind::Gamma { branches } = node.kind
            && let Some(&scrut) = residual.node_inputs(nid).and_then(|s| s.first())
            && let Some(ConstVal::Bool(cond_val)) = val_consts.get(scrut)
            && let [else_reg, then_reg] = residual.gamma_branches(branches).unwrap_or(&[])
        {
            let dead_reg = if *cond_val { *else_reg } else { *then_reg };
            pruned_branches += 1;
            if let Some(reg) = residual.regions.get(dead_reg) {
                for &vid in &reg.results {
                    let _ = side_table.insert(vid, StageTag::Pruned);
                }
            }
        }
    }
    pruned_branches
}

fn upgrade_value_fact_to_const(module: &mut ZirModule, vid: ValueId, val: &ConstVal) {
    if let Some(fact) = module.edge_fact_mut(vid) {
        *fact = const_to_edge_fact(val);
    }
}

/// Builds a tight singleton [`EdgeFact`] (`ValueRepr::UnboxedScalar` for scalars)
/// from a settled compile-time constant.
#[must_use]
pub fn const_to_edge_fact(val: &ConstVal) -> EdgeFact {
    match val {
        ConstVal::Unit => EdgeFact::typed(ZirType::Unit),
        ConstVal::Bool(_) => EdgeFact::typed(ZirType::Bool),
        ConstVal::Int(n) => {
            let mut f = EdgeFact::typed(ZirType::Int);
            f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
                n.clone(),
                n.clone(),
            )));
            f
        }
        ConstVal::Rat(_) => EdgeFact::typed(ZirType::Rat),
        ConstVal::F64(_) => EdgeFact::typed(ZirType::F64),
        ConstVal::F32(_) => EdgeFact::typed(ZirType::F32),
        ConstVal::Str(_) => EdgeFact::typed(ZirType::Str),
        ConstVal::Bytes(_) => EdgeFact::typed(ZirType::Bytes),
        ConstVal::Atom(sym) => EdgeFact::typed(ZirType::Atom(Some(*sym))),
    }
}

/// Returns `true` when `fact` qualifies for unboxed scalar representation (zero RC).
#[must_use]
pub fn is_unboxed_scalar_fact(fact: &EdgeFact) -> bool {
    fact.purity == Purity::Pure && fact.value_repr() == ValueRepr::UnboxedScalar
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ModuleBuilder, ParamSpec, PrimOp, RegionKind};

    use super::*;

    #[test]
    fn fold_direct_pure_call_rejects_outer_captures_and_arity_mismatch() {
        let mut interner = Interner::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (r_out, p_out) = b
            .create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])
            .expect("outer");
        let (r_cap, p_cap) = b
            .create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])
            .expect("cap");
        let (_, add_cap) = b
            .emit_prim(
                r_cap,
                PrimOp::Add,
                &[p_cap[0], p_out[0]],
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("add");
        b.set_region_results(r_cap, &[add_cap]).expect("res");
        let fid_cap = b
            .add_function(interner.intern("cap"), r_cap, false, Span::synthetic())
            .expect("fn");
        let (r_ret_out, _) = b
            .create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])
            .expect("ret_out");
        b.set_region_results(r_ret_out, &[p_out[0]]).expect("res");
        let fid_ret_out = b
            .add_function(
                interner.intern("ret_out"),
                r_ret_out,
                false,
                Span::synthetic(),
            )
            .expect("fn");
        let (_, c1) = b
            .emit_const(r_out, ConstVal::Int(Int::from(1)), int_f, Span::synthetic())
            .expect("c1");
        let m = b.finish();
        let mut vc = DenseMap::new();
        let _ = vc.insert(c1, ConstVal::Int(Int::from(1)));
        // Outer live-in capture in node inputs -> None
        assert_eq!(fold_direct_pure_call(&m, fid_cap, &[c1], &vc), None);
        // Outer live-in capture in region results -> None
        assert_eq!(fold_direct_pure_call(&m, fid_ret_out, &[c1], &vc), None);
        // Arity mismatch -> None
        assert_eq!(fold_direct_pure_call(&m, fid_cap, &[c1, c1], &vc), None);
    }
}
