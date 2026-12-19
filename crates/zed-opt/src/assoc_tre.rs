//! Associative-Accumulator Tail-Recursion Elimination (`TRE`) with 1-Level
//! Base-Case Specialization (`docs/TODO.md` §10.5).
//!
//! Transforms pure single-function linear recursion of the form
//! `f(x) = base(x) ? b(x) : term(x) (+) f(step(x))` (and commutative
//! `f(step(x)) (+) term(x)`) into a structured `NodeKind::Theta` accumulator
//! loop whenever `(+)` is a statically certified exact associative monoid
//! (`+`, `*`, `&`, `|`, `^` on `Int`/`Rat`, rejecting non-associative floats).
//!
//! With 1-level base-case specialization enabled (the default), the entry
//! check short-circuits `base(x)` without entering the loop and seeds the
//! accumulator directly with `term(x)` on the first recursive step; when
//! `b(x)` is statically equal to the monoid identity, the loop exit also
//! elides the trailing `acc (+) b(x)` combine.

#![forbid(unsafe_code)]

use zed_zir::{
    ApplyTarget, FuncDef, FuncId, NodeId, NodeKind, PrimOp, Purity, Region, RegionId, ValueId,
    ValueOrigin, ZirError, ZirModule, ZirType, validate_module,
};

use crate::assoc_tre_lower::lower_module;
use crate::fold_plan::{FoldCarrier, FoldIdentity, MonoidOp, MonoidSpec, classify_monoid};
use crate::fold_plan_zir_map::{carrier_of, const_matches_identity, monoid_op_of};

/// Default upper bound on total ZIR nodes per candidate function.
pub const DEFAULT_MAX_ASSOC_TRE_NODES: usize = 512;

/// Configuration for [`assoc_tre_module`] and [`assoc_tre_module_validated`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssocTreConfig {
    /// Maximum ZIR nodes across all regions of a single candidate function.
    pub max_func_nodes: usize,
    /// When `true`, emit a 1-level base-case short-circuiting outer `Gamma`
    /// and seed the loop accumulator directly with the first `term(x)`.
    pub specialize_base_level: bool,
}

impl Default for AssocTreConfig {
    fn default() -> Self {
        Self::release()
    }
}

impl AssocTreConfig {
    /// Default Release-mode configuration (`max_func_nodes = 512`, `specialize_base_level = true`).
    #[must_use]
    pub const fn release() -> Self {
        Self {
            max_func_nodes: DEFAULT_MAX_ASSOC_TRE_NODES,
            specialize_base_level: true,
        }
    }
}

/// Summary counters returned by [`assoc_tre_module`] and [`assoc_tre_module_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct AssocTreStats {
    /// Number of recursive functions lowered to associative-accumulator `Theta` loops.
    pub funcs_lowered: usize,
    /// Number of lowered functions with 1-level base-case specialization emitted.
    pub base_specialized: usize,
    /// Number of lowered functions where the trailing `acc (+) id` exit combine was elided.
    pub identity_elided: usize,
}

/// Output bundle returned by [`assoc_tre_module`] and [`assoc_tre_module_validated`].
#[derive(Clone, Debug)]
pub struct AssocTreResult {
    /// Optimized [`ZirModule`] (cloned unchanged when `stats.funcs_lowered == 0`).
    pub module: ZirModule,
    /// Summary counters.
    pub stats: AssocTreStats,
}

#[derive(Clone, Debug)]
pub(crate) struct AssocTrePlan {
    pub(crate) func_id: FuncId,
    pub(crate) gamma_nid: NodeId,
    pub(crate) gamma_branches: [RegionId; 2],
    pub(crate) base_bi: usize,
    pub(crate) self_call_nid: NodeId,
    pub(crate) comb_nid: NodeId,
    pub(crate) term_val: ValueId,
    pub(crate) base_res: ValueId,
    pub(crate) prim_op: PrimOp,
    pub(crate) spec: MonoidSpec,
    pub(crate) ret_ty: ZirType,
    pub(crate) param_tys: Vec<ZirType>,
    pub(crate) base_is_identity: bool,
}

struct RecCombiner {
    self_call_nid: NodeId,
    comb_nid: NodeId,
    term_val: ValueId,
    prim_op: PrimOp,
    spec: MonoidSpec,
}

/// Validates `module`, lowers all eligible associative-accumulator recursive
/// functions into `Theta` loops, and re-validates when any function changed.
///
/// # Errors
/// Returns [`ZirError`] if input or lowered ZIR fails structural validation.
pub fn assoc_tre_module(
    module: &ZirModule,
    cfg: &AssocTreConfig,
) -> Result<AssocTreResult, ZirError> {
    validate_module(module)?;
    assoc_tre_module_validated(module, cfg)
}

/// Runs associative-accumulator TRE on an already-validated [`ZirModule`],
/// re-validating the output when at least one function is lowered.
///
/// # Errors
/// Returns [`ZirError`] if lowering fails or lowered ZIR fails structural validation.
pub fn assoc_tre_module_validated(
    module: &ZirModule,
    cfg: &AssocTreConfig,
) -> Result<AssocTreResult, ZirError> {
    if has_blocking_module_tables(module) {
        return Ok(AssocTreResult {
            module: module.clone(),
            stats: AssocTreStats::default(),
        });
    }

    let mut plans: Vec<AssocTrePlan> = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if let Some(plan) = analyze_func(module, fid, fdef, cfg) {
            plans.push(plan);
        }
    }
    if plans.is_empty() {
        return Ok(AssocTreResult {
            module: module.clone(),
            stats: AssocTreStats::default(),
        });
    }

    let stats = AssocTreStats {
        funcs_lowered: plans.len(),
        base_specialized: if cfg.specialize_base_level {
            plans.len()
        } else {
            0
        },
        identity_elided: plans
            .iter()
            .fold(0, |acc, p| acc + usize::from(p.base_is_identity)),
    };

    let lowered = lower_module(module, &plans, cfg)?;
    validate_module(&lowered)?;
    Ok(AssocTreResult {
        module: lowered,
        stats,
    })
}

fn has_blocking_module_tables(module: &ZirModule) -> bool {
    !module.patch_plans.is_empty()
        || !module.splice_plans.is_empty()
        || !module.stream_plans.is_empty()
        || module.has_par_fork_plans()
        || !module.keypaths.is_empty()
        || !module.remaps.is_empty()
        || !module.tier_variants.is_empty()
        || !module.ad_sites.is_empty()
        || !module.theta_plans.is_empty()
        || !module.frame_plans.is_empty()
}

fn is_protected_func(module: &ZirModule, fid: FuncId) -> bool {
    module.cryptosafe_funcs.contains(&fid)
        || module.memoized_funcs.contains(&fid)
        || module.intrinsics.iter().any(|t| t.func == fid)
        || module.foreign_imports.iter().any(|i| i.func == fid)
        || module.linalg_tags.iter().any(|t| t.func == fid)
}

fn is_supported_monoid_op(op: MonoidOp) -> bool {
    matches!(
        op,
        MonoidOp::Add | MonoidOp::Mul | MonoidOp::BitAnd | MonoidOp::BitOr | MonoidOp::BitXor
    )
}

fn analyze_func(
    module: &ZirModule,
    fid: FuncId,
    fdef: &FuncDef,
    cfg: &AssocTreConfig,
) -> Option<AssocTrePlan> {
    if is_protected_func(module, fid) {
        return None;
    }
    let body = module.regions.get(fdef.body)?;
    if body.params.is_empty() || body.results.len() != 1 {
        return None;
    }
    let ret_val = body.results[0];
    let ret_fact = module.edge_fact(ret_val)?;
    if ret_fact.purity != Purity::Pure {
        return None;
    }
    let ret_ty = ret_fact.ty.clone();
    let carrier = carrier_of(&ret_ty)?;

    let mut param_tys = Vec::with_capacity(body.params.len());
    for &pv in &body.params {
        param_tys.push(module.edge_fact(pv)?.ty.clone());
    }

    let (gamma_nid, prefix_len, gamma_branches) = find_tail_two_way_gamma(module, body, ret_val)?;
    let mut total_nodes = 0usize;
    if count_self_calls_in_nodes(
        module,
        &body.nodes[..prefix_len],
        fid,
        &mut total_nodes,
        cfg.max_func_nodes,
    )? != 0
    {
        return None;
    }

    let (base_bi, base_reg, rec_rid, rec_reg) = classify_gamma_branches(
        module,
        gamma_branches,
        fid,
        &mut total_nodes,
        cfg.max_func_nodes,
    )?;

    if base_reg.results.len() != 1 {
        return None;
    }
    let base_res = base_reg.results[0];
    if module.edge_fact(base_res)?.ty != ret_ty {
        return None;
    }

    let comb = analyze_rec_combiner(module, fid, rec_rid, rec_reg, &param_tys, &ret_ty, carrier)?;
    let base_is_identity = value_matches_identity(module, base_res, comb.spec.identity);
    Some(AssocTrePlan {
        func_id: fid,
        gamma_nid,
        gamma_branches,
        base_bi,
        self_call_nid: comb.self_call_nid,
        comb_nid: comb.comb_nid,
        term_val: comb.term_val,
        base_res,
        prim_op: comb.prim_op,
        spec: comb.spec,
        ret_ty,
        param_tys,
        base_is_identity,
    })
}

fn classify_gamma_branches<'a>(
    module: &'a ZirModule,
    branches: [RegionId; 2],
    fid: FuncId,
    total_nodes: &mut usize,
    max_nodes: usize,
) -> Option<(usize, &'a Region, RegionId, &'a Region)> {
    let r0 = module.regions.get(branches[0])?;
    let r1 = module.regions.get(branches[1])?;
    let b0 = count_self_calls_in_nodes(module, &r0.nodes, fid, total_nodes, max_nodes)?;
    let b1 = count_self_calls_in_nodes(module, &r1.nodes, fid, total_nodes, max_nodes)?;
    match (b0, b1) {
        (0, 1) => Some((0, r0, branches[1], r1)),
        (1, 0) => Some((1, r1, branches[0], r0)),
        _ => None,
    }
}

fn analyze_rec_combiner(
    module: &ZirModule,
    fid: FuncId,
    rec_rid: RegionId,
    rec_reg: &Region,
    param_tys: &[ZirType],
    ret_ty: &ZirType,
    carrier: FoldCarrier,
) -> Option<RecCombiner> {
    if rec_reg.results.len() != 1 {
        return None;
    }
    let self_call_nid = find_top_level_self_call(module, rec_reg, fid)?;
    let call_ins = module.node_inputs(self_call_nid)?;
    if call_ins.len() != param_tys.len() {
        return None;
    }
    for (&arg, expected_ty) in call_ins.iter().zip(param_tys.iter()) {
        if module.edge_fact(arg)?.ty != *expected_ty {
            return None;
        }
    }
    let call_outs = module.node_outputs(self_call_nid)?;
    if call_outs.len() != 1 {
        return None;
    }
    let rec_val = call_outs[0];

    let rec_res = rec_reg.results[0];
    let comb_nid = match module.values.get(rec_res)?.origin {
        ValueOrigin::NodeOutput { node, .. } if rec_reg.nodes.contains(&node) => node,
        _ => return None,
    };
    let NodeKind::Prim(prim_op) = module.nodes.get(comb_nid)?.kind else {
        return None;
    };
    let mop = monoid_op_of(prim_op)?;
    if !is_supported_monoid_op(mop) {
        return None;
    }
    let spec = classify_monoid(mop, carrier).ok()?;
    if !spec.props.associative || !spec.props.exact {
        return None;
    }

    let comb_ins = module.node_inputs(comb_nid)?;
    if comb_ins.len() != 2 {
        return None;
    }
    let term_val = if comb_ins[1] == rec_val && comb_ins[0] != rec_val {
        comb_ins[0]
    } else if comb_ins[0] == rec_val && comb_ins[1] != rec_val && spec.props.commutative {
        comb_ins[1]
    } else {
        return None;
    };
    if module.edge_fact(term_val)?.ty != *ret_ty {
        return None;
    }
    if count_value_uses_in_region(module, rec_rid, rec_val) != 1 {
        return None;
    }
    Some(RecCombiner {
        self_call_nid,
        comb_nid,
        term_val,
        prim_op,
        spec,
    })
}

fn find_tail_two_way_gamma(
    module: &ZirModule,
    body: &Region,
    ret_val: ValueId,
) -> Option<(NodeId, usize, [RegionId; 2])> {
    let mut found = None;
    for (idx, &nid) in body.nodes.iter().enumerate().rev() {
        if module
            .nodes
            .get(nid)
            .is_some_and(|n| matches!(n.kind, NodeKind::Return))
        {
            continue;
        }
        found = Some((nid, idx));
        break;
    }
    let (gamma_nid, prefix_len) = found?;
    let NodeKind::Gamma { branches } = module.nodes.get(gamma_nid)?.kind else {
        return None;
    };
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    if brs.len() != 2 {
        return None;
    }
    let outs = module.node_outputs(gamma_nid)?;
    if outs.len() != 1 || outs[0] != ret_val {
        return None;
    }
    Some((gamma_nid, prefix_len, [brs[0], brs[1]]))
}

fn count_self_calls_in_nodes(
    module: &ZirModule,
    roots: &[NodeId],
    fid: FuncId,
    total_nodes: &mut usize,
    max_nodes: usize,
) -> Option<usize> {
    let mut calls = 0usize;
    let mut stack = roots.to_vec();
    while let Some(nid) = stack.pop() {
        *total_nodes += 1;
        if *total_nodes > max_nodes {
            return None;
        }
        let node = module.nodes.get(nid)?;
        if !outputs_are_pure(module, nid) {
            return None;
        }
        match node.kind {
            NodeKind::Const(_)
            | NodeKind::LoadParam { .. }
            | NodeKind::Return
            | NodeKind::Prim(_) => {}
            NodeKind::Gamma { branches } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    stack.extend_from_slice(&module.regions.get(br)?.nodes);
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(t),
            } if t == fid => {
                calls += 1;
            }
            _ => return None,
        }
    }
    Some(calls)
}

fn find_top_level_self_call(module: &ZirModule, reg: &Region, fid: FuncId) -> Option<NodeId> {
    reg.nodes.iter().copied().find(|&nid| {
        module.nodes.get(nid).is_some_and(|n| {
            matches!(
                n.kind,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(t)
                } if t == fid
            )
        })
    })
}

fn outputs_are_pure(module: &ZirModule, nid: NodeId) -> bool {
    module.node_outputs(nid).is_some_and(|outs| {
        outs.iter().all(|&ov| {
            module
                .edge_fact(ov)
                .is_some_and(|f| f.purity == Purity::Pure)
        })
    })
}

fn count_value_uses_in_region(module: &ZirModule, root: RegionId, target: ValueId) -> usize {
    let mut uses = 0usize;
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                if iv == target {
                    uses += 1;
                }
            }
            if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) {
                stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
            }
        }
    }
    uses
}

fn value_matches_identity(module: &ZirModule, val: ValueId, id: FoldIdentity) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(val).map(|v| v.origin)
    else {
        return false;
    };
    let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind) else {
        return false;
    };
    module
        .const_val(cid)
        .is_some_and(|cv| const_matches_identity(cv, id))
}
