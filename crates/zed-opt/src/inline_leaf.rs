//! Small leaf direct-call inliner (`Wave O17`, `O(V + E)`).
//!
//! Inlines direct `Apply` calls to small, loop-free, non-recursive leaf
//! functions (such as `xs[i] else #outOfBounds -> 0.0` accessors, elementwise
//! math helpers, and tiny scalar/vector wrappers) directly into their callers.
//! Exposing `ElseHandle(ArrayGet)` and `f64`/`i64` arithmetic inside enclosing
//! `Theta` loops unlocks `gamma_refine`, `theta_licm`, `proof_taint` unboxing,
//! `ssa_flat_else` fusion, and `ssa_flat_licm` pre-header hoisting without
//! special-casing any workload.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, validate_module,
};

use crate::laws::clone::inline_region_into;
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};

#[path = "inline_restitute_guard.rs"]
pub(crate) mod inline_restitute_guard;

/// Maximum total ZIR nodes (across nested `Gamma`/`ElseHandle` regions) for a
/// leaf callee to qualify for direct-call inlining.
pub const MAX_LEAF_INLINE_NODES: usize = 24;

/// Maximum total cloned nodes added to any single caller function per round (cold sites).
pub const MAX_INLINED_NODES_PER_FUNC: usize = 512;

/// Dedicated hot-loop (`Theta` depth > 0) per-caller cloned node budget per round.
pub const MAX_HOT_INLINED_NODES_PER_FUNC: usize = 1024;

/// Maximum number of bottom-up inlining rounds (handles 2-level wrappers such
/// as `f -> g -> leaf` while remaining strictly bounded and terminating).
const MAX_INLINE_ROUNDS: usize = 2;

/// Summary counters returned by [`inline_small_leaf_calls`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InlineLeafReport {
    /// Number of direct `Apply` call sites replaced by inlined leaf bodies.
    pub calls_inlined: usize,
    /// Number of distinct caller functions modified.
    pub callers_updated: usize,
}

fn is_special_func(module: &ZirModule, fid: FuncId) -> bool {
    if module.intrinsic_of(fid).is_some()
        || module.is_cryptosafe_func(fid)
        || module.memoized_funcs.contains(&fid)
    {
        return true;
    }
    for fi in &module.foreign_imports {
        if fi.func == fid {
            return true;
        }
    }
    for tv in &module.tier_variants {
        if tv.base_func == fid || tv.variant_func == fid {
            return true;
        }
    }
    for t in &module.linalg_tags {
        if t.func == fid {
            return true;
        }
    }
    for s in &module.ad_sites {
        if s.func == fid || s.primal_func == fid {
            return true;
        }
    }
    false
}

fn is_inlineable_prim(op: PrimOp) -> bool {
    !matches!(
        op,
        PrimOp::RtCompile
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::StoreOp
            | PrimOp::ParFold
            | PrimOp::DbspApply
    )
}

/// Returns `Some(total_nodes)` if `fid` is a small, loop-free, non-recursive
/// leaf function safe to inline at direct call sites.
pub(crate) fn leaf_inline_cost(module: &ZirModule, fid: FuncId) -> Option<usize> {
    if is_special_func(module, fid) || module.entry == Some(fid) {
        return None;
    }
    let fdef = module.funcs.get(fid)?;
    let root_reg = module.regions.get(fdef.body)?;
    if root_reg.results.is_empty() {
        return None;
    }
    let mut stack = vec![fdef.body];
    let mut total_nodes = 0usize;
    while let Some(rid) = stack.pop() {
        let reg = module.regions.get(rid)?;
        for &nid in &reg.nodes {
            total_nodes += 1;
            if total_nodes > MAX_LEAF_INLINE_NODES {
                return None;
            }
            match module.nodes.get(nid)?.kind {
                NodeKind::LoadParam { .. } | NodeKind::Const(_) | NodeKind::Return => {}
                NodeKind::Prim(op) if is_inlineable_prim(op) => {}
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(def) = default_arm {
                        stack.push(def);
                    }
                }
                _ => return None,
            }
        }
    }
    Some(total_nodes)
}

fn collect_func_regions(module: &ZirModule, root: RegionId) -> Vec<(RegionId, usize)> {
    let mut out = Vec::new();
    let mut stack = vec![(root, 0usize)];
    while let Some((rid, depth)) = stack.pop() {
        out.push((rid, depth));
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        let base_depth = depth + usize::from(reg.kind == zed_zir::RegionKind::ThetaBody);
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                match node.kind {
                    NodeKind::Theta { body } => stack.push((body, base_depth + 1)),
                    NodeKind::Lambda { body, .. } => stack.push((body, base_depth)),
                    NodeKind::Gamma { branches }
                    | NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    } => {
                        for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                            stack.push((br, base_depth));
                        }
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push((body, base_depth));
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            stack.push((arm.handler, base_depth));
                        }
                        if let Some(def) = default_arm {
                            stack.push((def, base_depth));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    out.sort_by_key(|&(_, d)| std::cmp::Reverse(d));
    out
}

struct InlineSite {
    region: RegionId,
    call_nid: NodeId,
    callee_body: RegionId,
    inputs: Vec<ValueId>,
    outputs: Vec<ValueId>,
}

fn try_build_inline_site(
    module: &ZirModule,
    caller_fid: FuncId,
    rid: RegionId,
    nid: NodeId,
    leaf_costs: &[Option<usize>],
    gamma_sources: &zed_hash::FastHashSet<NodeId>,
) -> Option<(InlineSite, usize)> {
    let NodeKind::Apply {
        target: ApplyTarget::Direct(callee_fid),
    } = module.nodes.get(nid)?.kind
    else {
        return None;
    };
    if callee_fid == caller_fid {
        return None;
    }
    let cost = leaf_costs.get(callee_fid.index()).copied().flatten()?;
    let callee_def = module.funcs.get(callee_fid)?;
    let callee_reg = module.regions.get(callee_def.body)?;
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    if inputs.len() != callee_reg.params.len()
        || outputs.len() != callee_reg.results.len()
        || inline_restitute_guard::breaks_call_restitution(
            module,
            rid,
            nid,
            callee_def.body,
            &inputs,
            &outputs,
            gamma_sources,
        )
    {
        return None;
    }
    Some((
        InlineSite {
            region: rid,
            call_nid: nid,
            callee_body: callee_def.body,
            inputs,
            outputs,
        },
        cost,
    ))
}

fn collect_inline_sites(
    module: &ZirModule,
    leaf_costs: &[Option<usize>],
) -> (Vec<InlineSite>, usize) {
    let (mut sites, mut callers_updated) = (Vec::new(), 0usize);
    for (caller_fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(caller_fid) {
            continue;
        }
        let (mut cold_added, mut hot_added, mut touched) = (0usize, 0usize, false);
        for (rid, loop_depth) in collect_func_regions(module, fdef.body) {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            let gamma_sources =
                inline_restitute_guard::collect_region_gamma_guard_sources(module, rid, &reg.nodes);
            for &nid in &reg.nodes {
                let Some((site, cost)) =
                    try_build_inline_site(module, caller_fid, rid, nid, leaf_costs, &gamma_sources)
                else {
                    continue;
                };
                let (used, cap) = if loop_depth > 0 {
                    (&mut hot_added, MAX_HOT_INLINED_NODES_PER_FUNC)
                } else {
                    (&mut cold_added, MAX_INLINED_NODES_PER_FUNC)
                };
                if *used + cost > cap {
                    continue;
                }
                *used += cost;
                touched = true;
                sites.push(site);
            }
        }
        callers_updated += usize::from(touched);
    }
    (sites, callers_updated)
}

fn run_one_round(module: &mut ZirModule) -> (usize, usize) {
    let leaf_costs: Vec<Option<usize>> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, _)| leaf_inline_cost(module, fid))
        .collect();
    let (sites, callers_updated) = collect_inline_sites(module, &leaf_costs);
    if sites.is_empty() {
        return (0, 0);
    }
    let mut candidate = module.clone();
    let idx = ModuleIndex::build(&candidate);
    let mut batch = RewriteBatch::new(&candidate, usize::MAX);
    let mut inlined_count = 0usize;
    for site in sites {
        let resolved_in: Vec<ValueId> = site.inputs.iter().map(|&v| batch.resolve(v)).collect();
        let new_outs = inline_region_into(
            &mut batch,
            &mut candidate,
            &idx,
            site.callee_body,
            site.region,
            Some(site.call_nid),
            &resolved_in,
        );
        if new_outs.len() == site.outputs.len() {
            for (&old_o, &new_o) in site.outputs.iter().zip(new_outs.iter()) {
                batch.substitute(old_o, new_o);
            }
            batch.mark_dead(site.call_nid);
            inlined_count += 1;
        }
    }
    if inlined_count == 0 {
        return (0, 0);
    }
    match compact_module(&mut candidate, &mut batch)
        .ok()
        .filter(|compacted| validate_module(compacted).is_ok())
    {
        Some(compacted) => {
            *module = compacted;
            (inlined_count, callers_updated)
        }
        None => (0, 0),
    }
}

/// Inlines direct calls to small, loop-free, non-recursive leaf functions in
/// `module` (up to 2 bounded rounds), validating the compacted ZIR before
/// committing each round.
pub fn inline_small_leaf_calls(module: &mut ZirModule) -> InlineLeafReport {
    if !module.ddg_ranks.is_empty() {
        return InlineLeafReport::default();
    }
    let mut report = InlineLeafReport::default();
    for _ in 0..MAX_INLINE_ROUNDS {
        let (calls, callers) = run_one_round(module);
        if calls == 0 {
            break;
        }
        report.calls_inlined += calls;
        report.callers_updated += callers;
    }
    report
}

pub(crate) fn parse_agg_make(
    module: &ZirModule,
    make_nid: zed_zir::NodeId,
) -> Option<(crate::loop_record_sroa::AggShape, Vec<ValueId>)> {
    let kind = module.nodes.get(make_nid)?.kind;
    let ins = module.node_inputs(make_nid)?;
    match kind {
        NodeKind::Prim(zed_zir::PrimOp::TupleMake)
            if !ins.is_empty() && ins.len() <= crate::loop_record_sroa::MAX_RECORD_SROA_FIELDS =>
        {
            Some((
                crate::loop_record_sroa::AggShape::Tuple(ins.len()),
                ins.to_vec(),
            ))
        }
        NodeKind::Prim(zed_zir::PrimOp::RecordMake)
            if ins.len() >= 2
                && ins.len().is_multiple_of(2)
                && ins.len() / 2 <= crate::loop_record_sroa::MAX_RECORD_SROA_FIELDS =>
        {
            let mut keys = Vec::with_capacity(ins.len() / 2);
            let mut vals = Vec::with_capacity(ins.len() / 2);
            let mut seen = zed_hash::FastHashSet::default();
            for pair in ins.as_chunks::<2>().0 {
                let sym = crate::theta_unpack_state::extract_const_atom(module, pair[0])?;
                if !seen.insert(sym) {
                    return None;
                }
                keys.push(sym);
                vals.push(pair[1]);
            }
            Some((crate::loop_record_sroa::AggShape::Record(keys), vals))
        }
        _ => None,
    }
}

pub(crate) fn lookup_agg_field(
    shape: &crate::loop_record_sroa::AggShape,
    vals: &[ValueId],
    kind: NodeKind,
) -> Option<ValueId> {
    match (shape, kind) {
        (
            crate::loop_record_sroa::AggShape::Tuple(n),
            NodeKind::Prim(zed_zir::PrimOp::TupleGet(i)),
        ) if (i as usize) < *n => Some(vals[i as usize]),
        (
            crate::loop_record_sroa::AggShape::Record(keys),
            NodeKind::Prim(zed_zir::PrimOp::RecordGet(sym)),
        ) => keys.iter().position(|&k| k == sym).map(|idx| vals[idx]),
        _ => None,
    }
}

pub(crate) fn body_has_load_param(module: &ZirModule, body_rid: RegionId) -> bool {
    let mut stack = vec![(body_rid, false)];
    while let Some((rid, _)) = stack.pop() {
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            if matches!(node.kind, NodeKind::LoadParam { .. }) {
                return true;
            }
            crate::wave_o8_util::push_child_regions(module, node.kind, false, &mut stack);
        }
    }
    false
}

pub(crate) fn theta_field_facts(
    module: &ZirModule,
    init_val: ValueId,
    shape: &crate::loop_record_sroa::AggShape,
) -> Option<Vec<zed_zir::EdgeFact>> {
    use crate::loop_record_sroa::AggShape;
    match (shape, &module.edge_fact(init_val)?.ty) {
        (AggShape::Tuple(n), zed_zir::ZirType::Tuple(tys)) if tys.len() == *n => {
            Some(tys.iter().cloned().map(zed_zir::EdgeFact::typed).collect())
        }
        (AggShape::Record(keys), zed_zir::ZirType::Record(fields))
            if fields.len() == keys.len() =>
        {
            keys.iter()
                .map(|&s| {
                    fields
                        .iter()
                        .find(|(k, _)| *k == s)
                        .map(|(_, t)| zed_zir::EdgeFact::typed(t.clone()))
                })
                .collect()
        }
        _ => None,
    }
}

#[cfg(test)]
mod hot_cov_tests {
    use super::*;
    use zed_intern::SymId;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};
    type TRes = Result<(), Box<dyn std::error::Error>>;
    #[test]
    fn hot_theta_leaf_and_sroa_helpers_cov() -> TRes {
        let mut m = ZirModule::new();
        let (sp, fi, fb) = (
            Span::synthetic(),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
        );
        let mut mb = ModuleBuilder::new();
        let (_, r, ps) = mb.begin_function(SymId(9), &[ParamSpec::new(fi.clone())], true, sp)?;
        let (tb, _) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi.clone())])?;
        let (_, lp) = mb.emit_load_param(tb, 0, fi.clone(), sp)?;
        let (_, c) = mb.emit_const(tb, ConstVal::Bool(false), fb, sp)?;
        mb.set_region_results(tb, &[c, lp])?;
        let (_, to) = mb.emit_theta(r, tb, &[ps[0]], &[fi], sp)?;
        mb.set_region_results(r, &to)?;
        let mut m2 = mb.finish();
        assert!(
            body_has_load_param(&m2, tb)
                && crate::loop_record_sroa::sroa_loop_records(&mut m2)?.record_makes_eliminated
                    == 0
        );
        assert_eq!(
            lookup_agg_field(
                &crate::loop_record_sroa::AggShape::Tuple(1),
                &[ps[0]],
                NodeKind::Prim(PrimOp::TupleGet(0))
            ),
            Some(ps[0])
        );
        let oob_c = crate::inline_small_else::ThetaCommit {
            parent_rid: RegionId(999),
            theta_nid: NodeId(999),
            body_rid: RegionId(999),
            new_ins: &[],
            new_outs: &[ValueId(999)],
            new_params: vec![ValueId(999)],
            new_results: vec![],
            pre_nodes: &[],
            post_nodes: &[],
            proj_map: &zed_hash::FastHashMap::default(),
            dead_nodes: &[],
        };
        crate::inline_small_else::commit_theta_sroa(&mut m, oob_c, &mut None);
        Ok(())
    }
}

#[cfg(test)]
#[path = "inline_leaf_tests.rs"]
mod tests;
