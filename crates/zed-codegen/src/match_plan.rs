//! Pattern-match `Gamma` decision-chain analysis and RC-preserving switch
//! planning over [`ZirModule`] and [`ModuleRcPlan`] (`R2-02` `switch-gen`).

mod range;
mod skip;
pub(crate) use self::range::collect_cryptosafe_switch_regions;
#[cfg(test)]
pub(crate) use self::range::is_cryptosafe_switch_scope;
pub(crate) use self::skip::collect_region_switch_skip_nodes;

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{
    ConstVal, ModuleRcPlan, NodeId, NodeKind, PrimOp, RcOp, RegionId, ValueDef, ValueId,
    ValueOrigin, ZirModule,
};

use crate::abi_map::SsaVal;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::FuncValMap;

const MAX_ACCUM_RC_OPS: usize = 64;

/// Non-generic read-only context for RVSDG `Gamma` switch-chain analysis.
pub(crate) struct SwitchAnalysisCtx<'a> {
    pub zir: &'a ZirModule,
    pub rc: &'a ModuleRcPlan,
    pub opt: &'a ModuleOptPlan,
    pub val_uses: &'a [u32],
    pub val_map: &'a FuncValMap,
    pub ct_scopes: Option<&'a crate::ssa_flat_mut::CtRcScopeIndex>,
}

pub(super) fn def_node_of(val: &ValueDef) -> Option<NodeId> {
    match val.origin {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SwitchKind {
    Int,
    Atom,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScrutineeSource {
    Value(ValueId),
    RecordField(ValueId, SymId),
    TupleElem(ValueId, u32),
}

pub(crate) struct SwitchArm {
    pub keys: Vec<i64>,
    pub then_rid: RegionId,
    pub fwd_vids: Vec<ValueId>,
    pub env_aliases: Vec<(ValueId, ValueId)>,
    pub prefix_rc: Vec<RcOp>,
    pub suffix_rc: Vec<RcOp>,
}

pub(crate) struct SwitchPlan {
    pub scrut: ScrutineeSource,
    pub kind: SwitchKind,
    pub arms: Vec<SwitchArm>,
    pub default_rid: RegionId,
    pub default_fwd_vids: Vec<ValueId>,
    pub default_env_aliases: Vec<(ValueId, ValueId)>,
    pub default_prefix_rc: Vec<RcOp>,
    pub default_suffix_rc: Vec<RcOp>,
    pub root_pred_nodes: FastHashSet<NodeId>,
}

struct PredMatch {
    scrut: ScrutineeSource,
    kind: SwitchKind,
    keys: Vec<i64>,
    pred_nodes: FastHashSet<NodeId>,
}

struct PeeledElse {
    keys: Vec<i64>,
    then_rid: RegionId,
    next_else: RegionId,
    fwd_vids: Vec<ValueId>,
    pre_rc: Vec<RcOp>,
    suf_rc: Vec<RcOp>,
}

fn region_has_restitute(rc: &ModuleRcPlan, rid: RegionId) -> bool {
    !rc.region_refills(rid).is_empty()
        || rc.region(rid).is_some_and(|r| {
            r.entry_ops
                .iter()
                .any(|op| matches!(op, RcOp::Restitute { .. }))
        })
}

/// Attempts to recognize a right-nested 2-way `Gamma` decision chain testing
/// the same scrutinee against `i64` literals or atom tags (`AtomIs`, `Or`,
/// unconditional `CloseGuard`, and projected `RecordGet`/`TupleGet` keys).
pub(crate) fn collect_switch_chain(
    ctx: &SwitchAnalysisCtx<'_>,
    sel0: ValueId,
    root_fwd: &[ValueId],
    else0: RegionId,
    then0: RegionId,
    out_len: usize,
) -> Option<SwitchPlan> {
    collect_switch_chain_with(ctx, sel0, root_fwd, else0, then0, out_len, |s, k| {
        scrut_compatible_for_switch(ctx, s, k)
    })
}

pub(super) fn collect_switch_chain_with(
    ctx: &SwitchAnalysisCtx<'_>,
    sel0: ValueId,
    root_fwd: &[ValueId],
    else0: RegionId,
    then0: RegionId,
    out_len: usize,
    scrut_ok: impl FnOnce(ScrutineeSource, SwitchKind) -> bool,
) -> Option<SwitchPlan> {
    let root_rid = ctx.zir.values.get(sel0).map_or(else0, |v| v.region);
    if region_has_restitute(ctx.rc, else0) || region_has_restitute(ctx.rc, then0) {
        return None;
    }
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let first = analyze_switch_pred(ctx, root_rid, sel0, true, &aliases)?;
    if !scrut_ok(first.scrut, first.kind) {
        return None;
    }
    let (mut total_keys, mut cur_fwd) = (first.keys.len(), root_fwd.to_vec());
    let mut accum_aliases: Vec<(ValueId, ValueId)> = Vec::new();
    let mut arms = vec![SwitchArm {
        keys: first.keys,
        then_rid: then0,
        fwd_vids: cur_fwd.clone(),
        env_aliases: Vec::new(),
        prefix_rc: Vec::new(),
        suffix_rc: Vec::new(),
    }];
    let (mut accum_pre, mut accum_suf, mut cur_else) = (Vec::new(), Vec::new(), else0);
    let mut seen_else = FastHashSet::default();
    while seen_else.insert(cur_else)
        && skip::bind_else_aliases(ctx.zir, cur_else, &cur_fwd, &mut aliases)
    {
        let Some(step) =
            try_peel_else_region(ctx, cur_else, first.scrut, first.kind, out_len, &aliases)
        else {
            break;
        };
        if accum_pre.len() + step.pre_rc.len() + accum_suf.len() + step.suf_rc.len()
            > MAX_ACCUM_RC_OPS
            || total_keys.saturating_add(step.keys.len()) > range::MAX_SWITCH_EXPANDED_KEYS
        {
            break;
        }
        skip::append_else_alias_pairs(ctx.zir, cur_else, &aliases, &mut accum_aliases);
        total_keys = total_keys.saturating_add(step.keys.len());
        accum_pre.extend_from_slice(&step.pre_rc);
        accum_suf.splice(0..0, step.suf_rc);
        cur_fwd = step.fwd_vids;
        arms.push(SwitchArm {
            keys: step.keys,
            then_rid: step.then_rid,
            fwd_vids: cur_fwd.clone(),
            env_aliases: accum_aliases.clone(),
            prefix_rc: accum_pre.clone(),
            suffix_rc: accum_suf.clone(),
        });
        cur_else = step.next_else;
    }
    let is_ct = ctx.ct_scopes.map_or_else(
        || range::is_cryptosafe_switch_scope(ctx.zir, root_rid),
        |ct| ct.is_cryptosafe_switch(root_rid),
    );
    if arms.len() < 2 || is_ct {
        return None;
    }
    Some(SwitchPlan {
        scrut: first.scrut,
        kind: first.kind,
        arms,
        default_rid: cur_else,
        default_fwd_vids: cur_fwd,
        default_env_aliases: accum_aliases,
        default_prefix_rc: accum_pre,
        default_suffix_rc: accum_suf,
        root_pred_nodes: first.pred_nodes,
    })
}

fn try_peel_else_region(
    ctx: &SwitchAnalysisCtx<'_>,
    rid: RegionId,
    want_scrut: ScrutineeSource,
    want_kind: SwitchKind,
    out_len: usize,
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<PeeledElse> {
    let zir = ctx.zir;
    let (Some(reg), Some(rplan)) = (zir.regions.get(rid), ctx.rc.region(rid)) else {
        return None;
    };
    let (&gamma_nid, pred_slice) = rplan.node_order.split_last()?;
    let gopt = ctx.opt.node(gamma_nid);
    let Some(NodeKind::Gamma { branches }) = zir.nodes.get(gamma_nid).map(|n| n.kind) else {
        return None;
    };
    let brs = zir.gamma_branches(branches).unwrap_or(&[]);
    let g_in = zir.node_inputs(gamma_nid).unwrap_or(&[]);
    let g_out = zir.node_outputs(gamma_nid).unwrap_or(&[]);
    let valid_shape = reg.results.len() == out_len
        && !gopt.is_dead
        && gopt.static_gamma_branch.is_none()
        && brs.len() == 2
        && !region_has_restitute(ctx.rc, brs[0])
        && !region_has_restitute(ctx.rc, brs[1])
        && !g_in.is_empty()
        && g_out == reg.results.as_slice()
        && ctx.rc.moved_outer_values(gamma_nid).is_empty()
        && ctx.rc.region_refills(rid).is_empty();
    if !valid_shape {
        return None;
    }
    let fwd_vids = skip::resolve_forwarded_inputs(zir, rid, &g_in[1..], aliases)?;
    let pm = analyze_switch_pred(ctx, rid, g_in[0], false, aliases)?;
    let ok = pm.scrut == want_scrut
        && pm.kind == want_kind
        && pred_slice.len() == pm.pred_nodes.len()
        && pred_slice.iter().all(|n| pm.pred_nodes.contains(n))
        && pred_vals_confined_to_region(ctx, rid, pred_slice, gamma_nid);
    if !ok {
        return None;
    }
    let (pre_rc, suf_rc) =
        skip::collect_else_region_rc(ctx, rid, rplan, pred_slice, gamma_nid, g_out, aliases)?;
    Some(PeeledElse {
        keys: pm.keys,
        then_rid: brs[1],
        next_else: brs[0],
        fwd_vids,
        pre_rc,
        suf_rc,
    })
}

pub(super) fn pred_vals_confined_to_region(
    ctx: &SwitchAnalysisCtx<'_>,
    rid: RegionId,
    pred_slice: &[NodeId],
    gamma_nid: NodeId,
) -> bool {
    let zir = ctx.zir;
    let mut local_uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    for &nid in pred_slice.iter().chain(std::iter::once(&gamma_nid)) {
        for &inp in zir.node_inputs(nid).unwrap_or(&[]) {
            if zir.values.get(inp).is_some_and(|v| v.region == rid) {
                *local_uses.entry(inp).or_insert(0) += 1;
            }
        }
    }
    for &nid in pred_slice {
        for &out in zir.node_outputs(nid).unwrap_or(&[]) {
            let total = ctx.val_uses.get(out.index()).copied().unwrap_or(u32::MAX);
            if local_uses.get(&out).copied().unwrap_or(0) != total {
                return false;
            }
        }
    }
    true
}

fn analyze_switch_pred(
    ctx: &SwitchAnalysisCtx<'_>,
    region: RegionId,
    root_pred: ValueId,
    is_root: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<PredMatch> {
    let zir = ctx.zir;
    let mut work = vec![root_pred];
    let mut visited_vals: FastHashSet<ValueId> = FastHashSet::default();
    let mut pred_nodes: FastHashSet<NodeId> = FastHashSet::default();
    let mut seen_keys: FastHashSet<i64> = FastHashSet::default();
    let mut keys: Vec<i64> = Vec::new();
    let mut expected: Option<(ScrutineeSource, SwitchKind)> = None;

    while let Some(v) = work.pop() {
        if !visited_vals.insert(v) {
            continue;
        }
        let nid = zir
            .values
            .get(v)
            .filter(|val| val.region == region)
            .and_then(def_node_of)?;
        let kind = zir.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
        let inputs = zir.node_inputs(nid).unwrap_or(&[]);
        if let NodeKind::Prim(PrimOp::Or) = kind
            && inputs.len() == 2
        {
            pred_nodes.insert(nid);
            work.push(inputs[1]);
            work.push(inputs[0]);
            continue;
        }
        let (scrut, sk, leaf_keys, leaf_nodes) =
            analyze_leaf_pred(ctx, region, nid, kind, inputs, is_root, aliases)?;
        match expected {
            Some(prev) if prev != (scrut, sk) => return None,
            None => expected = Some((scrut, sk)),
            _ => {}
        }
        for key in leaf_keys {
            if seen_keys.insert(key) {
                if keys.len() >= range::MAX_SWITCH_EXPANDED_KEYS {
                    return None;
                }
                keys.push(key);
            }
        }
        pred_nodes.extend(leaf_nodes);
    }

    expected.map(|(scrut, kind)| PredMatch {
        scrut,
        kind,
        keys,
        pred_nodes,
    })
}

fn peel_close_guards<'a>(
    ctx: &'a SwitchAnalysisCtx<'_>,
    region: RegionId,
    nid: NodeId,
    kind: NodeKind,
    inputs: &'a [ValueId],
) -> Option<(NodeKind, &'a [ValueId], Vec<NodeId>)> {
    let zir = ctx.zir;
    let (mut cur_kind, mut cur_inputs, mut nodes) = (kind, inputs, vec![nid]);
    while let NodeKind::Gamma { branches } = cur_kind
        && cur_inputs.len() == 1
    {
        if nodes.len() >= 64 {
            return None;
        }
        let tag_p = range::unwrap_close_guard(ctx, branches, cur_inputs[0])?;
        let next_nid = zir
            .values
            .get(tag_p)
            .filter(|v| v.region == region)
            .and_then(def_node_of)?;
        cur_kind = zir.nodes.get(next_nid).map_or(NodeKind::Return, |n| n.kind);
        cur_inputs = zir.node_inputs(next_nid).unwrap_or(&[]);
        nodes.push(next_nid);
    }
    Some((cur_kind, cur_inputs, nodes))
}

fn analyze_leaf_pred(
    ctx: &SwitchAnalysisCtx<'_>,
    region: RegionId,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    is_root: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<(ScrutineeSource, SwitchKind, Vec<i64>, Vec<NodeId>)> {
    let zir = ctx.zir;
    let (cur_kind, cur_inputs, mut nodes) = peel_close_guards(ctx, region, nid, kind, inputs)?;
    match cur_kind {
        NodeKind::Prim(PrimOp::AtomIs(sym)) if cur_inputs.len() == 1 => {
            let s0 = aliases
                .get(&cur_inputs[0])
                .copied()
                .unwrap_or(cur_inputs[0]);
            let scrut = resolve_scrutinee(zir, region, s0, is_root, &mut nodes)?;
            Some((scrut, SwitchKind::Atom, vec![i64::from(sym.0)], nodes))
        }
        NodeKind::Prim(PrimOp::Eq) if cur_inputs.len() == 2 => {
            let (scrut_vid, c_vid, k) = match (
                const_i64_in_region(zir, region, cur_inputs[1]),
                const_i64_in_region(zir, region, cur_inputs[0]),
            ) {
                (Some((cn, k)), _) => (cur_inputs[0], cn, k),
                (None, Some((cn, k))) => (cur_inputs[1], cn, k),
                (None, None) => return None,
            };
            nodes.extend(c_vid);
            let s0 = aliases.get(&scrut_vid).copied().unwrap_or(scrut_vid);
            let scrut = resolve_scrutinee(zir, region, s0, is_root, &mut nodes)?;
            Some((scrut, SwitchKind::Int, vec![k], nodes))
        }
        NodeKind::Prim(PrimOp::And) if cur_inputs.len() == 2 => {
            let (scrut, keys) = range::analyze_range_pred(
                ctx,
                region,
                cur_inputs[0],
                cur_inputs[1],
                is_root,
                aliases,
                &mut nodes,
            )?;
            Some((scrut, SwitchKind::Int, keys, nodes))
        }
        NodeKind::Prim(PrimOp::RangeContains) if cur_inputs.len() == 2 => {
            let (scrut, keys) = range::analyze_interval_set_pred(
                ctx,
                region,
                cur_inputs[0],
                cur_inputs[1],
                is_root,
                aliases,
                &mut nodes,
            )?;
            Some((scrut, SwitchKind::Int, keys, nodes))
        }
        _ => None,
    }
}

pub(super) fn resolve_scrutinee(
    zir: &ZirModule,
    region: RegionId,
    vid: ValueId,
    is_root: bool,
    nodes: &mut Vec<NodeId>,
) -> Option<ScrutineeSource> {
    let val = zir.values.get(vid)?;
    if val.region != region {
        return Some(ScrutineeSource::Value(vid));
    }
    let Some(nid) = def_node_of(val) else {
        return is_root.then_some(ScrutineeSource::Value(vid));
    };
    let inputs = zir.node_inputs(nid).unwrap_or(&[]);
    let kind = zir.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
    let outer_ok =
        |base: ValueId| is_root || zir.values.get(base).is_some_and(|b| b.region != region);
    match (kind, inputs) {
        (NodeKind::Prim(PrimOp::RecordGet(field)), [base]) if outer_ok(*base) => {
            nodes.push(nid);
            Some(ScrutineeSource::RecordField(*base, field))
        }
        (NodeKind::Prim(PrimOp::TupleGet(idx)), [base]) if outer_ok(*base) => {
            nodes.push(nid);
            Some(ScrutineeSource::TupleElem(*base, idx))
        }
        _ => is_root.then_some(ScrutineeSource::Value(vid)),
    }
}

pub(super) fn const_i64_in_region(
    zir: &ZirModule,
    region: RegionId,
    vid: ValueId,
) -> Option<(Option<NodeId>, i64)> {
    let val = zir.values.get(vid)?;
    let nid = def_node_of(val)?;
    let Some(NodeKind::Const(cid)) = zir.nodes.get(nid).map(|n| n.kind) else {
        return None;
    };
    let Some(ConstVal::Int(n)) = zir.const_val(cid) else {
        return None;
    };
    let k = n.to_i64()?;
    Some(((val.region == region).then_some(nid), k))
}

fn scrut_compatible_for_switch(
    ctx: &SwitchAnalysisCtx<'_>,
    scrut: ScrutineeSource,
    kind: SwitchKind,
) -> bool {
    match scrut {
        ScrutineeSource::Value(vid) => {
            let v = ctx.val_map.get(vid).copied().unwrap_or(SsaVal::Unit);
            matches!(
                (kind, v),
                (SwitchKind::Int, SsaVal::I64(_) | SsaVal::Word(_, _))
                    | (SwitchKind::Atom, SsaVal::Atom(_) | SsaVal::Word(_, _))
            )
        }
        ScrutineeSource::RecordField(base, _) | ScrutineeSource::TupleElem(base, _) => {
            ctx.val_map.get(base).is_some()
        }
    }
}

#[cfg(test)]
#[path = "match_plan_tests.rs"]
mod tests;
