//! Pattern-match `Gamma` decision-chain analysis and RC-preserving switch
//! planning over [`ZirModule`] and [`ModuleRcPlan`] (`R2-02` `switch-gen`).

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{
    ConstVal, IdSpan, ModuleRcPlan, NodeId, NodeKind, PrimOp, RcOp, RegionId, RegionRcPlan,
    ValueDef, ValueId, ValueOrigin, ZirModule,
};

use crate::abi_map::SsaVal;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::FuncValMap;

const MAX_ACCUM_RC_OPS: usize = 16;

/// Non-generic read-only context for RVSDG `Gamma` switch-chain analysis.
pub(crate) struct SwitchAnalysisCtx<'a> {
    pub zir: &'a ZirModule,
    pub rc: &'a ModuleRcPlan,
    pub opt: &'a ModuleOptPlan,
    pub val_uses: &'a [u32],
    pub val_map: &'a FuncValMap,
}

fn def_node_of(val: &ValueDef) -> Option<NodeId> {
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
    pub prefix_rc: Vec<RcOp>,
    pub suffix_rc: Vec<RcOp>,
}

pub(crate) struct SwitchPlan {
    pub scrut: ScrutineeSource,
    pub kind: SwitchKind,
    pub arms: Vec<SwitchArm>,
    pub default_rid: RegionId,
    pub default_prefix_rc: Vec<RcOp>,
    pub default_suffix_rc: Vec<RcOp>,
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
    else0: RegionId,
    then0: RegionId,
    out_len: usize,
) -> Option<SwitchPlan> {
    let root_rid = ctx.zir.values.get(sel0).map_or(else0, |v| v.region);
    if region_has_restitute(ctx.rc, else0) || region_has_restitute(ctx.rc, then0) {
        return None;
    }
    let first = analyze_switch_pred(ctx, root_rid, sel0, true)?;
    if !scrut_compatible_for_switch(ctx, first.scrut, first.kind) {
        return None;
    }
    let mut arms = vec![SwitchArm {
        keys: first.keys,
        then_rid: then0,
        prefix_rc: Vec::new(),
        suffix_rc: Vec::new(),
    }];
    let mut accum_pre: Vec<RcOp> = Vec::new();
    let mut accum_suf: Vec<RcOp> = Vec::new();
    let mut cur_else = else0;

    while let Some(step) = try_peel_else_region(ctx, cur_else, first.scrut, first.kind, out_len) {
        if accum_pre.len() + step.pre_rc.len() + accum_suf.len() + step.suf_rc.len()
            > MAX_ACCUM_RC_OPS
        {
            break;
        }
        accum_pre.extend_from_slice(&step.pre_rc);
        let mut next_suf = step.suf_rc;
        next_suf.extend_from_slice(&accum_suf);
        accum_suf = next_suf;
        arms.push(SwitchArm {
            keys: step.keys,
            then_rid: step.then_rid,
            prefix_rc: accum_pre.clone(),
            suffix_rc: accum_suf.clone(),
        });
        cur_else = step.next_else;
    }

    if arms.len() < 2 {
        return None;
    }
    Some(SwitchPlan {
        scrut: first.scrut,
        kind: first.kind,
        arms,
        default_rid: cur_else,
        default_prefix_rc: accum_pre,
        default_suffix_rc: accum_suf,
    })
}

fn try_peel_else_region(
    ctx: &SwitchAnalysisCtx<'_>,
    rid: RegionId,
    want_scrut: ScrutineeSource,
    want_kind: SwitchKind,
    out_len: usize,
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
    let valid_shape = reg.params.is_empty()
        && reg.results.len() == out_len
        && !gopt.is_dead
        && gopt.static_gamma_branch.is_none()
        && brs.len() == 2
        && !region_has_restitute(ctx.rc, brs[0])
        && !region_has_restitute(ctx.rc, brs[1])
        && g_in.len() == 1
        && g_out == reg.results.as_slice()
        && ctx.rc.moved_outer_values(gamma_nid).is_empty()
        && ctx.rc.region_refills(rid).is_empty();
    if !valid_shape {
        return None;
    }
    let pm = analyze_switch_pred(ctx, rid, g_in[0], false)?;
    let ok = pm.scrut == want_scrut
        && pm.kind == want_kind
        && pred_slice.len() == pm.pred_nodes.len()
        && pred_slice.iter().all(|n| pm.pred_nodes.contains(n))
        && pred_vals_confined_to_region(ctx, rid, pred_slice, gamma_nid);
    if !ok {
        return None;
    }
    let (pre_rc, suf_rc) = collect_else_region_rc(ctx, rid, rplan, pred_slice, gamma_nid, g_out)?;
    Some(PeeledElse {
        keys: pm.keys,
        then_rid: brs[1],
        next_else: brs[0],
        pre_rc,
        suf_rc,
    })
}

fn pred_vals_confined_to_region(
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

fn collect_else_region_rc(
    ctx: &SwitchAnalysisCtx<'_>,
    rid: RegionId,
    rplan: &RegionRcPlan,
    pred_slice: &[NodeId],
    gamma_nid: NodeId,
    g_out: &[ValueId],
) -> Option<(Vec<RcOp>, Vec<RcOp>)> {
    let zir = ctx.zir;
    let (mut pre, mut suf) = (Vec::new(), Vec::new());
    let mut ok = true;

    let mut push_outer = |ops: &[RcOp], dst: &mut Vec<RcOp>| {
        for &op in ops {
            match op {
                RcOp::Dup(vid) | RcOp::Drop(vid) if !g_out.contains(&vid) => {
                    if zir.values.get(vid).is_some_and(|v| v.region != rid) {
                        dst.push(op);
                    }
                }
                _ => ok = false,
            }
        }
    };

    push_outer(&rplan.entry_ops, &mut pre);
    for nops in pred_slice.iter().filter_map(|&nid| ctx.rc.node(nid)) {
        push_outer(&nops.pre, &mut pre);
        push_outer(&nops.post, &mut pre);
    }
    let (g_pre, g_post) = ctx
        .rc
        .node(gamma_nid)
        .map_or((&[][..], &[][..]), |n| (&n.pre[..], &n.post[..]));
    push_outer(g_pre, &mut pre);
    push_outer(g_post, &mut suf);
    push_outer(&rplan.exit_ops, &mut suf);
    ok.then_some((pre, suf))
}

fn analyze_switch_pred(
    ctx: &SwitchAnalysisCtx<'_>,
    region: RegionId,
    root_pred: ValueId,
    is_root: bool,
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
        let (scrut, sk, key, leaf_nodes) =
            analyze_leaf_pred(ctx, region, nid, kind, inputs, is_root)?;
        match expected {
            Some(prev) if prev != (scrut, sk) => return None,
            None => expected = Some((scrut, sk)),
            _ => {}
        }
        if seen_keys.insert(key) {
            keys.push(key);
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

fn analyze_leaf_pred(
    ctx: &SwitchAnalysisCtx<'_>,
    region: RegionId,
    nid: NodeId,
    kind: NodeKind,
    inputs: &[ValueId],
    is_root: bool,
) -> Option<(ScrutineeSource, SwitchKind, i64, Vec<NodeId>)> {
    let zir = ctx.zir;
    let mut cur_nid = nid;
    let mut cur_kind = kind;
    let mut cur_inputs = inputs;
    let mut nodes = vec![cur_nid];
    while let NodeKind::Gamma { branches } = cur_kind
        && cur_inputs.len() == 1
    {
        let tag_p = unwrap_close_guard(ctx, branches, cur_inputs[0])?;
        cur_nid = zir
            .values
            .get(tag_p)
            .filter(|val| val.region == region)
            .and_then(def_node_of)?;
        cur_kind = zir.nodes.get(cur_nid).map_or(NodeKind::Return, |n| n.kind);
        cur_inputs = zir.node_inputs(cur_nid).unwrap_or(&[]);
        nodes.push(cur_nid);
    }
    match cur_kind {
        NodeKind::Prim(PrimOp::AtomIs(sym)) if cur_inputs.len() == 1 => {
            let scrut = resolve_scrutinee(zir, region, cur_inputs[0], is_root, &mut nodes)?;
            Some((scrut, SwitchKind::Atom, i64::from(sym.0), nodes))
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
            if let Some(cn) = c_vid {
                nodes.push(cn);
            }
            let scrut = resolve_scrutinee(zir, region, scrut_vid, is_root, &mut nodes)?;
            Some((scrut, SwitchKind::Int, k, nodes))
        }
        _ => None,
    }
}

fn resolve_scrutinee(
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

fn const_i64_in_region(
    zir: &ZirModule,
    region: RegionId,
    vid: ValueId,
) -> Option<(Option<NodeId>, i64)> {
    let val = zir.values.get(vid)?;
    let nid = def_node_of(val)?;
    let NodeKind::Const(cid) = zir.nodes.get(nid).map(|n| n.kind)? else {
        return None;
    };
    let ConstVal::Int(n) = zir.const_val(cid)? else {
        return None;
    };
    let k = n.to_i64()?;
    Some(((val.region == region).then_some(nid), k))
}

fn unwrap_close_guard(
    ctx: &SwitchAnalysisCtx<'_>,
    branches: IdSpan,
    tag_p: ValueId,
) -> Option<ValueId> {
    let brs = ctx.zir.gamma_branches(branches).unwrap_or(&[]);
    let ok = brs.len() == 2
        && region_is_const_bool(ctx.zir, ctx.rc, brs[0], false)
        && region_is_const_bool(ctx.zir, ctx.rc, brs[1], true);
    ok.then_some(tag_p)
}

fn region_is_const_bool(zir: &ZirModule, rc: &ModuleRcPlan, rid: RegionId, want: bool) -> bool {
    let (Some(reg), Some(rplan)) = (zir.regions.get(rid), rc.region(rid)) else {
        return false;
    };
    let no_outer = |ops: &[RcOp]| {
        ops.iter().all(|&op| {
            matches!(op, RcOp::Dup(v) | RcOp::Drop(v) if zir.values.get(v).is_some_and(|val| val.region == rid))
        })
    };
    let nodes_ok = rplan.node_order.iter().all(|&nid| {
        let kind_ok = zir.nodes.get(nid).is_some_and(|n| {
            matches!(
                n.kind,
                NodeKind::Const(_)
                    | NodeKind::Prim(
                        PrimOp::AtomPayload | PrimOp::TupleGet(_) | PrimOp::RecordGet(_)
                    )
            )
        });
        let rc_ok = rc
            .node(nid)
            .is_none_or(|o| no_outer(&o.pre) && no_outer(&o.post));
        kind_ok && rc_ok
    });
    let res_ok = reg
        .results
        .first()
        .and_then(|&v| zir.values.get(v))
        .and_then(def_node_of)
        .is_some_and(|dn| {
            matches!(
                zir.nodes.get(dn).map(|n| n.kind),
                Some(NodeKind::Const(cid)) if matches!(zir.const_val(cid), Some(ConstVal::Bool(b)) if *b == want)
            )
        });
    reg.params.is_empty()
        && reg.results.len() == 1
        && no_outer(&rplan.entry_ops)
        && no_outer(&rplan.exit_ops)
        && nodes_ok
        && res_ok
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
