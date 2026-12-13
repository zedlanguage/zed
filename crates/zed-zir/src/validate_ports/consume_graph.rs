//! Iterative `O(V + E)` resource-tag propagation and callees-first function
//! ordering for [`super::consume::validate_must_consume`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use super::consume::{ConsumeViolation, ConsumeViolationKind, MustConsumeSpec, ReadCtx};
use super::consume_ctrl::Site;
use super::state_graph::canon_val;
use crate::facts::ZirType;
use crate::ir::{ApplyTarget, NodeId, NodeKind, Region, RegionId, ValueId, ZirModule};
use crate::validate::for_each_child_region;

pub(super) struct HubLayout {
    base: Vec<usize>,
    len: Vec<usize>,
    total_nodes: usize,
}

impl HubLayout {
    fn build(m: &ZirModule) -> Self {
        let mut base = Vec::with_capacity(m.regions.len());
        let mut len = Vec::with_capacity(m.regions.len());
        let mut next = m.values.len();
        for (_, reg) in m.regions.iter_enumerated() {
            let mut arity = reg.results.len();
            for &nid in &reg.nodes {
                if matches!(m.nodes.as_slice()[nid.index()].kind, NodeKind::Return) {
                    arity = arity.max(m.node_inputs(nid).unwrap_or(&[]).len());
                }
            }
            base.push(next);
            len.push(arity);
            next += arity;
        }
        Self {
            base,
            len,
            total_nodes: next,
        }
    }

    pub(super) fn slot(&self, rid: RegionId, idx: usize) -> Option<usize> {
        let r = rid.index();
        (idx < self.len[r]).then_some(self.base[r] + idx)
    }
}

/// Propagates `mustConsume` spec indices across every RVSDG value-forwarding
/// edge (`LoadParam`, `Apply::Direct`, `Gamma`, `Theta`, `ElseHandle`, `Lambda`,
/// and `Return`) in `O(V + E)` without native recursion, reverse result smearing,
/// or leaking resource tags into an authorized consumer's / `onAbort` handler's body.
pub(super) fn propagate_must_consume_tags(
    m: &ZirModule,
    spec_by_tag: &FastHashMap<SymId, usize>,
    specs: &[MustConsumeSpec],
    consumer_sets: &[FastHashSet<SymId>],
) -> Vec<Option<usize>> {
    let hubs = HubLayout::build(m);
    let val_count = m.values.len();
    let mut node_spec = vec![None; hubs.total_nodes];
    for (i, fact) in m.edge_facts.iter().enumerate() {
        if let ZirType::State(tag) = fact.ty {
            node_spec[i] = spec_by_tag.get(&tag).copied();
        }
    }
    let mut adj: Vec<Vec<(usize, Option<SymId>)>> = vec![Vec::new(); hubs.total_nodes];
    for (rid, reg) in m.regions.iter_enumerated() {
        for (j, &rv) in reg.results.iter().enumerate() {
            if let Some(h) = hubs.slot(rid, j) {
                adj[rv.index()].push((h, None));
            }
        }
        for &nid in &reg.nodes {
            collect_node_tag_edges(m, rid, reg, nid, &hubs, &mut adj);
        }
    }
    let mut work: Vec<usize> = node_spec
        .iter()
        .enumerate()
        .filter_map(|(i, s)| s.map(|_| i))
        .collect();
    while let Some(u) = work.pop() {
        let Some(spec_idx) = node_spec[u] else {
            continue;
        };
        for &(v, gate) in &adj[u] {
            if let Some(cname) = gate
                && (consumer_sets[spec_idx].contains(&cname)
                    || specs[spec_idx].on_abort == Some(cname))
            {
                continue;
            }
            if node_spec[v].is_none() {
                node_spec[v] = Some(spec_idx);
                work.push(v);
            }
        }
    }
    node_spec.truncate(val_count);
    node_spec
}

fn collect_node_tag_edges(
    m: &ZirModule,
    rid: RegionId,
    reg: &Region,
    nid: NodeId,
    hubs: &HubLayout,
    adj: &mut [Vec<(usize, Option<SymId>)>],
) {
    let ins = m.node_inputs(nid).unwrap_or(&[]);
    let outs = m.node_outputs(nid).unwrap_or(&[]);
    match m.nodes.as_slice()[nid.index()].kind {
        NodeKind::LoadParam { index } => {
            if let (Some(&pv), Some(&out)) = (reg.params.get(index as usize), outs.first()) {
                adj[pv.index()].push((out.index(), None));
                adj[out.index()].push((pv.index(), None));
            }
        }
        NodeKind::Return => {
            for (j, &rv) in ins.iter().enumerate() {
                if let Some(h) = hubs.slot(rid, j) {
                    adj[rv.index()].push((h, None));
                }
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            let fdef = &m.funcs.as_slice()[callee.index()];
            add_tag_edges(
                m,
                fdef.body,
                ins,
                outs,
                (0, 0, false, Some(fdef.name)),
                hubs,
                adj,
            );
        }
        kind @ (NodeKind::Gamma { branches } | NodeKind::ParBool { branches, .. }) => {
            let fwd = crate::par_fork_io::par_node_fwd_inputs(kind, ins);
            let brs = m.gamma_branches(branches).unwrap_or(&[]);
            if crate::port_ops::atom_bubble_guarded_val(m, nid, brs).is_some() {
                add_tag_edges(m, brs[0], fwd, outs, (0, 0, false, None), hubs, adj);
                add_tag_edges(
                    m,
                    brs[1],
                    fwd,
                    outs.get(1..).unwrap_or(&[]),
                    (0, 1, false, None),
                    hubs,
                    adj,
                );
            } else {
                for &br in brs {
                    add_tag_edges(m, br, fwd, outs, (0, 0, false, None), hubs, adj);
                }
            }
        }
        kind @ (NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. }) => {
            super::par_fork_consume::add_par_or_dag_tag_edges(m, kind, ins, outs, hubs, adj);
        }
        NodeKind::Theta { body } => {
            add_tag_edges(m, body, ins, outs, (0, 1, true, None), hubs, adj);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            add_tag_edges(m, body, ins, outs, (0, 0, false, None), hubs, adj);
            let arms = m.else_arms(arms).unwrap_or(&[]);
            for hr in arms.iter().map(|a| a.handler).chain(default_arm) {
                add_tag_edges(m, hr, ins, outs, (1, 0, false, None), hubs, adj);
            }
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => add_tag_edges(
            m,
            body,
            ins,
            &[],
            (param_count as usize, 0, false, None),
            hubs,
            adj,
        ),
        _ => {}
    }
}

fn add_tag_edges(
    m: &ZirModule,
    child: RegionId,
    fwd: &[ValueId],
    outs: &[ValueId],
    cfg: (usize, usize, bool, Option<SymId>),
    hubs: &HubLayout,
    adj: &mut [Vec<(usize, Option<SymId>)>],
) {
    let (p_off, r_off, back, gate) = cfg;
    let creg = &m.regions.as_slice()[child.index()];
    for (i, &fv) in fwd.iter().enumerate() {
        if let Some(&pv) = creg.params.get(p_off + i) {
            adj[fv.index()].push((pv.index(), gate));
            if m.edge_fact(fv).is_some_and(|f| f.ty == ZirType::Unknown) {
                adj[pv.index()].push((fv.index(), None));
            }
        }
    }
    let slot_count = hubs.len[child.index()].saturating_sub(r_off);
    for j in 0..slot_count {
        let Some(hub) = hubs.slot(child, r_off + j) else {
            continue;
        };
        if let Some(&ov) = outs.get(j) {
            adj[hub].push((ov.index(), None));
        }
        if back && let Some(&pv) = creg.params.get(j) {
            adj[hub].push((pv.index(), None));
        }
    }
}

/// Orders top-level function root regions in iterative DFS post-order over the
/// direct call graph so helper callees are summarized before their callers.
pub(super) fn order_func_roots_callees_first(m: &ZirModule) -> Vec<RegionId> {
    let fcount = m.funcs.len();
    let mut reg_owner = vec![usize::MAX; m.regions.len()];
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); fcount];
    for (fidx, fdef) in m.funcs.as_slice().iter().enumerate() {
        let mut stack = vec![fdef.body];
        while let Some(rid) = stack.pop() {
            if reg_owner[rid.index()] != usize::MAX {
                continue;
            }
            reg_owner[rid.index()] = fidx;
            for &nid in &m.regions.as_slice()[rid.index()].nodes {
                let kind = m.nodes.as_slice()[nid.index()].kind;
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(target),
                } = kind
                {
                    callees[fidx].push(target.index());
                }
                let _ = for_each_child_region(m, kind, |child, _| {
                    stack.push(child);
                    Ok(())
                });
            }
        }
    }
    let mut visited = vec![0u8; fcount];
    let mut order = Vec::with_capacity(fcount);
    for start in 0..fcount {
        if visited[start] != 0 {
            continue;
        }
        let mut stack = vec![(start, false)];
        while let Some((fidx, expanded)) = stack.pop() {
            if expanded {
                order.push(m.funcs.as_slice()[fidx].body);
                continue;
            }
            if visited[fidx] != 0 {
                continue;
            }
            visited[fidx] = 1;
            stack.push((fidx, true));
            for &callee in &callees[fidx] {
                if visited[callee] == 0 {
                    stack.push((callee, false));
                }
            }
        }
    }
    order
}

pub(super) fn partition_region_vals(
    m: &ZirModule,
    rid: RegionId,
    params: &[ValueId],
    mut vals: FastHashSet<ValueId>,
) -> (FastHashSet<usize>, FastHashSet<ValueId>) {
    let param_indices = params
        .iter()
        .enumerate()
        .filter_map(|(i, &pv)| vals.contains(&pv).then_some(i))
        .collect();
    let reg = &m.regions.as_slice()[rid.index()];
    if vals.len() <= reg.params.len() + reg.nodes.len() {
        let outer = vals
            .into_iter()
            .filter(|&v| m.values.as_slice()[v.index()].region != rid)
            .collect();
        return (param_indices, outer);
    }
    for &pv in &reg.params {
        vals.remove(&pv);
    }
    for &nid in &reg.nodes {
        for &ov in m.node_outputs(nid).unwrap_or(&[]) {
            vals.remove(&ov);
        }
    }
    (param_indices, vals)
}

pub(super) fn check_exposed_outputs(
    ctx: &ReadCtx<'_>,
    site: Site,
    expected_slots: &[Option<usize>],
    outs: &[ValueId],
    fallback_val: ValueId,
    violations: &mut Vec<ConsumeViolation>,
) {
    for (j, &slot_spec) in expected_slots.iter().enumerate() {
        let Some(spec_idx) = slot_spec else {
            continue;
        };
        if outs.get(j).and_then(|&ov| ctx.spec_of(ov)) != Some(spec_idx) {
            let v = outs.get(j).copied().unwrap_or(fallback_val);
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::UnconsumedAtExit,
                site.rid,
                site.nid,
                v,
            );
        }
    }
}

fn record_slot_mismatch(
    ctx: &ReadCtx<'_>,
    site: Site,
    sa: Option<usize>,
    sb: Option<usize>,
    av: Option<ValueId>,
    bv: Option<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    if sa != sb
        && let Some(spec_idx) = sa.or(sb)
    {
        let v = if sa.is_some() { av } else { bv }.unwrap_or(ValueId(0));
        ctx.record(
            violations,
            spec_idx,
            ConsumeViolationKind::BranchConsumptionMismatch,
            site.rid,
            site.nid,
            v,
        );
    }
}

pub(super) fn check_val_slice_agreement(
    ctx: &ReadCtx<'_>,
    site: Site,
    a_vals: &[ValueId],
    b_vals: &[ValueId],
    violations: &mut Vec<ConsumeViolation>,
) {
    for j in 0..a_vals.len().max(b_vals.len()) {
        let av = a_vals.get(j).copied();
        let bv = b_vals.get(j).copied();
        record_slot_mismatch(
            ctx,
            site,
            av.and_then(|v| ctx.spec_of(v)),
            bv.and_then(|v| ctx.spec_of(v)),
            av,
            bv,
            violations,
        );
    }
}

pub(super) fn check_slot_agreement(
    ctx: &ReadCtx<'_>,
    site: Site,
    a_specs: &[Option<usize>],
    b_specs: &[Option<usize>],
    a_vals: &[ValueId],
    b_vals: &[ValueId],
    violations: &mut Vec<ConsumeViolation>,
) {
    for j in 0..a_specs.len().max(b_specs.len()) {
        record_slot_mismatch(
            ctx,
            site,
            a_specs.get(j).copied().flatten(),
            b_specs.get(j).copied().flatten(),
            a_vals.get(j).copied(),
            b_vals.get(j).copied(),
            violations,
        );
    }
}

pub(super) fn check_exit_returns(
    ctx: &ReadCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    vals: &[ValueId],
    consumed: &FastHashSet<ValueId>,
    returned: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let mut seen_here = FastHashSet::default();
    for &raw_v in vals {
        let Some(spec_idx) = ctx.spec_of(raw_v) else {
            continue;
        };
        let cv = canon_val(ctx.m, raw_v);
        if consumed.contains(&cv) || !seen_here.insert(cv) {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::DoubleConsumed,
                rid,
                nid,
                raw_v,
            );
        } else {
            returned.insert(cv);
        }
    }
}

/// Validates linear `mustConsume` operands on `NodeKind::PortCall { op: PortOp::Sync }`:
/// authorizes `storeCommit`/`storeRollback` as consumers and `storeGet`/`storePut`/`storeDelete`
/// as pre-consumption borrows on slot `3`, rejecting all other uses as `PackedIntoPrimitive`.
pub(super) fn check_port_sync_consume(
    ctx: &ReadCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    ins: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let sync_op = crate::port_ops::port_sync_op_code(ctx.m, ins);
    for (arg_idx, &v) in ins.iter().enumerate() {
        let Some(s) = ctx.spec_of(v) else {
            continue;
        };
        if arg_idx == 3 && sync_op.is_some_and(crate::port_ops::is_store_txn_consumer) {
            if !consumed.insert(canon_val(ctx.m, v)) {
                ctx.record(
                    violations,
                    s,
                    ConsumeViolationKind::DoubleConsumed,
                    rid,
                    nid,
                    v,
                );
            }
            continue;
        }
        if arg_idx == 3 && sync_op.is_some_and(crate::port_ops::is_store_txn_borrower) {
            if consumed.contains(&canon_val(ctx.m, v)) {
                ctx.record(
                    violations,
                    s,
                    ConsumeViolationKind::DoubleConsumed,
                    rid,
                    nid,
                    v,
                );
            }
            continue;
        }
        ctx.record(
            violations,
            s,
            ConsumeViolationKind::PackedIntoPrimitive,
            rid,
            nid,
            v,
        );
    }
}

pub(super) fn malformed_module_violation(spec: &MustConsumeSpec) -> ConsumeViolation {
    ConsumeViolation {
        kind: ConsumeViolationKind::UnconsumedAtExit,
        resource_tag: spec.resource_tag,
        region: RegionId(0),
        node: NodeId(0),
        value: ValueId(0),
        else_msg: format!("malformed ZIR module: {}", spec.else_msg),
        consumers: spec.consumers.clone(),
        has_on_abort: spec.on_abort.is_some(),
    }
}
