//! Escape analysis and origin tracing for stack-allocated non-escaping arrays
//! (`ssa_fast_loop_stack` escape-analysis submodule).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

fn track(v: ValueId, tracked: &mut FastHashSet<ValueId>, queue: &mut Vec<ValueId>) {
    if tracked.insert(v) {
        queue.push(v);
    }
}

pub(crate) fn track_opt(
    v: Option<&ValueId>,
    tracked: &mut FastHashSet<ValueId>,
    queue: &mut Vec<ValueId>,
) {
    if let Some(&id) = v {
        track(id, tracked, queue);
    }
}

/// Returns `true` if `root_vid` (and all values transitively derived from it
/// through `Theta`/`Gamma`/`RecordMake`->`RecordGet`) never escapes the
/// enclosing function's body region.
pub(crate) fn is_non_escaping_array(
    zir: &ZirModule,
    start_region: RegionId,
    root_vid: ValueId,
) -> bool {
    let fn_region = find_enclosing_fn_region(zir, start_region);
    let mut tracked: FastHashSet<ValueId> = FastHashSet::default();
    let mut queue: Vec<ValueId> = vec![root_vid];
    tracked.insert(root_vid);

    let mut all_regions = Vec::new();
    collect_descendant_regions(zir, fn_region, &mut all_regions);
    let mut use_nodes: FastHashMap<ValueId, Vec<NodeId>> = FastHashMap::default();
    let mut res_regs: FastHashMap<ValueId, Vec<RegionId>> = FastHashMap::default();
    for &rid in &all_regions {
        if let Some(reg) = zir.regions.get(rid) {
            for &nid in &reg.nodes {
                for &iv in zir.node_inputs(nid).unwrap_or(&[]) {
                    use_nodes.entry(iv).or_default().push(nid);
                }
            }
            if rid != fn_region {
                for &rv in &reg.results {
                    res_regs.entry(rv).or_default().push(rid);
                }
            }
        }
    }
    let fn_results = zir.regions.get(fn_region).map_or(&[][..], |r| &r.results);
    while let Some(v) = queue.pop() {
        if fn_results.contains(&v) {
            return false;
        }
        if let Some(nids) = use_nodes.get(&v) {
            for &nid in nids {
                let ins = zir.node_inputs(nid).unwrap_or(&[]);
                let outs = zir.node_outputs(nid).unwrap_or(&[]);
                let ok = zir.nodes.get(nid).is_some_and(|n| {
                    check_node_use(
                        zir,
                        &all_regions,
                        n.kind,
                        ins,
                        outs,
                        v,
                        &mut tracked,
                        &mut queue,
                    )
                });
                if !ok {
                    return false;
                }
            }
        }
        if let Some(rids) = res_regs.get(&v) {
            for &rid in rids {
                if !track_region_exit_users(zir, &all_regions, rid, v, &mut tracked, &mut queue) {
                    return false;
                }
            }
        }
    }
    true
}

fn track_region_param_fwd(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    v: ValueId,
    tracked: &mut FastHashSet<ValueId>,
    queue: &mut Vec<ValueId>,
) {
    let params = zir.regions.get(rid).map_or(&[][..], |r| &r.params);
    for (idx, &inp) in fwd.iter().enumerate() {
        if inp == v {
            track_opt(params.get(idx), tracked, queue);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks one ZIR node use for array escape and propagates tracked aliases"
)]
fn check_node_use(
    zir: &ZirModule,
    all_regions: &[RegionId],
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    v: ValueId,
    tracked: &mut FastHashSet<ValueId>,
    queue: &mut Vec<ValueId>,
) -> bool {
    match kind {
        NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArrayLen) => ins.first().copied() == Some(v),
        NodeKind::Prim(PrimOp::ArrayPush) => {
            if ins.first().copied() != Some(v) || ins.get(1).copied() == Some(v) {
                return false;
            }
            for &ov in outs {
                track(ov, tracked, queue);
            }
            true
        }
        NodeKind::Prim(PrimOp::RecordMake) => {
            let Some(&rec_out) = outs.first() else {
                return false;
            };
            record_only_projected_locally(zir, all_regions, rec_out, tracked, queue)
        }
        NodeKind::Theta { body: tb } => {
            let tparams = zir.regions.get(tb).map_or(&[][..], |r| &r.params);
            for (idx, &inp) in ins.iter().enumerate() {
                if inp == v {
                    track_opt(tparams.get(idx), tracked, queue);
                    track_opt(outs.get(idx), tracked, queue);
                }
            }
            true
        }
        NodeKind::Gamma { branches } => {
            if ins.first().copied() == Some(v) {
                return false;
            }
            let fwd = ins.get(1..).unwrap_or(&[]);
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                track_region_param_fwd(zir, br, fwd, v, tracked, queue);
            }
            outs.iter().for_each(|&ov| track(ov, tracked, queue));
            true
        }
        NodeKind::ElseHandle {
            body: eb,
            arms,
            default_arm,
        } => {
            track_region_param_fwd(zir, eb, ins, v, tracked, queue);
            for a in zir.else_arms(arms).unwrap_or(&[]) {
                track_region_param_fwd(zir, a.handler, ins, v, tracked, queue);
            }
            if let Some(da) = default_arm {
                track_region_param_fwd(zir, da, ins, v, tracked, queue);
            }
            outs.iter().for_each(|&ov| track(ov, tracked, queue));
            true
        }
        _ => false,
    }
}

fn find_enclosing_fn_region(zir: &ZirModule, start: RegionId) -> RegionId {
    for body in (0..zir.funcs.len())
        .filter_map(|i| zir.funcs.get(zed_zir::FuncId(i as u32)).map(|f| f.body))
    {
        let mut regs = Vec::new();
        collect_descendant_regions(zir, body, &mut regs);
        if regs.contains(&start) {
            return body;
        }
    }
    for idx in 0..zir.nodes.len() {
        if let Some(NodeKind::Lambda { body, .. }) =
            zir.nodes.get(NodeId(idx as u32)).map(|n| n.kind)
        {
            let mut regs = Vec::new();
            collect_descendant_regions(zir, body, &mut regs);
            if regs.contains(&start) {
                return body;
            }
        }
    }
    start
}

fn collect_descendant_regions(zir: &ZirModule, rid: RegionId, out: &mut Vec<RegionId>) {
    out.push(rid);
    for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
        match zir.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Theta { body }) => collect_descendant_regions(zir, body, out),
            Some(
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. },
            ) => {
                for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                    collect_descendant_regions(zir, br, out);
                }
            }
            Some(NodeKind::DagSchedule { chunks, .. }) => {
                for &ch in zir.gamma_branches(chunks).unwrap_or(&[]) {
                    collect_descendant_regions(zir, ch, out);
                }
            }
            Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) => {
                collect_descendant_regions(zir, body, out);
                for a in zir.else_arms(arms).unwrap_or(&[]) {
                    collect_descendant_regions(zir, a.handler, out);
                }
                if let Some(da) = default_arm {
                    collect_descendant_regions(zir, da, out);
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn record_only_projected_locally(
    zir: &ZirModule,
    all_regions: &[RegionId],
    rec_out: ValueId,
    tracked: &mut FastHashSet<ValueId>,
    queue: &mut Vec<ValueId>,
) -> bool {
    for &rid in all_regions {
        let Some(reg) = zir.regions.get(rid) else {
            return false;
        };
        if reg.results.contains(&rec_out) {
            return false;
        }
        for &nid in &reg.nodes {
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            if !ins.contains(&rec_out) {
                continue;
            }
            if !matches!(
                zir.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::RecordGet(_)))
            ) {
                return false;
            }
            for &ov in zir.node_outputs(nid).unwrap_or(&[]) {
                track(ov, tracked, queue);
            }
        }
    }
    true
}

pub(crate) fn track_region_exit_users(
    zir: &ZirModule,
    all_regions: &[RegionId],
    child_rid: RegionId,
    v: ValueId,
    tracked: &mut FastHashSet<ValueId>,
    queue: &mut Vec<ValueId>,
) -> bool {
    let Some(creg) = zir.regions.get(child_rid) else {
        return false;
    };
    let pos_list: Vec<usize> = creg
        .results
        .iter()
        .enumerate()
        .filter_map(|(i, &r)| (r == v).then_some(i))
        .collect();
    let mut matched = false;
    for &prid in all_regions {
        for &nid in zir.regions.get(prid).map_or(&[][..], |r| &r.nodes) {
            let outs = zir.node_outputs(nid).unwrap_or(&[]);
            match zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Theta { body }) if body == child_rid => {
                    matched = true;
                    for &p in &pos_list {
                        let Some(k) = p.checked_sub(1) else {
                            return false;
                        };
                        track_opt(outs.get(k), tracked, queue);
                        track_opt(creg.params.get(k), tracked, queue);
                    }
                }
                Some(NodeKind::Gamma { branches })
                    if zir
                        .gamma_branches(branches)
                        .is_some_and(|bs| bs.contains(&child_rid)) =>
                {
                    matched = true;
                    for &p in &pos_list {
                        track_opt(outs.get(p), tracked, queue);
                    }
                }
                Some(NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                }) if body == child_rid
                    || default_arm == Some(child_rid)
                    || zir
                        .else_arms(arms)
                        .is_some_and(|al| al.iter().any(|a| a.handler == child_rid)) =>
                {
                    matched = true;
                    for &p in &pos_list {
                        track_opt(outs.get(p), tracked, queue);
                    }
                }
                _ => {}
            }
        }
    }
    matched
}

/// Returns `true` if `vid` traces back (through `Gamma` / `RecordGet(RecordMake)` / `ElseHandle`)
/// to a uniquely owned stack-allocated 1D flat array in `stack_uniq_vids`.
pub(crate) fn is_stack_uniq_source(
    zir: &ZirModule,
    stack_uniq_vids: &FastHashSet<ValueId>,
    vid: ValueId,
) -> bool {
    is_stack_uniq_rec(zir, stack_uniq_vids, vid, 8)
}

fn is_stack_uniq_rec(
    zir: &ZirModule,
    stack_uniq_vids: &FastHashSet<ValueId>,
    vid: ValueId,
    depth: u8,
) -> bool {
    if stack_uniq_vids.contains(&vid) {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let Some(origin) = zir.values.get(vid).map(|v| v.origin) else {
        return false;
    };
    match origin {
        ValueOrigin::RegionParam { region, index } => trace_gamma_param_input(zir, region, index)
            .is_some_and(|pv| is_stack_uniq_rec(zir, stack_uniq_vids, pv, depth - 1)),
        ValueOrigin::NodeOutput { node, index } => {
            zir.nodes.get(node).is_some_and(|n| match n.kind {
                NodeKind::Gamma { branches } => zir.gamma_branches(branches).is_some_and(|bs| {
                    let mut saw_stack = false;
                    !bs.is_empty()
                        && bs.iter().all(|&br| {
                            zir.regions
                                .get(br)
                                .and_then(|r| r.results.get(index as usize))
                                .is_some_and(|&rv| {
                                    if is_stack_uniq_rec(zir, stack_uniq_vids, rv, depth - 1) {
                                        saw_stack = true;
                                        true
                                    } else {
                                        is_empty_array_origin(zir, rv)
                                    }
                                })
                        })
                        && saw_stack
                }),
                NodeKind::ElseHandle { body, .. } => zir
                    .regions
                    .get(body)
                    .and_then(|r| r.results.get(index as usize))
                    .is_some_and(|&rv| is_stack_uniq_rec(zir, stack_uniq_vids, rv, depth - 1)),
                NodeKind::Prim(PrimOp::RecordGet(field)) => zir
                    .node_inputs(node)
                    .and_then(|s| s.first())
                    .is_some_and(|&rec_v| {
                        record_field_is_stack_uniq(zir, stack_uniq_vids, rec_v, field, depth - 1)
                    }),
                _ => false,
            })
        }
    }
}

fn record_field_is_stack_uniq(
    zir: &ZirModule,
    stack_uniq_vids: &FastHashSet<ValueId>,
    rec_v: ValueId,
    field: zed_intern::SymId,
    depth: u8,
) -> bool {
    if depth == 0 {
        return false;
    }
    let Some(ValueOrigin::NodeOutput { node: rnode, index }) =
        zir.values.get(rec_v).map(|v| v.origin)
    else {
        return false;
    };
    zir.nodes.get(rnode).is_some_and(|rn| match rn.kind {
        NodeKind::Prim(PrimOp::RecordMake) => zir.node_inputs(rnode).is_some_and(|rins| {
            rins.as_chunks::<2>().0.iter().any(|pair| {
                matches!(
                    zir.values.get(pair[0]).map(|v| v.origin),
                    Some(ValueOrigin::NodeOutput { node: kn, .. })
                        if matches!(
                            zir.nodes.get(kn).map(|n| n.kind),
                            Some(NodeKind::Const(cid))
                                if matches!(
                                    zir.const_val(cid),
                                    Some(zed_zir::ConstVal::Atom(sym)) if *sym == field
                                )
                        )
                ) && is_stack_uniq_rec(zir, stack_uniq_vids, pair[1], depth - 1)
            })
        }),
        NodeKind::Gamma { branches } => zir.gamma_branches(branches).is_some_and(|bs| {
            !bs.is_empty()
                && bs.iter().all(|&br| {
                    zir.regions
                        .get(br)
                        .and_then(|r| r.results.get(index as usize))
                        .is_some_and(|&rv| {
                            record_field_is_stack_uniq(zir, stack_uniq_vids, rv, field, depth - 1)
                        })
                })
        }),
        _ => false,
    })
}

pub(crate) fn is_empty_array_origin(zir: &ZirModule, mut vid: ValueId) -> bool {
    for _ in 0..8 {
        let Some(v) = zir.values.get(vid) else {
            return false;
        };
        match v.origin {
            ValueOrigin::NodeOutput { node: mk_nid, .. } => {
                return matches!(
                    zir.nodes.get(mk_nid).map(|n| n.kind),
                    Some(NodeKind::Prim(PrimOp::ArrayMake))
                ) && zir.node_inputs(mk_nid).is_some_and(|ins| ins.is_empty());
            }
            ValueOrigin::RegionParam { region, index } => {
                match trace_gamma_param_input(zir, region, index) {
                    Some(pv) => vid = pv,
                    None => return false,
                }
            }
        }
    }
    false
}

fn trace_gamma_param_input(zir: &ZirModule, region: RegionId, index: u32) -> Option<ValueId> {
    for idx in 0..zir.nodes.len() {
        let nid = NodeId(idx as u32);
        if let Some(NodeKind::Gamma { branches }) = zir.nodes.get(nid).map(|n| n.kind)
            && zir
                .gamma_branches(branches)
                .is_some_and(|bs| bs.contains(&region))
        {
            return zir
                .node_inputs(nid)
                .and_then(|ins| ins.get(index as usize + 1))
                .copied();
        }
    }
    None
}
