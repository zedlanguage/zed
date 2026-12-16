//! Certifying entry points for bounded ZIR inlining (`inline_small` / `inline_leaf`)
//! and failure-preserving loop-record SROA (`loop_record_sroa`), emitting
//! independent tiny-TCB [`InlineCert`] and [`SroaCert`] witnesses verified by
//! `zed-verify` (`docs/TODO.md §6.1`).

use std::collections::HashMap;

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_verify::{
    InlineCert, InlineSiteCert, MAX_INLINE_GROWTH_DEN, MAX_INLINE_GROWTH_NUM, SroaCert,
    SroaFoldedGet, SroaSiteCert, SroaSiteKind, SroaSlotMap, build_inline_cert, build_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, FuncId, IdSpan, Node, NodeId, NodeKind, PrimOp,
    RegionId, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType, validate_module,
};

use crate::inline_small::{InlineSmallConfig, InlineSmallStats};
use crate::loop_record_sroa::{LoopRecordSroaReport, sroa_loop_records};

/// Runs bounded single-round direct-call inlining honoring `cfg` and the
/// `<= 1.35x` growth invariant, returning stats and an independently verifiable
/// [`InlineCert`] when at least one call site was inlined.
pub fn inline_small_helpers_certified(
    module: &mut ZirModule,
    cfg: &InlineSmallConfig,
    interner: &Interner,
) -> (InlineSmallStats, Option<InlineCert>) {
    let mut stats = InlineSmallStats::default();
    if module.funcs.is_empty() || validate_module(module).is_err() {
        return (stats, None);
    }
    let before = module.clone();
    let before_nodes = before.nodes.len();
    let unit_cid = ensure_unit_const(module);
    let mut sites = Vec::new();
    let func_count = before.funcs.len();

    for fi in 0..func_count {
        let caller_fid = FuncId(fi as u32);
        let caller_body = before.funcs.as_slice()[caller_fid.index()].body;
        let caller_cs = before.is_cryptosafe_func(caller_fid);
        let call_nodes = collect_direct_calls_in_region(&before, caller_body);
        for (call_nid, callee_fid) in call_nodes {
            if caller_fid == callee_fid || before.is_cryptosafe_func(callee_fid) != caller_cs {
                continue;
            }
            let callee_body = before.funcs.as_slice()[callee_fid.index()].body;
            let callee_reg = &before.regions.as_slice()[callee_body.index()];
            if !callee_is_flat_pure(&before, callee_reg, cfg.max_callee_nodes) {
                continue;
            }
            let next_nodes = module.nodes.len() + callee_reg.nodes.len();
            if before_nodes > 0
                && (next_nodes as u128) * u128::from(MAX_INLINE_GROWTH_DEN)
                    > (before_nodes as u128) * u128::from(MAX_INLINE_GROWTH_NUM)
            {
                continue;
            }
            if let Some(site) = splice_flat_call(
                &before,
                module,
                caller_fid,
                callee_fid,
                caller_body,
                callee_body,
                call_nid,
                unit_cid,
            ) {
                stats.inlined_calls += 1;
                sites.push(site);
            }
        }
    }

    if !sites.is_empty() {
        module.ddg_ranks.clear();
    }
    if sites.is_empty() || validate_module(module).is_err() {
        *module = before;
        return (InlineSmallStats::default(), None);
    }
    let cert = build_inline_cert(&before, module, sites, interner).ok();
    (stats, cert)
}

fn ensure_unit_const(module: &mut ZirModule) -> ConstId {
    for (cid, val) in module.consts.iter_enumerated() {
        if *val == ConstVal::Unit {
            return cid;
        }
    }
    module.consts.push(ConstVal::Unit)
}

fn collect_direct_calls_in_region(module: &ZirModule, rid: RegionId) -> Vec<(NodeId, FuncId)> {
    let mut out = Vec::new();
    for &nid in &module.regions.as_slice()[rid.index()].nodes {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = module.nodes.as_slice()[nid.index()].kind
        {
            out.push((nid, callee));
        }
    }
    out
}

fn callee_is_flat_pure(module: &ZirModule, reg: &zed_zir::Region, max_nodes: usize) -> bool {
    !reg.nodes.is_empty()
        && reg.nodes.len() <= max_nodes
        && reg.nodes.iter().all(|&nid| {
            matches!(
                module.nodes.as_slice()[nid.index()].kind,
                NodeKind::Const(_) | NodeKind::Prim(_)
            )
        })
}

#[expect(
    clippy::too_many_arguments,
    reason = "splicing a single direct call site needs caller/callee handles"
)]
fn splice_flat_call(
    before: &ZirModule,
    after: &mut ZirModule,
    caller_func: FuncId,
    callee_func: FuncId,
    caller_region: RegionId,
    callee_body: RegionId,
    call_node: NodeId,
    unit_cid: ConstId,
) -> Option<InlineSiteCert> {
    let callee_reg = &before.regions.as_slice()[callee_body.index()];
    let arg_values = before.node_inputs(call_node).unwrap_or(&[]).to_vec();
    let after_args = after.node_inputs(call_node).unwrap_or(&[]).to_vec();
    let call_outputs = before.node_outputs(call_node).unwrap_or(&[]).to_vec();

    let mut vmap_tbl: HashMap<u32, ValueId> = HashMap::new();
    let mut value_map = Vec::new();
    for (&param, &arg) in callee_reg.params.iter().zip(after_args.iter()) {
        vmap_tbl.insert(param.0, arg);
        value_map.push((param, arg));
    }

    let mut spliced_nodes = Vec::with_capacity(callee_reg.nodes.len());
    for &cnid in &callee_reg.nodes {
        let cnode = before.nodes.as_slice()[cnid.index()];
        let c_ins = before.node_inputs(cnid).unwrap_or(&[]);
        let c_outs = before.node_outputs(cnid).unwrap_or(&[]);
        let s_ins: Vec<ValueId> = c_ins
            .iter()
            .map(|v| vmap_tbl.get(&v.0).copied().unwrap_or(*v))
            .collect();
        let in_start = after.value_pool.len() as u32;
        after.value_pool.extend_from_slice(&s_ins);
        let in_span = IdSpan::new(in_start, s_ins.len() as u32);

        let new_nid = NodeId(after.nodes.len() as u32);
        let mut s_outs = Vec::with_capacity(c_outs.len());
        for (oi, &co) in c_outs.iter().enumerate() {
            let ef = before.edge_facts[co.index()].clone();
            let new_vid = after.values.push(ValueDef {
                region: caller_region,
                origin: ValueOrigin::NodeOutput {
                    node: new_nid,
                    index: oi as u32,
                },
                name: None,
            });
            after.edge_facts.push(ef);
            vmap_tbl.insert(co.0, new_vid);
            value_map.push((co, new_vid));
            s_outs.push(new_vid);
        }
        let out_start = after.value_pool.len() as u32;
        after.value_pool.extend_from_slice(&s_outs);
        let out_span = IdSpan::new(out_start, s_outs.len() as u32);

        let span = before
            .node_span(cnid)
            .unwrap_or(zed_span::Span::synthetic());
        after.nodes.push(Node {
            region: caller_region,
            kind: cnode.kind,
            inputs: in_span,
            outputs: out_span,
        });
        after.node_spans.push(span);
        spliced_nodes.push(new_nid);
    }

    let return_values: Vec<ValueId> = callee_reg
        .results
        .iter()
        .map(|v| vmap_tbl.get(&v.0).copied().unwrap_or(*v))
        .collect();

    insert_spliced_and_rewire(
        after,
        caller_region,
        call_node,
        unit_cid,
        &spliced_nodes,
        &call_outputs,
        &return_values,
    );

    let mut preserved_failure_atoms = Vec::new();
    for &rv in &return_values {
        if let Some(ef) = after.edge_facts.get(rv.index()) {
            collect_atoms(&ef.ty, &mut preserved_failure_atoms);
        }
    }
    let cs = before.is_cryptosafe_func(caller_func);
    Some(InlineSiteCert {
        caller_func,
        callee_func,
        call_node,
        caller_region,
        caller_cryptosafe: cs,
        callee_cryptosafe: cs,
        caller_fuel: None,
        callee_fuel: None,
        callee_noinline: false,
        arg_values,
        return_values,
        spliced_nodes,
        value_map,
        region_map: vec![(callee_body, caller_region)],
        preserved_failure_atoms,
    })
}

fn insert_spliced_and_rewire(
    after: &mut ZirModule,
    caller_region: RegionId,
    call_node: NodeId,
    unit_cid: ConstId,
    spliced_nodes: &[NodeId],
    call_outputs: &[ValueId],
    return_values: &[ValueId],
) {
    if let Some(node) = after.nodes.get_mut(call_node) {
        node.kind = NodeKind::Const(unit_cid);
        node.inputs = IdSpan::EMPTY;
    }
    for &co in call_outputs {
        after.edge_facts[co.index()] = EdgeFact::typed(ZirType::Unit);
    }
    if let Some(reg) = after.regions.get_mut(caller_region)
        && let Some(pos) = reg.nodes.iter().position(|&n| n == call_node)
    {
        reg.nodes.splice(pos..pos, spliced_nodes.iter().copied());
    }
    let repl: HashMap<ValueId, ValueId> = call_outputs
        .iter()
        .copied()
        .zip(return_values.iter().copied())
        .collect();
    let input_spans: Vec<IdSpan> = after
        .nodes
        .iter_enumerated()
        .map(|(_, n)| n.inputs)
        .collect();
    for sp in input_spans {
        let start = sp.start as usize;
        let end = start + sp.len as usize;
        for slot in &mut after.value_pool[start..end] {
            if let Some(&nv) = repl.get(slot) {
                *slot = nv;
            }
        }
    }
    if let Some(reg) = after.regions.get_mut(caller_region) {
        for r in &mut reg.results {
            if let Some(&nv) = repl.get(r) {
                *r = nv;
            }
        }
    }
}

fn collect_atoms(ty: &ZirType, out: &mut Vec<SymId>) {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(Some(sym)) => {
                if !out.contains(sym) {
                    out.push(*sym);
                }
            }
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
}

/// Runs [`sroa_loop_records`] and emits an independently verifiable [`SroaCert`]
/// witnessing every direct `RecordMake` and `Gamma` record scalarization.
pub fn sroa_loop_records_certified(
    module: &mut ZirModule,
    interner: &Interner,
) -> (LoopRecordSroaReport, Option<SroaCert>) {
    let before = module.clone();
    let Ok(report) = sroa_loop_records(module) else {
        *module = before;
        return (LoopRecordSroaReport::default(), None);
    };
    if report.record_gets_folded == 0 && report.gammas_split == 0 {
        return (report, None);
    }
    let mut sites = Vec::new();
    for (nid, bnode) in before.nodes.iter_enumerated() {
        match bnode.kind {
            NodeKind::Prim(PrimOp::RecordMake) => {
                if let Some(site) = extract_direct_sroa_site(&before, module, nid, bnode.region) {
                    sites.push(site);
                }
            }
            NodeKind::Gamma { branches } => {
                if let Some(site) =
                    extract_gamma_sroa_site(&before, module, nid, bnode.region, branches)
                {
                    sites.push(site);
                }
            }
            _ => {}
        }
    }
    let cert = if sites.is_empty() {
        None
    } else {
        build_sroa_cert(&before, module, sites, interner).ok()
    };
    (report, cert)
}

fn extract_direct_sroa_site(
    before: &ZirModule,
    after: &ZirModule,
    nid: NodeId,
    region: RegionId,
) -> Option<SroaSiteCert> {
    if !matches!(after.nodes.as_slice()[nid.index()].kind, NodeKind::Const(_)) {
        return None;
    }
    let rec_val = before.node_outputs(nid).unwrap_or(&[])[0];
    let inputs = before.node_inputs(nid).unwrap_or(&[]);
    let mut slots = Vec::with_capacity(inputs.len() / 2);
    for (idx, pair) in inputs.as_chunks::<2>().0.iter().enumerate() {
        let sym = const_atom(before, pair[0])?;
        slots.push(SroaSlotMap {
            field_sym: sym,
            field_index: idx as u32,
            orig_value: pair[1],
            scalar_value: pair[1],
        });
    }
    let folded_gets = collect_folded_gets(before, after, rec_val, &slots);
    if folded_gets.is_empty() {
        return None;
    }
    Some(SroaSiteCert {
        kind: SroaSiteKind::DirectRecordMake,
        region,
        source_node: nid,
        record_value: rec_val,
        slots,
        folded_gets,
        preserved_failure_atoms: Vec::new(),
    })
}

fn extract_gamma_sroa_site(
    before: &ZirModule,
    after: &ZirModule,
    nid: NodeId,
    region: RegionId,
    branches: IdSpan,
) -> Option<SroaSiteCert> {
    let b_outs = before.node_outputs(nid).unwrap_or(&[]);
    let a_outs = after.node_outputs(nid).unwrap_or(&[]);
    if b_outs.len() != 1 || a_outs.len() <= 1 {
        return None;
    }
    let rec_val = b_outs[0];
    let first_br = before.gamma_branches(branches).unwrap_or(&[])[0];
    let first_res = before.regions.as_slice()[first_br.index()].results[0];
    let ValueOrigin::NodeOutput { node: make_nid, .. } =
        before.values.as_slice()[first_res.index()].origin
    else {
        return None;
    };
    let inputs = before.node_inputs(make_nid).unwrap_or(&[]);
    let mut slots = Vec::with_capacity(a_outs.len());
    for (idx, pair) in inputs.as_chunks::<2>().0.iter().enumerate() {
        let sym = const_atom(before, pair[0])?;
        slots.push(SroaSlotMap {
            field_sym: sym,
            field_index: idx as u32,
            orig_value: pair[1],
            scalar_value: a_outs[idx],
        });
    }
    let folded_gets = collect_folded_gets(before, after, rec_val, &slots);
    Some(SroaSiteCert {
        kind: SroaSiteKind::GammaRecordSplit,
        region,
        source_node: nid,
        record_value: rec_val,
        slots,
        folded_gets,
        preserved_failure_atoms: Vec::new(),
    })
}

fn collect_folded_gets(
    before: &ZirModule,
    after: &ZirModule,
    rec_val: ValueId,
    slots: &[SroaSlotMap],
) -> Vec<SroaFoldedGet> {
    let mut out = Vec::new();
    for (nid, node) in before.nodes.iter_enumerated() {
        let NodeKind::Prim(PrimOp::RecordGet(sym)) = node.kind else {
            continue;
        };
        if before.node_inputs(nid) != Some(&[rec_val]) {
            continue;
        }
        if !matches!(
            after.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Const(_))
        ) {
            continue;
        }
        if let Some((si, slot)) = slots.iter().enumerate().find(|(_, s)| s.field_sym == sym) {
            out.push(SroaFoldedGet {
                get_node: nid,
                folded_value: slot.scalar_value,
                slot_index: si as u32,
            });
        }
    }
    out
}

fn const_atom(module: &ZirModule, vid: ValueId) -> Option<SymId> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.as_slice()[vid.index()].origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.as_slice()[node.index()].kind else {
        return None;
    };
    match module.consts.as_slice()[cid.index()] {
        ConstVal::Atom(sym) => Some(sym),
        _ => None,
    }
}
