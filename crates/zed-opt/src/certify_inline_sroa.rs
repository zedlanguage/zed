//! Certifying entry points for bounded ZIR inlining (`inline_small` / `inline_leaf`)
//! and failure-preserving loop-record SROA (`loop_record_sroa`), emitting
//! independent tiny-TCB [`InlineCert`] and [`SroaCert`] witnesses verified by
//! `zed-verify` (`docs/TODO.md §6.1`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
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
use crate::wave_o8_util::rewrite_uses_map_in_region_tree;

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
    for fi in 0..before.funcs.len() {
        let caller_fid = FuncId(fi as u32);
        let caller_body = before.funcs.as_slice()[caller_fid.index()].body;
        let caller_cs = before.is_cryptosafe_func(caller_fid);
        let mut caller_repl: FastHashMap<ValueId, ValueId> = FastHashMap::default();
        for (call_nid, callee_fid) in collect_direct_calls_in_region(&before, caller_body) {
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
                &mut caller_repl,
            ) {
                stats.inlined_calls += 1;
                sites.push(site);
            }
        }
        if !caller_repl.is_empty() {
            let flat: FastHashMap<ValueId, ValueId> = caller_repl
                .keys()
                .map(|&k| (k, resolve_repl(&caller_repl, k)))
                .collect();
            rewrite_uses_map_in_region_tree(module, caller_body, &flat);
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

fn resolve_repl(repl: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..repl.len() {
        match repl.get(&v) {
            Some(&nv) => v = nv,
            None => break,
        }
    }
    v
}

fn clone_callee_nodes(
    before: &ZirModule,
    after: &mut ZirModule,
    caller_region: RegionId,
    callee_reg: &zed_zir::Region,
    vmap_tbl: &mut FastHashMap<u32, ValueId>,
    value_map: &mut Vec<(ValueId, ValueId)>,
) -> Vec<NodeId> {
    let mut spliced = Vec::with_capacity(callee_reg.nodes.len());
    for &cnid in &callee_reg.nodes {
        let cnode = before.nodes.as_slice()[cnid.index()];
        let c_ins = before.node_inputs(cnid).unwrap_or(&[]);
        let c_outs = before.node_outputs(cnid).unwrap_or(&[]);
        let in_start = after.value_pool.len() as u32;
        after.value_pool.extend(
            c_ins
                .iter()
                .map(|v| vmap_tbl.get(&v.0).copied().unwrap_or(*v)),
        );
        let in_span = IdSpan::new(in_start, c_ins.len() as u32);
        let new_nid = NodeId(after.nodes.len() as u32);
        let out_start = after.value_pool.len() as u32;
        for (oi, &co) in c_outs.iter().enumerate() {
            let new_vid = after.values.push(ValueDef {
                region: caller_region,
                origin: ValueOrigin::NodeOutput {
                    node: new_nid,
                    index: oi as u32,
                },
                name: None,
            });
            after.edge_facts.push(before.edge_facts[co.index()].clone());
            vmap_tbl.insert(co.0, new_vid);
            value_map.push((co, new_vid));
            after.value_pool.push(new_vid);
        }
        let out_span = IdSpan::new(out_start, c_outs.len() as u32);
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
        spliced.push(new_nid);
    }
    spliced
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
    caller_repl: &mut FastHashMap<ValueId, ValueId>,
) -> Option<InlineSiteCert> {
    let callee_reg = &before.regions.as_slice()[callee_body.index()];
    let arg_values = before.node_inputs(call_node).unwrap_or(&[]).to_vec();
    let after_args: Vec<ValueId> = after
        .node_inputs(call_node)
        .unwrap_or(&[])
        .iter()
        .map(|&v| resolve_repl(caller_repl, v))
        .collect();
    let call_outputs = before.node_outputs(call_node).unwrap_or(&[]).to_vec();
    let mut vmap_tbl: FastHashMap<u32, ValueId> = FastHashMap::default();
    let mut value_map = Vec::with_capacity(callee_reg.params.len() + callee_reg.nodes.len());
    for (&param, &arg) in callee_reg.params.iter().zip(after_args.iter()) {
        vmap_tbl.insert(param.0, arg);
        value_map.push((param, arg));
    }
    let spliced_nodes = clone_callee_nodes(
        before,
        after,
        caller_region,
        callee_reg,
        &mut vmap_tbl,
        &mut value_map,
    );
    let return_values: Vec<ValueId> = callee_reg
        .results
        .iter()
        .map(|v| vmap_tbl.get(&v.0).copied().unwrap_or(*v))
        .collect();
    if let Some(node) = after.nodes.get_mut(call_node) {
        node.kind = NodeKind::Const(unit_cid);
        node.inputs = IdSpan::EMPTY;
    }
    for &co in &call_outputs {
        after.edge_facts[co.index()] = EdgeFact::typed(ZirType::Unit);
    }
    if let Some(reg) = after.regions.get_mut(caller_region)
        && let Some(pos) = reg.nodes.iter().position(|&n| n == call_node)
    {
        reg.nodes.splice(pos..pos, spliced_nodes.iter().copied());
    }
    for (&co, &rv) in call_outputs.iter().zip(return_values.iter()) {
        caller_repl.insert(co, rv);
    }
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

fn collect_atoms(ty: &ZirType, out: &mut Vec<SymId>) {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(Some(sym)) if !out.contains(sym) => out.push(*sym),
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
}

type FoldedGetIndex = FastHashMap<ValueId, Vec<(NodeId, SymId)>>;

fn index_folded_gets(before: &ZirModule, after: &ZirModule) -> FoldedGetIndex {
    let mut by_rec: FoldedGetIndex = FastHashMap::default();
    for (nid, node) in before.nodes.iter_enumerated() {
        let NodeKind::Prim(PrimOp::RecordGet(sym)) = node.kind else {
            continue;
        };
        let Some(&[rec_val]) = before.node_inputs(nid) else {
            continue;
        };
        if matches!(
            after.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Const(_))
        ) {
            by_rec.entry(rec_val).or_default().push((nid, sym));
        }
    }
    by_rec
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
    let folded_index = index_folded_gets(&before, module);
    let mut sites = Vec::new();
    for (nid, bnode) in before.nodes.iter_enumerated() {
        let site = match bnode.kind {
            NodeKind::Prim(PrimOp::RecordMake) => {
                extract_direct_sroa_site(&before, module, nid, bnode.region, &folded_index)
            }
            NodeKind::Gamma { branches } => {
                extract_gamma_sroa_site(&before, module, nid, bnode.region, branches, &folded_index)
            }
            _ => None,
        };
        if let Some(s) = site {
            sites.push(s);
        }
    }
    let cert = (!sites.is_empty())
        .then(|| build_sroa_cert(&before, module, sites, interner).ok())
        .flatten();
    (report, cert)
}

fn extract_direct_sroa_site(
    before: &ZirModule,
    after: &ZirModule,
    nid: NodeId,
    region: RegionId,
    folded_index: &FoldedGetIndex,
) -> Option<SroaSiteCert> {
    if !matches!(after.nodes.as_slice()[nid.index()].kind, NodeKind::Const(_)) {
        return None;
    }
    let rec_val = *before.node_outputs(nid).unwrap_or(&[]).first()?;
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
    let folded_gets = collect_folded_gets(folded_index, rec_val, &slots);
    (!folded_gets.is_empty()).then_some(SroaSiteCert {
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
    folded_index: &FoldedGetIndex,
) -> Option<SroaSiteCert> {
    let b_outs = before.node_outputs(nid).unwrap_or(&[]);
    let a_outs = after.node_outputs(nid).unwrap_or(&[]);
    if b_outs.len() != 1 || a_outs.is_empty() || a_outs == b_outs {
        return None;
    }
    let rec_val = b_outs[0];
    let first_br = *before.gamma_branches(branches).unwrap_or(&[]).first()?;
    let first_res = *before.regions.as_slice()[first_br.index()]
        .results
        .first()?;
    let ValueOrigin::NodeOutput { node: make_nid, .. } =
        before.values.as_slice()[first_res.index()].origin
    else {
        return None;
    };
    let after_br_res = &after.regions.as_slice()[first_br.index()].results;
    if after_br_res.len() != a_outs.len() {
        return None;
    }
    let fields: Vec<(u32, SymId, ValueId)> = before
        .node_inputs(make_nid)
        .unwrap_or(&[])
        .as_chunks::<2>()
        .0
        .iter()
        .enumerate()
        .map(|(i, p)| Some((i as u32, const_atom(before, p[0])?, p[1])))
        .collect::<Option<_>>()?;
    if a_outs.len() != fields.len() {
        return None;
    }
    let mut live_syms = Vec::new();
    for &(_, sym) in folded_index.get(&rec_val).map_or(&[][..], Vec::as_slice) {
        if !live_syms.contains(&sym) {
            live_syms.push(sym);
        }
    }
    let mut used = vec![false; fields.len()];
    let mut slots = Vec::with_capacity(a_outs.len());
    for (out_idx, (&a_out, &after_val)) in a_outs.iter().zip(after_br_res.iter()).enumerate() {
        let pref = live_syms.get(out_idx).copied();
        let mut chosen = None;
        for (i, &(_, s, v)) in fields.iter().enumerate() {
            if !used[i] && v == after_val {
                chosen = Some(i);
                if pref == Some(s) {
                    break;
                }
            }
        }
        let pos = chosen?;
        used[pos] = true;
        let (field_index, field_sym, orig_value) = fields[pos];
        slots.push(SroaSlotMap {
            field_sym,
            field_index,
            orig_value,
            scalar_value: a_out,
        });
    }
    let folded_gets = collect_folded_gets(folded_index, rec_val, &slots);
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
    folded_index: &FoldedGetIndex,
    rec_val: ValueId,
    slots: &[SroaSlotMap],
) -> Vec<SroaFoldedGet> {
    let mut out = Vec::new();
    for &(nid, sym) in folded_index.get(&rec_val).map_or(&[][..], Vec::as_slice) {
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
