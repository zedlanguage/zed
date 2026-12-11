//! `O(V + E)` batched RVSDG canonical fixpoint `Theta` and bounded `Gamma+Theta`
//! emission and compaction for [`crate::converge`] (`0` `unsafe`).

use zed_ds::Id;
use zed_hash::FxHashSet;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Region,
    RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;
use crate::laws::purity_cache::for_each_child_region;

use super::analyze::{ArgSlot, ConvergeTarget, FixpointMatch};
use super::cert::ConvergeError;

/// Rewrites every matched function in `matches` into its exact canonical
/// RVSDG form (unbounded `Theta` or `par.len`-bounded `Gamma+Theta`) in ONE
/// batched `O(V + E)` pass + compaction.
pub(crate) fn apply_convergence_matches(
    module: &ZirModule,
    matches: &[FixpointMatch],
) -> Result<ZirModule, ConvergeError> {
    let mut working = module.clone();
    let mut replaced_node_spans: FxHashSet<Span> = FxHashSet::default();
    let mut replaced_fn_spans: Vec<Span> = Vec::with_capacity(matches.len());
    for m in matches {
        if let Some(func) = working.funcs.get(m.fid) {
            replaced_fn_spans.push(func.span);
            collect_region_node_spans(&working, func.body, &mut replaced_node_spans);
        }
        rewrite_single_func_body(&mut working, m);
    }
    if !replaced_fn_spans.is_empty() {
        let is_stale = |sp: Span| {
            replaced_node_spans.contains(&sp)
                || replaced_fn_spans
                    .iter()
                    .any(|&fsp| sp.file == fsp.file && sp.start >= fsp.start && sp.end <= fsp.end)
        };
        working.theta_plans.retain(|p| !is_stale(p.span));
        working.frame_plans.retain(|p| !is_stale(p.span));
    }
    let mut batch = RewriteBatch::new(&working, 0);
    compact_module(&mut working, &mut batch).map_err(ConvergeError::Opt)
}

fn collect_region_node_spans(module: &ZirModule, root: RegionId, out: &mut FxHashSet<Span>) {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            if let Some(&sp) = module.node_spans.get(nid.index()) {
                out.insert(sp);
            }
            for_each_child_region(module, nid, |ch| stack.push(ch));
        }
    }
}

fn rewrite_single_func_body(module: &mut ZirModule, m: &FixpointMatch) {
    let Some(fbody) = module.funcs.get(m.fid).map(|f| f.body) else {
        return;
    };
    let Some(fn_params) = module.regions.get(fbody).map(|r| r.params.clone()) else {
        return;
    };
    let Some(&cur_param) = fn_params.get(m.cur_param_idx) else {
        return;
    };
    // Clear stale pre-convergence alias annotations (`Shared`/`Borrowed`) left
    // by eliminated uses so downstream alias/reuse planning computes the exact
    // canonical alias class for the rewritten body (sound: `Unknown` is top).
    for &p in &fn_params {
        if let Some(fact) = module.edge_facts.get_mut(p.index()) {
            fact.alias = AliasClass::Unknown;
        }
    }

    let span = Span::synthetic();
    let cur_fact = EdgeFact::typed(m.cur_ty.clone());
    match m.target {
        ConvergeTarget::Unbounded => {
            emit_unbounded_canonical_body(module, fbody, m, &fn_params, cur_param, &cur_fact, span);
        }
        ConvergeTarget::BoundedLen {
            bound_par_idx,
            len_op,
        } => {
            emit_bounded_canonical_body(
                module,
                fbody,
                m,
                (&fn_params, cur_param, bound_par_idx, len_op),
                &cur_fact,
                span,
            );
        }
    }
}

fn emit_unbounded_canonical_body(
    module: &mut ZirModule,
    fbody: RegionId,
    m: &FixpointMatch,
    fn_params: &[ValueId],
    cur_param: ValueId,
    cur_fact: &EdgeFact,
    span: Span,
) {
    let tbody = build_unbounded_theta_body(module, m, fn_params, cur_fact, span);
    let (theta_nid, theta_out) = alloc_node_1out(
        module,
        fbody,
        NodeKind::Theta { body: tbody },
        &[cur_param],
        cur_fact.clone(),
        span,
    );
    let func_ret_nid = alloc_return_node(module, fbody, &[theta_out], span);
    if let Some(freg) = module.regions.get_mut(fbody) {
        freg.nodes = vec![theta_nid, func_ret_nid];
        freg.results = vec![theta_out];
    }
}

fn build_unbounded_theta_body(
    module: &mut ZirModule,
    m: &FixpointMatch,
    fn_params: &[ValueId],
    cur_fact: &EdgeFact,
    span: Span,
) -> RegionId {
    let bool_fact = EdgeFact::typed(ZirType::Bool);
    let tbody = push_empty_region(module, RegionKind::ThetaBody);
    let p_cur = alloc_value(
        module,
        tbody,
        ValueOrigin::RegionParam {
            region: tbody,
            index: 0,
        },
        cur_fact.clone(),
    );
    let call_ins = build_call_ins(&m.call_arg_map, fn_params, p_cur);
    let (apply_nid, next_v) = alloc_node_1out(
        module,
        tbody,
        NodeKind::Apply {
            target: ApplyTarget::Direct(m.step_callee),
        },
        &call_ins,
        cur_fact.clone(),
        span,
    );
    let (ne_nid, cont) = alloc_node_1out(
        module,
        tbody,
        NodeKind::Prim(PrimOp::Ne),
        &[next_v, p_cur],
        bool_fact,
        span,
    );
    let body_ret_nid = alloc_return_node(module, tbody, &[cont, next_v], span);
    if let Some(treg) = module.regions.get_mut(tbody) {
        treg.params = vec![p_cur];
        treg.nodes = vec![apply_nid, ne_nid, body_ret_nid];
        treg.results = vec![cont, next_v];
    }
    tbody
}

fn emit_bounded_canonical_body(
    module: &mut ZirModule,
    fbody: RegionId,
    m: &FixpointMatch,
    spec: (&[ValueId], ValueId, usize, PrimOp),
    cur_fact: &EdgeFact,
    span: Span,
) {
    let (fn_params, cur_param, bound_par_idx, len_op) = spec;
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (len_nid, len_v) = alloc_node_1out(
        module,
        fbody,
        NodeKind::Prim(len_op),
        &[fn_params[bound_par_idx]],
        int_f.clone(),
        span,
    );
    let zero_cid = module.consts.push(ConstVal::Int(Int::from(0)));
    let (z_nid, zero_v) = alloc_node_1out(
        module,
        fbody,
        NodeKind::Const(zero_cid),
        &[],
        int_f.clone(),
        span,
    );
    let (lt0_nid, has_steps) = alloc_node_1out(
        module,
        fbody,
        NodeKind::Prim(PrimOp::Lt),
        &[zero_v, len_v],
        bool_f,
        span,
    );

    let br_zero = push_empty_region(module, RegionKind::GammaBranch);
    let br0_ret = alloc_return_node(module, br_zero, &[cur_param], span);
    if let Some(r0) = module.regions.get_mut(br_zero) {
        r0.nodes = vec![br0_ret];
        r0.results = vec![cur_param];
    }

    let br_run = push_empty_region(module, RegionKind::GammaBranch);
    let tbody = build_bounded_theta_body(module, m, fn_params, len_v, cur_fact, span);
    let (th_nid, th_outs) = alloc_node_2out(
        module,
        br_run,
        NodeKind::Theta { body: tbody },
        &[zero_v, cur_param],
        (int_f, cur_fact.clone()),
        span,
    );
    let br1_ret = alloc_return_node(module, br_run, &[th_outs[1]], span);
    if let Some(r1) = module.regions.get_mut(br_run) {
        r1.nodes = vec![th_nid, br1_ret];
        r1.results = vec![th_outs[1]];
    }

    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.extend_from_slice(&[br_zero, br_run]);
    let branches = IdSpan::new(br_start, 2);
    let (g_nid, g_out) = alloc_node_1out(
        module,
        fbody,
        NodeKind::Gamma { branches },
        &[has_steps],
        cur_fact.clone(),
        span,
    );
    let func_ret_nid = alloc_return_node(module, fbody, &[g_out], span);
    if let Some(freg) = module.regions.get_mut(fbody) {
        freg.nodes = vec![len_nid, z_nid, lt0_nid, g_nid, func_ret_nid];
        freg.results = vec![g_out];
    }
}

fn build_bounded_theta_body(
    module: &mut ZirModule,
    m: &FixpointMatch,
    fn_params: &[ValueId],
    len_v: ValueId,
    cur_fact: &EdgeFact,
    span: Span,
) -> RegionId {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let tbody = push_empty_region(module, RegionKind::ThetaBody);
    let p_t = alloc_reg_param(module, tbody, 0, int_f.clone());
    let p_cur = alloc_reg_param(module, tbody, 1, cur_fact.clone());
    let call_ins = build_call_ins(&m.call_arg_map, fn_params, p_cur);
    let apply_kind = NodeKind::Apply {
        target: ApplyTarget::Direct(m.step_callee),
    };
    let (apply_nid, next_v) =
        alloc_node_1out(module, tbody, apply_kind, &call_ins, cur_fact.clone(), span);
    let one_cid = module.consts.push(ConstVal::Int(Int::from(1)));
    let (one_nid, one_v) = alloc_node_1out(
        module,
        tbody,
        NodeKind::Const(one_cid),
        &[],
        int_f.clone(),
        span,
    );
    let (add_nid, next_t) = alloc_prim(module, tbody, PrimOp::Add, &[p_t, one_v], int_f, span);
    let (lt_nid, lt_v) = alloc_prim(
        module,
        tbody,
        PrimOp::Lt,
        &[next_t, len_v],
        bool_f.clone(),
        span,
    );
    let (ne_nid, ne_v) = alloc_prim(
        module,
        tbody,
        PrimOp::Ne,
        &[next_v, p_cur],
        bool_f.clone(),
        span,
    );
    let (and_nid, cont) = alloc_prim(module, tbody, PrimOp::And, &[lt_v, ne_v], bool_f, span);
    let ret_nid = alloc_return_node(module, tbody, &[cont, next_t, next_v], span);
    if let Some(treg) = module.regions.get_mut(tbody) {
        treg.params = vec![p_t, p_cur];
        treg.nodes = vec![
            apply_nid, one_nid, add_nid, lt_nid, ne_nid, and_nid, ret_nid,
        ];
        treg.results = vec![cont, next_t, next_v];
    }
    tbody
}

fn alloc_reg_param(
    module: &mut ZirModule,
    region: RegionId,
    index: u32,
    fact: EdgeFact,
) -> ValueId {
    alloc_value(
        module,
        region,
        ValueOrigin::RegionParam { region, index },
        fact,
    )
}

fn alloc_prim(
    module: &mut ZirModule,
    region: RegionId,
    op: PrimOp,
    inputs: &[ValueId],
    out_fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    alloc_node_1out(module, region, NodeKind::Prim(op), inputs, out_fact, span)
}

fn build_call_ins(map: &[ArgSlot], fn_params: &[ValueId], p_cur: ValueId) -> Vec<ValueId> {
    map.iter()
        .map(|slot| match *slot {
            ArgSlot::OuterParam(idx) => fn_params[idx],
            ArgSlot::CurState => p_cur,
        })
        .collect()
}

fn push_empty_region(module: &mut ZirModule, kind: RegionKind) -> RegionId {
    module.regions.push(Region {
        kind,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })
}

fn alloc_value(
    module: &mut ZirModule,
    region: RegionId,
    origin: ValueOrigin,
    fact: EdgeFact,
) -> ValueId {
    let vid = module.values.push(ValueDef {
        region,
        origin,
        name: None,
    });
    module.edge_facts.push(fact);
    vid
}

fn push_val_span(module: &mut ZirModule, vals: &[ValueId]) -> IdSpan {
    let start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(vals);
    let len = u32::try_from(vals.len()).unwrap_or(u32::MAX);
    IdSpan::new(start, len)
}

fn alloc_node_1out(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    out_fact: EdgeFact,
    span: Span,
) -> (NodeId, ValueId) {
    let in_span = push_val_span(module, inputs);
    let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let out_vid = alloc_value(
        module,
        region,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        out_fact,
    );
    let out_span = push_val_span(module, &[out_vid]);
    let pushed = module.nodes.push(Node {
        kind,
        region,
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(span);
    (pushed, out_vid)
}

fn alloc_node_2out(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    out_facts: (EdgeFact, EdgeFact),
    span: Span,
) -> (NodeId, [ValueId; 2]) {
    let in_span = push_val_span(module, inputs);
    let nid = NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let o0 = alloc_value(
        module,
        region,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        out_facts.0,
    );
    let o1 = alloc_value(
        module,
        region,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 1,
        },
        out_facts.1,
    );
    let out_span = push_val_span(module, &[o0, o1]);
    let pushed = module.nodes.push(Node {
        kind,
        region,
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(span);
    (pushed, [o0, o1])
}

fn alloc_return_node(
    module: &mut ZirModule,
    region: RegionId,
    results: &[ValueId],
    span: Span,
) -> NodeId {
    let in_span = push_val_span(module, results);
    let out_span = IdSpan::new(
        u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX),
        0,
    );
    let nid = module.nodes.push(Node {
        kind: NodeKind::Return,
        region,
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(span);
    nid
}
