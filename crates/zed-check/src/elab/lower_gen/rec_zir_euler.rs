//! Direct `zed_zir::rec::lower_euler_plan_to_zir` delegation and RVSDG module
//! splicer for pure tagged-atom `.fold` and `.map` plans.

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, EdgeFact, EulerLoweredIr, EulerTourPlan, FuncId, NodeId, NodeKind, ParamSpec,
    PrimOp, RecZirError, RegionId, ValueId, ValueOrigin, ZirModule, ZirRecFoldOp, ZirRecMapOp,
    lower_euler_plan_to_zir,
};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::ZirLowerer;

fn map_euler_err<T>(res: Result<T, RecZirError>, span: Span) -> Result<T, ElabError> {
    match res {
        Ok(v) => Ok(v),
        Err(_) => Err(ElabError::UnsupportedExpr {
            kind: "invalid recursive Euler plan",
            span,
        }),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "splices lowered Euler-tour fold IR and emits direct call with receiver and algebras"
)]
pub(super) fn emit_pure_euler_fold_call(
    ctx: &mut ZirLowerer<'_>,
    op: &ZirRecFoldOp,
    multi_flags: &[Vec<bool>],
    method_sym: SymId,
    recv_val: ValueId,
    algs_arr: ValueId,
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let mut tmp_interner = ctx.interner.clone();
    let plan = EulerTourPlan::new_fold(op.clone(), &tmp_interner);
    emit_lowered_euler_driver(
        ctx,
        plan,
        &mut tmp_interner,
        multi_flags,
        method_sym,
        recv_val,
        algs_arr,
        ret_fact,
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "splices lowered Euler-tour map IR and emits direct call with receiver and mappers"
)]
pub(super) fn emit_pure_euler_map_call(
    ctx: &mut ZirLowerer<'_>,
    op: &ZirRecMapOp,
    multi_flags: &[Vec<bool>],
    method_sym: SymId,
    recv_val: ValueId,
    mappers_arr: ValueId,
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let mut tmp_interner = ctx.interner.clone();
    let plan = EulerTourPlan::new_map(op.clone(), &tmp_interner);
    emit_lowered_euler_driver(
        ctx,
        plan,
        &mut tmp_interner,
        multi_flags,
        method_sym,
        recv_val,
        mappers_arr,
        ret_fact,
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared Euler-tour driver lowers plan, splices RVSDG regions, and emits direct call"
)]
fn emit_lowered_euler_driver(
    ctx: &mut ZirLowerer<'_>,
    plan_res: Result<EulerTourPlan, RecZirError>,
    tmp_interner: &mut zed_intern::Interner,
    multi_flags: &[Vec<bool>],
    method_sym: SymId,
    recv_val: ValueId,
    cb_arr: ValueId,
    ret_fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let lowered = map_euler_err(
        plan_res.and_then(|plan| lower_euler_plan_to_zir(&plan, tmp_interner)),
        span,
    )?;
    let driver_fid = splice_euler_ir(ctx, &lowered, multi_flags, method_sym, span);
    Ok(ctx.emit_apply(
        ctx.cur_region,
        ApplyTarget::Direct(driver_fid),
        &[recv_val, cb_arr],
        ret_fact,
        span,
    ))
}

fn splice_euler_ir(
    ctx: &mut ZirLowerer<'_>,
    lowered: &EulerLoweredIr,
    multi_flags: &[Vec<bool>],
    safe_sym: SymId,
    span: Span,
) -> FuncId {
    let src = &lowered.module;
    let multi_tags = collect_multi_arg_tags(&lowered.plan, multi_flags);
    let mut func_map: FastHashMap<FuncId, FuncId> = FastHashMap::default();
    let mut reg_map: FastHashMap<RegionId, RegionId> = FastHashMap::default();
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();

    for (src_fid, fdef) in src.funcs.iter_enumerated() {
        let Some(body_reg) = src.regions.get(fdef.body) else {
            continue;
        };
        let pspecs: Vec<ParamSpec> = body_reg
            .params
            .iter()
            .map(|&pv| {
                let fact = src
                    .edge_facts
                    .get(pv.index())
                    .cloned()
                    .unwrap_or_else(EdgeFact::unknown);
                ParamSpec::new(fact)
            })
            .collect();
        let begin_res = ctx.builder.begin_function(safe_sym, &pspecs, false, span);
        let (dst_fid, dst_body, dst_params) =
            ctx.try_zir(begin_res, (FuncId(0), RegionId(0), Vec::new()));
        func_map.insert(src_fid, dst_fid);
        reg_map.insert(fdef.body, dst_body);
        for (&sp, &dp) in body_reg.params.iter().zip(dst_params.iter()) {
            val_map.insert(sp, dp);
        }
    }

    for (_, fdef) in src.funcs.iter_enumerated() {
        splice_region_tree(
            ctx,
            src,
            fdef.body,
            &multi_tags,
            &func_map,
            &mut reg_map,
            &mut val_map,
            span,
        );
    }

    func_map
        .get(&lowered.driver_fn)
        .copied()
        .unwrap_or(FuncId(0))
}

fn collect_multi_arg_tags(
    plan: &EulerTourPlan,
    multi_flags: &[Vec<bool>],
) -> FastHashMap<SymId, bool> {
    let mut out = FastHashMap::default();
    for (m_idx, member) in plan.members.iter().enumerate() {
        let flags = multi_flags.get(m_idx).map_or(&[][..], Vec::as_slice);
        for (v_idx, var) in member.variants.iter().enumerate() {
            let is_multi = flags.get(v_idx).copied().unwrap_or(var.slots.len() > 1);
            out.insert(var.tag, is_multi);
        }
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative region-tree splicer remaps regions, nodes, and values into ctx.builder"
)]
fn splice_region_tree(
    ctx: &mut ZirLowerer<'_>,
    src: &ZirModule,
    root_src_rid: RegionId,
    multi_tags: &FastHashMap<SymId, bool>,
    func_map: &FastHashMap<FuncId, FuncId>,
    reg_map: &mut FastHashMap<RegionId, RegionId>,
    val_map: &mut FastHashMap<ValueId, ValueId>,
    span: Span,
) {
    enum Step {
        Populate(RegionId),
        EmitNode(RegionId, NodeId),
        SetResults(RegionId),
    }
    let mut stack = vec![Step::Populate(root_src_rid)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Populate(s_rid) => {
                if let Some(reg) = src.regions.get(s_rid) {
                    stack.push(Step::SetResults(s_rid));
                    for &nid in reg.nodes.iter().rev() {
                        stack.push(Step::EmitNode(s_rid, nid));
                        if let Some(node) = src.nodes.get(nid) {
                            for child_s_rid in child_regions_of(src, node.kind) {
                                ensure_mapped_region(ctx, src, child_s_rid, reg_map, val_map);
                                stack.push(Step::Populate(child_s_rid));
                            }
                        }
                    }
                }
            }
            Step::EmitNode(s_rid, nid) => {
                splice_single_node(
                    ctx, src, s_rid, nid, multi_tags, func_map, reg_map, val_map, span,
                );
            }
            Step::SetResults(s_rid) => {
                if let Some(reg) = src.regions.get(s_rid)
                    && let Some(&d_rid) = reg_map.get(&s_rid)
                {
                    let res: Vec<ValueId> = reg
                        .results
                        .iter()
                        .filter_map(|v| val_map.get(v).copied())
                        .collect();
                    ctx.set_region_results(d_rid, &res);
                }
            }
        }
    }
}

fn child_regions_of(src: &ZirModule, kind: NodeKind) -> Vec<RegionId> {
    match kind {
        NodeKind::Gamma { branches } => src.gamma_branches(branches).unwrap_or(&[]).to_vec(),
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => vec![body],
        _ => Vec::new(),
    }
}

fn ensure_mapped_region(
    ctx: &mut ZirLowerer<'_>,
    src: &ZirModule,
    s_rid: RegionId,
    reg_map: &mut FastHashMap<RegionId, RegionId>,
    val_map: &mut FastHashMap<ValueId, ValueId>,
) {
    if let Some(s_reg) = src.regions.get(s_rid)
        && !reg_map.contains_key(&s_rid)
    {
        let pspecs: Vec<ParamSpec> = s_reg
            .params
            .iter()
            .map(|&pv| {
                let fact = src
                    .edge_facts
                    .get(pv.index())
                    .cloned()
                    .unwrap_or_else(EdgeFact::unknown);
                ParamSpec::new(fact)
            })
            .collect();
        let (d_rid, d_params) = ctx.create_region(s_reg.kind, &pspecs);
        reg_map.insert(s_rid, d_rid);
        for (&sp, &dp) in s_reg.params.iter().zip(d_params.iter()) {
            val_map.insert(sp, dp);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-node splicer translates Const/Prim/Apply/Gamma/Theta and flattens multi-arg AtomWrap"
)]
fn splice_single_node(
    ctx: &mut ZirLowerer<'_>,
    src: &ZirModule,
    s_rid: RegionId,
    nid: NodeId,
    multi_tags: &FastHashMap<SymId, bool>,
    func_map: &FastHashMap<FuncId, FuncId>,
    reg_map: &FastHashMap<RegionId, RegionId>,
    val_map: &mut FastHashMap<ValueId, ValueId>,
    span: Span,
) {
    let (Some(node), Some(&d_rid)) = (src.nodes.get(nid), reg_map.get(&s_rid)) else {
        return;
    };
    let s_ins = src.node_inputs(nid).unwrap_or(&[]);
    let s_outs = src.node_outputs(nid).unwrap_or(&[]);
    let d_ins: Vec<ValueId> = s_ins
        .iter()
        .filter_map(|v| val_map.get(v).copied())
        .collect();
    let out_facts: Vec<EdgeFact> = s_outs
        .iter()
        .map(|&v| {
            src.edge_facts
                .get(v.index())
                .cloned()
                .unwrap_or_else(EdgeFact::unknown)
        })
        .collect();

    let d_outs = emit_spliced_node_kind(
        ctx, src, d_rid, node.kind, s_ins, &d_ins, &out_facts, multi_tags, func_map, reg_map,
        val_map, span,
    );
    for (&sv, &dv) in s_outs.iter().zip(d_outs.iter()) {
        val_map.insert(sv, dv);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "node-kind splicer translates Const, AtomWrap, Prim, Apply, Gamma, and Theta"
)]
fn emit_spliced_node_kind(
    ctx: &mut ZirLowerer<'_>,
    src: &ZirModule,
    d_rid: RegionId,
    kind: NodeKind,
    s_ins: &[ValueId],
    d_ins: &[ValueId],
    out_facts: &[EdgeFact],
    multi_tags: &FastHashMap<SymId, bool>,
    func_map: &FastHashMap<FuncId, FuncId>,
    reg_map: &FastHashMap<RegionId, RegionId>,
    val_map: &FastHashMap<ValueId, ValueId>,
    span: Span,
) -> Vec<ValueId> {
    match kind {
        NodeKind::Const(cid) => {
            let cval = src
                .const_val(cid)
                .cloned()
                .unwrap_or(zed_zir::ConstVal::Unit);
            let fact = out_facts.first().cloned().unwrap_or_else(EdgeFact::unknown);
            vec![ctx.emit_const(d_rid, cval, fact, span)]
        }
        NodeKind::Prim(PrimOp::AtomWrap(tag))
            if multi_tags.get(&tag).copied().unwrap_or(false) && s_ins.len() == 1 =>
        {
            let flat_ins = flatten_multi_atom_inputs(src, s_ins[0], d_ins, val_map);
            let fact = out_facts.first().cloned().unwrap_or_else(EdgeFact::unknown);
            vec![ctx.emit_prim(d_rid, PrimOp::AtomWrap(tag), &flat_ins, fact, span)]
        }
        NodeKind::Prim(op) => {
            let fact = out_facts.first().cloned().unwrap_or_else(EdgeFact::unknown);
            vec![ctx.emit_prim(d_rid, op, d_ins, fact, span)]
        }
        NodeKind::Apply { target } => {
            let d_target = match target {
                ApplyTarget::Direct(f) => ApplyTarget::Direct(*func_map.get(&f).unwrap_or(&f)),
                ApplyTarget::Indirect => ApplyTarget::Indirect,
            };
            let res = ctx
                .builder
                .emit_apply(d_rid, d_target, d_ins, out_facts, span);
            ctx.try_zir(res, (NodeId(0), Vec::new())).1
        }
        NodeKind::Gamma { branches } => {
            let s_brs = src.gamma_branches(branches).unwrap_or(&[]);
            let d_brs: Vec<RegionId> = s_brs
                .iter()
                .filter_map(|r| reg_map.get(r).copied())
                .collect();
            let Some((&pred, fwd)) = d_ins.split_first() else {
                return Vec::new();
            };
            let res = ctx
                .builder
                .emit_gamma(d_rid, pred, fwd, &d_brs, out_facts, span);
            ctx.try_zir(res, (NodeId(0), Vec::new())).1
        }
        NodeKind::Theta { body } => {
            let d_body = reg_map.get(&body).copied().unwrap_or(body);
            let res = ctx
                .builder
                .emit_theta(d_rid, d_body, d_ins, out_facts, span);
            ctx.try_zir(res, (NodeId(0), Vec::new())).1
        }
        _ => Vec::new(),
    }
}

fn flatten_multi_atom_inputs(
    src: &ZirModule,
    tup_vid: ValueId,
    d_ins: &[ValueId],
    val_map: &FastHashMap<ValueId, ValueId>,
) -> Vec<ValueId> {
    if let Some(vdef) = src.values.get(tup_vid)
        && let ValueOrigin::NodeOutput { node, index: 0 } = vdef.origin
        && let Some(n) = src.nodes.get(node)
        && matches!(n.kind, NodeKind::Prim(PrimOp::TupleMake))
        && let Some(raw_ins) = src.node_inputs(node)
        && raw_ins.len() > 1
    {
        return raw_ins
            .iter()
            .filter_map(|v| val_map.get(v).copied())
            .collect();
    }
    d_ins.to_vec()
}
