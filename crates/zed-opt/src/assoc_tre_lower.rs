//! RVSDG `Theta` + 1-Level Base-Case Specialization lowering for [`crate::assoc_tre`].

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, Region,
    RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
};

use crate::assoc_tre::{AssocTreConfig, AssocTrePlan};
use crate::contify_scc_clone::{
    bind_slice, clone_node_normal, clone_region_normal, get_func, get_node, get_region, map_inputs,
    region_param_specs,
};
use crate::fold_plan::FoldIdentity;

struct LowerCtx<'a> {
    module: &'a ZirModule,
    plan: &'a AssocTrePlan,
    orig_body: &'a Region,
    carried_facts: &'a [EdgeFact],
    sp: Span,
}

struct Lowerer<'a> {
    b: &'a mut ModuleBuilder,
    err: Option<ZirError>,
}

impl Lowerer<'_> {
    fn ok_or<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.err.is_none() {
                    self.err = Some(e);
                }
                fallback
            }
        }
    }

    fn check(&mut self, res: Result<(), ZirError>) {
        self.ok_or(res, ());
    }

    fn create_region(&mut self, kind: RegionKind, specs: &[ParamSpec]) -> (RegionId, Vec<ValueId>) {
        let r = self.b.create_region(kind, specs);
        self.ok_or(r, (RegionId(0), vec![ValueId(0); specs.len()]))
    }

    fn emit_const(&mut self, rid: RegionId, cv: ConstVal, f: EdgeFact, sp: Span) -> ValueId {
        let r = self.b.emit_const(rid, cv, f, sp);
        self.ok_or(r, (NodeId(0), ValueId(0))).1
    }

    fn emit_prim(
        &mut self,
        rid: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        f: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let r = self.b.emit_prim(rid, op, ins, f, sp);
        self.ok_or(r, (NodeId(0), ValueId(0))).1
    }

    fn emit_gamma(
        &mut self,
        rid: RegionId,
        pred: ValueId,
        caps: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let r = self.b.emit_gamma(rid, pred, caps, branches, out_facts, sp);
        self.ok_or(r, (NodeId(0), Vec::new())).1
    }

    fn emit_theta(
        &mut self,
        rid: RegionId,
        body: RegionId,
        ins: &[ValueId],
        facts: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let r = self.b.emit_theta(rid, body, ins, facts, sp);
        self.ok_or(r, (NodeId(0), vec![ValueId(0); facts.len()])).1
    }

    fn set_results(&mut self, rid: RegionId, vals: &[ValueId]) {
        let r = self.b.set_region_results(rid, vals);
        self.check(r);
    }

    fn finish(self) -> Result<(), ZirError> {
        match self.err {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

pub(crate) fn lower_module(
    module: &ZirModule,
    plans: &[AssocTrePlan],
    cfg: &AssocTreConfig,
) -> Result<ZirModule, ZirError> {
    let mut b = ModuleBuilder::new();
    let mut l = Lowerer {
        b: &mut b,
        err: None,
    };
    let mut fn_regions = Vec::with_capacity(module.funcs.len());
    for (_, fdef) in module.funcs.iter_enumerated() {
        let Some(orig_reg) = l.ok_or(get_region(module, fdef.body).map(Some), None) else {
            continue;
        };
        let specs = region_param_specs(module, &orig_reg.params);
        let r =
            l.b.begin_function(fdef.name, &specs, fdef.exported, fdef.span);
        let (_, body, params) = l.ok_or(r, (FuncId(0), RegionId(0), Vec::new()));
        fn_regions.push((body, params));
    }
    if let Some(e) = l.err.take() {
        return Err(e);
    }

    for (fid, fdef) in module.funcs.iter_enumerated() {
        let (dst_body, ref dst_params) = fn_regions[fid.index()];
        if let Some(plan) = plans.iter().find(|p| p.func_id == fid) {
            lower_func(module, &mut l, plan, dst_body, dst_params, cfg);
        } else if let Some(orig_reg) = l.ok_or(get_region(module, fdef.body).map(Some), None) {
            let mut vmap = DenseMap::with_capacity(module.values.len());
            bind_slice(&mut vmap, &orig_reg.params, dst_params);
            let res = clone_region_normal(module, l.b, fdef.body, dst_body, &mut vmap);
            l.check(res);
        }
    }
    l.finish()?;

    let mut out = b.finish();
    copy_module_metadata(module, &mut out);
    Ok(out)
}

fn lower_func(
    module: &ZirModule,
    l: &mut Lowerer<'_>,
    plan: &AssocTrePlan,
    dst_body: RegionId,
    dst_params: &[ValueId],
    cfg: &AssocTreConfig,
) {
    let Some(fdef) = l.ok_or(get_func(module, plan.func_id).map(Some), None) else {
        return;
    };
    let Some(orig_body) = l.ok_or(get_region(module, fdef.body).map(Some), None) else {
        return;
    };
    let acc_fact = EdgeFact::typed(plan.ret_ty.clone());
    let mut carried_facts: Vec<EdgeFact> = plan
        .param_tys
        .iter()
        .cloned()
        .map(EdgeFact::typed)
        .collect();
    carried_facts.push(acc_fact.clone());

    let ctx = LowerCtx {
        module,
        plan,
        orig_body,
        carried_facts: &carried_facts,
        sp: fdef.span,
    };
    let theta_body = build_theta_body(&ctx, l);
    let acc_slot = plan.param_tys.len();

    if !cfg.specialize_base_level {
        let init_acc = emit_monoid_identity(l, dst_body, plan.spec.identity, &acc_fact, ctx.sp);
        let mut theta_in = Vec::with_capacity(dst_params.len() + 1);
        theta_in.extend_from_slice(dst_params);
        theta_in.push(init_acc);
        let theta_outs = l.emit_theta(dst_body, theta_body, &theta_in, ctx.carried_facts, ctx.sp);
        l.set_results(dst_body, &[theta_outs[acc_slot]]);
        return;
    }

    let mut vmap_outer = DenseMap::with_capacity(module.values.len());
    bind_slice(&mut vmap_outer, &orig_body.params, dst_params);
    let stop = orig_body
        .nodes
        .iter()
        .position(|&n| n == plan.gamma_nid)
        .unwrap_or(0);
    clone_nodes(
        &ctx,
        l,
        &orig_body.nodes[..stop],
        dst_body,
        &mut vmap_outer,
        &[],
    );

    let gamma_ins = map_inputs(module, plan.gamma_nid, &vmap_outer);
    let (pred, caps) = (gamma_ins[0], &gamma_ins[1..]);
    let mut out_branches = [RegionId(0); 2];
    for (bi, slot) in out_branches.iter_mut().enumerate() {
        *slot = emit_outer_branch(&ctx, l, bi, &vmap_outer, theta_body);
    }

    let gamma_outs = l.emit_gamma(dst_body, pred, caps, &out_branches, &[acc_fact], ctx.sp);
    l.set_results(dst_body, &gamma_outs);
}

fn emit_outer_branch(
    ctx: &LowerCtx<'_>,
    l: &mut Lowerer<'_>,
    bi: usize,
    vmap_outer: &DenseMap<ValueId, ValueId>,
    theta_body: RegionId,
) -> RegionId {
    let Some(orig_br) = l.ok_or(
        get_region(ctx.module, ctx.plan.gamma_branches[bi]).map(Some),
        None,
    ) else {
        return RegionId(0);
    };
    let br_specs = region_param_specs(ctx.module, &orig_br.params);
    let (br_dst, br_params) = l.create_region(RegionKind::GammaBranch, &br_specs);
    let mut vmap_br = vmap_outer.clone();
    bind_slice(&mut vmap_br, &orig_br.params, &br_params);

    if bi == ctx.plan.base_bi {
        clone_nodes(ctx, l, &orig_br.nodes, br_dst, &mut vmap_br, &[]);
        let bv = vmap_br
            .get(ctx.plan.base_res)
            .copied()
            .unwrap_or(ctx.plan.base_res);
        l.set_results(br_dst, &[bv]);
    } else {
        let skip = [ctx.plan.self_call_nid, ctx.plan.comb_nid];
        clone_nodes(ctx, l, &orig_br.nodes, br_dst, &mut vmap_br, &skip);
        let step_args = map_inputs(ctx.module, ctx.plan.self_call_nid, &vmap_br);
        let init_acc = vmap_br
            .get(ctx.plan.term_val)
            .copied()
            .unwrap_or(ctx.plan.term_val);
        let mut theta_in = Vec::with_capacity(step_args.len() + 1);
        theta_in.extend_from_slice(&step_args);
        theta_in.push(init_acc);
        let acc_slot = ctx.plan.param_tys.len();
        let theta_outs = l.emit_theta(br_dst, theta_body, &theta_in, ctx.carried_facts, ctx.sp);
        l.set_results(br_dst, &[theta_outs[acc_slot]]);
    }
    br_dst
}

fn build_theta_body(ctx: &LowerCtx<'_>, l: &mut Lowerer<'_>) -> RegionId {
    let theta_specs: Vec<ParamSpec> = ctx
        .carried_facts
        .iter()
        .cloned()
        .map(ParamSpec::new)
        .collect();
    let k = ctx.plan.param_tys.len();
    let (theta_body, theta_params) = l.create_region(RegionKind::ThetaBody, &theta_specs);
    let (cur_x, cur_acc) = (&theta_params[..k], theta_params[k]);

    let mut vmap_loop = DenseMap::with_capacity(ctx.module.values.len());
    bind_slice(&mut vmap_loop, &ctx.orig_body.params, cur_x);
    let stop = ctx
        .orig_body
        .nodes
        .iter()
        .position(|&n| n == ctx.plan.gamma_nid)
        .unwrap_or(0);
    clone_nodes(
        ctx,
        l,
        &ctx.orig_body.nodes[..stop],
        theta_body,
        &mut vmap_loop,
        &[],
    );

    let gamma_ins = map_inputs(ctx.module, ctx.plan.gamma_nid, &vmap_loop);
    let (pred, caps) = (gamma_ins[0], &gamma_ins[1..]);

    let mut inner_out_facts = Vec::with_capacity(1 + ctx.carried_facts.len());
    inner_out_facts.push(EdgeFact::typed(ZirType::Bool));
    inner_out_facts.extend(ctx.carried_facts.iter().cloned());

    let mut inner_branches = [RegionId(0); 2];
    for (bi, slot) in inner_branches.iter_mut().enumerate() {
        *slot = emit_inner_branch(ctx, l, bi, &vmap_loop, cur_x, cur_acc);
    }

    let gamma_outs = l.emit_gamma(
        theta_body,
        pred,
        caps,
        &inner_branches,
        &inner_out_facts,
        ctx.sp,
    );
    l.set_results(theta_body, &gamma_outs);
    theta_body
}

fn emit_inner_branch(
    ctx: &LowerCtx<'_>,
    l: &mut Lowerer<'_>,
    bi: usize,
    vmap_loop: &DenseMap<ValueId, ValueId>,
    cur_x: &[ValueId],
    cur_acc: ValueId,
) -> RegionId {
    let Some(orig_br) = l.ok_or(
        get_region(ctx.module, ctx.plan.gamma_branches[bi]).map(Some),
        None,
    ) else {
        return RegionId(0);
    };
    let br_specs = region_param_specs(ctx.module, &orig_br.params);
    let (br_dst, br_params) = l.create_region(RegionKind::GammaBranch, &br_specs);
    let mut vmap_br = vmap_loop.clone();
    bind_slice(&mut vmap_br, &orig_br.params, &br_params);

    let acc_fact = EdgeFact::typed(ctx.plan.ret_ty.clone());
    let res = if bi == ctx.plan.base_bi {
        emit_inner_base(
            ctx,
            l,
            orig_br,
            br_dst,
            &mut vmap_br,
            cur_x,
            cur_acc,
            acc_fact,
        )
    } else {
        emit_inner_rec(ctx, l, orig_br, br_dst, &mut vmap_br, cur_acc, acc_fact)
    };
    l.set_results(br_dst, &res);
    br_dst
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal lowering helper carrying loop state"
)]
fn emit_inner_base(
    ctx: &LowerCtx<'_>,
    l: &mut Lowerer<'_>,
    orig_br: &Region,
    br_dst: RegionId,
    vmap_br: &mut DenseMap<ValueId, ValueId>,
    cur_x: &[ValueId],
    cur_acc: ValueId,
    acc_fact: EdgeFact,
) -> Vec<ValueId> {
    let bool_fact = EdgeFact::typed(ZirType::Bool);
    let cont_false = l.emit_const(br_dst, ConstVal::Bool(false), bool_fact, ctx.sp);
    let mut res = Vec::with_capacity(2 + cur_x.len());
    res.push(cont_false);
    res.extend_from_slice(cur_x);
    if ctx.plan.base_is_identity {
        res.push(cur_acc);
    } else {
        clone_nodes(ctx, l, &orig_br.nodes, br_dst, vmap_br, &[]);
        let bv = vmap_br
            .get(ctx.plan.base_res)
            .copied()
            .unwrap_or(ctx.plan.base_res);
        let final_acc = l.emit_prim(br_dst, ctx.plan.prim_op, &[cur_acc, bv], acc_fact, ctx.sp);
        res.push(final_acc);
    }
    res
}

fn emit_inner_rec(
    ctx: &LowerCtx<'_>,
    l: &mut Lowerer<'_>,
    orig_br: &Region,
    br_dst: RegionId,
    vmap_br: &mut DenseMap<ValueId, ValueId>,
    cur_acc: ValueId,
    acc_fact: EdgeFact,
) -> Vec<ValueId> {
    let skip = [ctx.plan.self_call_nid, ctx.plan.comb_nid];
    clone_nodes(ctx, l, &orig_br.nodes, br_dst, vmap_br, &skip);
    let next_x = map_inputs(ctx.module, ctx.plan.self_call_nid, vmap_br);
    let cur_term = vmap_br
        .get(ctx.plan.term_val)
        .copied()
        .unwrap_or(ctx.plan.term_val);
    let bool_fact = EdgeFact::typed(ZirType::Bool);
    let cont_true = l.emit_const(br_dst, ConstVal::Bool(true), bool_fact, ctx.sp);
    let next_acc = l.emit_prim(
        br_dst,
        ctx.plan.prim_op,
        &[cur_acc, cur_term],
        acc_fact,
        ctx.sp,
    );
    let mut res = Vec::with_capacity(2 + next_x.len());
    res.push(cont_true);
    res.extend_from_slice(&next_x);
    res.push(next_acc);
    res
}

fn clone_nodes(
    ctx: &LowerCtx<'_>,
    l: &mut Lowerer<'_>,
    nodes: &[NodeId],
    dst_r: RegionId,
    vmap: &mut DenseMap<ValueId, ValueId>,
    skip: &[NodeId],
) {
    for &nid in nodes {
        if skip.contains(&nid) {
            continue;
        }
        clone_single_node(ctx.module, l, &ctx.orig_body.params, dst_r, nid, vmap);
    }
}

fn clone_single_node(
    module: &ZirModule,
    l: &mut Lowerer<'_>,
    orig_body_params: &[ValueId],
    dst_r: RegionId,
    nid: NodeId,
    vmap: &mut DenseMap<ValueId, ValueId>,
) {
    let Some(node) = l.ok_or(get_node(module, nid).map(Some), None) else {
        return;
    };
    if matches!(node.kind, NodeKind::Return) {
        return;
    }
    if let NodeKind::LoadParam { index } = node.kind {
        if let Some(&orig_pv) = orig_body_params.get(index as usize)
            && let Some(&mapped) = vmap.get(orig_pv)
            && let Some(&out_v) = module.node_outputs(nid).and_then(|o| o.first())
        {
            vmap.insert(out_v, mapped);
        }
        return;
    }
    let res = clone_node_normal(module, l.b, dst_r, nid, vmap);
    l.check(res);
}

fn emit_monoid_identity(
    l: &mut Lowerer<'_>,
    rid: RegionId,
    id: FoldIdentity,
    fact: &EdgeFact,
    sp: Span,
) -> ValueId {
    let cv = match id {
        FoldIdentity::IntOne => ConstVal::Int(Int::one()),
        FoldIdentity::IntMinusOne => ConstVal::Int(Int::from(-1)),
        FoldIdentity::RatZero => ConstVal::Rat(Rat::zero()),
        FoldIdentity::RatOne => ConstVal::Rat(Rat::one()),
        _ => ConstVal::Int(Int::zero()),
    };
    l.emit_const(rid, cv, fact.clone(), sp)
}

fn copy_module_metadata(src: &ZirModule, dst: &mut ZirModule) {
    dst.entry = src.entry;
    dst.cryptosafe_funcs.clone_from(&src.cryptosafe_funcs);
    dst.memoized_funcs.clone_from(&src.memoized_funcs);
    dst.intrinsics.clone_from(&src.intrinsics);
    dst.foreign_imports.clone_from(&src.foreign_imports);
    dst.c_exports.clone_from(&src.c_exports);
    dst.linalg_tags.clone_from(&src.linalg_tags);
    dst.ad_sites.clone_from(&src.ad_sites);
    dst.theta_plans.clone_from(&src.theta_plans);
    dst.frame_plans.clone_from(&src.frame_plans);
    dst.cpu_tiers.clone_from(&src.cpu_tiers);
}
