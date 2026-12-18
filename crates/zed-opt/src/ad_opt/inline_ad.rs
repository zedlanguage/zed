//! Strictly iterative `O(V + E)` pure AD callee inliner and pure bounded
//! `Lambda` beta-reducer for [`super::optimize_ad_module`].
//!
//! Inlines small, pure, non-recursive AD-generated functions (`grad`/`vjp`/`jvp`
//! and AD helpers) and beta-reduces same-region pure bounded `Lambda` pullbacks
//! directly into caller regions (including `Theta` loop bodies and `Gamma`
//! branches) while strictly preserving `@cryptosafe` boundaries, `FuncId`s
//! 1-to-1, and RVSDG scoping via per-site value maps.

#![forbid(unsafe_code)]

#[path = "inline_ad_beta.rs"]
mod inline_ad_beta;

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, NodeId, NodeKind, RegionId, ValueId,
    ZirError, ZirModule,
};

use self::inline_ad_beta::{
    LambdaDef, can_inline_call_arity, collect_eligible_ad_callees, has_eligible_call_site,
    is_pure_bounded_region,
};
use super::super::AdOptError;
use super::super::rebuild::{AdBuilder, region_param_specs};
use super::super::rebuild_par::build_par_fork_plan_index;

const MAX_INLINE_AD_SITES: usize = 64;

struct ScopedCopyJob {
    orig_rid: RegionId,
    dst_rid: RegionId,
    dst_params: Vec<ValueId>,
    scope: usize,
}

struct InlineCtx<'a> {
    src: &'a ZirModule,
    topo_orders: &'a [Vec<NodeId>],
    crypto_regs: &'a [bool],
    crypto_set: FastHashSet<FuncId>,
    eligible: &'a FastHashSet<FuncId>,
    par_fork_plan_idx: FastHashMap<NodeId, usize>,
    lambda_defs: FastHashMap<(RegionId, ValueId), LambdaDef>,
    scopes: Vec<FastHashMap<ValueId, ValueId>>,
    worklist: Vec<ScopedCopyJob>,
    inlined_sites: usize,
}

/// Inlines eligible small pure AD callees and beta-reduces pure bounded
/// `Lambda` pullbacks in non-`@cryptosafe` regions, returning `Ok(None)` when
/// no eligible site exists.
pub(super) fn inline_ad_callees(
    src: &ZirModule,
    topo_orders: &[Vec<NodeId>],
    crypto_regs: &[bool],
) -> Result<Option<ZirModule>, AdOptError> {
    let crypto_set: FastHashSet<FuncId> = src.cryptosafe_funcs.iter().copied().collect();
    let eligible = collect_eligible_ad_callees(src, crypto_regs, &crypto_set);
    if !has_eligible_call_site(src, &eligible, crypto_regs, &crypto_set) {
        return Ok(None);
    }
    let (mut b, worklist) = init_builder_and_roots(src);
    let mut ctx = InlineCtx {
        src,
        topo_orders,
        crypto_regs,
        crypto_set,
        eligible: &eligible,
        par_fork_plan_idx: build_par_fork_plan_index(src),
        lambda_defs: FastHashMap::default(),
        scopes: vec![FastHashMap::default()],
        worklist,
        inlined_sites: 0,
    };
    while let Some(job) = ctx.worklist.pop() {
        copy_region_inlining(&mut ctx, &mut b, job);
    }
    Ok((ctx.inlined_sites > 0).then(|| b.finish()).transpose()?)
}

fn init_builder_and_roots(src: &ZirModule) -> (AdBuilder, Vec<ScopedCopyJob>) {
    let mut b = AdBuilder::new();
    let mut wl = Vec::with_capacity(src.regions.len());
    for (_, fd) in src.funcs.iter_enumerated() {
        let specs = region_param_specs(src, fd.body);
        let (_, dst_rid, dst_params) = b.begin_function(fd.name, &specs, fd.exported, fd.span);
        wl.push(ScopedCopyJob {
            orig_rid: fd.body,
            dst_rid,
            dst_params,
            scope: 0,
        });
    }
    if let Some(entry) = src.entry {
        b.set_entry(entry);
    }
    let id_map: Vec<FuncId> = (0..src.funcs.len()).map(|i| FuncId(i as u32)).collect();
    b.inner.copy_linalg_ad_metadata(src, &id_map);
    b.inner.copy_module_tags(src);
    for tag in &src.intrinsics {
        b.inner.record_intrinsic(tag.func, tag.id);
    }
    (b, wl)
}

fn copy_region_inlining(ctx: &mut InlineCtx<'_>, b: &mut AdBuilder, job: ScopedCopyJob) {
    let orig_reg = &ctx.src.regions.as_slice()[job.orig_rid.index()];
    for (&op, &dp) in orig_reg.params.iter().zip(job.dst_params.iter()) {
        ctx.scopes[job.scope].insert(op, dp);
    }
    let is_crypto = ctx
        .crypto_regs
        .get(job.orig_rid.index())
        .copied()
        .unwrap_or(false);
    let nodes = ctx
        .topo_orders
        .get(job.orig_rid.index())
        .map_or(orig_reg.nodes.as_slice(), Vec::as_slice);
    for &nid in nodes {
        emit_node_in_scope(ctx, b, job.dst_rid, nid, job.scope, !is_crypto, is_crypto);
    }
    let dst_res: Vec<ValueId> = orig_reg
        .results
        .iter()
        .map(|&v| lookup_scoped(b, &ctx.scopes[job.scope], v))
        .collect();
    b.set_region_results(job.dst_rid, &dst_res);
}

fn emit_node_in_scope(
    ctx: &mut InlineCtx<'_>,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    nid: NodeId,
    scope: usize,
    allow_inline: bool,
    is_crypto: bool,
) {
    let kind = ctx.src.nodes.as_slice()[nid.index()].kind;
    let span = ctx.src.node_span(nid).unwrap_or(Span::synthetic());
    let orig_in = ctx.src.node_inputs(nid).unwrap_or(&[]);
    let orig_out = ctx.src.node_outputs(nid).unwrap_or(&[]);
    let mapped_in: Vec<ValueId> = orig_in
        .iter()
        .map(|&v| lookup_scoped(b, &ctx.scopes[scope], v))
        .collect();
    if allow_inline && try_inline_apply(ctx, b, dst_rid, nid, kind, &mapped_in, orig_out, scope) {
        return;
    }
    let out_facts: Vec<EdgeFact> = orig_out
        .iter()
        .map(|&v| {
            ctx.src
                .edge_fact(v)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown)
        })
        .collect();
    let emit = NodeEmit {
        dst_rid,
        orig_nid: nid,
        kind,
        mapped_in: &mapped_in,
        out_facts: &out_facts,
        span,
        scope,
        is_crypto,
    };
    let dst_outs = emit_scoped_node(ctx, b, &emit);
    if !is_crypto
        && let NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } = kind
        && let Some(&closure_dst) = dst_outs.first()
        && !ctx.crypto_regs.get(body.index()).copied().unwrap_or(false)
        && is_pure_bounded_region(ctx.src, body, &ctx.crypto_set)
    {
        ctx.lambda_defs.insert(
            (dst_rid, closure_dst),
            LambdaDef {
                body,
                param_count,
                result_count,
                mapped_captures: mapped_in,
            },
        );
    }
    bind_outputs(&mut ctx.scopes[scope], orig_out, &dst_outs);
}

#[expect(
    clippy::too_many_arguments,
    reason = "handles direct AD callee inlining and same-region lambda beta-reduction"
)]
fn try_inline_apply(
    ctx: &mut InlineCtx<'_>,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    mapped_in: &[ValueId],
    orig_out: &[ValueId],
    scope: usize,
) -> bool {
    if ctx.inlined_sites >= MAX_INLINE_AD_SITES {
        return false;
    }
    if let NodeKind::Apply {
        target: ApplyTarget::Direct(callee),
    } = kind
        && ctx.eligible.contains(&callee)
        && can_inline_call_arity(ctx.src, nid, callee)
    {
        let body = ctx.src.funcs.as_slice()[callee.index()].body;
        let dst_outs = inline_region_body(ctx, b, dst_rid, body, mapped_in, &[]);
        ctx.inlined_sites += 1;
        bind_outputs(&mut ctx.scopes[scope], orig_out, &dst_outs);
        return true;
    }
    if let NodeKind::Apply {
        target: ApplyTarget::Indirect,
    } = kind
        && let Some(&callee_dst) = mapped_in.first()
        && let Some(lam) = ctx.lambda_defs.get(&(dst_rid, callee_dst))
        && mapped_in.len() == 1 + lam.param_count as usize
        && orig_out.len() == lam.result_count as usize
    {
        let (lam_body, caps) = (lam.body, lam.mapped_captures.clone());
        let dst_outs = inline_region_body(ctx, b, dst_rid, lam_body, &mapped_in[1..], &caps);
        ctx.inlined_sites += 1;
        bind_outputs(&mut ctx.scopes[scope], orig_out, &dst_outs);
        return true;
    }
    false
}

fn bind_outputs(
    scope_map: &mut FastHashMap<ValueId, ValueId>,
    orig_out: &[ValueId],
    dst_outs: &[ValueId],
) {
    for (&ov, &dv) in orig_out.iter().zip(dst_outs.iter()) {
        scope_map.insert(ov, dv);
    }
}

fn inline_region_body(
    ctx: &mut InlineCtx<'_>,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    body_id: RegionId,
    args: &[ValueId],
    captures: &[ValueId],
) -> Vec<ValueId> {
    let body = &ctx.src.regions.as_slice()[body_id.index()];
    let cscope = ctx.scopes.len();
    let mut map = FastHashMap::default();
    for (&param, &val) in body.params.iter().zip(args.iter().chain(captures.iter())) {
        map.insert(param, val);
    }
    ctx.scopes.push(map);
    let nodes = ctx
        .topo_orders
        .get(body_id.index())
        .map_or(body.nodes.as_slice(), Vec::as_slice);
    for &cnid in nodes {
        emit_node_in_scope(ctx, b, dst_rid, cnid, cscope, false, false);
    }
    body.results
        .iter()
        .map(|&rv| lookup_scoped(b, &ctx.scopes[cscope], rv))
        .collect()
}

struct NodeEmit<'a> {
    dst_rid: RegionId,
    orig_nid: NodeId,
    kind: NodeKind,
    mapped_in: &'a [ValueId],
    out_facts: &'a [EdgeFact],
    span: Span,
    scope: usize,
    is_crypto: bool,
}

fn emit_scoped_node(ctx: &mut InlineCtx<'_>, b: &mut AdBuilder, e: &NodeEmit<'_>) -> Vec<ValueId> {
    let first = e
        .out_facts
        .first()
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    match e.kind {
        NodeKind::Const(cid) => {
            let cv = ctx.src.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
            vec![b.emit_const(e.dst_rid, cv, first, e.span)]
        }
        NodeKind::Prim(op) => vec![b.emit_prim(e.dst_rid, op, e.mapped_in, first, e.span)],
        NodeKind::LoadParam { index } => vec![b.emit_load_param(e.dst_rid, index, first, e.span)],
        NodeKind::Return => {
            b.emit_return(e.dst_rid, e.mapped_in, e.span);
            Vec::new()
        }
        NodeKind::Apply { target } => {
            b.emit_apply(e.dst_rid, target, e.mapped_in, e.out_facts, e.span)
        }
        NodeKind::PortCall { port, op } => {
            b.emit_port_call(e.dst_rid, port, op, e.mapped_in, e.out_facts, e.span)
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let nb = alloc_scoped_child(ctx, b, body, e.scope);
            vec![b.emit_lambda(
                e.dst_rid,
                nb,
                param_count,
                result_count,
                e.mapped_in,
                first,
                e.span,
            )]
        }
        NodeKind::Gamma { branches } => {
            let nbs: Vec<RegionId> = ctx
                .src
                .gamma_branches(branches)
                .unwrap_or(&[])
                .iter()
                .map(|&br| alloc_scoped_child(ctx, b, br, e.scope))
                .collect();
            let pred = e.mapped_in.first().copied().unwrap_or(ValueId(0));
            b.emit_gamma(
                e.dst_rid,
                pred,
                e.mapped_in.get(1..).unwrap_or(&[]),
                &nbs,
                e.out_facts,
                e.span,
            )
        }
        NodeKind::Theta { body } => {
            let nb = alloc_scoped_child(ctx, b, body, e.scope);
            b.emit_theta(e.dst_rid, nb, e.mapped_in, e.out_facts, e.span)
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => emit_scoped_else(ctx, b, e, body, arms, default_arm),
        NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            emit_scoped_par(ctx, b, e)
        }
    }
}

fn emit_scoped_else(
    ctx: &mut InlineCtx<'_>,
    b: &mut AdBuilder,
    e: &NodeEmit<'_>,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
) -> Vec<ValueId> {
    let nb = alloc_scoped_child(ctx, b, body, e.scope);
    let narms: Vec<ElseArm> = ctx
        .src
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| ElseArm {
            atom: a.atom,
            handler: alloc_scoped_child(ctx, b, a.handler, e.scope),
        })
        .collect();
    let ndef = default_arm.map(|dr| alloc_scoped_child(ctx, b, dr, e.scope));
    b.emit_else_handle(
        e.dst_rid,
        nb,
        &narms,
        ndef,
        e.mapped_in,
        e.out_facts,
        e.span,
    )
}

fn emit_scoped_par(ctx: &mut InlineCtx<'_>, b: &mut AdBuilder, e: &NodeEmit<'_>) -> Vec<ValueId> {
    let mut tmp = Vec::new();
    let outs = super::super::rebuild_par::emit_copied_par_or_dag(
        ctx.src,
        b,
        e.dst_rid,
        e.orig_nid,
        e.kind,
        e.mapped_in,
        e.out_facts,
        e.span,
        e.is_crypto,
        &ctx.par_fork_plan_idx,
        &mut tmp,
    );
    ctx.worklist.extend(tmp.into_iter().map(|j| ScopedCopyJob {
        orig_rid: j.orig_rid,
        dst_rid: j.dst_rid,
        dst_params: j.dst_params,
        scope: e.scope,
    }));
    outs
}

fn alloc_scoped_child(
    ctx: &mut InlineCtx<'_>,
    b: &mut AdBuilder,
    orig_rid: RegionId,
    scope: usize,
) -> RegionId {
    let kind = ctx.src.regions.as_slice()[orig_rid.index()].kind;
    let (dst_rid, dst_params) = b.create_region(kind, &region_param_specs(ctx.src, orig_rid));
    ctx.worklist.push(ScopedCopyJob {
        orig_rid,
        dst_rid,
        dst_params,
        scope,
    });
    dst_rid
}

fn lookup_scoped(
    b: &mut AdBuilder,
    scope_map: &FastHashMap<ValueId, ValueId>,
    orig: ValueId,
) -> ValueId {
    scope_map.get(&orig).copied().unwrap_or_else(|| {
        let err = ZirError::ValueOutOfBounds {
            value: orig,
            count: scope_map.len(),
        };
        b.latch(Err(err), ValueId(0))
    })
}
