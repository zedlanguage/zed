//! Strictly iterative RVSDG [`ZirModule`] to `zed-kernel` [`KernelOracle`]
//! translator (`R6-02b`).
//!
//! Used for units with AD / symbolic transforms (`!module.ad_sites.is_empty()`)
//! so `zed-kernel` matches Pre-PE JIT, Post-PE JIT, and AOT ELF.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_kernel::{Prim, Term, TermArena, TermId, Value};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PortOp, RegionId, ValueId, ZirModule, ZirType,
};

use crate::elab::zir_to_kernel_ops::{
    lower_const, lower_else_handle, lower_gamma, lower_lambda, lower_port_push, lower_prim,
    lower_theta,
};
use crate::elab::{ElabError, KernelOracle};

pub(crate) const fn func_sym(fid: FuncId) -> SymId {
    SymId(0x8000_0000 | fid.0)
}

pub(crate) const fn val_sym(vid: ValueId) -> SymId {
    SymId(0xA000_0000 | vid.0)
}

pub(crate) struct ZirKernelCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) arena: TermArena,
    next_fresh: u32,
}

impl<'a> ZirKernelCtx<'a> {
    fn new(module: &'a ZirModule) -> Self {
        Self {
            module,
            arena: TermArena::new(),
            next_fresh: 0xC000_0000,
        }
    }

    /// Whether `v` carries a `Str`-typed edge fact. `O(1)`.
    pub(crate) fn is_str(&self, v: Option<&ValueId>) -> bool {
        let fact = v.and_then(|&v| self.module.edge_fact(v));
        fact.is_some_and(|f| f.ty == ZirType::Str)
    }

    pub(crate) fn fresh_sym(&mut self) -> SymId {
        let s = SymId(self.next_fresh);
        self.next_fresh = self.next_fresh.saturating_add(1);
        s
    }

    pub(crate) fn alloc(&mut self, term: Term, span: Span) -> TermId {
        self.arena.alloc_spanned(term, span)
    }

    pub(crate) fn var(&mut self, sym: SymId, span: Span) -> TermId {
        self.alloc(Term::Var(sym), span)
    }

    pub(crate) fn val_var(&mut self, vid: ValueId, span: Span) -> TermId {
        self.var(val_sym(vid), span)
    }

    pub(crate) fn app(&mut self, callee: TermId, args: Vec<TermId>, span: Span) -> TermId {
        self.alloc(Term::App { callee, args }, span)
    }

    pub(crate) fn lam(&mut self, params: Vec<SymId>, body: TermId, span: Span) -> TermId {
        self.alloc(Term::Lambda { params, body }, span)
    }

    pub(crate) fn prim(&mut self, prim: Prim, args: Vec<TermId>, span: Span) -> TermId {
        self.alloc(Term::Prim { prim, args }, span)
    }

    pub(crate) fn tuple_get(&mut self, tup: TermId, slot: usize, span: Span) -> TermId {
        let idx = self.alloc(Term::Lit(Value::Int(Int::from(slot as i64))), span);
        self.prim(Prim::TupleGet, vec![tup, idx], span)
    }

    pub(crate) fn wrap_lets(
        &mut self,
        pairs: &[(SymId, TermId)],
        mut body: TermId,
        span: Span,
    ) -> TermId {
        for &(name, value) in pairs.iter().rev() {
            body = self.alloc(Term::Let { name, value, body }, span);
        }
        body
    }
}

/// Translates a validated [`ZirModule`] into a [`KernelOracle`] in strictly
/// iterative `O(V + E)` time (zero native recursion).
pub fn zir_module_to_kernel_oracle(
    module: &ZirModule,
    _interner: &Interner,
) -> Result<KernelOracle, ElabError> {
    let mut ctx = ZirKernelCtx::new(module);
    let func_count = module.funcs.len();
    let mut gb = DiGraphBuilder::with_nodes(func_count);
    for (fid, fdef) in module.funcs.iter_enumerated() {
        for callee in collect_func_direct_callees(module, fdef.body) {
            gb.add_edge(DsNodeId(fid.0), DsNodeId(callee.0));
        }
    }
    let graph = gb.build();
    let reachable = reachable_funcs(module, &graph);
    let sccs = tarjan_scc(&graph);

    let mut preamble: Vec<(SymId, TermId)> = Vec::new();
    let mut functions: Vec<(SymId, DefId, SymId)> = Vec::with_capacity(func_count);
    let mut def_terms: DenseMap<DefId, TermId> = DenseMap::with_capacity(func_count);

    for comp in sccs
        .components
        .iter()
        .filter(|c| c.iter().any(|u| reachable[u.0 as usize]))
    {
        match comp.as_slice() {
            [] => {}
            &[u] => {
                let fid = FuncId::from_u32(u.0);
                let is_self_rec = graph.successors(u).contains(&u);
                let Some(fdef) = module.funcs.get(fid).copied() else {
                    continue;
                };
                let (params, body) = lower_func_body(&mut ctx, fid)?;
                let arity = params.len();
                let lam = ctx.alloc(Term::Lambda { params, body }, fdef.span);
                let term = if is_self_rec {
                    wrap_z_combinator(&mut ctx, func_sym(fid), lam, Some(arity), fdef.span)
                } else {
                    lam
                };
                preamble.push((func_sym(fid), term));
                let did = DefId(fid.0);
                functions.push((fdef.name, did, func_sym(fid)));
                def_terms.insert(did, term);
            }
            many => {
                let fids: Vec<FuncId> = many.iter().map(|u| FuncId::from_u32(u.0)).collect();
                emit_mutual_func_scc(
                    &mut ctx,
                    &fids,
                    &mut preamble,
                    &mut functions,
                    &mut def_terms,
                )?;
            }
        }
    }

    let entry = module.entry.and_then(|efid| {
        let fdef = module.funcs.get(efid)?;
        if !module.regions.get(fdef.body)?.params.is_empty() {
            return None;
        }
        let callee = ctx.var(func_sym(efid), fdef.span);
        let call = ctx.app(callee, Vec::new(), fdef.span);
        Some(ctx.wrap_lets(&preamble, call, fdef.span))
    });
    Ok(KernelOracle {
        arena: ctx.arena,
        entry,
        functions,
        preamble,
        def_terms,
        def_trace_syms: FastHashMap::default(),
    })
}

fn emit_mutual_func_scc(
    ctx: &mut ZirKernelCtx<'_>,
    fids: &[FuncId],
    preamble: &mut Vec<(SymId, TermId)>,
    functions: &mut Vec<(SymId, DefId, SymId)>,
    def_terms: &mut DenseMap<DefId, TermId>,
) -> Result<(), ElabError> {
    let rec_fn_sym = ctx.fresh_sym();
    let span = Span::synthetic();
    let mut lams = Vec::with_capacity(fids.len());
    for &fid in fids {
        let Some(fdef) = ctx.module.funcs.get(fid).copied() else {
            continue;
        };
        let (params, mut body) = lower_func_body(ctx, fid)?;
        let tup_sym = ctx.fresh_sym();
        let bindings: Vec<_> = fids
            .iter()
            .enumerate()
            .map(|(slot, &peer)| {
                let tv = ctx.var(tup_sym, fdef.span);
                (func_sym(peer), ctx.tuple_get(tv, slot, fdef.span))
            })
            .collect();
        body = ctx.wrap_lets(&bindings, body, fdef.span);
        let rec_v = ctx.var(rec_fn_sym, fdef.span);
        let call_rec = ctx.app(rec_v, Vec::new(), fdef.span);
        body = ctx.wrap_lets(&[(tup_sym, call_rec)], body, fdef.span);
        let lf = ctx.lam(params, body, fdef.span);
        lams.push((fid, fdef.name, lf, fdef.span));
    }
    let tup = ctx.alloc(Term::Tuple(lams.iter().map(|x| x.2).collect()), span);
    let pack = ctx.lam(vec![rec_fn_sym], tup, span);
    let fixed_tup = apply_z_fixed(ctx, pack, None, span);
    let scc_sym = ctx.fresh_sym();
    preamble.push((scc_sym, fixed_tup));
    for (slot, (fid, name, _, fspan)) in lams.into_iter().enumerate() {
        let sv = ctx.var(scc_sym, fspan);
        let proj = ctx.tuple_get(sv, slot, fspan);
        preamble.push((func_sym(fid), proj));
        let did = DefId(fid.0);
        functions.push((name, did, func_sym(fid)));
        def_terms.insert(did, proj);
    }
    Ok(())
}

fn reachable_funcs(module: &ZirModule, graph: &zed_ds::DiGraph) -> Vec<bool> {
    let n = module.funcs.len();
    let mut stack: Vec<DsNodeId> = module.entry.into_iter().map(|e| DsNodeId(e.0)).collect();
    for s in &module.ad_sites {
        stack.extend([DsNodeId(s.func.0), DsNodeId(s.primal_func.0)]);
    }
    if stack.is_empty() {
        return vec![true; n];
    }
    let mut seen = vec![false; n];
    while let Some(u) = stack.pop() {
        if let Some(slot @ false) = seen.get_mut(u.0 as usize) {
            *slot = true;
            stack.extend(graph.successors(u).iter().copied());
        }
    }
    seen
}

fn collect_func_direct_callees(module: &ZirModule, root_body: RegionId) -> Vec<FuncId> {
    let mut stack = vec![root_body];
    let mut callees = Vec::new();
    while let Some(rid) = stack.pop() {
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            if let Some(node) = module.nodes.get(nid) {
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } = node.kind
                {
                    callees.push(fid);
                }
                push_child_regions(module, node.kind, &mut stack);
            }
        }
    }
    callees
}

fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            out.extend(
                module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.handler),
            );
            out.extend(default_arm);
        }
        _ => {}
    }
}

fn lower_func_body(
    ctx: &mut ZirKernelCtx<'_>,
    fid: FuncId,
) -> Result<(Vec<SymId>, TermId), ElabError> {
    let root_rid = ctx.module.funcs.get(fid).map_or(RegionId(0), |f| f.body);
    let rparams = ctx
        .module
        .regions
        .get(root_rid)
        .map_or(&[][..], |r| &r.params);
    let params: Vec<SymId> = rparams.iter().map(|&v| val_sym(v)).collect();
    let order = postorder_regions(ctx.module, root_rid);
    let mut reg_terms: FastHashMap<RegionId, TermId> = FastHashMap::default();
    for rid in order {
        let term = lower_single_region(ctx, rid, &reg_terms)?;
        reg_terms.insert(rid, term);
    }
    let body = reg_terms
        .get(&root_rid)
        .copied()
        .unwrap_or_else(|| ctx.alloc(Term::Lit(Value::Unit), Span::synthetic()));
    Ok((params, body))
}

fn postorder_regions(module: &ZirModule, root: RegionId) -> Vec<RegionId> {
    let mut stack = vec![(root, false)];
    let mut order = Vec::new();
    let mut children = Vec::new();
    while let Some((rid, ready)) = stack.pop() {
        if ready {
            order.push(rid);
            continue;
        }
        stack.push((rid, true));
        children.clear();
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, &mut children);
                }
            }
        }
        for &ch in children.iter().rev() {
            stack.push((ch, false));
        }
    }
    order
}

fn lower_single_region(
    ctx: &mut ZirKernelCtx<'_>,
    rid: RegionId,
    reg_terms: &FastHashMap<RegionId, TermId>,
) -> Result<TermId, ElabError> {
    let Some(reg) = ctx.module.regions.get(rid) else {
        return Ok(ctx.alloc(Term::Lit(Value::Unit), Span::synthetic()));
    };
    let mut bindings: Vec<(SymId, TermId)> = Vec::new();
    for &nid in &reg.nodes {
        let Some(node) = ctx.module.nodes.get(nid).copied() else {
            continue;
        };
        if node.kind == NodeKind::Return {
            continue;
        }
        let span = ctx.module.node_span(nid).unwrap_or_else(Span::synthetic);
        let term = lower_node(ctx, rid, nid, node.kind, reg_terms, span)?;
        let outs = ctx.module.node_outputs(nid).unwrap_or(&[]);
        match outs {
            [] => bindings.push((ctx.fresh_sym(), term)),
            &[single] => bindings.push((val_sym(single), term)),
            many => {
                let tup_sym = ctx.fresh_sym();
                bindings.push((tup_sym, term));
                for (slot, &ov) in many.iter().enumerate() {
                    let tv = ctx.var(tup_sym, span);
                    bindings.push((val_sym(ov), ctx.tuple_get(tv, slot, span)));
                }
            }
        }
    }
    let tail_span = Span::synthetic();
    let tail = match reg.results.as_slice() {
        [] => ctx.alloc(Term::Lit(Value::Unit), tail_span),
        &[only] => ctx.val_var(only, tail_span),
        many => {
            let elems: Vec<TermId> = many.iter().map(|&v| ctx.val_var(v, tail_span)).collect();
            ctx.alloc(Term::Tuple(elems), tail_span)
        }
    };
    Ok(ctx.wrap_lets(&bindings, tail, tail_span))
}

fn lower_node(
    ctx: &mut ZirKernelCtx<'_>,
    enclosing: RegionId,
    nid: NodeId,
    kind: NodeKind,
    reg_terms: &FastHashMap<RegionId, TermId>,
    span: Span,
) -> Result<TermId, ElabError> {
    let ins = ctx.module.node_inputs(nid).unwrap_or(&[]);
    match kind {
        NodeKind::Const(cid) => Ok(lower_const(ctx, ctx.module.const_val(cid), span)),
        NodeKind::LoadParam { index } => {
            let reg = ctx.module.regions.get(enclosing);
            let pvid = reg.and_then(|r| r.params.get(index as usize)).copied();
            Ok(ctx.val_var(pvid.unwrap_or(ValueId(0)), span))
        }
        NodeKind::Prim(op) => lower_prim(ctx, op, ins, span),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            let callee = ctx.var(func_sym(fid), span);
            let args = ins.iter().map(|&v| ctx.val_var(v, span)).collect();
            Ok(ctx.app(callee, args, span))
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => {
            let (&callee_v, rest) = ins.split_first().unwrap_or((&ValueId(0), &[]));
            let callee = ctx.val_var(callee_v, span);
            let args = rest.iter().map(|&v| ctx.val_var(v, span)).collect();
            Ok(ctx.app(callee, args, span))
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => Ok(lower_lambda(
            ctx,
            body,
            param_count as usize,
            ins,
            reg_terms,
            span,
        )),
        NodeKind::Gamma { branches } => Ok(lower_gamma(ctx, branches, ins, reg_terms, span)),
        NodeKind::Theta { body } => Ok(lower_theta(ctx, body, ins, reg_terms, span)),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => Ok(lower_else_handle(
            ctx,
            body,
            arms,
            default_arm,
            ins,
            reg_terms,
            span,
        )),
        NodeKind::PortCall {
            port,
            op: PortOp::Push,
        } => Ok(lower_port_push(ctx, port, ins, span)),
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported ZIR node in AD kernel oracle",
            span,
        }),
    }
}

pub(crate) fn wrap_z_combinator(
    ctx: &mut ZirKernelCtx<'_>,
    fn_sym: SymId,
    inner_lam: TermId,
    arity: Option<usize>,
    span: Span,
) -> TermId {
    let gen_f = ctx.lam(vec![fn_sym], inner_lam, span);
    apply_z_fixed(ctx, gen_f, arity, span)
}

fn apply_z_fixed(
    ctx: &mut ZirKernelCtx<'_>,
    gen_term: TermId,
    arity: Option<usize>,
    span: Span,
) -> TermId {
    let f_sym = ctx.fresh_sym();
    let (h1, h2) = (
        z_half(ctx, f_sym, arity, span),
        z_half(ctx, f_sym, arity, span),
    );
    let app = ctx.app(h1, vec![h2], span);
    ctx.wrap_lets(&[(f_sym, gen_term)], app, span)
}

fn z_half(ctx: &mut ZirKernelCtx<'_>, f_sym: SymId, arity: Option<usize>, span: Span) -> TermId {
    let x_sym = ctx.fresh_sym();
    let (x1, x2) = (ctx.var(x_sym, span), ctx.var(x_sym, span));
    let xx = ctx.app(x1, vec![x2], span);
    let wrapped = if let Some(n) = arity {
        let arg_syms: Vec<SymId> = (0..n).map(|_| ctx.fresh_sym()).collect();
        let fwd_args = arg_syms.iter().map(|&s| ctx.var(s, span)).collect();
        let eta_body = ctx.app(xx, fwd_args, span);
        ctx.lam(arg_syms, eta_body, span)
    } else {
        ctx.lam(Vec::new(), xx, span)
    };
    let f_ref = ctx.var(f_sym, span);
    let call_f = ctx.app(f_ref, vec![wrapped], span);
    ctx.lam(vec![x_sym], call_f, span)
}
