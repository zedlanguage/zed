//! Shared ZIR emission helpers for recursive-to-DP lowering (`Wave O22A`):
//! a latching builder cursor, integer/boolean primitive shorthands, forwarding
//! `Gamma` selects, and the self-call-intercepting function-body cloner.
#![forbid(unsafe_code)]
use super::RecDpError;
use super::affine_wf::ring2_types::SliceExpr;
use super::analyze::RecDpPlan;
use super::lower_nd::SlabReads;
use crate::contify_scc_clone::{
    clone_node_normal, direct_child_regions, region_param_specs, sanitize_fact,
};
use std::ops::Range;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IdSpan, IntInterval, ModuleBuilder,
    NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirModule,
    ZirType,
};

/// Unrefined arbitrary-precision integer fact (`Mixed` representation).
pub(crate) const fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

/// Boolean fact.
pub(crate) const fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

/// Fact of an exact integer singleton `c` (proves non-zero divisors).
pub(crate) fn exact_fact(c: i64) -> EdgeFact {
    int_fact().with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(c),
        Int::from(c),
    )))
}

/// `[int]` slab fact.
pub(crate) fn slab_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

/// Latching emission cursor over a [`ModuleBuilder`]: records the first
/// [`RecDpError`] once and surfaces it from [`Self::finish`].
pub(crate) struct Em<'b> {
    pub(crate) b: &'b mut ModuleBuilder,
    pub(crate) span: Span,
    pub(crate) err: Option<RecDpError>,
}

impl<'b> Em<'b> {
    pub(crate) const fn new(b: &'b mut ModuleBuilder, span: Span) -> Self {
        Self { b, span, err: None }
    }

    pub(crate) fn latch<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.err.is_none() {
                    self.err = Some(RecDpError::InvalidZir(e));
                }
                fallback
            }
        }
    }

    pub(crate) fn fail(&mut self) {
        if self.err.is_none() {
            self.err = Some(RecDpError::Malformed);
        }
    }

    pub(crate) fn req<T>(&mut self, opt: Option<T>) -> Option<T> {
        if opt.is_none() {
            self.fail();
        }
        opt
    }

    pub(crate) fn finish<T>(self, val: T) -> Result<T, RecDpError> {
        match self.err {
            Some(e) => Err(e),
            None => Ok(val),
        }
    }

    pub(crate) fn emit_const(
        &mut self,
        r: RegionId,
        cv: ConstVal,
        f: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self.b.emit_const(r, cv, f, sp);
        self.latch(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn int(&mut self, r: RegionId, c: i64) -> ValueId {
        self.emit_const(r, ConstVal::Int(Int::from(c)), int_fact(), self.span)
    }

    pub(crate) fn exact_int(&mut self, r: RegionId, c: i64) -> ValueId {
        self.emit_const(r, ConstVal::Int(Int::from(c)), exact_fact(c), self.span)
    }

    pub(crate) fn bool_const(&mut self, r: RegionId, v: bool) -> ValueId {
        self.emit_const(r, ConstVal::Bool(v), bool_fact(), self.span)
    }

    pub(crate) fn prim(
        &mut self,
        r: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        f: EdgeFact,
    ) -> ValueId {
        let res = self.b.emit_prim(r, op, ins, f, self.span);
        self.latch(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn add(&mut self, r: RegionId, a: ValueId, b: ValueId) -> ValueId {
        self.prim(r, PrimOp::Add, &[a, b], int_fact())
    }

    pub(crate) fn sub(&mut self, r: RegionId, a: ValueId, b: ValueId) -> ValueId {
        self.prim(r, PrimOp::Sub, &[a, b], int_fact())
    }

    pub(crate) fn mul(&mut self, r: RegionId, a: ValueId, b: ValueId) -> ValueId {
        self.prim(r, PrimOp::Mul, &[a, b], int_fact())
    }

    /// `a + c` for a small constant step `c`.
    pub(crate) fn add_const(&mut self, r: RegionId, a: ValueId, c: i64) -> ValueId {
        let cv = self.int(r, c);
        self.add(r, a, cv)
    }

    pub(crate) fn cmp(&mut self, r: RegionId, op: PrimOp, a: ValueId, b: ValueId) -> ValueId {
        self.prim(r, op, &[a, b], bool_fact())
    }

    pub(crate) fn and(&mut self, r: RegionId, a: ValueId, b: ValueId) -> ValueId {
        self.prim(r, PrimOp::And, &[a, b], bool_fact())
    }

    pub(crate) fn region_specs(
        &mut self,
        kind: RegionKind,
        specs: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.b.create_region(kind, specs);
        self.latch(res, (RegionId(0), Vec::new()))
    }

    pub(crate) fn region(
        &mut self,
        kind: RegionKind,
        facts: &[EdgeFact],
    ) -> (RegionId, Vec<ValueId>) {
        let specs: Vec<ParamSpec> = facts.iter().cloned().map(ParamSpec::new).collect();
        self.region_specs(kind, &specs)
    }

    pub(crate) fn set_results(&mut self, r: RegionId, results: &[ValueId]) {
        let res = self.b.set_region_results(r, results);
        self.latch(res, ());
    }

    pub(crate) fn gamma(
        &mut self,
        r: RegionId,
        pred: ValueId,
        fwd: &[ValueId],
        branches: &[RegionId],
        outs: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self.b.emit_gamma(r, pred, fwd, branches, outs, sp);
        self.latch(res, (NodeId(0), Vec::new())).1
    }

    /// Two-way `Gamma(pred)`: the `false` arm forwards `fwd[keep]` unchanged,
    /// the `true` arm computes replacement values from its forwarded params.
    pub(crate) fn select(
        &mut self,
        r: RegionId,
        pred: ValueId,
        fwd: &[ValueId],
        keep: Range<usize>,
        then_fn: impl FnOnce(&mut Self, RegionId, &[ValueId]) -> Vec<ValueId>,
    ) -> Vec<ValueId> {
        let facts = vec![int_fact(); fwd.len()];
        let (else_r, else_ps) = self.region(RegionKind::GammaBranch, &facts);
        let Some(kept) = self.req(else_ps.get(keep).map(<[ValueId]>::to_vec)) else {
            return Vec::new();
        };
        self.set_results(else_r, &kept);
        let (then_r, then_ps) = self.region(RegionKind::GammaBranch, &facts);
        let res = then_fn(self, then_r, &then_ps);
        if res.len() != kept.len() {
            self.fail();
            return vec![ValueId(0); kept.len()];
        }
        self.set_results(then_r, &res);
        let outs = vec![int_fact(); kept.len()];
        self.gamma(r, pred, fwd, &[else_r, then_r], &outs, self.span)
    }

    /// Emits a do-while `Theta` and returns its final carried values.
    pub(crate) fn theta(
        &mut self,
        r: RegionId,
        body: RegionId,
        init: &[ValueId],
        facts: &[EdgeFact],
    ) -> Vec<ValueId> {
        let res = self.b.emit_theta(r, body, init, facts, self.span);
        self.latch(res, (NodeId(0), Vec::new())).1
    }
}

/// How a cloned direct self-call is materialized.
pub(crate) enum CallImpl<'a> {
    /// Dead call on a provable base path: an in-domain dummy constant.
    Dummy(i64),
    /// Real recursive call (exact out-of-domain fallback).
    Recurse,
    /// 1D rolling registers: dependence lag `l` reads `regs[l - 1]`.
    Registers(&'a [ValueId]),
    /// `d`-D slab-ring table read.
    Slab(&'a SlabReads<'a>),
}

/// Original-function parameter values rebound for one cloned evaluation.
pub(crate) fn param_map(plan: &RecDpPlan, fparams: &[ValueId], q: &[ValueId]) -> Vec<ValueId> {
    let mut map = fparams.to_vec();
    for (dim, &qv) in plan.dims.iter().zip(q) {
        if let Some(slot) = map.get_mut(dim.param) {
            *slot = qv;
        }
    }
    map
}

pub(crate) fn clone_body(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    dst: RegionId,
    params: &[ValueId],
    calls: &CallImpl<'_>,
) -> ValueId {
    let mut cl = Cloner {
        src,
        plan,
        calls,
        params,
        vmap: FastHashMap::default(),
        rmap: FastHashMap::default(),
    };
    cl.run(em, dst).unwrap_or(ValueId(0))
}

struct Cloner<'s, 'c> {
    src: &'s ZirModule,
    plan: &'s RecDpPlan,
    calls: &'s CallImpl<'c>,
    params: &'s [ValueId],
    vmap: FastHashMap<ValueId, ValueId>,
    rmap: FastHashMap<RegionId, RegionId>,
}

impl Cloner<'_, '_> {
    fn run(&mut self, em: &mut Em<'_>, dst: RegionId) -> Option<ValueId> {
        let src = self.src;
        let body = self.plan.body;
        let body_reg = em.req(src.regions.get(body))?;
        self.vmap.extend(
            body_reg
                .params
                .iter()
                .copied()
                .zip(self.params.iter().copied()),
        );
        self.rmap.insert(body, dst);
        let mut stack: Vec<(RegionId, RegionId, usize)> = vec![(body, dst, 0)];
        while let Some((src_r, dst_r, cursor)) = stack.last_mut() {
            let (src_r, dst_r) = (*src_r, *dst_r);
            let reg = em.req(src.regions.get(src_r))?;
            if *cursor < reg.nodes.len() {
                let nid = reg.nodes[*cursor];
                let node = em.req(src.nodes.get(nid))?;
                let child = direct_child_regions(src, node.kind)
                    .into_iter()
                    .find(|&c| !self.rmap.contains_key(&c));
                if let Some(child) = child {
                    let c_reg = em.req(src.regions.get(child))?;
                    let specs = region_param_specs(src, &c_reg.params);
                    let (child_dst, ps) = em.region_specs(c_reg.kind, &specs);
                    self.vmap.extend(c_reg.params.iter().copied().zip(ps));
                    self.rmap.insert(child, child_dst);
                    stack.push((child, child_dst, 0));
                    continue;
                }
                self.emit_node(em, src_r == body, dst_r, nid)?;
                *cursor += 1;
            } else {
                stack.pop();
                if src_r != body {
                    let res: Vec<ValueId> = reg.results.iter().map(|&v| self.map(v)).collect();
                    em.set_results(dst_r, &res);
                }
            }
        }
        let &r0 = em.req(body_reg.results.first())?;
        Some(self.map(r0))
    }

    fn map(&self, v: ValueId) -> ValueId {
        self.vmap.get(&v).copied().unwrap_or(v)
    }

    fn emit_node(
        &mut self,
        em: &mut Em<'_>,
        in_root: bool,
        dst: RegionId,
        nid: NodeId,
    ) -> Option<()> {
        let src = self.src;
        let kind = em.req(src.nodes.get(nid))?.kind;
        let outs = src.node_outputs(nid).unwrap_or(&[]);
        let ins: Vec<ValueId> = src
            .node_inputs(nid)
            .unwrap_or(&[])
            .iter()
            .map(|&v| self.map(v))
            .collect();
        let facts: Vec<EdgeFact> = outs
            .iter()
            .map(|&v| sanitize_fact(src.edge_fact(v)))
            .collect();
        let first_fact = facts.first().cloned().unwrap_or_default();
        let sp = src.node_span(nid).unwrap_or(em.span);
        let new_outs: Vec<ValueId> = match kind {
            NodeKind::Const(cid) => {
                let cv = em.req(src.const_val(cid).cloned())?;
                vec![em.emit_const(dst, cv, first_fact, sp)]
            }
            NodeKind::Prim(op) => {
                let res = em.b.emit_node(dst, NodeKind::Prim(op), &ins, &facts, sp);
                em.latch(res, (NodeId(0), Vec::new())).1
            }
            NodeKind::LoadParam { index } if in_root => {
                vec![*em.req(self.params.get(index as usize))?]
            }
            NodeKind::LoadParam { index } => {
                let res = em.b.emit_load_param(dst, index, first_fact, sp);
                vec![em.latch(res, (NodeId(0), ValueId(0))).1]
            }
            NodeKind::Return => Vec::new(),
            NodeKind::Apply {
                target: ApplyTarget::Direct(_),
            } => {
                let pos = em.req(self.plan.calls.binary_search_by_key(&nid, |&(c, _)| c).ok())?;
                vec![self.emit_call(em, dst, self.plan.calls[pos].1, &ins, &first_fact)?]
            }
            NodeKind::Gamma { branches } => {
                let (&pred, fwd) = em.req(ins.split_first())?;
                let brs: Vec<RegionId> = src
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .map(|&r| self.rmap.get(&r).copied().unwrap_or(r))
                    .collect();
                em.gamma(dst, pred, fwd, &brs, &facts, sp)
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.emit_else(em, dst, (body, arms, default_arm), (&ins, &facts, sp)),
            _ => {
                em.fail();
                return None;
            }
        };
        self.vmap.extend(outs.iter().copied().zip(new_outs));
        Some(())
    }

    fn emit_else(
        &self,
        em: &mut Em<'_>,
        dst: RegionId,
        (body, arms, default_arm): (RegionId, IdSpan, Option<RegionId>),
        (ins, facts, sp): (&[ValueId], &[EdgeFact], Span),
    ) -> Vec<ValueId> {
        let nb = self.rmap.get(&body).copied().unwrap_or(body);
        let new_arms: Vec<ElseArm> = self
            .src
            .else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .map(|a| ElseArm {
                atom: a.atom,
                handler: self.rmap.get(&a.handler).copied().unwrap_or(a.handler),
            })
            .collect();
        let new_def = default_arm.map(|d| self.rmap.get(&d).copied().unwrap_or(d));
        let res =
            em.b.emit_else_handle(dst, nb, &new_arms, new_def, ins, facts, sp);
        em.latch(res, (NodeId(0), Vec::new())).1
    }

    fn emit_call(
        &self,
        em: &mut Em<'_>,
        dst: RegionId,
        k: usize,
        ins: &[ValueId],
        fact: &EdgeFact,
    ) -> Option<ValueId> {
        match self.calls {
            CallImpl::Dummy(c) => Some(em.int(dst, *c)),
            CallImpl::Recurse => {
                let target = ApplyTarget::Direct(self.plan.func);
                let res =
                    em.b.emit_apply(dst, target, ins, std::slice::from_ref(fact), em.span);
                let outs = em.latch(res, (NodeId(0), Vec::new())).1;
                Some(outs.first().copied().unwrap_or(ValueId(0)))
            }
            CallImpl::Registers(regs) => {
                let lag = self
                    .plan
                    .deps
                    .get(k)
                    .and_then(|d| d.first())
                    .map_or(0, |c| c.unsigned_abs());
                let val = usize::try_from(lag)
                    .ok()
                    .and_then(|l| l.checked_sub(1))
                    .and_then(|s| regs.get(s).copied());
                em.req(val)
            }
            CallImpl::Slab(reads) => Some(reads.emit_read(em, dst, k)),
        }
    }
}

pub(crate) fn dummy_value(plan: &RecDpPlan) -> i64 {
    let iv = plan
        .result_fact
        .domain
        .as_ref()
        .and_then(|d| d.interval.as_ref());
    let (lo, hi) = (
        iv.and_then(|i| i.lo.as_ref()).and_then(Int::to_i64),
        iv.and_then(|i| i.hi.as_ref()).and_then(Int::to_i64),
    );
    match (lo, hi) {
        (Some(l), _) if l > 0 => l,
        (_, Some(h)) if h < 0 => h,
        _ => 0,
    }
}

pub(crate) fn widen_step_fact(base: &EdgeFact) -> EdgeFact {
    let iv = base.domain.as_ref().and_then(|d| d.interval.as_ref());
    let bounds = iv.and_then(|i| i.lo.as_ref()?.to_i64().zip(i.hi.as_ref()?.to_i64()));
    let Some((lo, hi)) = bounds.filter(|&(l, h)| l > i64::MIN + 4 && h < i64::MAX - 4 && l <= h)
    else {
        return int_fact();
    };
    let iv = IntInterval::closed(Int::from(lo.min(0)), Int::from(hi + 1));
    int_fact().with_domain(DomainSummary::from_interval(iv))
}

pub(crate) fn eval_slice_expr(
    src: &ZirModule,
    em: &mut Em<'_>,
    dst: RegionId,
    s: &SliceExpr,
    arg: ValueId,
) -> ValueId {
    let mut vmap: DenseMap<ValueId, ValueId> = DenseMap::with_capacity(src.values.len());
    vmap.insert(s.param, arg);
    for &nid in &s.nodes {
        let res = clone_node_normal(src, em.b, dst, nid, &mut vmap);
        em.latch(res, ());
    }
    vmap.get(s.result).copied().unwrap_or(s.result)
}
