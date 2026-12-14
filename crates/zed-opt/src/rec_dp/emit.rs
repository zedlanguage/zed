//! Shared ZIR emission helpers for recursive-to-DP lowering (`Wave O22A`):
//! a thin builder cursor, integer/boolean primitive shorthands, forwarding
//! `Gamma` selects, `Theta` plan attachment, and the self-call-intercepting
//! function-body cloner.

#![forbid(unsafe_code)]

use std::ops::Range;

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IdSpan, IntInterval, ModuleBuilder,
    NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ThetaGenVarSpec, ThetaKeyOnlySplit,
    ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind,
    ThetaStopSpec, ThetaWavefrontSpec, ValueId, ZirModule, ZirType, validate_theta_plan,
};

use super::RecDpError;
use super::analyze::RecDpPlan;
use super::lower_nd::SlabReads;
use crate::contify_scc_clone::{
    bind_slice, direct_child_regions, get_node, get_region, region_param_specs, sanitize_fact,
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

/// Thin emission cursor over a [`ModuleBuilder`].
pub(crate) struct Em<'b> {
    pub(crate) b: &'b mut ModuleBuilder,
    pub(crate) span: Span,
}

impl Em<'_> {
    pub(crate) fn int(&mut self, r: RegionId, c: i64) -> Result<ValueId, RecDpError> {
        let cv = ConstVal::Int(Int::from(c));
        Ok(self.b.emit_const(r, cv, int_fact(), self.span)?.1)
    }

    pub(crate) fn exact_int(&mut self, r: RegionId, c: i64) -> Result<ValueId, RecDpError> {
        let cv = ConstVal::Int(Int::from(c));
        Ok(self.b.emit_const(r, cv, exact_fact(c), self.span)?.1)
    }

    pub(crate) fn prim(
        &mut self,
        r: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        fact: EdgeFact,
    ) -> Result<ValueId, RecDpError> {
        Ok(self.b.emit_prim(r, op, ins, fact, self.span)?.1)
    }

    pub(crate) fn add(
        &mut self,
        r: RegionId,
        a: ValueId,
        b: ValueId,
    ) -> Result<ValueId, RecDpError> {
        self.prim(r, PrimOp::Add, &[a, b], int_fact())
    }

    pub(crate) fn sub(
        &mut self,
        r: RegionId,
        a: ValueId,
        b: ValueId,
    ) -> Result<ValueId, RecDpError> {
        self.prim(r, PrimOp::Sub, &[a, b], int_fact())
    }

    pub(crate) fn mul(
        &mut self,
        r: RegionId,
        a: ValueId,
        b: ValueId,
    ) -> Result<ValueId, RecDpError> {
        self.prim(r, PrimOp::Mul, &[a, b], int_fact())
    }

    /// `a + c` for a small constant step `c`.
    pub(crate) fn add_const(
        &mut self,
        r: RegionId,
        a: ValueId,
        c: i64,
    ) -> Result<ValueId, RecDpError> {
        let cv = self.int(r, c)?;
        self.add(r, a, cv)
    }

    pub(crate) fn cmp(
        &mut self,
        r: RegionId,
        op: PrimOp,
        a: ValueId,
        b: ValueId,
    ) -> Result<ValueId, RecDpError> {
        self.prim(r, op, &[a, b], bool_fact())
    }

    pub(crate) fn and(
        &mut self,
        r: RegionId,
        a: ValueId,
        b: ValueId,
    ) -> Result<ValueId, RecDpError> {
        self.prim(r, PrimOp::And, &[a, b], bool_fact())
    }

    pub(crate) fn region(
        &mut self,
        kind: RegionKind,
        facts: &[EdgeFact],
    ) -> Result<(RegionId, Vec<ValueId>), RecDpError> {
        let specs: Vec<ParamSpec> = facts.iter().cloned().map(ParamSpec::new).collect();
        Ok(self.b.create_region(kind, &specs)?)
    }

    /// Two-way `Gamma(pred)`: the `false` arm forwards `fwd[keep]` unchanged,
    /// the `true` arm computes replacement values from its forwarded params.
    pub(crate) fn select(
        &mut self,
        r: RegionId,
        pred: ValueId,
        fwd: &[ValueId],
        keep: Range<usize>,
        then_fn: impl FnOnce(&mut Self, RegionId, &[ValueId]) -> Result<Vec<ValueId>, RecDpError>,
    ) -> Result<Vec<ValueId>, RecDpError> {
        let facts = vec![int_fact(); fwd.len()];
        let (else_r, else_ps) = self.region(RegionKind::GammaBranch, &facts)?;
        let kept = else_ps
            .get(keep.clone())
            .ok_or(RecDpError::Malformed)?
            .to_vec();
        self.b.set_region_results(else_r, &kept)?;
        let (then_r, then_ps) = self.region(RegionKind::GammaBranch, &facts)?;
        let res = then_fn(self, then_r, &then_ps)?;
        if res.len() != kept.len() {
            return Err(RecDpError::Malformed);
        }
        self.b.set_region_results(then_r, &res)?;
        let outs = vec![int_fact(); kept.len()];
        Ok(self
            .b
            .emit_gamma(r, pred, fwd, &[else_r, then_r], &outs, self.span)?
            .1)
    }

    /// Emits a do-while `Theta` and returns its final carried values.
    pub(crate) fn theta(
        &mut self,
        r: RegionId,
        body: RegionId,
        init: &[ValueId],
        facts: &[EdgeFact],
    ) -> Result<Vec<ValueId>, RecDpError> {
        Ok(self.b.emit_theta(r, body, init, facts, self.span)?.1)
    }
}

/// Attaches a validated `GenLoop` plan with `FixedRing(ring)` retention and an
/// optional certified `d`-dimensional wavefront.
pub(crate) fn attach_ring_plan(
    em: &mut Em<'_>,
    (name, state_ty): (SymId, ZirType),
    (ring, lag): (u32, u32),
    wavefront: Option<ThetaWavefrontSpec>,
    interner: &Interner,
) -> bool {
    let gv = ThetaGenVarSpec {
        slot: 0,
        ty: state_ty,
        local: false,
        carry_forward: false,
        max_lookback: lag,
        retention: ThetaRetentionSpec::FixedRing(ring),
        may_carry_skipped_sentinel: false,
        debug_name: Some(name),
    };
    let stops = vec![ThetaStopSpec {
        kind: ThetaStopKind::WhileBefore,
        is_presburger: true,
        can_bubble_atom: false,
        reads_primed: false,
    }];
    let mut plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![gv],
        Vec::new(),
        stops,
        Vec::new(),
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 1,
            has_upper_bound: true,
        },
        None,
        ThetaKeyOnlySplit::default(),
        true,
        Some(name),
        em.span,
        interner,
    );
    if let Some(wf) = wavefront {
        plan = plan.with_wavefront(wf, interner);
    }
    let ok = validate_theta_plan(&plan).is_ok();
    if ok {
        em.b.attach_theta_plan(plan);
    }
    ok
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

/// Clones `plan.body` into `dst` with parameters rebound to `params`,
/// intercepting every direct self-call through `calls`; returns the result.
pub(crate) fn clone_body(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    dst: RegionId,
    params: &[ValueId],
    calls: &CallImpl<'_>,
) -> Result<ValueId, RecDpError> {
    let mut cl = Cloner {
        src,
        plan,
        calls,
        params,
        vmap: DenseMap::with_capacity(src.values.len()),
        rmap: DenseMap::with_capacity(16),
    };
    cl.run(em, dst)
}

struct Cloner<'s, 'c> {
    src: &'s ZirModule,
    plan: &'s RecDpPlan,
    calls: &'s CallImpl<'c>,
    params: &'s [ValueId],
    vmap: DenseMap<ValueId, ValueId>,
    rmap: DenseMap<RegionId, RegionId>,
}

impl Cloner<'_, '_> {
    fn run(&mut self, em: &mut Em<'_>, dst: RegionId) -> Result<ValueId, RecDpError> {
        let src = self.src;
        let body = self.plan.body;
        bind_slice(&mut self.vmap, &get_region(src, body)?.params, self.params);
        self.rmap.insert(body, dst);
        let mut stack: Vec<(RegionId, RegionId, usize)> = vec![(body, dst, 0)];
        while let Some((src_r, dst_r, cursor)) = stack.last_mut() {
            let (src_r, dst_r) = (*src_r, *dst_r);
            let nodes = &get_region(src, src_r)?.nodes;
            if *cursor < nodes.len() {
                let nid = nodes[*cursor];
                if let Some(child) = self.next_uncloned_branch(nid)? {
                    let c_reg = get_region(src, child)?;
                    let specs = region_param_specs(src, &c_reg.params);
                    let (child_dst, ps) = em.b.create_region(c_reg.kind, &specs)?;
                    bind_slice(&mut self.vmap, &c_reg.params, &ps);
                    self.rmap.insert(child, child_dst);
                    stack.push((child, child_dst, 0));
                    continue;
                }
                self.emit_node(em, src_r == body, dst_r, nid)?;
                *cursor += 1;
            } else {
                stack.pop();
                if src_r != body {
                    let res: Vec<ValueId> = get_region(src, src_r)?
                        .results
                        .iter()
                        .map(|&v| self.map(v))
                        .collect();
                    em.b.set_region_results(dst_r, &res)?;
                }
            }
        }
        let r0 = *get_region(src, body)?
            .results
            .first()
            .ok_or(RecDpError::Malformed)?;
        Ok(self.map(r0))
    }

    fn map(&self, v: ValueId) -> ValueId {
        self.vmap.get(v).copied().unwrap_or(v)
    }

    fn next_uncloned_branch(&self, nid: NodeId) -> Result<Option<RegionId>, RecDpError> {
        let kind = get_node(self.src, nid)?.kind;
        Ok(direct_child_regions(self.src, kind)
            .into_iter()
            .find(|&c| self.rmap.get(c).is_none()))
    }

    fn emit_node(
        &mut self,
        em: &mut Em<'_>,
        in_root: bool,
        dst: RegionId,
        nid: NodeId,
    ) -> Result<(), RecDpError> {
        let src = self.src;
        let kind = get_node(src, nid)?.kind;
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
                let cv = src.const_val(cid).cloned().ok_or(RecDpError::Malformed)?;
                vec![em.b.emit_const(dst, cv, first_fact, sp)?.1]
            }
            NodeKind::Prim(op) => em.b.emit_node(dst, NodeKind::Prim(op), &ins, &facts, sp)?.1,
            NodeKind::LoadParam { index } if in_root => {
                vec![
                    *self
                        .params
                        .get(index as usize)
                        .ok_or(RecDpError::Malformed)?,
                ]
            }
            NodeKind::LoadParam { index } => {
                vec![em.b.emit_load_param(dst, index, first_fact, sp)?.1]
            }
            NodeKind::Return => Vec::new(),
            NodeKind::Apply {
                target: ApplyTarget::Direct(_),
            } => {
                let pos = self
                    .plan
                    .calls
                    .binary_search_by_key(&nid, |&(c, _)| c)
                    .map_err(|_| RecDpError::Malformed)?;
                let k = self.plan.calls[pos].1;
                vec![self.emit_call(em, dst, k, &ins, &first_fact)?]
            }
            NodeKind::Gamma { branches } => {
                let brs = src
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .map(|&r| self.rmap.get(r).copied().ok_or(RecDpError::Malformed))
                    .collect::<Result<Vec<RegionId>, RecDpError>>()?;
                let (pred, fwd) = ins.split_first().ok_or(RecDpError::Malformed)?;
                em.b.emit_gamma(dst, *pred, fwd, &brs, &facts, sp)?.1
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.emit_else(em, dst, (body, arms, default_arm), (&ins, &facts, sp))?,
            _ => return Err(RecDpError::Malformed),
        };
        if new_outs.len() != outs.len() && !matches!(kind, NodeKind::Return) {
            return Err(RecDpError::Malformed);
        }
        bind_slice(&mut self.vmap, outs, &new_outs);
        Ok(())
    }

    fn emit_else(
        &self,
        em: &mut Em<'_>,
        dst: RegionId,
        (body, arms, default_arm): (RegionId, IdSpan, Option<RegionId>),
        (ins, facts, sp): (&[ValueId], &[EdgeFact], Span),
    ) -> Result<Vec<ValueId>, RecDpError> {
        let nb = *self.rmap.get(body).ok_or(RecDpError::Malformed)?;
        let new_arms = self
            .src
            .else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .map(|a| {
                Ok(ElseArm {
                    atom: a.atom,
                    handler: *self.rmap.get(a.handler).ok_or(RecDpError::Malformed)?,
                })
            })
            .collect::<Result<Vec<_>, RecDpError>>()?;
        let new_def = match default_arm {
            Some(d) => Some(*self.rmap.get(d).ok_or(RecDpError::Malformed)?),
            None => None,
        };
        Ok(em
            .b
            .emit_else_handle(dst, nb, &new_arms, new_def, ins, facts, sp)?
            .1)
    }

    fn emit_call(
        &self,
        em: &mut Em<'_>,
        dst: RegionId,
        k: usize,
        ins: &[ValueId],
        fact: &EdgeFact,
    ) -> Result<ValueId, RecDpError> {
        match self.calls {
            CallImpl::Dummy(c) => em.int(dst, *c),
            CallImpl::Recurse => {
                let target = ApplyTarget::Direct(self.plan.func);
                let outs =
                    em.b.emit_apply(dst, target, ins, std::slice::from_ref(fact), em.span)?
                        .1;
                outs.first().copied().ok_or(RecDpError::Malformed)
            }
            CallImpl::Registers(regs) => {
                let lag = self
                    .plan
                    .deps
                    .get(k)
                    .and_then(|d| d.first())
                    .map_or(0, |c| c.unsigned_abs());
                let slot = usize::try_from(lag).ok().and_then(|l| l.checked_sub(1));
                slot.and_then(|s| regs.get(s).copied())
                    .ok_or(RecDpError::Malformed)
            }
            CallImpl::Slab(reads) => reads.emit_read(em, dst, k),
        }
    }
}

/// In-domain dummy value for provably dead or unreachable table reads: the
/// integer nearest `0` inside the declared result interval.
pub(crate) fn dummy_value(plan: &RecDpPlan) -> i64 {
    let iv = plan
        .result_fact
        .domain
        .as_ref()
        .and_then(|d| d.interval.as_ref());
    let lo = iv.and_then(|i| i.lo.as_ref()).and_then(Int::to_i64);
    let hi = iv.and_then(|i| i.hi.as_ref()).and_then(Int::to_i64);
    match (lo, hi) {
        (Some(l), _) if l > 0 => l,
        (_, Some(h)) if h < 0 => h,
        _ => 0,
    }
}
