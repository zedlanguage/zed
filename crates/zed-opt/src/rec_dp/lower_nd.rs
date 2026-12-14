//! `d >= 2` affine-hyperplane wavefront lowering for recursive-to-DP
//! (`Wave O22A`): a lexicographic nested `Theta` nest over the reachable box
//! (each axis iterated in its monotone direction `sigma_r`, which orders every
//! dependence vector strictly before its sink) with an outer-axis slab ring of
//! `L_0 + 1` flattened `(d - 1)`-dimensional slabs (`L_0 = max_k |d_{k,0}|`),
//! plus a certified `d`-dimensional `ThetaWavefrontSpec` for tiled execution.
//!
//! The box is `[anchor_r, p_r]` (or `[p_r, anchor_r]`) on anchored axes; on
//! unanchored axes it extends `Phi(p) * max_k |d_{k,r}|` beyond `p_r`, where
//! `Phi(p) = sum_{anchored s} |p_s - anchor_s|` bounds the recursion depth
//! (every dependence makes `>= 1` progress on an anchored axis). Reads that
//! cross an unanchored box face are only issued at unreachable cells and
//! return the in-domain dummy.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_zir::{PrimOp, RegionId, RegionKind, ThetaWavefrontSpec, ValueId, ZirModule, ZirType};

use super::RecDpError;
use super::analyze::RecDpPlan;
use super::emit::{
    CallImpl, Em, attach_ring_plan, clone_body, dummy_value, int_fact, param_map, slab_fact,
};

/// Runtime per-axis box `[lo_r, hi_r]` and flattened slab strides (axes `>= 1`).
pub(crate) struct Bounds {
    pub(crate) lo: Vec<ValueId>,
    pub(crate) hi: Vec<ValueId>,
    pub(crate) stride: Vec<ValueId>,
    pub(crate) slab_len: ValueId,
}

/// Table-read context for one innermost cell evaluation.
pub(crate) struct SlabReads<'a> {
    pub(crate) plan: &'a RecDpPlan,
    /// Current (partially written) slab.
    pub(crate) cur: ValueId,
    /// `prev[j - 1]` = slab `j` outer steps back.
    pub(crate) prev: &'a [ValueId],
    /// Flattened offset of the current cell.
    pub(crate) off: ValueId,
    /// Per-dependence flattened offset delta `sum_{r >= 1} d_{k,r} * stride_r`.
    pub(crate) deltas: &'a [ValueId],
    /// Loop indices of the current cell.
    pub(crate) q: &'a [ValueId],
    pub(crate) bounds: &'a Bounds,
    pub(crate) dummy: i64,
}

impl SlabReads<'_> {
    /// Emits the read of `f(q - d_k)` in region `r`.
    pub(crate) fn emit_read(
        &self,
        em: &mut Em<'_>,
        r: RegionId,
        k: usize,
    ) -> Result<ValueId, RecDpError> {
        let dep = self.plan.deps.get(k).ok_or(RecDpError::Malformed)?;
        let ring = usize::try_from(dep.first().map_or(0, |c| c.unsigned_abs()))
            .map_err(|_| RecDpError::Malformed)?;
        let slab = match ring.checked_sub(1) {
            None => self.cur,
            Some(j) => *self.prev.get(j).ok_or(RecDpError::Malformed)?,
        };
        let delta = *self.deltas.get(k).ok_or(RecDpError::Malformed)?;
        let idx = em.sub(r, self.off, delta)?;
        let mut ok: Option<ValueId> = None;
        for (axis, dp) in self.plan.dims.iter().enumerate() {
            let comp = dep.get(axis).copied().unwrap_or(0);
            if dp.anchor.is_some() || comp == 0 {
                continue;
            }
            let c = em.int(r, comp)?;
            let src_q = em.sub(r, self.q[axis], c)?;
            let test = if dp.sigma > 0 {
                em.cmp(r, PrimOp::Ge, src_q, self.bounds.lo[axis])?
            } else {
                em.cmp(r, PrimOp::Le, src_q, self.bounds.hi[axis])?
            };
            ok = Some(match ok {
                Some(prev) => em.and(r, prev, test)?,
                None => test,
            });
        }
        let Some(ok) = ok else {
            return em.prim(r, PrimOp::ArrayGet, &[slab, idx], int_fact());
        };
        let (else_r, _) = em.region(RegionKind::GammaBranch, &[])?;
        let dv = em.int(else_r, self.dummy)?;
        em.b.set_region_results(else_r, &[dv])?;
        let (then_r, _) = em.region(RegionKind::GammaBranch, &[])?;
        let got = em.prim(then_r, PrimOp::ArrayGet, &[slab, idx], int_fact())?;
        em.b.set_region_results(then_r, &[got])?;
        let outs =
            em.b.emit_gamma(r, ok, &[], &[else_r, then_r], &[int_fact()], em.span)?
                .1;
        outs.first().copied().ok_or(RecDpError::Malformed)
    }
}

/// Read-only state threaded through the nested axis emission.
struct NestCtx<'a> {
    src: &'a ZirModule,
    plan: &'a RecDpPlan,
    fparams: &'a [ValueId],
    bounds: &'a Bounds,
    deltas: &'a [ValueId],
    prev: &'a [ValueId],
    dummy: i64,
}

/// Lowers a `d >= 2` plan inside DP region `dp_r`; returns `(f(p), plan attached)`.
pub(crate) fn lower_slab(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    (dp_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
    interner: &Interner,
) -> Result<(ValueId, bool), RecDpError> {
    let bounds = emit_bounds(em, dp_r, plan, p)?;
    let deltas = emit_deltas(em, dp_r, plan, &bounds)?;
    let d0 = *plan.dims.first().ok_or(RecDpError::Malformed)?;
    let l0 = usize::try_from(d0.max_lag).map_err(|_| RecDpError::Malformed)?;
    if l0 == 0 {
        return Err(RecDpError::Malformed);
    }
    let dummy = dummy_value(plan);
    let mut init = Vec::with_capacity(l0 + 2);
    init.push(if d0.sigma > 0 {
        bounds.lo[0]
    } else {
        bounds.hi[0]
    });
    for _ in 0..=l0 {
        init.push(prefill_slab(em, dp_r, bounds.slab_len, dummy)?);
    }
    let mut facts = vec![int_fact()];
    facts.extend(std::iter::repeat_n(slab_fact(), l0 + 1));
    let (obody, op) = em.region(RegionKind::ThetaBody, &facts)?;
    let ctx = NestCtx {
        src,
        plan,
        fparams,
        bounds: &bounds,
        deltas: &deltas,
        prev: &op[1..=l0],
        dummy,
    };
    let mut q = vec![op[0]];
    let cur = emit_axis(em, &ctx, 1, obody, op[l0 + 1], &mut q)?;
    let next = em.add_const(obody, op[0], d0.sigma)?;
    let cont = if d0.sigma > 0 {
        em.cmp(obody, PrimOp::Le, next, bounds.hi[0])?
    } else {
        em.cmp(obody, PrimOp::Ge, next, bounds.lo[0])?
    };
    let mut res = vec![cont, next, cur];
    res.extend_from_slice(&op[1..=l0]);
    em.b.set_region_results(obody, &res)?;
    let outs = em.theta(dp_r, obody, &init, &facts)?;
    let last = *outs.get(1).ok_or(RecDpError::Malformed)?;
    let off_p = flat_offset(em, dp_r, &bounds, p)?;
    let value = em.prim(dp_r, PrimOp::ArrayGet, &[last, off_p], int_fact())?;
    let name = src.funcs.get(plan.func).ok_or(RecDpError::Malformed)?.name;
    let ring = u32::try_from(l0 + 1).map_err(|_| RecDpError::Malformed)?;
    let lag = u32::try_from(l0).map_err(|_| RecDpError::Malformed)?;
    let wf = ThetaWavefrontSpec {
        normal: plan.shape.normal.clone(),
        dependence_vectors: plan.deps.clone(),
    };
    let state_ty = ZirType::Array(Box::new(ZirType::Int));
    let attached = attach_ring_plan(em, (name, state_ty), (ring, lag), Some(wf), interner);
    Ok((value, attached))
}

/// Emits one axis `Theta` (recursing inward) and returns the updated slab.
fn emit_axis(
    em: &mut Em<'_>,
    ctx: &NestCtx<'_>,
    axis: usize,
    region: RegionId,
    slab_in: ValueId,
    q: &mut Vec<ValueId>,
) -> Result<ValueId, RecDpError> {
    let dp = *ctx.plan.dims.get(axis).ok_or(RecDpError::Malformed)?;
    let (lo, hi) = (ctx.bounds.lo[axis], ctx.bounds.hi[axis]);
    let start = if dp.sigma > 0 { lo } else { hi };
    let (body, ps) = em.region(RegionKind::ThetaBody, &[int_fact(), slab_fact()])?;
    q.push(ps[0]);
    let slab = if axis + 1 < ctx.plan.dims.len() {
        emit_axis(em, ctx, axis + 1, body, ps[1], q)?
    } else {
        emit_cell(em, ctx, body, ps[1], q)?
    };
    q.pop();
    let next = em.add_const(body, ps[0], dp.sigma)?;
    let cont = if dp.sigma > 0 {
        em.cmp(body, PrimOp::Le, next, hi)?
    } else {
        em.cmp(body, PrimOp::Ge, next, lo)?
    };
    em.b.set_region_results(body, &[cont, next, slab])?;
    let outs = em.theta(region, body, &[start, slab_in], &[int_fact(), slab_fact()])?;
    outs.get(1).copied().ok_or(RecDpError::Malformed)
}

/// Evaluates the cloned body at cell `q` and writes it into `slab`.
fn emit_cell(
    em: &mut Em<'_>,
    ctx: &NestCtx<'_>,
    body: RegionId,
    slab: ValueId,
    q: &[ValueId],
) -> Result<ValueId, RecDpError> {
    let off = flat_offset(em, body, ctx.bounds, q)?;
    let reads = SlabReads {
        plan: ctx.plan,
        cur: slab,
        prev: ctx.prev,
        off,
        deltas: ctx.deltas,
        q,
        bounds: ctx.bounds,
        dummy: ctx.dummy,
    };
    let pm = param_map(ctx.plan, ctx.fparams, q);
    let v = clone_body(ctx.src, em, ctx.plan, body, &pm, &CallImpl::Slab(&reads))?;
    em.prim(body, PrimOp::ArraySet, &[slab, off, v], slab_fact())
}

/// `sum_{r >= 1} (q_r - lo_r) * stride_r`.
fn flat_offset(
    em: &mut Em<'_>,
    r: RegionId,
    bounds: &Bounds,
    q: &[ValueId],
) -> Result<ValueId, RecDpError> {
    let last = q.len().saturating_sub(1);
    let mut acc: Option<ValueId> = None;
    for axis in 1..q.len() {
        let rel = em.sub(r, q[axis], bounds.lo[axis])?;
        let term = if axis == last {
            rel
        } else {
            em.mul(r, rel, bounds.stride[axis])?
        };
        acc = Some(match acc {
            Some(a) => em.add(r, a, term)?,
            None => term,
        });
    }
    acc.ok_or(RecDpError::Malformed)
}

/// Runtime box bounds, strides, and slab length.
fn emit_bounds(
    em: &mut Em<'_>,
    r: RegionId,
    plan: &RecDpPlan,
    p: &[ValueId],
) -> Result<Bounds, RecDpError> {
    let d = plan.dims.len();
    let phi = if plan.dims.iter().any(|dp| dp.anchor.is_none()) {
        Some(emit_phi(em, r, plan, p)?)
    } else {
        None
    };
    let (mut lo, mut hi) = (Vec::with_capacity(d), Vec::with_capacity(d));
    for (axis, dp) in plan.dims.iter().enumerate() {
        let (l, h) = match (dp.anchor, dp.sigma > 0) {
            (Some(a), true) => (em.int(r, a)?, p[axis]),
            (Some(a), false) => (p[axis], em.int(r, a)?),
            (None, up) => {
                let m = em.int(r, dp.max_lag)?;
                let reach = em.mul(r, phi.ok_or(RecDpError::Malformed)?, m)?;
                if up {
                    (em.sub(r, p[axis], reach)?, p[axis])
                } else {
                    (p[axis], em.add(r, p[axis], reach)?)
                }
            }
        };
        lo.push(l);
        hi.push(h);
    }
    let one = em.int(r, 1)?;
    let mut stride = vec![one; d];
    let mut slab_len = one;
    for axis in (1..d).rev() {
        let span = em.sub(r, hi[axis], lo[axis])?;
        let extent = em.add(r, span, one)?;
        if axis == 1 {
            slab_len = em.mul(r, stride[1], extent)?;
        } else {
            stride[axis - 1] = em.mul(r, stride[axis], extent)?;
        }
    }
    Ok(Bounds {
        lo,
        hi,
        stride,
        slab_len,
    })
}

/// `Phi(p) = sum_{anchored s} sigma_s (p_s - anchor_s) >= 0` inside the domain.
fn emit_phi(
    em: &mut Em<'_>,
    r: RegionId,
    plan: &RecDpPlan,
    p: &[ValueId],
) -> Result<ValueId, RecDpError> {
    let mut acc: Option<ValueId> = None;
    for (axis, dp) in plan.dims.iter().enumerate() {
        let Some(a) = dp.anchor else {
            continue;
        };
        let av = em.int(r, a)?;
        let term = if dp.sigma > 0 {
            em.sub(r, p[axis], av)?
        } else {
            em.sub(r, av, p[axis])?
        };
        acc = Some(match acc {
            Some(x) => em.add(r, x, term)?,
            None => term,
        });
    }
    acc.ok_or(RecDpError::Malformed)
}

/// Per-dependence flattened offset deltas.
fn emit_deltas(
    em: &mut Em<'_>,
    r: RegionId,
    plan: &RecDpPlan,
    bounds: &Bounds,
) -> Result<Vec<ValueId>, RecDpError> {
    let mut out = Vec::with_capacity(plan.deps.len());
    for dep in &plan.deps {
        let mut acc: Option<ValueId> = None;
        for (axis, &comp) in dep.iter().enumerate().skip(1) {
            if comp == 0 {
                continue;
            }
            let c = em.int(r, comp)?;
            let term = em.mul(r, c, bounds.stride[axis])?;
            acc = Some(match acc {
                Some(a) => em.add(r, a, term)?,
                None => term,
            });
        }
        out.push(match acc {
            Some(a) => a,
            None => em.int(r, 0)?,
        });
    }
    Ok(out)
}

/// Allocates one `[int]` slab of `len >= 1` dummy cells.
fn prefill_slab(
    em: &mut Em<'_>,
    r: RegionId,
    len: ValueId,
    dummy: i64,
) -> Result<ValueId, RecDpError> {
    let empty = em.prim(r, PrimOp::ArrayMake, &[], slab_fact())?;
    let zero = em.int(r, 0)?;
    let dv = em.int(r, dummy)?;
    let (body, ps) = em.region(RegionKind::ThetaBody, &[int_fact(), slab_fact()])?;
    let arr = em.prim(body, PrimOp::ArrayPush, &[ps[1], dv], slab_fact())?;
    let next = em.add_const(body, ps[0], 1)?;
    let cont = em.cmp(body, PrimOp::Lt, next, len)?;
    em.b.set_region_results(body, &[cont, next, arr])?;
    let outs = em.theta(r, body, &[zero, empty], &[int_fact(), slab_fact()])?;
    outs.get(1).copied().ok_or(RecDpError::Malformed)
}
