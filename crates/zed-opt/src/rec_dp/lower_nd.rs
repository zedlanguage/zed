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

use super::analyze::RecDpPlan;
use super::emit::{CallImpl, Em, clone_body, dummy_value, int_fact, param_map, slab_fact};
use super::lower_1d::attach_ring_plan;

/// Maximum total cells evaluated across a `d >= 2` DP box before falling back
/// to exact recursion (prevents unbounded slab prefill on huge box extents).
pub(crate) const MAX_SLAB_TABLE_CELLS: i64 = 1 << 22;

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
    pub(crate) fn emit_read(&self, em: &mut Em<'_>, r: RegionId, k: usize) -> ValueId {
        let Some((dep, &delta)) = self.plan.deps.get(k).zip(self.deltas.get(k)) else {
            em.fail();
            return ValueId(0);
        };
        let ring = usize::try_from(dep.first().map_or(0, |c| c.unsigned_abs())).unwrap_or(0);
        let slab = match ring.checked_sub(1) {
            None => self.cur,
            Some(j) => match self.prev.get(j) {
                Some(&s) => s,
                None => {
                    em.fail();
                    return ValueId(0);
                }
            },
        };
        let idx = em.sub(r, self.off, delta);
        let mut ok: Option<ValueId> = None;
        for (axis, dp) in self.plan.dims.iter().enumerate() {
            let comp = dep.get(axis).copied().unwrap_or(0);
            if dp.anchor.is_some() || comp == 0 {
                continue;
            }
            let c = em.int(r, comp);
            let src_q = em.sub(r, self.q[axis], c);
            let test = if dp.sigma > 0 {
                em.cmp(r, PrimOp::Ge, src_q, self.bounds.lo[axis])
            } else {
                em.cmp(r, PrimOp::Le, src_q, self.bounds.hi[axis])
            };
            ok = Some(match ok {
                Some(prev) => em.and(r, prev, test),
                None => test,
            });
        }
        let Some(ok) = ok else {
            return em.prim(r, PrimOp::ArrayGet, &[slab, idx], int_fact());
        };
        let (else_r, _) = em.region(RegionKind::GammaBranch, &[]);
        let dv = em.int(else_r, self.dummy);
        em.set_results(else_r, &[dv]);
        let (then_r, _) = em.region(RegionKind::GammaBranch, &[]);
        let got = em.prim(then_r, PrimOp::ArrayGet, &[slab, idx], int_fact());
        em.set_results(then_r, &[got]);
        let outs = em.gamma(r, ok, &[], &[else_r, then_r], &[int_fact()], em.span);
        outs.first().copied().unwrap_or(ValueId(0))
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
) -> (ValueId, bool) {
    if plan.dims.len() < 2 || p.len() < plan.dims.len() {
        em.fail();
        return (ValueId(0), false);
    }
    let d0 = plan.dims[0];
    let Some(l0) = usize::try_from(d0.max_lag).ok().filter(|&l| l > 0) else {
        em.fail();
        return (ValueId(0), false);
    };
    let bounds = emit_bounds(em, dp_r, plan, p);
    let one = em.int(dp_r, 1);
    let outer_span = em.sub(dp_r, bounds.hi[0], bounds.lo[0]);
    let outer_ext = em.add(dp_r, outer_span, one);
    let total_cells = em.mul(dp_r, outer_ext, bounds.slab_len);
    let budget = em.int(dp_r, MAX_SLAB_TABLE_CELLS);
    let in_budget = em.cmp(dp_r, PrimOp::Le, total_cells, budget);
    let (fb_r, _) = em.region(RegionKind::GammaBranch, &[]);
    let fb_v = clone_body(src, em, plan, fb_r, fparams, &CallImpl::Recurse);
    em.set_results(fb_r, &[fb_v]);
    let (run_r, _) = em.region(RegionKind::GammaBranch, &[]);
    let run_v = emit_slab_wavefront(src, em, plan, (run_r, fparams, p), &bounds, l0);
    em.set_results(run_r, &[run_v]);
    let outs = em.gamma(dp_r, in_budget, &[], &[fb_r, run_r], &[int_fact()], em.span);
    let value = outs.first().copied().unwrap_or(ValueId(0));
    let Some(fdef) = src.funcs.get(plan.func) else {
        em.fail();
        return (value, false);
    };
    let ring = u32::try_from(l0 + 1).unwrap_or(2);
    let lag = u32::try_from(l0).unwrap_or(1);
    let wf = ThetaWavefrontSpec {
        normal: plan.shape.normal.clone(),
        dependence_vectors: plan.deps.clone(),
    };
    let state_ty = ZirType::Array(Box::new(ZirType::Int));
    let attached = attach_ring_plan(em, (fdef.name, state_ty), (ring, lag), Some(wf), interner);
    (value, attached)
}

/// Emits the in-budget slab-ring `Theta` wavefront nest inside `run_r`.
fn emit_slab_wavefront(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    (run_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
    bounds: &Bounds,
    l0: usize,
) -> ValueId {
    let d0 = plan.dims[0];
    let deltas = emit_deltas(em, run_r, plan, bounds);
    let dummy = dummy_value(plan);
    let mut init = Vec::with_capacity(l0 + 2);
    init.push(if d0.sigma > 0 {
        bounds.lo[0]
    } else {
        bounds.hi[0]
    });
    for _ in 0..=l0 {
        init.push(prefill_slab(em, run_r, bounds.slab_len, dummy));
    }
    let mut facts = vec![int_fact()];
    facts.extend(std::iter::repeat_n(slab_fact(), l0 + 1));
    let (obody, op) = em.region(RegionKind::ThetaBody, &facts);
    let ctx = NestCtx {
        src,
        plan,
        fparams,
        bounds,
        deltas: &deltas,
        prev: &op[1..=l0],
        dummy,
    };
    let mut q = vec![op[0]];
    let cur = emit_axis(em, &ctx, 1, obody, op[l0 + 1], &mut q);
    let next = em.add_const(obody, op[0], d0.sigma);
    let cont = if d0.sigma > 0 {
        em.cmp(obody, PrimOp::Le, next, bounds.hi[0])
    } else {
        em.cmp(obody, PrimOp::Ge, next, bounds.lo[0])
    };
    let mut res = vec![cont, next, cur];
    res.extend_from_slice(&op[1..=l0]);
    em.set_results(obody, &res);
    let outs = em.theta(run_r, obody, &init, &facts);
    let last = outs.get(1).copied().unwrap_or(ValueId(0));
    let off_p = flat_offset(em, run_r, bounds, p);
    em.prim(run_r, PrimOp::ArrayGet, &[last, off_p], int_fact())
}

/// Emits one axis `Theta` (recursing inward) and returns the updated slab.
fn emit_axis(
    em: &mut Em<'_>,
    ctx: &NestCtx<'_>,
    axis: usize,
    region: RegionId,
    slab_in: ValueId,
    q: &mut Vec<ValueId>,
) -> ValueId {
    let dp = ctx.plan.dims[axis];
    let (lo, hi) = (ctx.bounds.lo[axis], ctx.bounds.hi[axis]);
    let start = if dp.sigma > 0 { lo } else { hi };
    let (body, ps) = em.region(RegionKind::ThetaBody, &[int_fact(), slab_fact()]);
    q.push(ps[0]);
    let slab = if axis + 1 < ctx.plan.dims.len() {
        emit_axis(em, ctx, axis + 1, body, ps[1], q)
    } else {
        emit_cell(em, ctx, body, ps[1], q)
    };
    q.pop();
    let next = em.add_const(body, ps[0], dp.sigma);
    let cont = if dp.sigma > 0 {
        em.cmp(body, PrimOp::Le, next, hi)
    } else {
        em.cmp(body, PrimOp::Ge, next, lo)
    };
    em.set_results(body, &[cont, next, slab]);
    let outs = em.theta(region, body, &[start, slab_in], &[int_fact(), slab_fact()]);
    outs.get(1).copied().unwrap_or(ValueId(0))
}

/// Evaluates the cloned body at cell `q` and writes it into `slab`.
fn emit_cell(
    em: &mut Em<'_>,
    ctx: &NestCtx<'_>,
    body: RegionId,
    slab: ValueId,
    q: &[ValueId],
) -> ValueId {
    let off = flat_offset(em, body, ctx.bounds, q);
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
    let v = clone_body(ctx.src, em, ctx.plan, body, &pm, &CallImpl::Slab(&reads));
    em.prim(body, PrimOp::ArraySet, &[slab, off, v], slab_fact())
}

/// `sum_{r >= 1} (q_r - lo_r) * stride_r` (`q.len() >= 2`).
fn flat_offset(em: &mut Em<'_>, r: RegionId, bounds: &Bounds, q: &[ValueId]) -> ValueId {
    let last = q.len() - 1;
    let term_at = |em: &mut Em<'_>, axis: usize| {
        let rel = em.sub(r, q[axis], bounds.lo[axis]);
        if axis == last {
            rel
        } else {
            em.mul(r, rel, bounds.stride[axis])
        }
    };
    let mut acc = term_at(em, 1);
    for axis in 2..q.len() {
        let term = term_at(em, axis);
        acc = em.add(r, acc, term);
    }
    acc
}

/// Runtime box bounds, strides, and slab length.
fn emit_bounds(em: &mut Em<'_>, r: RegionId, plan: &RecDpPlan, p: &[ValueId]) -> Bounds {
    let d = plan.dims.len();
    let phi = plan
        .dims
        .iter()
        .any(|dp| dp.anchor.is_none())
        .then(|| emit_phi(em, r, plan, p));
    let (mut lo, mut hi) = (Vec::with_capacity(d), Vec::with_capacity(d));
    for (axis, dp) in plan.dims.iter().enumerate() {
        let (l, h) = match (dp.anchor, dp.sigma > 0) {
            (Some(a), true) => (em.int(r, a), p[axis]),
            (Some(a), false) => (p[axis], em.int(r, a)),
            (None, up) => {
                let m = em.int(r, dp.max_lag);
                let reach = em.mul(r, phi.unwrap_or(ValueId(0)), m);
                if up {
                    (em.sub(r, p[axis], reach), p[axis])
                } else {
                    (p[axis], em.add(r, p[axis], reach))
                }
            }
        };
        lo.push(l);
        hi.push(h);
    }
    let one = em.int(r, 1);
    let mut stride = vec![one; d];
    let mut slab_len = one;
    for axis in (1..d).rev() {
        let span = em.sub(r, hi[axis], lo[axis]);
        let extent = em.add(r, span, one);
        if axis == 1 {
            slab_len = em.mul(r, stride[1], extent);
        } else {
            stride[axis - 1] = em.mul(r, stride[axis], extent);
        }
    }
    Bounds {
        lo,
        hi,
        stride,
        slab_len,
    }
}

/// `Phi(p) = sum_{anchored s} sigma_s (p_s - anchor_s) >= 0` inside the domain.
pub(super) fn emit_phi(em: &mut Em<'_>, r: RegionId, plan: &RecDpPlan, p: &[ValueId]) -> ValueId {
    let mut acc: Option<ValueId> = None;
    for (axis, dp) in plan.dims.iter().enumerate() {
        let Some(a) = dp.anchor else {
            continue;
        };
        let av = em.int(r, a);
        let term = if dp.sigma > 0 {
            em.sub(r, p[axis], av)
        } else {
            em.sub(r, av, p[axis])
        };
        acc = Some(match acc {
            Some(x) => em.add(r, x, term),
            None => term,
        });
    }
    match acc {
        Some(v) => v,
        None => {
            em.fail();
            ValueId(0)
        }
    }
}

/// Per-dependence flattened offset deltas.
fn emit_deltas(em: &mut Em<'_>, r: RegionId, plan: &RecDpPlan, bounds: &Bounds) -> Vec<ValueId> {
    let mut out = Vec::with_capacity(plan.deps.len());
    for dep in &plan.deps {
        let mut acc: Option<ValueId> = None;
        for (axis, &comp) in dep.iter().enumerate().skip(1) {
            if comp == 0 {
                continue;
            }
            let c = em.int(r, comp);
            let term = em.mul(r, c, bounds.stride[axis]);
            acc = Some(match acc {
                Some(a) => em.add(r, a, term),
                None => term,
            });
        }
        out.push(match acc {
            Some(a) => a,
            None => em.int(r, 0),
        });
    }
    out
}

/// Allocates one `[int]` slab of `len >= 1` dummy cells.
fn prefill_slab(em: &mut Em<'_>, r: RegionId, len: ValueId, dummy: i64) -> ValueId {
    let empty = em.prim(r, PrimOp::ArrayMake, &[], slab_fact());
    let zero = em.int(r, 0);
    let dv = em.int(r, dummy);
    let (body, ps) = em.region(RegionKind::ThetaBody, &[int_fact(), slab_fact()]);
    let arr = em.prim(body, PrimOp::ArrayPush, &[ps[1], dv], slab_fact());
    let next = em.add_const(body, ps[0], 1);
    let cont = em.cmp(body, PrimOp::Lt, next, len);
    em.set_results(body, &[cont, next, arr]);
    let outs = em.theta(r, body, &[zero, empty], &[int_fact(), slab_fact()]);
    outs.get(1).copied().unwrap_or(ValueId(0))
}
