//! `d >= 2` affine-hyperplane wavefront lowering (`Wave O22A`) with dynamic
//! `O(min(m, n))` 2D orientation selection and skewed thin-strip ping-pong reuse.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_zir::{PrimOp, RegionId, RegionKind, ThetaWavefrontSpec, ValueId, ZirModule, ZirType};

use super::analyze::RecDpPlan;
use super::emit::{CallImpl, Em, clone_body, dummy_value, int_fact, param_map, slab_fact};
use super::lower_1d::attach_ring_plan;

pub(crate) const MAX_SLAB_TABLE_CELLS: i64 = 1 << 22;

pub(crate) struct Bounds {
    pub(crate) lo: Vec<ValueId>,
    pub(crate) hi: Vec<ValueId>,
    pub(crate) stride: Vec<ValueId>,
    pub(crate) slab_len: ValueId,
}

pub(crate) struct SlabReads<'a> {
    pub(crate) plan: &'a RecDpPlan,
    pub(crate) cur: ValueId,
    pub(crate) prev: &'a [ValueId],
    pub(crate) off: ValueId,
    pub(crate) deltas: &'a [ValueId],
    pub(crate) q: &'a [ValueId],
    pub(crate) bounds: &'a Bounds,
    pub(crate) dummy: i64,
}

impl SlabReads<'_> {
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
            ok = Some(ok.map_or(test, |prev| em.and(r, prev, test)));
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
        em.gamma(r, ok, &[], &[else_r, then_r], &[int_fact()], em.span)
            .first()
            .copied()
            .unwrap_or(ValueId(0))
    }
}

struct NestCtx<'a> {
    src: &'a ZirModule,
    plan: &'a RecDpPlan,
    fparams: &'a [ValueId],
    bounds: &'a Bounds,
    deltas: &'a [ValueId],
    prev: &'a [ValueId],
    dummy: i64,
}

fn transpose_2d_plan(plan: &RecDpPlan) -> Option<(RecDpPlan, usize)> {
    if plan.dims.len() != 2 {
        return None;
    }
    let l1 = usize::try_from(plan.dims[1].max_lag)
        .ok()
        .filter(|&l| l > 0)?;
    let (s0, s1) = (plan.dims[0].sigma, plan.dims[1].sigma);
    if !plan
        .deps
        .iter()
        .all(|d| d.len() == 2 && (d[1] * s1 > 0 || (d[1] == 0 && d[0] * s0 > 0)))
    {
        return None;
    }
    let mut tplan = plan.clone();
    tplan.dims = vec![plan.dims[1], plan.dims[0]];
    tplan.deps = plan.deps.iter().map(|d| vec![d[1], d[0]]).collect();
    Some((tplan, l1))
}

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
    let Some(l0) = usize::try_from(plan.dims[0].max_lag)
        .ok()
        .filter(|&l| l > 0)
    else {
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
    let run_v = emit_best_orientation(src, em, plan, (run_r, fparams, p), (&bounds, outer_ext), l0);
    em.set_results(run_r, &[run_v]);
    let value = em
        .gamma(dp_r, in_budget, &[], &[fb_r, run_r], &[int_fact()], em.span)
        .first()
        .copied()
        .unwrap_or(ValueId(0));
    let Some(fdef) = src.funcs.get(plan.func) else {
        em.fail();
        return (value, false);
    };
    let (ring, lag) = (
        u32::try_from(l0 + 1).unwrap_or(2),
        u32::try_from(l0).unwrap_or(1),
    );
    let wf = ThetaWavefrontSpec {
        normal: plan.shape.normal.clone(),
        dependence_vectors: plan.deps.clone(),
    };
    let state_ty = ZirType::Array(Box::new(ZirType::Int));
    (
        value,
        attach_ring_plan(em, (fdef.name, state_ty), (ring, lag), Some(wf), interner),
    )
}

fn emit_best_orientation(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    (run_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
    (bounds, outer_ext): (&Bounds, ValueId),
    l0: usize,
) -> ValueId {
    let Some((tplan, l1)) = transpose_2d_plan(plan) else {
        return emit_oriented_slab(src, em, plan, (run_r, fparams, p), (bounds, outer_ext), l0);
    };
    let r0_k = em.int(run_r, i64::try_from(l0 + 1).unwrap_or(2));
    let r1_k = em.int(run_r, i64::try_from(l1 + 1).unwrap_or(2));
    let (cost0, cost1) = (
        em.mul(run_r, r0_k, bounds.slab_len),
        em.mul(run_r, r1_k, outer_ext),
    );
    let use_trans = em.cmp(run_r, PrimOp::Lt, cost1, cost0);
    let (br_orig, _) = em.region(RegionKind::GammaBranch, &[]);
    let obounds = emit_bounds(em, br_orig, plan, p);
    let v_orig = emit_oriented_slab(
        src,
        em,
        plan,
        (br_orig, fparams, p),
        (&obounds, outer_ext),
        l0,
    );
    em.set_results(br_orig, &[v_orig]);
    let (br_trans, _) = em.region(RegionKind::GammaBranch, &[]);
    let tp = [p[1], p[0]];
    let tbounds = emit_bounds(em, br_trans, &tplan, &tp);
    let v_trans = emit_oriented_slab(
        src,
        em,
        &tplan,
        (br_trans, fparams, &tp),
        (&tbounds, bounds.slab_len),
        l1,
    );
    em.set_results(br_trans, &[v_trans]);
    em.gamma(
        run_r,
        use_trans,
        &[],
        &[br_orig, br_trans],
        &[int_fact()],
        em.span,
    )
    .first()
    .copied()
    .unwrap_or(ValueId(0))
}

fn emit_oriented_slab(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    (r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
    (bounds, outer_ext): (&Bounds, ValueId),
    l0: usize,
) -> ValueId {
    if plan.dims.len() != 2 || l0 != 1 || plan.dims[0].sigma != 1 || plan.dims[1].sigma != 1 {
        return emit_slab_wavefront(src, em, plan, (r, fparams, p), bounds, l0, false);
    }
    let (c512, c256, c2) = (em.int(r, 512), em.int(r, 256), em.int(r, 2));
    let gt512 = em.cmp(r, PrimOp::Gt, outer_ext, c512);
    let le256 = em.cmp(r, PrimOp::Le, bounds.slab_len, c256);
    let twice_in = em.mul(r, bounds.slab_len, c2);
    let skew = em.cmp(r, PrimOp::Gt, outer_ext, twice_in);
    let t0 = em.and(r, gt512, le256);
    let thin = em.and(r, t0, skew);
    let (br_norm, _) = em.region(RegionKind::GammaBranch, &[]);
    let vn = emit_slab_wavefront(src, em, plan, (br_norm, fparams, p), bounds, l0, false);
    em.set_results(br_norm, &[vn]);
    let (br_thin, _) = em.region(RegionKind::GammaBranch, &[]);
    let vt = emit_slab_wavefront(src, em, plan, (br_thin, fparams, p), bounds, l0, true);
    em.set_results(br_thin, &[vt]);
    em.gamma(r, thin, &[], &[br_norm, br_thin], &[int_fact()], em.span)
        .first()
        .copied()
        .unwrap_or(ValueId(0))
}

fn emit_slab_wavefront(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    (run_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
    bounds: &Bounds,
    l0: usize,
    thin_strip: bool,
) -> ValueId {
    let d0 = plan.dims[0];
    let (deltas, dummy) = (emit_deltas(em, run_r, plan, bounds), dummy_value(plan));
    let start = if d0.sigma > 0 {
        bounds.lo[0]
    } else {
        bounds.hi[0]
    };
    let (mut init, mut facts) = (Vec::with_capacity(l0 + 2), Vec::with_capacity(l0 + 2));
    if !thin_strip {
        init.push(start);
        facts.push(int_fact());
    }
    for _ in 0..=l0 {
        init.push(prefill_slab(em, run_r, bounds.slab_len, dummy));
        facts.push(slab_fact());
    }
    if thin_strip {
        init.push(start);
        facts.push(int_fact());
    }
    let (obody, op) = em.region(RegionKind::ThetaBody, &facts);
    let (idx_v, prev_slabs, cur_in) = if thin_strip {
        (op[l0 + 1], &op[..l0], op[l0])
    } else {
        (op[0], &op[1..=l0], op[l0 + 1])
    };
    let ctx = NestCtx {
        src,
        plan,
        fparams,
        bounds,
        deltas: &deltas,
        prev: prev_slabs,
        dummy,
    };
    let mut q = vec![idx_v];
    let cur = emit_axis(em, &ctx, 1, obody, cur_in, &mut q);
    let next = em.add_const(obody, idx_v, d0.sigma);
    let cont = if d0.sigma > 0 {
        em.cmp(obody, PrimOp::Le, next, bounds.hi[0])
    } else {
        em.cmp(obody, PrimOp::Ge, next, bounds.lo[0])
    };
    let mut res = Vec::with_capacity(l0 + 3);
    res.push(cont);
    if thin_strip {
        res.push(cur);
        res.extend_from_slice(prev_slabs);
        res.push(next);
    } else {
        res.extend([next, cur]);
        res.extend_from_slice(prev_slabs);
    }
    em.set_results(obody, &res);
    let outs = em.theta(run_r, obody, &init, &facts);
    let last = outs
        .get(usize::from(!thin_strip))
        .copied()
        .unwrap_or(ValueId(0));
    let off_p = flat_offset(em, run_r, bounds, p);
    em.prim(run_r, PrimOp::ArrayGet, &[last, off_p], int_fact())
}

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
    em.theta(region, body, &[start, slab_in], &[int_fact(), slab_fact()])
        .get(1)
        .copied()
        .unwrap_or(ValueId(0))
}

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
    let v = clone_body(
        ctx.src,
        em,
        ctx.plan,
        body,
        &param_map(ctx.plan, ctx.fparams, q),
        &CallImpl::Slab(&reads),
    );
    em.prim(body, PrimOp::ArraySet, &[slab, off, v], slab_fact())
}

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
    let (mut stride, mut slab_len) = (vec![one; d], one);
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

pub(super) fn emit_phi(em: &mut Em<'_>, r: RegionId, plan: &RecDpPlan, p: &[ValueId]) -> ValueId {
    let mut acc: Option<ValueId> = None;
    for (axis, dp) in plan.dims.iter().enumerate() {
        let Some(a) = dp.anchor else { continue };
        let av = em.int(r, a);
        let term = if dp.sigma > 0 {
            em.sub(r, p[axis], av)
        } else {
            em.sub(r, av, p[axis])
        };
        acc = Some(acc.map_or(term, |x| em.add(r, x, term)));
    }
    acc.unwrap_or_else(|| {
        em.fail();
        ValueId(0)
    })
}

fn emit_deltas(em: &mut Em<'_>, r: RegionId, plan: &RecDpPlan, bounds: &Bounds) -> Vec<ValueId> {
    plan.deps
        .iter()
        .map(|dep| {
            let mut acc: Option<ValueId> = None;
            for (axis, &comp) in dep.iter().enumerate().skip(1) {
                if comp == 0 {
                    continue;
                }
                let c = em.int(r, comp);
                let term = em.mul(r, c, bounds.stride[axis]);
                acc = Some(acc.map_or(term, |a| em.add(r, a, term)));
            }
            acc.unwrap_or_else(|| em.int(r, 0))
        })
        .collect()
}

fn prefill_slab(em: &mut Em<'_>, r: RegionId, len: ValueId, dummy: i64) -> ValueId {
    let empty = em.prim(r, PrimOp::ArrayMake, &[], slab_fact());
    let (zero, dv) = (em.int(r, 0), em.int(r, dummy));
    let (body, ps) = em.region(RegionKind::ThetaBody, &[int_fact(), slab_fact()]);
    let arr = em.prim(body, PrimOp::ArrayPush, &[ps[1], dv], slab_fact());
    let next = em.add_const(body, ps[0], 1);
    let cont = em.cmp(body, PrimOp::Lt, next, len);
    em.set_results(body, &[cont, next, arr]);
    em.theta(r, body, &[zero, empty], &[int_fact(), slab_fact()])
        .get(1)
        .copied()
        .unwrap_or(ValueId(0))
}
