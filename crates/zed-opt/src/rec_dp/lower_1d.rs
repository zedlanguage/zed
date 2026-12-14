//! `d == 1` general (non-linear) recursion lowering for recursive-to-DP
//! (`Wave O22A`): an `O(n)`-time, `O(1)`-space single `Theta` carrying
//! `L = max_k |d_k|` scalar registers (`r_l = f(q - sigma * l)`), iterated from
//! the base-case anchor toward the input in the monotone direction `sigma`.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_zir::{
    PrimOp, RegionId, RegionKind, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ThetaWavefrontSpec,
    ValueId, ZirModule, ZirType, validate_theta_plan,
};

use super::analyze::RecDpPlan;
use super::emit::{CallImpl, Em, clone_body, dummy_value, int_fact, param_map};

/// Lowers a rolling-register plan inside DP region `dp_r`; returns
/// `(f(p), plan attached)`.
pub(crate) fn lower_rolling(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    (dp_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
    interner: &Interner,
) -> (ValueId, bool) {
    let Some((&dim, &end)) = plan.dims.first().zip(p.first()) else {
        em.fail();
        return (ValueId(0), false);
    };
    let (Some(anchor), Some(lags)) = (
        dim.anchor,
        usize::try_from(dim.max_lag).ok().filter(|&l| l > 0),
    ) else {
        em.fail();
        return (ValueId(0), false);
    };
    let start = em.int(dp_r, anchor);
    let dummy = em.int(dp_r, dummy_value(plan));
    let mut init = Vec::with_capacity(lags + 1);
    init.push(start);
    init.extend(std::iter::repeat_n(dummy, lags));
    let facts = vec![int_fact(); lags + 1];
    let (body, ps) = em.region(RegionKind::ThetaBody, &facts);
    let q = [ps[0]];
    let regs = &ps[1..];
    let pm = param_map(plan, fparams, &q);
    let v = clone_body(src, em, plan, body, &pm, &CallImpl::Registers(regs));
    let next = em.add_const(body, ps[0], dim.sigma);
    let op = if dim.sigma > 0 {
        PrimOp::Le
    } else {
        PrimOp::Ge
    };
    let cont = em.cmp(body, op, next, end);
    let mut res = Vec::with_capacity(lags + 2);
    res.extend([cont, next, v]);
    res.extend_from_slice(&regs[..lags - 1]);
    em.set_results(body, &res);
    let outs = em.theta(dp_r, body, &init, &facts);
    let value = outs.get(1).copied().unwrap_or(ValueId(0));
    let Some(fdef) = src.funcs.get(plan.func) else {
        em.fail();
        return (value, false);
    };
    let ring = u32::try_from(lags).unwrap_or(1);
    let attached = attach_ring_plan(em, (fdef.name, ZirType::Int), (ring, ring), None, interner);
    (value, attached)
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
