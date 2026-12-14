//! `d == 1` general (non-linear) recursion lowering for recursive-to-DP
//! (`Wave O22A`): an `O(n)`-time, `O(1)`-space single `Theta` carrying
//! `L = max_k |d_k|` scalar registers (`r_l = f(q - sigma * l)`), iterated from
//! the base-case anchor toward the input in the monotone direction `sigma`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_zir::{PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType};

use super::RecDpError;
use super::analyze::RecDpPlan;
use super::emit::{CallImpl, Em, attach_ring_plan, clone_body, dummy_value, int_fact, param_map};

/// Lowers a rolling-register plan inside DP region `dp_r`; returns
/// `(f(p), plan attached)`.
pub(crate) fn lower_rolling(
    src: &ZirModule,
    em: &mut Em<'_>,
    plan: &RecDpPlan,
    (dp_r, fparams, p): (RegionId, &[ValueId], &[ValueId]),
    interner: &Interner,
) -> Result<(ValueId, bool), RecDpError> {
    let dim = *plan.dims.first().ok_or(RecDpError::Malformed)?;
    let anchor = dim.anchor.ok_or(RecDpError::Malformed)?;
    let lags = usize::try_from(dim.max_lag).map_err(|_| RecDpError::Malformed)?;
    let end = *p.first().ok_or(RecDpError::Malformed)?;
    if lags == 0 {
        return Err(RecDpError::Malformed);
    }
    let start = em.int(dp_r, anchor)?;
    let dummy = em.int(dp_r, dummy_value(plan))?;
    let mut init = Vec::with_capacity(lags + 1);
    init.push(start);
    init.extend(std::iter::repeat_n(dummy, lags));
    let facts = vec![int_fact(); lags + 1];
    let (body, ps) = em.region(RegionKind::ThetaBody, &facts)?;
    let q = [ps[0]];
    let regs = &ps[1..];
    let pm = param_map(plan, fparams, &q);
    let v = clone_body(src, em, plan, body, &pm, &CallImpl::Registers(regs))?;
    let next = em.add_const(body, ps[0], dim.sigma)?;
    let op = if dim.sigma > 0 {
        PrimOp::Le
    } else {
        PrimOp::Ge
    };
    let cont = em.cmp(body, op, next, end)?;
    let mut res = Vec::with_capacity(lags + 2);
    res.extend([cont, next, v]);
    res.extend_from_slice(&regs[..lags - 1]);
    em.b.set_region_results(body, &res)?;
    let outs = em.theta(dp_r, body, &init, &facts)?;
    let value = *outs.get(1).ok_or(RecDpError::Malformed)?;
    let name = src.funcs.get(plan.func).ok_or(RecDpError::Malformed)?.name;
    let ring = u32::try_from(lags).map_err(|_| RecDpError::Malformed)?;
    let attached = attach_ring_plan(em, (name, ZirType::Int), (ring, ring), None, interner);
    Ok((value, attached))
}
