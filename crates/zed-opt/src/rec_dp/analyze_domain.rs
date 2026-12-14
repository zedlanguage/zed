//! Base-case domain planning for recursive-to-DP lowering (`Wave O22A`):
//! per-index monotone directions, base-case anchors proven by the exact guard
//! decision procedure, out-of-domain handling, and linear-recurrence (matrix
//! power) recognition.
//!
//! Soundness invariant: for every self-call `k` with path condition `PC_k`
//! and every anchored index `r`, no point within `|d_{k,r}|` of the anchor
//! (inside the declared parameter interval) satisfies `PC_k`. Hence every
//! point reachable from an in-domain input stays on the anchored side, the DP
//! table covers the whole reachable set, and table reads never cross an anchor.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_zir::{EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin};

use super::analyze::{BodyScan, DimPlan, DpMode, ElseKind, MatrixPlan, Reject};
use super::guard::{DimRange, GuardArena, GuardCtx, GuardNode, const_int_of};

/// Maximum lag lowered through matrix squaring (`L + 1 <= 5` state entries).
pub(crate) const MAX_MATRIX_LAG: i64 = 4;
/// Maximum linear-form expression depth.
const MAX_LINEAR_DEPTH: u32 = 32;

/// Declared integer interval of one recursion parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ParamDomain(pub(crate) DimRange);

impl ParamDomain {
    /// Interval of `fact` (`None` for congruence / finite-set / bottom / non-`i64` domains).
    pub(crate) fn of_fact(fact: Option<&EdgeFact>) -> Option<Self> {
        let Some(dom) = &fact?.domain else {
            return Some(Self(DimRange::FULL));
        };
        if dom.is_bottom || dom.congruence.is_some() || dom.finite_set.is_some() {
            return None;
        }
        let Some(iv) = &dom.interval else {
            return Some(Self(DimRange::FULL));
        };
        let lo = match &iv.lo {
            Some(x) => Some(x.to_i64()?),
            None => None,
        };
        let hi = match &iv.hi {
            Some(x) => Some(x.to_i64()?),
            None => None,
        };
        Some(Self(DimRange { lo, hi }))
    }
}

/// Inputs shared by the domain planner.
pub(crate) struct DomainInput<'a> {
    pub(crate) body: RegionId,
    pub(crate) scan: &'a BodyScan,
    pub(crate) pcs: &'a [PathCond],
    pub(crate) calls: &'a [(NodeId, usize)],
    pub(crate) deps: &'a [Vec<i64>],
    pub(crate) rec_pos: &'a [usize],
    pub(crate) doms: &'a [ParamDomain],
}

/// Planned axes, strategy, and out-of-domain handling.
pub(crate) struct DomainPlan {
    pub(crate) dims: Vec<DimPlan>,
    pub(crate) mode: DpMode,
    pub(crate) else_kind: ElseKind,
}

/// Plans every recursion axis and the lowering strategy (fail closed).
pub(crate) fn plan_domain(
    ctx: &GuardCtx<'_>,
    arena: &mut GuardArena,
    inp: &DomainInput<'_>,
) -> Result<DomainPlan, Reject> {
    let d = inp.rec_pos.len();
    let mut dims = Vec::with_capacity(d);
    for r in 0..d {
        let all_nonneg = inp.deps.iter().all(|dep| dep[r] >= 0);
        let all_nonpos = inp.deps.iter().all(|dep| dep[r] <= 0);
        let sigma = match (all_nonneg, all_nonpos) {
            (true, false) => 1,
            (false, true) => -1,
            _ => return Err(Reject::Domain),
        };
        let max_lag = inp.deps.iter().map(|dep| dep[r].abs()).max().unwrap_or(0);
        let dom = inp.doms[r].0;
        let anchor = find_anchor(arena, inp, r, sigma, max_lag).filter(|&a| {
            if sigma > 0 {
                dom.lo.is_none_or(|l| a >= l)
            } else {
                dom.hi.is_none_or(|h| a <= h)
            }
        });
        let crosses_dom = if sigma > 0 {
            dom.lo.is_some()
        } else {
            dom.hi.is_some()
        };
        if anchor.is_none() && crosses_dom {
            return Err(Reject::Domain);
        }
        dims.push(DimPlan {
            param: inp.rec_pos[r],
            sigma,
            anchor,
            max_lag,
        });
    }
    check_unanchored(&dims, inp.deps)?;
    let matrix = if d == 1 {
        plan_matrix(ctx, arena, inp, &dims[0])
    } else {
        None
    };
    let (mode, else_kind) = match matrix {
        Some(m) => {
            let band = DimRange {
                lo: None,
                hi: Some(m.n0.saturating_sub(1)),
            };
            let ek = else_kind_for_band(arena, inp, 0, band);
            (DpMode::Matrix(m), ek)
        }
        None => {
            let ek = else_kind_outside(arena, inp, &dims);
            (
                if d == 1 {
                    DpMode::Rolling
                } else {
                    DpMode::Slab
                },
                ek,
            )
        }
    };
    Ok(DomainPlan {
        dims,
        mode,
        else_kind,
    })
}

/// Largest (`sigma = +1`) or smallest (`sigma = -1`) provably valid anchor.
fn find_anchor(
    arena: &GuardArena,
    inp: &DomainInput<'_>,
    r: usize,
    sigma: i64,
    max_lag: i64,
) -> Option<i64> {
    let mut cands: Vec<i64> = Vec::new();
    for c in arena.anchor_consts(r) {
        for delta in -(max_lag + 1)..=(max_lag + 1) {
            cands.push(c + delta);
        }
    }
    let dom = inp.doms[r].0;
    cands.extend(if sigma > 0 { dom.lo } else { dom.hi });
    cands.sort_unstable();
    cands.dedup();
    if sigma > 0 {
        cands.reverse();
    }
    cands
        .into_iter()
        .find(|&a| anchor_valid(arena, inp, r, sigma, a))
}

/// `true` iff no point within `|d_{k,r}|` of anchor `a` satisfies any `PC_k`,
/// and `a` does not strand all recursion on the out-of-domain side.
fn anchor_valid(arena: &GuardArena, inp: &DomainInput<'_>, r: usize, sigma: i64, a: i64) -> bool {
    let band_ok = inp.calls.iter().zip(inp.pcs).all(|(&(_, k), pc)| {
        let comp = inp.deps[k][r];
        if comp == 0 {
            return true;
        }
        let lag = comp.abs();
        let band = if sigma > 0 {
            DimRange::closed(a, a.saturating_add(lag - 1))
        } else {
            DimRange::closed(a.saturating_sub(lag - 1), a)
        };
        arena.forall_not(pc.guard, &dom_ranges(inp, r, band)) == Some(true)
    });
    if !band_ok {
        return false;
    }
    let (dp_side, out_side) = if sigma > 0 {
        (
            DimRange {
                lo: Some(a),
                hi: None,
            },
            DimRange {
                lo: None,
                hi: Some(a.saturating_sub(1)),
            },
        )
    } else {
        (
            DimRange {
                lo: None,
                hi: Some(a),
            },
            DimRange {
                lo: Some(a.saturating_add(1)),
                hi: None,
            },
        )
    };
    let dp_ranges = dom_ranges(inp, r, dp_side);
    let out_ranges = dom_ranges(inp, r, out_side);
    let dp_all_dead = inp.calls.iter().zip(inp.pcs).all(|(&(_, k), pc)| {
        inp.deps[k][r] == 0 || arena.forall_not(pc.guard, &dp_ranges) == Some(true)
    });
    let out_all_dead = inp.calls.iter().zip(inp.pcs).all(|(&(_, k), pc)| {
        inp.deps[k][r] == 0 || arena.forall_not(pc.guard, &out_ranges) == Some(true)
    });
    !(dp_all_dead && !out_all_dead)
}

/// Declared parameter intervals with index `r` restricted to `band`.
fn dom_ranges(inp: &DomainInput<'_>, r: usize, band: DimRange) -> Vec<DimRange> {
    inp.doms
        .iter()
        .enumerate()
        .map(|(t, d)| if t == r { d.0.meet(band) } else { d.0 })
        .collect()
}

/// At least one anchored axis; with unanchored axes, every dependence must
/// make progress on an anchored axis so the step count stays bounded.
fn check_unanchored(dims: &[DimPlan], deps: &[Vec<i64>]) -> Result<(), Reject> {
    if dims.iter().all(|d| d.anchor.is_none()) {
        return Err(Reject::Domain);
    }
    if dims.iter().any(|d| d.anchor.is_none()) {
        let progress = deps.iter().all(|dep| {
            dims.iter()
                .zip(dep)
                .any(|(dp, &c)| dp.anchor.is_some() && c != 0)
        });
        if !progress {
            return Err(Reject::Domain);
        }
    }
    Ok(())
}

/// `BaseDirect` iff every input beyond some anchor provably takes a base case.
fn else_kind_outside(arena: &GuardArena, inp: &DomainInput<'_>, dims: &[DimPlan]) -> ElseKind {
    for (r, dp) in dims.iter().enumerate() {
        let Some(a) = dp.anchor else {
            continue;
        };
        let band = if dp.sigma > 0 {
            DimRange {
                lo: None,
                hi: Some(a.saturating_sub(1)),
            }
        } else {
            DimRange {
                lo: Some(a.saturating_add(1)),
                hi: None,
            }
        };
        if else_kind_for_band(arena, inp, r, band) == ElseKind::Fallback {
            return ElseKind::Fallback;
        }
    }
    ElseKind::BaseDirect
}

fn else_kind_for_band(
    arena: &GuardArena,
    inp: &DomainInput<'_>,
    r: usize,
    band: DimRange,
) -> ElseKind {
    let ranges = dom_ranges(inp, r, band);
    if inp
        .pcs
        .iter()
        .all(|pc| arena.forall_not(pc.guard, &ranges) == Some(true))
    {
        ElseKind::BaseDirect
    } else {
        ElseKind::Fallback
    }
}

/// Recognizes `f(n) = sum_l a_l f(n - l) + c` with every call in one exact
/// leaf taken for all `n >= n0 = lo + L` (and base for `lo ..= n0 - 1`).
fn plan_matrix(
    ctx: &GuardCtx<'_>,
    arena: &mut GuardArena,
    inp: &DomainInput<'_>,
    dim: &DimPlan,
) -> Option<MatrixPlan> {
    let lo = dim.anchor?;
    if dim.sigma != 1 || dim.max_lag > MAX_MATRIX_LAG || !inp.pcs.iter().all(|pc| pc.exact) {
        return None;
    }
    let module = ctx.module;
    let leaf = module.nodes.get(inp.calls.first()?.0)?.region;
    let same_leaf = inp
        .calls
        .iter()
        .all(|&(c, _)| module.nodes.get(c).is_some_and(|n| n.region == leaf));
    if leaf == inp.body || !same_leaf || !leaf_forwards_cleanly(ctx, inp.scan, leaf, inp.body) {
        return None;
    }
    let lag_of = inp
        .calls
        .iter()
        .map(|&(c, k)| {
            let out = *module.node_outputs(c)?.first()?;
            Some((out, usize::try_from(inp.deps[k][0]).ok()?))
        })
        .collect::<Option<Vec<(ValueId, usize)>>>()?;
    let lag = usize::try_from(dim.max_lag).ok()?;
    let leaf_val = *module.regions.get(leaf)?.results.first()?;
    let form = linear_form(ctx, &lag_of, lag, leaf_val, 0)?;
    let n0 = lo.checked_add(dim.max_lag)?;
    let ranges = [inp.doms[0].0.meet(DimRange {
        lo: Some(n0),
        hi: None,
    })];
    if arena.forall_holds(inp.pcs.first()?.guard, &ranges) != Some(true) {
        return None;
    }
    Some(MatrixPlan {
        coeffs: form[..lag].to_vec(),
        constant: form[lag],
        n0,
    })
}

/// True when `leaf`'s single result flows unchanged through pure `Gamma`s to `body.results[0]`.
fn leaf_forwards_cleanly(
    ctx: &GuardCtx<'_>,
    scan: &BodyScan,
    leaf: RegionId,
    body: RegionId,
) -> bool {
    use PrimOp::{ArrayGet, BytesGet, Div, MapGet, Mod, StrByteAt, StrCharAt};
    let m = ctx.module;
    let clean = |rid: RegionId| -> Option<&[ValueId]> {
        let reg = m.regions.get(rid)?;
        let ok = reg.results.len() == 1
            && !reg.nodes.iter().any(|&nid| {
                matches!(
                    m.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Prim(
                        Div | Mod | ArrayGet | MapGet | BytesGet | StrByteAt | StrCharAt
                    ))
                )
            });
        ok.then_some(reg.results.as_slice())
    };
    if clean(leaf).is_none() {
        return false;
    }
    let mut cur = leaf;
    while cur != body {
        let Some(&(g_nid, _)) = scan.parent.get(cur) else {
            return false;
        };
        let (Some(g_node), Some(&[g_out])) = (m.nodes.get(g_nid), m.node_outputs(g_nid)) else {
            return false;
        };
        let parent_rid = g_node.region;
        if clean(parent_rid).is_none_or(|res| (ctx.resolve)(res[0]) != g_out) {
            return false;
        }
        cur = parent_rid;
    }
    true
}

/// `[a_1, ..., a_L, c]` with `v == sum a_l f(n - l) + c`, or `None`.
fn linear_form(
    ctx: &GuardCtx<'_>,
    lag_of: &[(ValueId, usize)],
    lag: usize,
    v: ValueId,
    depth: u32,
) -> Option<Vec<i64>> {
    if depth > MAX_LINEAR_DEPTH {
        return None;
    }
    let v = (ctx.resolve)(v);
    let mut out = vec![0i64; lag + 1];
    if let Some(&(_, l)) = lag_of.iter().find(|&&(o, _)| o == v) {
        *out.get_mut(l.checked_sub(1)?)? = 1;
        return Some(out);
    }
    if let Some(c) = const_int_of(ctx.module, v) {
        out[lag] = c;
        return Some(out);
    }
    let ValueOrigin::NodeOutput { node, .. } = ctx.module.values.get(v)?.origin else {
        return None;
    };
    let ins = ctx.module.node_inputs(node)?;
    let sub = |i: usize| linear_form(ctx, lag_of, lag, *ins.get(i)?, depth + 1);
    match ctx.module.nodes.get(node)?.kind {
        NodeKind::Prim(PrimOp::Add) => zip_with(&sub(0)?, &sub(1)?, i64::checked_add),
        NodeKind::Prim(PrimOp::Sub) => zip_with(&sub(0)?, &sub(1)?, i64::checked_sub),
        NodeKind::Prim(PrimOp::Neg) => sub(0)?.iter().map(|x| x.checked_neg()).collect(),
        NodeKind::Prim(PrimOp::Mul) => {
            let (a, b) = (sub(0)?, sub(1)?);
            let scalar = |f: &[i64]| f[..lag].iter().all(|&x| x == 0).then_some(f[lag]);
            let (k, f) = match (scalar(&a), scalar(&b)) {
                (Some(k), _) => (k, b),
                (None, Some(k)) => (k, a),
                (None, None) => return None,
            };
            f.iter().map(|x| x.checked_mul(k)).collect()
        }
        _ => None,
    }
}

fn zip_with(a: &[i64], b: &[i64], f: fn(i64, i64) -> Option<i64>) -> Option<Vec<i64>> {
    a.iter().zip(b).map(|(&x, &y)| f(x, y)).collect()
}

/// Per-call over-approximated path condition `PC+` (conjunction of every
/// analyzable enclosing `Gamma` literal) and whether it is exact.
pub(crate) struct PathCond {
    pub(crate) guard: u32,
    pub(crate) exact: bool,
}

/// Extracts over-approximated path conditions `PC+` for every direct self-call.
pub(crate) fn path_conditions(
    ctx: &GuardCtx<'_>,
    arena: &mut GuardArena,
    scan: &BodyScan,
    body: RegionId,
    calls: &[(NodeId, usize)],
) -> Vec<PathCond> {
    let module = ctx.module;
    let mut cache: DenseMap<NodeId, Option<u32>> = DenseMap::with_capacity(module.nodes.len());
    let mut out = Vec::with_capacity(calls.len());
    for &(call, _) in calls {
        let mut guard = arena.push(GuardNode::Const(true));
        let mut exact = true;
        let mut rid = module.nodes.get(call).map_or(body, |n| n.region);
        while rid != body {
            if let Some(&(g, branch)) = scan.parent.get(rid) {
                let parsed = match cache.get(g) {
                    Some(&p) => p,
                    None => {
                        let p = parse_gamma_pred(ctx, arena, g);
                        cache.insert(g, p);
                        p
                    }
                };
                match parsed {
                    Some(p) => {
                        let lit = if branch == 1 { p } else { arena.not(p) };
                        guard = arena.and(guard, lit);
                    }
                    None => exact = false,
                }
                rid = module.nodes.get(g).map_or(body, |n| n.region);
            } else if let Some(&eh) = scan.else_parent.get(rid) {
                exact = false;
                rid = module.nodes.get(eh).map_or(body, |n| n.region);
            } else {
                exact = false;
                break;
            }
        }
        out.push(PathCond { guard, exact });
    }
    out
}

/// Guard of a two-way boolean `Gamma` predicate (`None` when unanalyzable).
fn parse_gamma_pred(ctx: &GuardCtx<'_>, arena: &mut GuardArena, g: NodeId) -> Option<u32> {
    let NodeKind::Gamma { branches } = ctx.module.nodes.get(g)?.kind else {
        return None;
    };
    let pred = *ctx.module.node_inputs(g)?.first()?;
    if ctx.module.gamma_branches(branches)?.len() != 2 || !ctx.is_bool(pred) {
        return None;
    }
    ctx.parse(arena, pred)
}
