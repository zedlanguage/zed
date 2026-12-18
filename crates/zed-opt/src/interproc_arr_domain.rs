//! Whole-module interprocedural array-length, array-element, and closed-world scalar
//! interval domain propagation (`#![forbid(unsafe_code)]`, `O(V + E)` per bounded round).
//!
//! Tracks provable `i128` length intervals (`len1`, `len2`), element intervals (`arr1`,
//! `arr2`), and scalar intervals (`int_iv`) across `Array*`/`Bytes*`, `RecordGet`/`TupleGet`,
//! `Gamma`, `ElseHandle`, `Theta`, and direct `Apply` calls to closed-world `local`
//! functions (`!exported && entry != Some(fid)`), failing closed on `@cryptosafe`.

#![forbid(unsafe_code)]

#[path = "interproc_arr_domain_eval.rs"]
mod eval;

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, FuncId, IntInterval, NodeKind, PrimOp, Purity, RegionId,
    ValueId, ValueOrigin, ZirModule, ZirType, validate_module,
};

use crate::theta_iv_eval::{fits_i64, peel_load_param};
use crate::wave_o8_util::{compute_region_preorder_and_crypto, domain_i128_bounds_of};

const MAX_ROUNDS: usize = 4;

/// Summary of interprocedural array-length, array-element, and scalar domain refinement.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InterprocArrDomainReport {
    /// Number of pure `ZirType::Int` values whose `EdgeFact.domain` was narrowed to `i64`.
    pub domains_refined: usize,
}

impl InterprocArrDomainReport {
    /// Returns `true` when at least one `EdgeFact` domain was tightened.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.domains_refined > 0
    }
}

pub(crate) fn seed_existing_bounds(
    m: &ZirModule,
    bounds: &mut [Option<(i128, i128)>],
    halves: &mut [(Option<i128>, Option<i128>)],
) {
    for (vid, _) in m.values.iter_enumerated() {
        let i = vid.index();
        if let Some((lo, hi)) = domain_i128_bounds_of(m, vid) {
            (bounds[i], halves[i]) = (Some((lo, hi)), (Some(lo), Some(hi)));
        } else if let Some(iv) = m
            .edge_fact(vid)
            .and_then(|f| f.domain.as_ref()?.interval.as_ref())
        {
            halves[i] = (
                iv.lo.as_ref().and_then(Int::to_i128),
                iv.hi.as_ref().and_then(Int::to_i128),
            );
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ArrIv {
    Empty,
    Bounded(i128, i128),
}

impl ArrIv {
    pub(super) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, x) | (x, Self::Empty) => x,
            (Self::Bounded(a, b), Self::Bounded(c, d)) => Self::Bounded(a.min(c), b.max(d)),
        }
    }
}

pub(super) fn join_iv(a: Option<(i128, i128)>, b: Option<(i128, i128)>) -> Option<(i128, i128)> {
    a.zip(b)
        .map(|((a0, a1), (b0, b1))| (a0.min(b0), a1.max(b1)))
}

pub(super) fn intersect_iv(
    a: Option<(i128, i128)>,
    b: Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    match (a, b) {
        (Some((a0, a1)), Some((b0, b1))) => {
            let (lo, hi) = (a0.max(b0), a1.min(b1));
            (lo <= hi).then_some((lo, hi))
        }
        (x, y) => x.or(y),
    }
}

pub(super) fn is_tighter_i64(old: Option<(i128, i128)>, (lo, hi): (i128, i128)) -> bool {
    fits_i64(lo, hi) && old.is_none_or(|(olo, ohi)| !fits_i64(olo, ohi) || lo > olo || hi < ohi)
}

pub(super) fn join_arr(a: Option<ArrIv>, b: Option<ArrIv>) -> Option<ArrIv> {
    a.zip(b).map(|(x, y)| x.join(y))
}

pub(crate) fn slice_len_interval(
    (l_lo, l_hi): (i128, i128),
    start: Option<(i128, i128)>,
    end: Option<(i128, i128)>,
) -> (i128, i128) {
    let diff = |len: i128, s: i128, e: i128| {
        let lo = s.max(0).min(len);
        e.max(0).min(len).max(lo) - lo
    };
    let min_l = start
        .zip(end)
        .map_or(0, |((_, sh), (el, _))| diff(l_lo.max(0), sh, el));
    let hl = l_hi.max(0);
    let max_l = match (start, end) {
        (Some((sl, _)), Some((_, eh))) => diff(hl, sl, eh),
        (None, Some((_, eh))) => eh.max(0).min(hl),
        (Some((sl, _)), None) => hl - sl.max(0).min(hl),
        (None, None) => hl,
    };
    (min_l, max_l.max(min_l))
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct ValFacts {
    pub(super) int_iv: Option<(i128, i128)>,
    pub(super) arr1: Option<ArrIv>,
    pub(super) arr2: Option<ArrIv>,
    pub(super) len1: Option<(i128, i128)>,
    pub(super) len2: Option<ArrIv>,
    pub(super) refine_int: bool,
}

impl ValFacts {
    pub(super) fn join(self, other: Self) -> Self {
        let int_iv = join_iv(self.int_iv, other.int_iv);
        Self {
            int_iv,
            arr1: join_arr(self.arr1, other.arr1),
            arr2: join_arr(self.arr2, other.arr2),
            len1: join_iv(self.len1, other.len1),
            len2: join_arr(self.len2, other.len2),
            refine_int: int_iv.is_some() && (self.refine_int || other.refine_int),
        }
    }
}

pub(super) struct PropState<'a> {
    pub(super) m: &'a ZirModule,
    pub(super) seed_int: Vec<Option<(i128, i128)>>,
    pub(super) vals: Vec<ValFacts>,
    pub(super) fn_ret: Vec<ValFacts>,
    pub(super) calls: &'a [Vec<Vec<ValueId>>],
    pub(super) closed: &'a [bool],
    pub(super) crypto: &'a [bool],
}

/// Propagates provable array-length, array-element, and closed-world scalar bounds across
/// `local` function boundaries and narrows pure `ZirType::Int` `EdgeFact` domains.
pub fn propagate_interproc_arr_domains(module: &mut ZirModule) -> InterprocArrDomainReport {
    let (n_vals, n_funcs) = (module.values.len(), module.funcs.len());
    if n_vals == 0 || n_funcs == 0 {
        return InterprocArrDomainReport::default();
    }
    let mut crypto = vec![false; n_funcs];
    for &fid in &module.cryptosafe_funcs {
        if fid.index() < n_funcs {
            crypto[fid.index()] = true;
        }
    }
    let closed = compute_closed_funcs(module, &crypto);
    let mut calls = vec![Vec::new(); n_funcs];
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } = node.kind
            && c.index() < n_funcs
        {
            calls[c.index()].push(module.node_inputs(nid).unwrap_or(&[]).to_vec());
        }
    }
    let mut total = InterprocArrDomainReport::default();
    for _ in 0..2 {
        let rep = run_interproc_round(module, &calls, &closed, &crypto);
        if !rep.changed() {
            break;
        }
        total.domains_refined += rep.domains_refined;
        let iv_rep = crate::theta_iv_refine::refine_theta_iv_domains_validated(module);
        total.domains_refined += iv_rep.facts_refined;
        if iv_rep.facts_refined == 0 {
            break;
        }
    }
    total
}

fn compute_closed_funcs(m: &ZirModule, crypto: &[bool]) -> Vec<bool> {
    if !m.patch_plans.is_empty() || !m.splice_plans.is_empty() {
        return vec![false; m.funcs.len()];
    }
    let mut closed: Vec<bool> = m
        .funcs
        .iter_enumerated()
        .map(|(fid, f)| {
            !f.exported
                && m.entry != Some(fid)
                && !crypto[fid.index()]
                && m.c_export_of(fid).is_none()
                && !m.is_foreign_import(fid)
        })
        .collect();
    for tv in &m.tier_variants {
        if let Some(s) = closed.get_mut(tv.variant_func.index()) {
            *s = false;
        }
    }
    for ad in &m.ad_sites {
        for f in [ad.func, ad.primal_func] {
            if let Some(s) = closed.get_mut(f.index()) {
                *s = false;
            }
        }
    }
    closed
}

fn run_interproc_round(
    module: &mut ZirModule,
    calls: &[Vec<Vec<ValueId>>],
    closed: &[bool],
    crypto: &[bool],
) -> InterprocArrDomainReport {
    let seed_int = seed_initial_ints(module);
    let vals = seed_int
        .iter()
        .map(|&int_iv| ValFacts {
            int_iv,
            ..ValFacts::default()
        })
        .collect();
    let mut st = PropState {
        m: module,
        seed_int,
        vals,
        fn_ret: vec![ValFacts::default(); module.funcs.len()],
        calls,
        closed,
        crypto,
    };
    run_fixed_point(&mut st);
    let final_vals = st.vals;
    write_back_domains(module, &final_vals)
}

/// Validated wrapper: runs [`propagate_interproc_arr_domains`] and restores on validation error.
pub fn propagate_interproc_arr_domains_validated(
    module: &mut ZirModule,
) -> InterprocArrDomainReport {
    if validate_module(module).is_err() {
        return InterprocArrDomainReport::default();
    }
    let snap = module.clone();
    let rep = propagate_interproc_arr_domains(module);
    if rep.changed() && validate_module(module).is_err() {
        *module = snap;
        return InterprocArrDomainReport::default();
    }
    rep
}

fn run_fixed_point(st: &mut PropState<'_>) {
    for _ in 0..MAX_ROUNDS {
        let mut changed = false;
        for (fid, fdef) in st.m.funcs.iter_enumerated() {
            if st.crypto[fid.index()] {
                continue;
            }
            eval::eval_region(st, fdef.body);
            if let Some(reg) = st.m.regions.get(fdef.body)
                && let [rv] = reg.results.as_slice()
                && st.fn_ret[fid.index()] != st.vals[rv.index()]
            {
                st.fn_ret[fid.index()] = st.vals[rv.index()];
                changed = true;
            }
        }
        for (fid, fdef) in st.m.funcs.iter_enumerated() {
            if st.closed[fid.index()] {
                changed |= seed_closed_params(st, fid, fdef.body);
            }
        }
        if !changed {
            break;
        }
    }
}

fn seed_initial_ints(m: &ZirModule) -> Vec<Option<(i128, i128)>> {
    let mut out: Vec<_> = m
        .values
        .iter_enumerated()
        .map(|(v, _)| domain_i128_bounds_of(m, v))
        .collect();
    for (nid, node) in m.nodes.iter_enumerated() {
        if let NodeKind::Const(cid) = node.kind
            && let Some(ConstVal::Int(n)) = m.consts.get(cid)
            && let Some(v) = n.to_i128()
            && let Some(&ov) = m.node_outputs(nid).and_then(|o| o.first())
        {
            out[ov.index()] = Some((v, v));
        }
    }
    out
}

fn seed_closed_params(st: &mut PropState<'_>, fid: FuncId, body: RegionId) -> bool {
    let sites = &st.calls[fid.index()];
    let Some(reg) = st.m.regions.get(body).filter(|_| !sites.is_empty()) else {
        return false;
    };
    let mut changed = false;
    for (k, &pvid) in reg.params.iter().enumerate() {
        let joined = sites
            .iter()
            .try_fold(None::<ValFacts>, |acc, site| {
                let f = st.vals.get(site.get(k)?.index()).copied()?;
                Some(Some(acc.map_or(f, |prev| prev.join(f))))
            })
            .flatten()
            .unwrap_or_default();
        let base = st.seed_int[pvid.index()];
        let int_iv = intersect_iv(base, joined.int_iv);
        let next = ValFacts {
            int_iv,
            refine_int: int_iv.is_some_and(|niv| is_tighter_i64(base, niv)),
            ..joined
        };
        if st.vals[pvid.index()] != next {
            st.vals[pvid.index()] = next;
            changed = true;
        }
    }
    changed
}

fn write_back_domains(module: &mut ZirModule, vals: &[ValFacts]) -> InterprocArrDomainReport {
    let (_, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut report = InterprocArrDomainReport::default();
    for (vid, fact) in module.edge_facts.iter_mut().enumerate() {
        let in_c = module
            .values
            .get(ValueId(vid as u32))
            .is_none_or(|v| in_crypto.get(v.region.index()).copied().unwrap_or(true));
        if in_c
            || !vals.get(vid).is_some_and(|v| v.refine_int)
            || fact.ty != ZirType::Int
            || fact.purity != Purity::Pure
        {
            continue;
        }
        let old_b = fact
            .domain
            .as_ref()
            .and_then(|d| d.interval.as_ref())
            .and_then(|iv| iv.lo.as_ref()?.to_i128().zip(iv.hi.as_ref()?.to_i128()));
        if let Some((mlo, mhi)) = intersect_iv(old_b, vals[vid].int_iv)
            && is_tighter_i64(old_b, (mlo, mhi))
            && let (Ok(lo64), Ok(hi64)) = (i64::try_from(mlo), i64::try_from(mhi))
        {
            fact.domain
                .get_or_insert_with(DomainSummary::default)
                .interval = Some(IntInterval::closed(Int::from(lo64), Int::from(hi64)));
            report.domains_refined += 1;
        }
    }
    report
}

pub(super) fn infer_theta_trips(
    st: &PropState<'_>,
    reg: &zed_zir::Region,
    ins: &[ValueId],
    n: usize,
) -> Option<(i128, i128)> {
    let cv = peel_load_param(st.m, *reg.results.first()?);
    let (NodeKind::Prim(cmp @ (PrimOp::Lt | PrimOp::Le)), [lhs, rhs]) = prim_node_of(st.m, cv)?
    else {
        return None;
    };
    let (r_lo, r_hi) = st.vals[rhs.index()].int_iv?;
    let adj = i128::from(cmp == PrimOp::Lt);
    let (lim_lo, lim_hi) = (r_lo - adj, r_hi - adj);
    for (k, (&pv, &bk)) in reg
        .params
        .iter()
        .zip(reg.results.iter().skip(1))
        .take(n)
        .enumerate()
    {
        if peel_load_param(st.m, *lhs) == peel_load_param(st.m, bk)
            && is_unit_add(st, pv, bk)
            && let Some((ilo, ihi)) = st.vals[ins[k].index()].int_iv
        {
            let (t1, t0) = ((lim_hi - ilo + 1).max(1), (lim_lo - ihi + 1).max(1));
            return Some((t0.min(t1), t1));
        }
    }
    None
}

pub(super) fn prim_node_of(m: &ZirModule, v: ValueId) -> Option<(NodeKind, &[ValueId])> {
    let ValueOrigin::NodeOutput { node, .. } = m.values.get(v).map(|d| d.origin)? else {
        return None;
    };
    Some((m.nodes.get(node)?.kind, m.node_inputs(node)?))
}

fn is_unit_add(st: &PropState<'_>, pv: ValueId, bk: ValueId) -> bool {
    matches!(
        prim_node_of(st.m, peel_load_param(st.m, bk)),
        Some((NodeKind::Prim(PrimOp::Add), [a, b]))
            if (peel_load_param(st.m, *a) == pv && st.vals[b.index()].int_iv == Some((1, 1)))
                || (peel_load_param(st.m, *b) == pv && st.vals[a.index()].int_iv == Some((1, 1)))
    )
}

pub(super) fn is_bytes(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| f.ty == ZirType::Bytes)
}
pub(super) fn is_any_arr(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| matches!(f.ty, ZirType::Array(_)))
}
pub(super) fn is_nested_coll_arr(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| {
        matches!(&f.ty, ZirType::Array(i) if matches!(i.as_ref(), ZirType::Array(_) | ZirType::Bytes))
    })
}
pub(super) fn is_arr1(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v)
        .is_some_and(|f| matches!(&f.ty, ZirType::Array(i) if **i == ZirType::Int))
}
pub(super) fn is_arr2(m: &ZirModule, v: ValueId) -> bool {
    m.edge_fact(v).is_some_and(|f| {
        matches!(&f.ty, ZirType::Array(i) if matches!(i.as_ref(), ZirType::Array(e) if **e == ZirType::Int))
    })
}

#[cfg(test)]
pub(crate) fn domain_fits_i64(dom: &DomainSummary) -> bool {
    dom.interval.as_ref().is_some_and(|iv| {
        iv.lo
            .as_ref()
            .and_then(Int::to_i128)
            .is_some_and(|v| i64::try_from(v).is_ok())
            && iv
                .hi
                .as_ref()
                .and_then(Int::to_i128)
                .is_some_and(|v| i64::try_from(v).is_ok())
    })
}

#[cfg(test)]
#[path = "interproc_arr_domain_tests.rs"]
mod tests;
