//! Whole-module interprocedural `Array(Int)` / `Array(Array(Int))` element-interval
//! propagation (`#![forbid(unsafe_code)]`, `O(V + E)` per bounded round).
//!
//! Tracks provable `i128` element intervals for depth-1 `[int]` and depth-2 `[[int]]`
//! arrays across `ArrayMake`, `ArrayPush`, `ArraySet`, `ArrayConcat`, `ArraySlice`,
//! `ArrayGet`, `Gamma`, `ElseHandle`, `Theta`, and direct `Apply` calls to closed-world
//! `local` functions (`!exported && entry != Some(fid)`). Refines pure `ZirType::Int`
//! `EdgeFact` domains derived from bounded array loads when proven to fit in signed
//! `i64`, unlocking unboxed `i64` lowering without altering semantics or `@cryptosafe`
//! functions.

#![forbid(unsafe_code)]

#[path = "interproc_arr_domain_eval.rs"]
mod eval;

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, FuncId, IntInterval, NodeKind, Purity, RegionId, ValueId,
    ZirModule, ZirType, validate_module,
};

use crate::wave_o8_util::domain_i128_bounds_of;

const MAX_ROUNDS: usize = 4;

/// Summary of interprocedural array-element domain refinement.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InterprocArrDomainReport {
    /// Number of pure `ZirType::Int` values whose `EdgeFact.domain` was narrowed to `i64`.
    pub domains_refined: usize,
}

impl InterprocArrDomainReport {
    /// Returns `true` when at least one `EdgeFact.domain` was refined.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.domains_refined > 0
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

pub(super) fn join_arr(a: Option<ArrIv>, b: Option<ArrIv>) -> Option<ArrIv> {
    a.zip(b).map(|(x, y)| x.join(y))
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct ValFacts {
    pub(super) int_iv: Option<(i128, i128)>,
    pub(super) arr1: Option<ArrIv>,
    pub(super) arr2: Option<ArrIv>,
    pub(super) from_arr: bool,
}

impl ValFacts {
    pub(super) fn join(self, other: Self) -> Self {
        let int_iv = join_iv(self.int_iv, other.int_iv);
        Self {
            int_iv,
            arr1: join_arr(self.arr1, other.arr1),
            arr2: join_arr(self.arr2, other.arr2),
            from_arr: int_iv.is_some() && (self.from_arr || other.from_arr),
        }
    }
}

pub(super) struct PropState<'a> {
    pub(super) m: &'a ZirModule,
    pub(super) seed_int: Vec<Option<(i128, i128)>>,
    pub(super) vals: Vec<ValFacts>,
    pub(super) fn_ret: Vec<ValFacts>,
    pub(super) calls: Vec<Vec<Vec<ValueId>>>,
    pub(super) closed: Vec<bool>,
    pub(super) crypto: Vec<bool>,
}

/// Propagates provable `Array(Int)` / `Array(Array(Int))` element bounds across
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
    let closed: Vec<bool> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, f)| !f.exported && module.entry != Some(fid) && !crypto[fid.index()])
        .collect();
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
        fn_ret: vec![ValFacts::default(); n_funcs],
        calls,
        closed,
        crypto,
    };
    run_fixed_point(&mut st);
    let (final_vals, crypto_flags) = (st.vals, st.crypto);
    write_back_domains(module, &final_vals, &crypto_flags)
}

/// Validated wrapper: runs [`propagate_interproc_arr_domains`] and restores on any
/// structural validation failure.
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
                && reg.results.len() == 1
            {
                let ret = st.vals[reg.results[0].index()];
                if st.fn_ret[fid.index()] != ret {
                    st.fn_ret[fid.index()] = ret;
                    changed = true;
                }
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

fn seed_initial_ints(module: &ZirModule) -> Vec<Option<(i128, i128)>> {
    let mut out: Vec<_> = module
        .values
        .iter_enumerated()
        .map(|(vid, _)| domain_i128_bounds_of(module, vid))
        .collect();
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Const(cid) = node.kind
            && let Some(ConstVal::Int(n)) = module.consts.get(cid)
            && let Some(v) = n.to_i128()
            && let Some(&ov) = module.node_outputs(nid).and_then(|o| o.first())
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
                let f = st.vals[site.get(k)?.index()];
                Some(Some(acc.map_or(f, |prev| prev.join(f))))
            })
            .flatten()
            .unwrap_or_default();
        let next = ValFacts {
            int_iv: st.seed_int[pvid.index()],
            arr1: joined.arr1,
            arr2: joined.arr2,
            from_arr: false,
        };
        if st.vals[pvid.index()] != next {
            st.vals[pvid.index()] = next;
            changed = true;
        }
    }
    changed
}

fn write_back_domains(
    module: &mut ZirModule,
    vals: &[ValFacts],
    crypto: &[bool],
) -> InterprocArrDomainReport {
    let mut crypto_vals = vec![false; module.values.len()];
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if crypto[fid.index()] {
            mark_region_vals(module, fdef.body, &mut crypto_vals);
        }
    }
    let mut report = InterprocArrDomainReport::default();
    for (vid, fact) in module.edge_facts.iter_mut().enumerate() {
        if crypto_vals[vid]
            || !vals[vid].from_arr
            || fact.ty != ZirType::Int
            || fact.purity != Purity::Pure
            || fact.domain.as_ref().is_some_and(domain_fits_i64)
        {
            continue;
        }
        if let Some((lo, hi)) = vals[vid].int_iv
            && let (Ok(lo64), Ok(hi64)) = (i64::try_from(lo), i64::try_from(hi))
        {
            let dom = fact.domain.get_or_insert_with(DomainSummary::default);
            dom.interval = Some(IntInterval::closed(Int::from(lo64), Int::from(hi64)));
            report.domains_refined += 1;
        }
    }
    report
}

fn mark_region_vals(module: &ZirModule, rid: RegionId, out: &mut [bool]) {
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    for &pv in &reg.params {
        out[pv.index()] = true;
    }
    for &nid in &reg.nodes {
        for &ov in module.node_outputs(nid).unwrap_or(&[]) {
            out[ov.index()] = true;
        }
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        match node.kind {
            NodeKind::Gamma { branches }
            | NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    mark_region_vals(module, br, out);
                }
            }
            NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                mark_region_vals(module, body, out);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                mark_region_vals(module, body, out);
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    mark_region_vals(module, arm.handler, out);
                }
                if let Some(dr) = default_arm {
                    mark_region_vals(module, dr, out);
                }
            }
            _ => {}
        }
    }
}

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
