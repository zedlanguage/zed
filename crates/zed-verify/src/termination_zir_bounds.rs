//! Greatest-fixpoint inductive `EdgeFact` bound preservation across SCCs.

#[path = "termination_zir_bounds_ext.rs"]
mod ext;

pub(crate) use self::ext::{
    ParamBoundReq, collect_member_required_bounds, find_uncertified_bound_violations,
    verify_member_ext_callees,
};
use self::ext::{eval_arg_lb, eval_arg_ub};

use std::collections::{BTreeMap, VecDeque};

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{ValueId, ZirModule};

use crate::linear::{LinearIneq, LinearTerm};
use crate::termination_zir_arith::domain_int_bounds;
use crate::termination_zir_ineq::FlatArg;
use crate::termination_zir_walk::{ReturnVal, ZirCallSite, ZirMemberFacts};

/// Surviving inductive parameter/return bounds for one SCC (indexed by member).
pub(crate) struct ResolvedSccBounds {
    pub(crate) cand_lo: Vec<BTreeMap<u32, Int>>,
    pub(crate) cand_hi: Vec<BTreeMap<u32, Int>>,
    pub(crate) cand_ret_lo: FastHashMap<u32, Int>,
}

/// Extracts candidate `(lo, hi)` bounds from a value's `EdgeFact` across
/// intervals, singleton congruences, and finite sets.
pub(crate) fn extract_edge_fact_interval(
    module: &ZirModule,
    vid: ValueId,
) -> (Option<Int>, Option<Int>) {
    let Some(dom) = module.edge_fact(vid).and_then(|ef| ef.domain.as_ref()) else {
        return (None, None);
    };
    domain_int_bounds(dom)
}

/// Runs a worklist greatest-fixpoint inductive preservation check in `O(V + E)`
/// over all candidate `EdgeFact` parameter/return bounds across the SCC,
/// materializes verified guards in deterministic ascending parameter order on
/// every intra-SCC call site, and flags `@preallocated` arithmetic whose
/// relied-on parameter bounds failed inductive preservation.
pub(crate) fn resolve_inductive_bounds(facts: &mut [ZirMemberFacts]) -> ResolvedSccBounds {
    let n = facts.len();
    let mut cand_lo: Vec<BTreeMap<u32, Int>> = vec![BTreeMap::new(); n];
    let mut cand_hi: Vec<BTreeMap<u32, Int>> = vec![BTreeMap::new(); n];
    let mut cand_ret_lo: FastHashMap<u32, Int> = FastHashMap::default();
    let mut total_calls = 0usize;
    for (u, f) in facts.iter().enumerate() {
        total_calls += f.intra_calls.len();
        for (&p, lo) in &f.param_cand_lo {
            cand_lo[u].insert(p, lo.clone());
        }
        for (&p, hi) in &f.param_cand_hi {
            cand_hi[u].insert(p, hi.clone());
        }
        if let Some(rlo) = &f.ret_cand_lo {
            cand_ret_lo.insert(u as u32, rlo.clone());
        }
    }

    if total_calls > 0 {
        run_inductive_gfp(facts, &mut cand_lo, &mut cand_hi, &mut cand_ret_lo);
    }

    for (u, f) in facts.iter_mut().enumerate() {
        for &dep_p in &f.i64_arith_param_deps {
            if !cand_lo[u].contains_key(&dep_p) || !cand_hi[u].contains_key(&dep_p) {
                f.has_bigint_arith_alloc = true;
            }
        }
        for site in &mut f.intra_calls {
            materialize_site_guards(site, &cand_lo[u], &cand_hi[u]);
        }
    }
    ResolvedSccBounds {
        cand_lo,
        cand_hi,
        cand_ret_lo,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum GfpItem {
    Lo(usize, u32),
    Hi(usize, u32),
    RetLo(usize),
}

struct GfpIndex {
    incoming: Vec<Vec<(usize, usize)>>,
    member_dependents: Vec<Vec<usize>>,
    ret_dependents: Vec<Vec<GfpItem>>,
}

fn build_gfp_index(facts: &[ZirMemberFacts], cand_lo: &[BTreeMap<u32, Int>]) -> GfpIndex {
    let n = facts.len();
    let mut incoming = vec![Vec::new(); n];
    let mut member_dep_sets: Vec<FastHashSet<usize>> = vec![FastHashSet::default(); n];
    let mut ret_dependents: Vec<Vec<GfpItem>> = vec![Vec::new(); n];
    for (u, f) in facts.iter().enumerate() {
        for (si, site) in f.intra_calls.iter().enumerate() {
            let v = site.callee as usize;
            if v < n {
                incoming[v].push((u, si));
                member_dep_sets[u].insert(v);
                for (dst_p, opt_arg) in site.args.iter().enumerate() {
                    if let Some(FlatArg::CallResult(rc)) = opt_arg
                        && (*rc as usize) < n
                        && cand_lo[v].contains_key(&(dst_p as u32))
                    {
                        ret_dependents[*rc as usize].push(GfpItem::Lo(v, dst_p as u32));
                    }
                }
            }
        }
        for rv in &f.return_vals {
            let rc = match rv {
                ReturnVal::IntraCall(rc)
                | ReturnVal::Expr {
                    arg: FlatArg::CallResult(rc),
                    ..
                } => Some(*rc as usize),
                _ => None,
            };
            if let Some(rci) = rc.filter(|&i| i < n) {
                ret_dependents[rci].push(GfpItem::RetLo(u));
            }
        }
    }
    let member_dependents = member_dep_sets
        .into_iter()
        .map(|s| {
            let mut v: Vec<usize> = s.into_iter().collect();
            v.sort_unstable();
            v
        })
        .collect();
    GfpIndex {
        incoming,
        member_dependents,
        ret_dependents,
    }
}

struct GfpWork<'a> {
    idx: GfpIndex,
    cand_lo: &'a mut [BTreeMap<u32, Int>],
    cand_hi: &'a mut [BTreeMap<u32, Int>],
    cand_ret_lo: &'a mut FastHashMap<u32, Int>,
    queue: VecDeque<GfpItem>,
    in_q: FastHashSet<GfpItem>,
}

impl GfpWork<'_> {
    fn push(&mut self, item: GfpItem) {
        if self.in_q.insert(item) {
            self.queue.push_back(item);
        }
    }

    fn push_member_deps(&mut self, u: usize) {
        let Self {
            idx,
            cand_lo,
            cand_hi,
            cand_ret_lo,
            queue,
            in_q,
        } = self;
        let mut add = |item: GfpItem| {
            if in_q.insert(item) {
                queue.push_back(item);
            }
        };
        if cand_ret_lo.contains_key(&(u as u32)) {
            add(GfpItem::RetLo(u));
        }
        for &callee in &idx.member_dependents[u] {
            for &p in cand_lo[callee].keys() {
                add(GfpItem::Lo(callee, p));
            }
            for &p in cand_hi[callee].keys() {
                add(GfpItem::Hi(callee, p));
            }
        }
    }
}

fn run_inductive_gfp(
    facts: &[ZirMemberFacts],
    cand_lo: &mut [BTreeMap<u32, Int>],
    cand_hi: &mut [BTreeMap<u32, Int>],
    cand_ret_lo: &mut FastHashMap<u32, Int>,
) {
    let idx = build_gfp_index(facts, cand_lo);
    let mut w = GfpWork {
        idx,
        cand_lo,
        cand_hi,
        cand_ret_lo,
        queue: VecDeque::new(),
        in_q: FastHashSet::default(),
    };
    for u in 0..facts.len() {
        for &p in w.cand_lo[u].keys() {
            if w.in_q.insert(GfpItem::Lo(u, p)) {
                w.queue.push_back(GfpItem::Lo(u, p));
            }
        }
        for &p in w.cand_hi[u].keys() {
            if w.in_q.insert(GfpItem::Hi(u, p)) {
                w.queue.push_back(GfpItem::Hi(u, p));
            }
        }
        if w.cand_ret_lo.contains_key(&(u as u32)) {
            w.push(GfpItem::RetLo(u));
        }
    }
    while let Some(item) = w.queue.pop_front() {
        w.in_q.remove(&item);
        match item {
            GfpItem::Lo(v, p) => {
                if w.cand_lo[v].get(&p).is_some_and(|req| {
                    !all_calls_preserve_lo(
                        facts,
                        &w.idx.incoming[v],
                        p,
                        req,
                        w.cand_lo,
                        w.cand_hi,
                        w.cand_ret_lo,
                    )
                }) {
                    w.cand_lo[v].remove(&p);
                    w.push_member_deps(v);
                }
            }
            GfpItem::Hi(v, p) => {
                if w.cand_hi[v].get(&p).is_some_and(|req| {
                    !all_calls_preserve_hi(facts, &w.idx.incoming[v], p, req, w.cand_lo, w.cand_hi)
                }) {
                    w.cand_hi[v].remove(&p);
                    w.push_member_deps(v);
                }
            }
            GfpItem::RetLo(u) => {
                if w.cand_ret_lo.get(&(u as u32)).is_some_and(|req| {
                    !all_returns_preserve_lo(
                        &facts[u],
                        req,
                        &w.cand_lo[u],
                        &w.cand_hi[u],
                        w.cand_ret_lo,
                    )
                }) {
                    w.cand_ret_lo.remove(&(u as u32));
                    for &dep in &w.idx.ret_dependents[u] {
                        if w.in_q.insert(dep) {
                            w.queue.push_back(dep);
                        }
                    }
                }
            }
        }
    }
}

fn all_calls_preserve_lo(
    facts: &[ZirMemberFacts],
    incoming: &[(usize, usize)],
    dst_p: u32,
    req_lo: &Int,
    cand_lo: &[BTreeMap<u32, Int>],
    cand_hi: &[BTreeMap<u32, Int>],
    cand_ret_lo: &FastHashMap<u32, Int>,
) -> bool {
    for &(u, si) in incoming {
        let site = &facts[u].intra_calls[si];
        let (lbs, ubs) = caller_param_bounds(
            &site.explicit_guards,
            &site.raw_neq_guards,
            &cand_lo[u],
            &cand_hi[u],
        );
        let Some(Some(arg)) = site.args.get(dst_p as usize) else {
            return false;
        };
        let Some(arg_lo) = eval_arg_lb(arg, &lbs, &ubs, cand_ret_lo) else {
            return false;
        };
        if arg_lo < *req_lo {
            return false;
        }
    }
    true
}

fn all_calls_preserve_hi(
    facts: &[ZirMemberFacts],
    incoming: &[(usize, usize)],
    dst_p: u32,
    req_hi: &Int,
    cand_lo: &[BTreeMap<u32, Int>],
    cand_hi: &[BTreeMap<u32, Int>],
) -> bool {
    for &(u, si) in incoming {
        let site = &facts[u].intra_calls[si];
        let (lbs, ubs) = caller_param_bounds(
            &site.explicit_guards,
            &site.raw_neq_guards,
            &cand_lo[u],
            &cand_hi[u],
        );
        let Some(Some(arg)) = site.args.get(dst_p as usize) else {
            return false;
        };
        let Some(arg_hi) = eval_arg_ub(arg, &lbs, &ubs) else {
            return false;
        };
        if arg_hi > *req_hi {
            return false;
        }
    }
    true
}

fn all_returns_preserve_lo(
    f: &ZirMemberFacts,
    req_lo: &Int,
    member_lo: &BTreeMap<u32, Int>,
    member_hi: &BTreeMap<u32, Int>,
    cand_ret_lo: &FastHashMap<u32, Int>,
) -> bool {
    if f.return_vals.is_empty() {
        return false;
    }
    for rv in &f.return_vals {
        match rv {
            ReturnVal::Unknown => return false,
            ReturnVal::IntraCall(callee) => {
                if !cand_ret_lo.get(callee).is_some_and(|lo| lo >= req_lo) {
                    return false;
                }
            }
            ReturnVal::Expr {
                arg,
                explicit_guards,
                raw_neq_guards,
            } => {
                let (lbs, ubs) =
                    caller_param_bounds(explicit_guards, raw_neq_guards, member_lo, member_hi);
                let Some(val_lo) = eval_arg_lb(arg, &lbs, &ubs, cand_ret_lo) else {
                    return false;
                };
                if val_lo < *req_lo {
                    return false;
                }
            }
        }
    }
    true
}

pub(super) fn caller_param_bounds(
    explicit_guards: &[LinearIneq],
    raw_neq_guards: &[(u32, Int)],
    member_lo: &BTreeMap<u32, Int>,
    member_hi: &BTreeMap<u32, Int>,
) -> (FastHashMap<u32, Int>, FastHashMap<u32, Int>) {
    let mut lbs: FastHashMap<u32, Int> = FastHashMap::default();
    let mut ubs: FastHashMap<u32, Int> = FastHashMap::default();
    for (&p, lo) in member_lo {
        lbs.insert(p, lo.clone());
    }
    for (&p, hi) in member_hi {
        ubs.insert(p, hi.clone());
    }
    for g in explicit_guards {
        if let [t] = g.terms.as_slice() {
            if t.coeff == Int::from(-1) {
                tighten_lb(&mut lbs, t.var, g.bound.neg());
            } else if t.coeff == Int::one() {
                tighten_ub(&mut ubs, t.var, g.bound.clone());
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (var, target) in raw_neq_guards {
            if lbs.get(var) == Some(target) {
                tighten_lb(&mut lbs, *var, target.add(&Int::one()));
                changed = true;
            }
            if ubs.get(var) == Some(target) {
                tighten_ub(&mut ubs, *var, target.sub(&Int::one()));
                changed = true;
            }
        }
    }
    (lbs, ubs)
}

fn tighten_lb(lbs: &mut FastHashMap<u32, Int>, var: u32, cand: Int) {
    lbs.entry(var)
        .and_modify(|cur| {
            if cand > *cur {
                *cur = cand.clone();
            }
        })
        .or_insert(cand);
}

fn tighten_ub(ubs: &mut FastHashMap<u32, Int>, var: u32, cand: Int) {
    ubs.entry(var)
        .and_modify(|cur| {
            if cand < *cur {
                *cur = cand.clone();
            }
        })
        .or_insert(cand);
}

fn materialize_site_guards(
    site: &mut ZirCallSite,
    member_lo: &BTreeMap<u32, Int>,
    member_hi: &BTreeMap<u32, Int>,
) {
    let mut guards = site.explicit_guards.clone();
    let (lbs, ubs) = caller_param_bounds(
        &site.explicit_guards,
        &site.raw_neq_guards,
        member_lo,
        member_hi,
    );
    for (&p, lo) in member_lo {
        guards.push(LinearIneq {
            terms: vec![LinearTerm {
                var: p,
                coeff: Int::from(-1),
            }],
            bound: lo.neg(),
        });
    }
    for (&p, hi) in member_hi {
        guards.push(LinearIneq {
            terms: vec![LinearTerm {
                var: p,
                coeff: Int::one(),
            }],
            bound: hi.clone(),
        });
    }
    for (var, target) in &site.raw_neq_guards {
        let lb = target.add(&Int::one());
        if member_lo.get(var) == Some(target) && lbs.get(var).is_some_and(|cur| *cur >= lb) {
            guards.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: *var,
                    coeff: Int::from(-1),
                }],
                bound: lb.neg(),
            });
        }
        let ub = target.sub(&Int::one());
        if member_hi.get(var) == Some(target) && ubs.get(var).is_some_and(|cur| *cur <= ub) {
            guards.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: *var,
                    coeff: Int::one(),
                }],
                bound: ub,
            });
        }
    }
    site.guards = guards;
}
