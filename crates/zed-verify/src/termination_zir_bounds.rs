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

use crate::termination::zir::BoundTimeline;
use crate::termination_zir_arith::domain_int_bounds;
use crate::termination_zir_ineq::FlatArg;
use crate::termination_zir_walk::{ReturnVal, ZirMemberFacts};

/// Surviving inductive parameter/return bounds for one SCC (indexed by member).
pub(crate) struct ResolvedSccBounds {
    pub(crate) cand_lo: Vec<BTreeMap<u32, Int>>,
    pub(crate) cand_hi: Vec<BTreeMap<u32, Int>>,
    pub(crate) cand_ret_lo: FastHashMap<u32, Int>,
    pub(crate) timelines: Vec<BoundTimeline>,
}

/// Extracts candidate `(lo, hi)` bounds from a value's `EdgeFact`.
pub(crate) fn extract_edge_fact_interval(
    module: &ZirModule,
    vid: ValueId,
) -> (Option<Int>, Option<Int>) {
    let Some(dom) = module.edge_fact(vid).and_then(|ef| ef.domain.as_ref()) else {
        return (None, None);
    };
    domain_int_bounds(dom)
}

/// Runs a worklist greatest-fixpoint inductive preservation check over all
/// candidate `EdgeFact` parameter/return bounds across the SCC (`O(N log N)`).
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

    let mut cached_tl: Vec<Option<BoundTimeline>> = (0..n).map(|_| None).collect();
    if total_calls > 0 {
        run_inductive_gfp(
            facts,
            &mut cand_lo,
            &mut cand_hi,
            &mut cand_ret_lo,
            &mut cached_tl,
        );
    }

    let mut timelines = Vec::with_capacity(n);
    for (u, f) in facts.iter_mut().enumerate() {
        for &dep_p in &f.i64_arith_param_deps {
            if !cand_lo[u].contains_key(&dep_p) || !cand_hi[u].contains_key(&dep_p) {
                f.has_bigint_arith_alloc = true;
            }
        }
        f.surviving_lo.clone_from(&cand_lo[u]);
        f.surviving_hi.clone_from(&cand_hi[u]);
        let tl = cached_tl[u]
            .take()
            .unwrap_or_else(|| BoundTimeline::build(&f.guard_tree, &cand_lo[u], &cand_hi[u]));
        timelines.push(tl);
    }
    ResolvedSccBounds {
        cand_lo,
        cand_hi,
        cand_ret_lo,
        timelines,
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
            if let Some(rci) = rc
                && rci < n
            {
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
    timelines: &'a mut [Option<BoundTimeline>],
    queue: VecDeque<GfpItem>,
    in_q: FastHashSet<GfpItem>,
}

impl GfpWork<'_> {
    fn push(&mut self, item: GfpItem) {
        if self.in_q.insert(item) {
            self.queue.push_back(item);
        }
    }

    fn invalidate_and_push_deps(&mut self, u: usize) {
        self.timelines[u] = None;
        if self.cand_ret_lo.contains_key(&(u as u32)) && self.in_q.insert(GfpItem::RetLo(u)) {
            self.queue.push_back(GfpItem::RetLo(u));
        }
        for &callee in &self.idx.member_dependents[u] {
            for &p in self.cand_lo[callee].keys() {
                if self.in_q.insert(GfpItem::Lo(callee, p)) {
                    self.queue.push_back(GfpItem::Lo(callee, p));
                }
            }
            for &p in self.cand_hi[callee].keys() {
                if self.in_q.insert(GfpItem::Hi(callee, p)) {
                    self.queue.push_back(GfpItem::Hi(callee, p));
                }
            }
        }
    }

    fn step_item(&mut self, facts: &[ZirMemberFacts], item: GfpItem) {
        match item {
            GfpItem::Lo(v, p) => {
                let drop_it = self.cand_lo[v].get(&p).cloned().is_some_and(|req| {
                    !all_calls_preserve_lo(
                        facts,
                        &self.idx.incoming[v],
                        p,
                        &req,
                        self.cand_lo,
                        self.cand_hi,
                        self.cand_ret_lo,
                        self.timelines,
                    )
                });
                if drop_it {
                    self.cand_lo[v].remove(&p);
                    self.invalidate_and_push_deps(v);
                }
            }
            GfpItem::Hi(v, p) => {
                let drop_it = self.cand_hi[v].get(&p).cloned().is_some_and(|req| {
                    !all_calls_preserve_hi(
                        facts,
                        &self.idx.incoming[v],
                        p,
                        &req,
                        self.cand_lo,
                        self.cand_hi,
                        self.timelines,
                    )
                });
                if drop_it {
                    self.cand_hi[v].remove(&p);
                    self.invalidate_and_push_deps(v);
                }
            }
            GfpItem::RetLo(u) => {
                let drop_it = self
                    .cand_ret_lo
                    .get(&(u as u32))
                    .cloned()
                    .is_some_and(|req| {
                        let tl =
                            ensure_timeline(u, facts, self.cand_lo, self.cand_hi, self.timelines);
                        !all_returns_preserve_lo(&facts[u], &req, tl, self.cand_ret_lo)
                    });
                if drop_it {
                    self.cand_ret_lo.remove(&(u as u32));
                    for &dep in &self.idx.ret_dependents[u] {
                        if self.in_q.insert(dep) {
                            self.queue.push_back(dep);
                        }
                    }
                }
            }
        }
    }
}

fn ensure_timeline<'a>(
    u: usize,
    facts: &[ZirMemberFacts],
    cand_lo: &[BTreeMap<u32, Int>],
    cand_hi: &[BTreeMap<u32, Int>],
    timelines: &'a mut [Option<BoundTimeline>],
) -> &'a BoundTimeline {
    timelines[u]
        .get_or_insert_with(|| BoundTimeline::build(&facts[u].guard_tree, &cand_lo[u], &cand_hi[u]))
}

fn run_inductive_gfp(
    facts: &[ZirMemberFacts],
    cand_lo: &mut [BTreeMap<u32, Int>],
    cand_hi: &mut [BTreeMap<u32, Int>],
    cand_ret_lo: &mut FastHashMap<u32, Int>,
    timelines: &mut [Option<BoundTimeline>],
) {
    let idx = build_gfp_index(facts, cand_lo);
    let mut w = GfpWork {
        idx,
        cand_lo,
        cand_hi,
        cand_ret_lo,
        timelines,
        queue: VecDeque::new(),
        in_q: FastHashSet::default(),
    };
    for u in 0..facts.len() {
        let lo_keys: Vec<u32> = w.cand_lo[u].keys().copied().collect();
        for p in lo_keys {
            w.push(GfpItem::Lo(u, p));
        }
        let hi_keys: Vec<u32> = w.cand_hi[u].keys().copied().collect();
        for p in hi_keys {
            w.push(GfpItem::Hi(u, p));
        }
        if w.cand_ret_lo.contains_key(&(u as u32)) {
            w.push(GfpItem::RetLo(u));
        }
    }
    while let Some(item) = w.queue.pop_front() {
        w.in_q.remove(&item);
        w.step_item(facts, item);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "GFP preservation check threads SCC facts, incoming edges, candidate bounds, and timeline cache"
)]
fn all_calls_preserve_lo(
    facts: &[ZirMemberFacts],
    incoming: &[(usize, usize)],
    dst_p: u32,
    req_lo: &Int,
    cand_lo: &[BTreeMap<u32, Int>],
    cand_hi: &[BTreeMap<u32, Int>],
    cand_ret_lo: &FastHashMap<u32, Int>,
    timelines: &mut [Option<BoundTimeline>],
) -> bool {
    for &(u, si) in incoming {
        let site = &facts[u].intra_calls[si];
        let Some(Some(arg)) = site.args.get(dst_p as usize) else {
            return false;
        };
        let tl = ensure_timeline(u, facts, cand_lo, cand_hi, timelines);
        if !eval_arg_lb(arg, site.guard_ctx, tl, cand_ret_lo).is_some_and(|lo| lo >= *req_lo) {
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
    timelines: &mut [Option<BoundTimeline>],
) -> bool {
    for &(u, si) in incoming {
        let site = &facts[u].intra_calls[si];
        let Some(Some(arg)) = site.args.get(dst_p as usize) else {
            return false;
        };
        let tl = ensure_timeline(u, facts, cand_lo, cand_hi, timelines);
        if !eval_arg_ub(arg, site.guard_ctx, tl).is_some_and(|hi| hi <= *req_hi) {
            return false;
        }
    }
    true
}

fn all_returns_preserve_lo(
    f: &ZirMemberFacts,
    req_lo: &Int,
    tl: &BoundTimeline,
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
            ReturnVal::Expr { arg, guard_ctx } => {
                if !eval_arg_lb(arg, *guard_ctx, tl, cand_ret_lo).is_some_and(|lo| lo >= *req_lo) {
                    return false;
                }
            }
        }
    }
    true
}
