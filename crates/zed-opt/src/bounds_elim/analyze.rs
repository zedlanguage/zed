//! Forward `O(|V| + |E|)` dominance, alias, known-length, and `0 <= idx < arr.len`
//! proof engine for [`crate::bounds_elim`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_num::Int;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::BoundsElimReport;
use super::rewrite::{ElidePlan, try_plan_else_elide};
use crate::wave_o8_util::compute_region_preorder_and_crypto;

/// Per-region symbolic bounds facts active throughout a region.
#[derive(Clone, Default)]
pub(super) struct RegionFacts {
    /// `v >= lo`
    pub(super) lower_ge: FastHashMap<ValueId, i128>,
    /// `v + margin < len(arr)` (`margin == 0` => `v < arr.len`, `margin == -1` => `v <= arr.len`).
    pub(super) upper_lt_len: FastHashMap<(ValueId, ValueId), i64>,
    /// `v + margin < sym` (`margin == 0` => `v < sym`, `margin == -1` => `v <= sym`).
    pub(super) upper_lt_sym: FastHashMap<(ValueId, ValueId), i64>,
    /// Constant `k < len(arr)` (equivalently `arr.len >= k + 1`).
    pub(super) const_lt_len: FastHashMap<ValueId, i64>,
    /// Constant `k < sym` (equivalently `sym >= k + 1`).
    pub(super) const_lt_sym: FastHashMap<ValueId, i64>,
    /// Dominating pure `ArrayGet(resolved_arr, const_slot) -> first_val` for CSE aliasing.
    pub(super) array_get_cse: FastHashMap<(ValueId, i64), ValueId>,
    /// Monotonic lower bound on a Form-3 `Theta` state-array slot `(theta_arr, slot) >= lo`.
    pub(super) array_slot_lower_ge: FastHashMap<(ValueId, i64), i128>,
}

impl RegionFacts {
    pub(super) fn record_lower(&mut self, v: ValueId, lo: i128) {
        max_insert_i128(&mut self.lower_ge, v, lo);
    }

    pub(super) fn record_upper_len(&mut self, v: ValueId, arr: ValueId, margin: i64) {
        max_insert_i64(&mut self.upper_lt_len, (v, arr), margin);
    }

    pub(super) fn record_upper_sym(&mut self, v: ValueId, sym: ValueId, margin: i64) {
        max_insert_i64(&mut self.upper_lt_sym, (v, sym), margin);
    }

    pub(super) fn record_const_lt_len(&mut self, arr: ValueId, k: i64) {
        max_insert_i64(&mut self.const_lt_len, arr, k);
    }

    pub(super) fn record_const_lt_sym(&mut self, sym: ValueId, k: i64) {
        max_insert_i64(&mut self.const_lt_sym, sym, k);
    }
}

pub(super) fn max_insert_i64<K: Eq + std::hash::Hash>(
    map: &mut FastHashMap<K, i64>,
    key: K,
    val: i64,
) {
    map.entry(key)
        .and_modify(|cur| *cur = (*cur).max(val))
        .or_insert(val);
}

pub(super) fn max_insert_i128<K: Eq + std::hash::Hash>(
    map: &mut FastHashMap<K, i128>,
    key: K,
    val: i128,
) {
    map.entry(key)
        .and_modify(|cur| *cur = (*cur).max(val))
        .or_insert(val);
}

/// Module-wide `O(|V| + |E|)` analysis context for bounds-check elimination.
pub(super) struct BoundsCtx<'a> {
    pub(super) module: &'a ZirModule,
    pub(super) aliases: FastHashMap<ValueId, ValueId>,
    pub(super) len_aliases: FastHashMap<ValueId, ValueId>,
    pub(super) known_min_len: FastHashMap<ValueId, i128>,
    pub(super) region_facts: FastHashMap<RegionId, RegionFacts>,
}

impl<'a> BoundsCtx<'a> {
    pub(super) fn new(module: &'a ZirModule) -> Self {
        Self {
            module,
            aliases: FastHashMap::default(),
            len_aliases: FastHashMap::default(),
            known_min_len: FastHashMap::default(),
            region_facts: FastHashMap::default(),
        }
    }

    pub(super) fn resolve(&self, mut v: ValueId) -> ValueId {
        for _ in 0..16 {
            match self.aliases.get(&v) {
                Some(&next) if next != v => v = next,
                _ => break,
            }
        }
        v
    }

    pub(super) fn resolve_len(&self, v: ValueId) -> ValueId {
        let mut cur = self.resolve(v);
        for _ in 0..16 {
            match self.len_aliases.get(&cur) {
                Some(&next) if next != cur => cur = self.resolve(next),
                _ => break,
            }
        }
        cur
    }

    pub(super) fn set_alias(&mut self, from: ValueId, to: ValueId) {
        let target = self.resolve(to);
        if target != from {
            self.aliases.insert(from, target);
        }
    }

    pub(super) fn set_len_alias(&mut self, from: ValueId, to: ValueId) {
        let target = self.resolve_len(to);
        if target != from {
            self.len_aliases.insert(from, target);
        }
        if let Some(min_l) = self.min_len_of(to) {
            self.known_min_len.insert(from, min_l);
        }
    }

    pub(super) fn min_len_of(&self, v: ValueId) -> Option<i128> {
        let r = self.resolve(v);
        let rl = self.resolve_len(r);
        self.known_min_len
            .get(&v)
            .or_else(|| self.known_min_len.get(&r))
            .or_else(|| self.known_min_len.get(&rl))
            .copied()
    }

    pub(super) fn origin(&self, v: ValueId) -> Option<(NodeId, u32)> {
        match self.module.values.get(self.resolve(v))?.origin {
            ValueOrigin::NodeOutput { node, index } => Some((node, index)),
            ValueOrigin::RegionParam { .. } => None,
        }
    }

    pub(super) fn const_i64(&self, v: ValueId) -> Option<i64> {
        let r = self.resolve(v);
        if let Some((nid, _)) = self.origin(r)
            && let Some(NodeKind::Const(cid)) = self.module.nodes.get(nid).map(|n| n.kind)
            && let Some(ConstVal::Int(n)) = self.module.const_val(cid)
        {
            return n.to_i64();
        }
        let dom = self.module.edge_fact(r)?.domain.as_ref()?;
        if let Some(iv) = dom.interval.as_ref()
            && let (Some(lo), Some(hi)) = (iv.lo.as_ref()?.to_i64(), iv.hi.as_ref()?.to_i64())
            && lo == hi
        {
            return Some(lo);
        }
        None
    }

    pub(super) fn int_interval(&self, v: ValueId) -> Option<(i128, i128)> {
        let r = self.resolve(v);
        if let Some(k) = self.const_i64(r) {
            let k128 = i128::from(k);
            return Some((k128, k128));
        }
        let f = self.module.edge_fact(r)?;
        if f.ty != ZirType::Int || f.purity != Purity::Pure {
            return None;
        }
        let dom = f.domain.as_ref()?;
        if let Some(iv) = dom.interval.as_ref()
            && let (Some(lo), Some(hi)) = (iv.lo.as_ref()?.to_i64(), iv.hi.as_ref()?.to_i64())
        {
            return Some((i128::from(lo), i128::from(hi)));
        }
        if let Some(fs) = dom.finite_set.as_ref()
            && let (Some(lo), Some(hi)) = (
                fs.first().and_then(Int::to_i64),
                fs.last().and_then(Int::to_i64),
            )
        {
            return Some((i128::from(lo), i128::from(hi)));
        }
        None
    }

    pub(super) fn lower_of(&self, facts: &RegionFacts, v: ValueId) -> Option<i128> {
        let r = self.resolve(v);
        let mut best: Option<i128> = None;
        if let Some((lo, _)) = self.int_interval(r) {
            best = Some(best.map_or(lo, |b| b.max(lo)));
        }
        if let Some(&lo) = facts.lower_ge.get(&r) {
            best = Some(best.map_or(lo, |b| b.max(lo)));
        }
        let (base, off) = self.decompose_affine(r, 0);
        if base != r {
            let base_lo = facts
                .lower_ge
                .get(&base)
                .copied()
                .or_else(|| self.int_interval(base).map(|(l, _)| l));
            if let Some(sum) = base_lo.and_then(|l| l.checked_add(i128::from(off))) {
                best = Some(best.map_or(sum, |b| b.max(sum)));
            }
        }
        if let Some((nid, _)) = self.origin(r)
            && matches!(
                self.module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::ArrayLen))
            )
        {
            best = Some(best.map_or(0, |b| b.max(0)));
        }
        best
    }

    /// Proves `0 <= idx < arr.len` in region `rid`.
    pub(super) fn proves_in_bounds(&self, rid: RegionId, arr: ValueId, idx: ValueId) -> bool {
        let facts = self.region_facts.get(&rid);
        let ca = self.resolve_len(arr);
        if let (Some(min_l), Some((lo, hi))) = (self.min_len_of(arr), self.int_interval(idx))
            && lo >= 0
            && hi < min_l
        {
            return true;
        }
        let Some(f) = facts else {
            return false;
        };
        let (base, off) = self.decompose_affine(idx, 0);
        let nonneg = self.lower_of(f, idx).is_some_and(|l| l >= 0)
            || self
                .lower_of(f, base)
                .and_then(|l| l.checked_add(i128::from(off)))
                .is_some_and(|s| s >= 0);
        if !nonneg {
            return false;
        }
        if let Some(k) = self.const_i64(idx) {
            if f.const_lt_len.get(&ca).is_some_and(|&c| k <= c) {
                return true;
            }
            for (&sym, &cs) in &f.const_lt_sym {
                if k <= cs && f.upper_lt_len.get(&(sym, ca)).is_some_and(|&m| m >= -1) {
                    return true;
                }
            }
        }
        if f.upper_lt_len.get(&(base, ca)).is_some_and(|&m| off <= m) {
            return true;
        }
        for (&(u, sym), &m1) in &f.upper_lt_sym {
            if u != base {
                continue;
            }
            if let Some(&m2) = f.upper_lt_len.get(&(sym, ca))
                && m1
                    .checked_add(m2)
                    .and_then(|s| s.checked_add(1))
                    .is_some_and(|tot| off <= tot)
            {
                return true;
            }
        }
        false
    }

    pub(super) fn alias_region_params(&mut self, rid: RegionId, fwd: &[ValueId]) {
        let Some(reg) = self.module.regions.get(rid) else {
            return;
        };
        let params = reg.params.clone();
        let nodes = reg.nodes.clone();
        for (&p, &inp) in params.iter().zip(fwd) {
            self.set_alias(p, inp);
        }
        for nid in nodes {
            if let Some(NodeKind::LoadParam { index }) = self.module.nodes.get(nid).map(|n| n.kind)
                && let (Some(&out), Some(&p)) = (
                    self.module.node_outputs(nid).and_then(|os| os.first()),
                    params.get(index as usize),
                )
            {
                self.set_alias(out, p);
            }
        }
    }
}

/// Runs the forward `O(|V| + |E|)` dominance analysis and collects all provably safe
/// `ElseHandle` elimination plans across `module`.
pub(super) fn collect_elide_plans(module: &ZirModule) -> (Vec<ElidePlan>, BoundsElimReport) {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut ctx = BoundsCtx::new(module);
    let mut plans = Vec::new();
    let mut report = BoundsElimReport::default();

    for &rid in &preorder {
        let crypto = in_crypto[rid.index()];
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            visit_node(
                &mut ctx,
                rid,
                nid,
                node.kind,
                ins,
                outs,
                crypto,
                &mut plans,
                &mut report,
            );
        }
    }
    (plans, report)
}

#[expect(
    clippy::too_many_arguments,
    reason = "node dispatch threads analysis context, region/node IDs, IO, crypto flag, plans, and counters"
)]
fn visit_node(
    ctx: &mut BoundsCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    crypto: bool,
    plans: &mut Vec<ElidePlan>,
    report: &mut BoundsElimReport,
) {
    match kind {
        NodeKind::LoadParam { index } => {
            if let (Some(&out), Some(&p)) = (
                outs.first(),
                ctx.module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize)),
            ) {
                ctx.set_alias(out, p);
            }
        }
        NodeKind::Prim(PrimOp::ArrayGet) => {
            if let ([arr, idx], Some(&out)) = (ins, outs.first())
                && let Some(k) = ctx.const_i64(*idx)
            {
                let ra = ctx.resolve(*arr);
                let prev = ctx
                    .region_facts
                    .get(&rid)
                    .and_then(|f| f.array_get_cse.get(&(ra, k)).copied());
                if let Some(p) = prev {
                    ctx.set_alias(out, p);
                } else {
                    let f = ctx.region_facts.entry(rid).or_default();
                    f.array_get_cse.insert((ra, k), out);
                    if let Some(&lo) = f.array_slot_lower_ge.get(&(ra, k)) {
                        f.record_lower(out, lo);
                    }
                }
            }
        }
        NodeKind::Prim(PrimOp::ArrayMake) => {
            if let Some(&out) = outs.first() {
                ctx.known_min_len.insert(out, ins.len() as i128);
            }
        }
        NodeKind::Prim(PrimOp::ArraySet) => {
            if let (Some(&arr), Some(&out)) = (ins.first(), outs.first()) {
                ctx.set_len_alias(out, arr);
            }
        }
        NodeKind::Gamma { branches } => {
            ctx.propagate_gamma(rid, branches, ins, outs);
        }
        NodeKind::Theta { body } => {
            ctx.propagate_theta(rid, body, ins, outs);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            ctx.propagate_else_handle(rid, body, arms, default_arm, ins, outs);
            if crypto {
                report.cryptosafe_skipped += 1;
            } else {
                report.else_handles_inspected += 1;
                if let Some(plan) = try_plan_else_elide(ctx, rid, nid, body, ins, outs) {
                    report.elided_else_handles += 1;
                    report.proved_array_ops += plan.proved_ops;
                    plans.push(plan);
                }
            }
        }
        _ => {}
    }
}
