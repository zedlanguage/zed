//! Loop-induction, affine/2D sum proof, and frame-slot helpers for `proof_opts_bce`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::{BceContext, BceView, RegionBceFacts, const_i64_of};

#[path = "proof_opts_bce_lower.rs"]
mod lower_helpers;
use lower_helpers::{is_param_or_load, is_param_or_load_mod};

impl BceContext {
    pub(super) fn mark_nonneg_slots(
        &mut self,
        v: BceView<'_>,
        p: ValueId,
        iv: ValueId,
        nv: ValueId,
    ) -> Option<()> {
        let (node, _) = v.origin(self.resolve(iv))?;
        if v.kind(node) != Some(NodeKind::Prim(PrimOp::ArrayMake)) {
            return None;
        }
        for (slot, &e) in v.module.node_inputs(node)?.iter().enumerate() {
            let k = slot as i64;
            if const_i64_of(v, self.resolve(e)).is_some_and(|c| c >= 0)
                && self.slot_mono_ge(v, nv, p, k, 0)
            {
                self.slot_nonneg.insert((p, k));
            }
        }
        Some(())
    }

    fn slot_mono_ge(&self, v: BceView<'_>, val: ValueId, p: ValueId, k: i64, d: usize) -> bool {
        let c = self.resolve(val);
        if d >= 6 {
            return false;
        }
        if c == p {
            return true;
        }
        let Some((node, idx)) = v.origin(c) else {
            return false;
        };
        match v.kind(node) {
            Some(NodeKind::Prim(PrimOp::ArraySet)) => {
                let [a, i, nv] = v.module.node_inputs(node).unwrap_or(&[]) else {
                    return false;
                };
                let Some(sk) = const_i64_of(v, self.resolve(*i)) else {
                    return false;
                };
                let ok = sk != k || {
                    let (nb, no) = self.decompose_affine(v, *nv, 0);
                    no >= 0
                        && bin_prim(self, v.module, nb).is_some_and(|(op, ga, gi)| {
                            op == PrimOp::ArrayGet
                                && self.resolve(ga) == p
                                && const_i64_of(v, self.resolve(gi)) == Some(k)
                        })
                };
                ok && self.slot_mono_ge(v, *a, p, k, d + 1)
            }
            Some(NodeKind::Gamma { branches }) => gamma_all(v.module, branches, idx, |rv| {
                self.slot_mono_ge(v, rv, p, k, d + 1)
            }),
            _ => false,
        }
    }

    pub(super) fn lower_of(
        &self,
        v: BceView<'_>,
        f: &RegionBceFacts,
        vid: ValueId,
        mul: bool,
    ) -> Option<i128> {
        self.lower_of_rec(v, f, vid, mul, 0)
    }

    pub(super) fn proves_in_bounds(
        &self,
        v: BceView<'_>,
        rid: RegionId,
        arr: ValueId,
        idx: ValueId,
    ) -> bool {
        let Some(f) = self.region_facts.get(&rid) else {
            return false;
        };
        let (ca, (ib, io)) = (self.resolve_len(arr), self.decompose_affine(v, idx, 0));
        if let Some(&m) = f.upper_lt_len.get(&(ib, ca))
            && io <= m
        {
            let ge0 = v.kb(idx).is_some_and(|(l, _)| l >= 0)
                || self
                    .lower_of(v, f, ib, true)
                    .is_some_and(|l| l.checked_add(i128::from(io)).is_some_and(|s| s >= 0));
            if ge0 {
                return true;
            }
        }
        self.proves_sum_in_bounds(v, f, ca, ib, io)
    }

    fn proves_sum_in_bounds(
        &self,
        v: BceView<'_>,
        f: &RegionBceFacts,
        ca: ValueId,
        ib: ValueId,
        io: i64,
    ) -> bool {
        let Some((PrimOp::Add, a, b)) = bin_prim(self, v.module, ib) else {
            return false;
        };
        let (x, y) = (self.resolve(a), self.resolve(b));
        if io < 0
            || self.lower_of(v, f, x, true).is_none_or(|l| l < 0)
            || self.lower_of(v, f, y, true).is_none_or(|l| l < 0)
        {
            return false;
        }
        for (t, o) in [(x, y), (y, x)] {
            let (tb, to) = self.decompose_affine(v, t, 0);
            if let Some(tot) = io.checked_add(to) {
                for (&(u, lim), &ms) in &f.upper_lt_sym {
                    if u != tb {
                        continue;
                    }
                    for (&(sv, sa), &ml) in &f.upper_lt_len {
                        if sa == ca
                            && is_pair(self, v.module, sv, PrimOp::Add, o, lim)
                            && ml
                                .checked_add(ms)
                                .and_then(|s| s.checked_add(1))
                                .is_some_and(|z| tot <= z)
                        {
                            return true;
                        }
                    }
                }
                if tot >= 0
                    && let Some((PrimOp::Mul, m0, m1)) = bin_prim(self, v.module, o)
                    && self.proves_2d(v, f, ca, (self.resolve(m0), self.resolve(m1)), (tb, tot))
                {
                    return true;
                }
            }
        }
        false
    }

    fn proves_2d(
        &self,
        v: BceView<'_>,
        f: &RegionBceFacts,
        ca: ValueId,
        (c0, c1): (ValueId, ValueId),
        (col, col_off): (ValueId, i64),
    ) -> bool {
        for (r, s) in [(c0, c1), (c1, c0)] {
            if self.lower_of(v, f, r, false).is_none_or(|l| l < 0)
                || self.lower_of(v, f, s, false).is_none_or(|l| l < 0)
                || f.upper_lt_sym.get(&(col, s)).is_none_or(|&m| m < col_off)
            {
                continue;
            }
            for (&(rv, rows), &rm) in &f.upper_lt_sym {
                if rv == r
                    && rm >= 0
                    && f.upper_lt_len.iter().any(|(&(mv, ma), &mm)| {
                        ma == ca && mm >= -1 && is_pair(self, v.module, mv, PrimOp::Mul, rows, s)
                    })
                {
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn preserves_len(&self, m: &ZirModule, v: ValueId, p: ValueId, d: usize) -> bool {
        let c = self.resolve(v);
        if d >= 16 {
            return false;
        }
        if c == p || is_param_or_load_mod(m, c, p) {
            return true;
        }
        let Some(ValueOrigin::NodeOutput { node, index }) = m.values.get(c).map(|x| x.origin)
        else {
            return false;
        };
        match m.nodes.get(node).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::ArraySet)) => m
                .node_inputs(node)
                .and_then(|i| i.first())
                .is_some_and(|&a| self.preserves_len(m, a, p, d + 1)),
            Some(NodeKind::Gamma { branches }) => {
                gamma_all(m, branches, index, |rv| self.preserves_len(m, rv, p, d + 1))
            }
            Some(NodeKind::ElseHandle { .. }) => self.else_preserves_len(m, node, index, p, d),
            _ => false,
        }
    }

    pub(super) fn extract_guard(
        &self,
        v: BceView<'_>,
        p: ValueId,
        neg: bool,
        ctx: &RegionBceFacts,
        out: &mut RegionBceFacts,
        d: usize,
    ) -> Option<()> {
        if d >= 8 {
            return None;
        }
        let (node, _) = v.origin(self.resolve(p))?;
        let kind = v.kind(node)?;
        let ins = v.module.node_inputs(node).unwrap_or(&[]);
        if let NodeKind::Gamma { branches } = kind {
            let (&sel, [b0, b1]) = (ins.first()?, v.module.gamma_branches(branches)?) else {
                return None;
            };
            let (chk, tgt) = if !neg { (*b0, *b1) } else { (*b1, *b0) };
            if region_const_bool(v.module, chk) == Some(neg) {
                let &r = v.module.regions.get(tgt)?.results.first()?;
                let _ = self.extract_guard(v, sel, neg, ctx, out, d + 1);
                let _ = self.extract_guard(v, r, neg, ctx, out, d + 1);
            }
            return Some(());
        }
        let NodeKind::Prim(op) = kind else {
            return None;
        };
        if op == PrimOp::Not && ins.len() == 1 {
            return self.extract_guard(v, ins[0], !neg, ctx, out, d + 1);
        }
        if ((op == PrimOp::And && !neg) || (op == PrimOp::Or && neg)) && ins.len() == 2 {
            let _ = self.extract_guard(v, ins[0], neg, ctx, out, d + 1);
            return self.extract_guard(v, ins[1], neg, ctx, out, d + 1);
        }
        if op == PrimOp::Eq
            && !neg
            && let [a, b] = ins
        {
            self.record_cmp(v, false, *a, *b, ctx, out);
            self.record_cmp(v, false, *b, *a, ctx, out);
            return Some(());
        }
        let (strict, l, r) = match (op, neg, ins) {
            (PrimOp::Lt, false, [a, b]) | (PrimOp::Ge, true, [a, b]) => (true, *a, *b),
            (PrimOp::Le, false, [a, b]) | (PrimOp::Gt, true, [a, b]) => (false, *a, *b),
            (PrimOp::Gt, false, [a, b]) | (PrimOp::Le, true, [a, b]) => (true, *b, *a),
            (PrimOp::Ge, false, [a, b]) | (PrimOp::Lt, true, [a, b]) => (false, *b, *a),
            _ => return None,
        };
        self.record_cmp(v, strict, l, r, ctx, out);
        Some(())
    }

    fn record_cmp(
        &self,
        v: BceView<'_>,
        strict: bool,
        l: ValueId,
        r: ValueId,
        ctx: &RegionBceFacts,
        out: &mut RegionBceFacts,
    ) {
        let (lb, lo) = self.decompose_affine(v, l, 0);
        let (rb, ro) = self.decompose_affine(v, r, 0);
        let adj = i64::from(!strict);
        if let Some((arr, loff)) = self.resolve_array_len_offset(v, r, 0) {
            if let Some(m) = lo.checked_sub(loff).and_then(|m| m.checked_sub(adj)) {
                out.record_upper(lb, arr, m);
            }
        } else {
            if let Some(m) = lo.checked_sub(ro).and_then(|m| m.checked_sub(adj)) {
                max_ins(&mut out.upper_lt_sym, (lb, rb), m);
            }
            let mut derived = Vec::new();
            for (&(bv, arr), &bm) in ctx.upper_lt_len.iter().chain(&out.upper_lt_len) {
                if bv == rb
                    && let Some(m) = lo
                        .checked_sub(ro)
                        .and_then(|x| x.checked_add(bm))
                        .and_then(|x| x.checked_add(i64::from(strict)))
                {
                    derived.push((arr, m));
                }
            }
            for (arr, m) in derived {
                out.record_upper(lb, arr, m);
            }
        }
        if let Some(c) = const_i64_of(v, self.resolve(l)) {
            out.record_lower(rb, i128::from(c) + i128::from(strict) - i128::from(ro));
        }
    }

    pub(super) fn is_mono_ge(&self, v: BceView<'_>, val: ValueId, p: ValueId, d: usize) -> bool {
        if d >= 6 {
            return false;
        }
        let (b, o) = self.decompose_affine(v, val, 0);
        if o >= 0 && is_param_or_load(v, b, p) {
            return true;
        }
        let Some((node, idx)) = v.origin(b) else {
            return false;
        };
        matches!(
            v.kind(node),
            Some(NodeKind::Gamma { branches })
                if gamma_all(v.module, branches, idx, |rv| self.is_mono_ge(v, rv, p, d + 1))
        )
    }
}

pub(super) fn max_ins<K: Eq + std::hash::Hash, V: Ord + Copy>(
    m: &mut FastHashMap<K, V>,
    k: K,
    v: V,
) {
    let e = m.entry(k).or_insert(v);
    *e = (*e).max(v);
}

pub(super) fn bin_prim(
    ctx: &BceContext,
    m: &ZirModule,
    vid: ValueId,
) -> Option<(PrimOp, ValueId, ValueId)> {
    let ValueOrigin::NodeOutput { node, .. } = m.values.get(ctx.resolve(vid))?.origin else {
        return None;
    };
    let NodeKind::Prim(op) = m.nodes.get(node)?.kind else {
        return None;
    };
    let &[a, b] = <&[ValueId; 2]>::try_from(m.node_inputs(node)?).ok()?;
    Some((op, a, b))
}

fn is_pair(ctx: &BceContext, m: &ZirModule, v: ValueId, w: PrimOp, x: ValueId, y: ValueId) -> bool {
    bin_prim(ctx, m, v).is_some_and(|(op, a, b)| {
        op == w
            && ((ctx.resolve(a) == x && ctx.resolve(b) == y)
                || (ctx.resolve(a) == y && ctx.resolve(b) == x))
    })
}

pub(super) fn induct_map(
    v: BceView<'_>,
    cf: &FastHashMap<(ValueId, ValueId), i64>,
    pf: &FastHashMap<(ValueId, ValueId), i64>,
    (p, ic_v, ic, nb, no): (ValueId, ValueId, Option<i64>, ValueId, i64),
    out: &mut FastHashMap<(ValueId, ValueId), i64>,
) {
    for (&(cb, k2), &cm) in cf {
        if cb == nb
            && let Some(eff) = cm.checked_sub(no)
            && let Some(im) = find_map_margin(v, pf, ic_v, ic, k2)
        {
            max_ins(out, (p, k2), im.min(eff));
        }
    }
}

pub(super) fn find_map_margin(
    v: BceView<'_>,
    m: &FastHashMap<(ValueId, ValueId), i64>,
    ic_v: ValueId,
    ic: Option<i64>,
    k2: ValueId,
) -> Option<i64> {
    let mut best = m.get(&(ic_v, k2)).copied();
    if let Some(c0) = ic {
        for (&(kv, b2), &gm) in m {
            if b2 == k2
                && let Some(cg) = const_i64_of(v, kv)
                && let Some(s) = cg.checked_sub(c0).and_then(|d| d.checked_add(gm))
            {
                best = Some(best.map_or(s, |p| p.max(s)));
            }
        }
    }
    best
}

fn gamma_all(
    m: &ZirModule,
    brs: zed_zir::IdSpan,
    idx: u32,
    mut f: impl FnMut(ValueId) -> bool,
) -> bool {
    m.gamma_branches(brs).is_some_and(|bs| {
        !bs.is_empty()
            && bs.iter().all(|&r| {
                m.regions
                    .get(r)
                    .and_then(|rg| rg.results.get(idx as usize).copied())
                    .is_some_and(&mut f)
            })
    })
}

pub(super) fn region_const_bool(m: &ZirModule, rid: RegionId) -> Option<bool> {
    let rv = *m.regions.get(rid)?.results.first()?;
    let ValueOrigin::NodeOutput { node, .. } = m.values.get(rv)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = m.nodes.get(node)?.kind else {
        return None;
    };
    match m.const_val(cid)? {
        ConstVal::Bool(b) => Some(*b),
        _ => None,
    }
}

pub(super) fn is_pure_bool(v: BceView<'_>, vid: ValueId) -> bool {
    !v.forced_boxed.get(vid.index()).copied().unwrap_or(false)
        && v.module
            .edge_fact(vid)
            .is_some_and(|f| f.ty == ZirType::Bool && f.purity == Purity::Pure)
}

#[cfg(test)]
#[path = "proof_opts_bce_loop_tests.rs"]
mod tests;
