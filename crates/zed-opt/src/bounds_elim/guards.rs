//! Guard extraction, affine decomposition, `min(a.len, b.len)` recognition,
//! and `Gamma`/`ElseHandle` propagation for [`crate::bounds_elim`].

#![forbid(unsafe_code)]

use zed_zir::{ConstVal, IdSpan, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirType};

use super::analyze::{BoundsCtx, RegionFacts};

impl BoundsCtx<'_> {
    /// Decomposes `v` into `(base, offset)` for `base + c` / `base - c` up to depth 6.
    pub(super) fn decompose_affine(&self, v: ValueId, depth: usize) -> (ValueId, i64) {
        let r = self.resolve(v);
        if depth >= 6 {
            return (r, 0);
        }
        let Some((nid, _)) = self.origin(r) else {
            return (r, 0);
        };
        let Some(NodeKind::Prim(op @ (PrimOp::Add | PrimOp::Sub))) =
            self.module.nodes.get(nid).map(|n| n.kind)
        else {
            return (r, 0);
        };
        let [a, b] = self.module.node_inputs(nid).unwrap_or(&[]) else {
            return (r, 0);
        };
        if let Some(k) = self.const_i64(*b) {
            let delta = if op == PrimOp::Add {
                Some(k)
            } else {
                k.checked_neg()
            };
            if let Some(d) = delta {
                let (base, off) = self.decompose_affine(*a, depth + 1);
                if let Some(sum) = off.checked_add(d) {
                    return (base, sum);
                }
            }
        }
        if op == PrimOp::Add
            && let Some(k) = self.const_i64(*a)
        {
            let (base, off) = self.decompose_affine(*b, depth + 1);
            if let Some(sum) = off.checked_add(k) {
                return (base, sum);
            }
        }
        (r, 0)
    }

    pub(super) fn propagate_gamma(
        &mut self,
        prid: RegionId,
        branches: IdSpan,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let Some(bids) = self.module.gamma_branches(branches) else {
            return;
        };
        let bids = bids.to_vec();
        let pf = self.region_facts.get(&prid).cloned().unwrap_or_default();
        let fwd = ins.get(1..).unwrap_or(&[]);
        for &br in &bids {
            self.alias_region_params(br, fwd);
            self.region_facts.insert(br, pf.clone());
        }
        if let ([b0, b1], Some(&sel)) = (bids.as_slice(), ins.first())
            && self.is_pure_bool(sel)
        {
            for (br, neg) in [(*b0, true), (*b1, false)] {
                let mut f = pf.clone();
                self.extract_guard(sel, neg, &mut f, 0);
                self.region_facts.insert(br, f);
            }
            self.record_min_gamma(prid, sel, *b0, *b1, outs);
        }
        self.join_branch_len_facts(&bids, outs);
    }

    /// Recognizes `min(x, y)` encoded as `Gamma(x < y | x <= y) { y } { x }` (or `>` / `>=`)
    /// and records `out <= x` and `out <= y` (including `ArrayLen` targets) in `prid`.
    fn record_min_gamma(
        &mut self,
        prid: RegionId,
        sel: ValueId,
        b_false: RegionId,
        b_true: RegionId,
        outs: &[ValueId],
    ) {
        let Some(&out) = outs.first() else {
            return;
        };
        let (Some((nid, _)), Some(r_false), Some(r_true)) = (
            self.origin(sel),
            self.region_single_result(b_false),
            self.region_single_result(b_true),
        ) else {
            return;
        };
        let Some(NodeKind::Prim(op)) = self.module.nodes.get(nid).map(|n| n.kind) else {
            return;
        };
        let [a, b] = self.module.node_inputs(nid).unwrap_or(&[]) else {
            return;
        };
        let (ra, rb) = (self.resolve(*a), self.resolve(*b));
        let (rf, rt) = (self.resolve(r_false), self.resolve(r_true));
        let is_min = match op {
            PrimOp::Lt | PrimOp::Le => {
                self.same_val_or_array_len(rt, ra) && self.same_val_or_array_len(rf, rb)
            }
            PrimOp::Gt | PrimOp::Ge => {
                self.same_val_or_array_len(rt, rb) && self.same_val_or_array_len(rf, ra)
            }
            _ => false,
        };
        if !is_min {
            return;
        }
        let mut facts = self.region_facts.get(&prid).cloned().unwrap_or_default();
        self.record_le_target(out, ra, &mut facts);
        self.record_le_target(out, rb, &mut facts);
        self.region_facts.insert(prid, facts);
    }

    fn same_val_or_array_len(&self, a: ValueId, b: ValueId) -> bool {
        if a == b {
            return true;
        }
        matches!(
            (self.array_len_of(a), self.array_len_of(b)),
            (Some(la), Some(lb)) if la == lb
        )
    }

    fn record_le_target(&self, lhs: ValueId, rhs: ValueId, out: &mut RegionFacts) {
        if let Some(arr) = self.array_len_of(rhs) {
            out.record_upper_len(lhs, arr, -1);
        } else {
            out.record_upper_sym(lhs, rhs, -1);
        }
    }

    fn region_single_result(&self, rid: RegionId) -> Option<ValueId> {
        let reg = self.module.regions.get(rid)?;
        (reg.results.len() == 1).then(|| reg.results[0])
    }

    pub(super) fn propagate_else_handle(
        &mut self,
        prid: RegionId,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let pf = self.region_facts.get(&prid).cloned().unwrap_or_default();
        self.alias_region_params(body, ins);
        self.region_facts.insert(body, pf.clone());
        let mut all_regs = vec![body];
        let arm_handlers: Vec<RegionId> = self
            .module
            .else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .map(|a| a.handler)
            .collect();
        for h in arm_handlers {
            self.alias_else_handler_params(h, ins);
            self.region_facts.insert(h, pf.clone());
            all_regs.push(h);
        }
        if let Some(d) = default_arm {
            self.alias_else_handler_params(d, ins);
            self.region_facts.insert(d, pf);
            all_regs.push(d);
        }
        self.join_branch_len_facts(&all_regs, outs);
    }

    fn alias_else_handler_params(&mut self, rid: RegionId, fwd: &[ValueId]) {
        let params = self
            .module
            .regions
            .get(rid)
            .map(|r| r.params.clone())
            .unwrap_or_default();
        for (&p, &inp) in params.iter().skip(1).zip(fwd) {
            self.set_alias(p, inp);
        }
    }

    fn join_branch_len_facts(&mut self, regs: &[RegionId], outs: &[ValueId]) {
        for (idx, &out) in outs.iter().enumerate() {
            let mut common_len: Option<ValueId> = None;
            let mut len_ok = !regs.is_empty();
            let mut min_k: Option<i128> = None;
            let mut k_ok = !regs.is_empty();
            for &r in regs {
                let Some(rv) = self
                    .module
                    .regions
                    .get(r)
                    .and_then(|reg| reg.results.get(idx).copied())
                else {
                    len_ok = false;
                    k_ok = false;
                    break;
                };
                let rl = self.resolve_len(rv);
                match common_len {
                    None => common_len = Some(rl),
                    Some(prev) if prev != rl => len_ok = false,
                    _ => {}
                }
                match self.min_len_of(rv) {
                    Some(k) => min_k = Some(min_k.map_or(k, |cur| cur.min(k))),
                    None => k_ok = false,
                }
            }
            if len_ok && let Some(cl) = common_len {
                self.set_len_alias(out, cl);
            }
            if k_ok && let Some(k) = min_k {
                self.known_min_len.insert(out, k);
            }
        }
    }

    pub(super) fn is_pure_bool(&self, v: ValueId) -> bool {
        self.module
            .edge_fact(self.resolve(v))
            .is_some_and(|f| f.ty == ZirType::Bool && f.purity == Purity::Pure)
    }

    pub(super) fn array_len_of(&self, v: ValueId) -> Option<ValueId> {
        let (nid, _) = self.origin(v)?;
        if self.module.nodes.get(nid)?.kind == NodeKind::Prim(PrimOp::ArrayLen) {
            let arr = *self.module.node_inputs(nid)?.first()?;
            return Some(self.resolve_len(arr));
        }
        None
    }

    pub(super) fn extract_guard(&self, pred: ValueId, neg: bool, out: &mut RegionFacts, d: usize) {
        if d >= 8 {
            return;
        }
        let Some((nid, _)) = self.origin(pred) else {
            return;
        };
        let Some(kind) = self.module.nodes.get(nid).map(|n| n.kind) else {
            return;
        };
        let ins = self.module.node_inputs(nid).unwrap_or(&[]);
        if let NodeKind::Gamma { branches } = kind {
            self.extract_gamma_bool_guard(branches, ins, neg, out, d);
            return;
        }
        let NodeKind::Prim(op) = kind else {
            return;
        };
        match (op, ins, neg) {
            (PrimOp::Not, [a], _) => self.extract_guard(*a, !neg, out, d + 1),
            (PrimOp::And, [a, b], false) | (PrimOp::Or, [a, b], true) => {
                self.extract_guard(*a, neg, out, d + 1);
                self.extract_guard(*b, neg, out, d + 1);
            }
            (PrimOp::Lt, [a, b], false) | (PrimOp::Ge, [a, b], true) => {
                self.record_cmp_lt(*a, *b, 0, out);
            }
            (PrimOp::Le, [a, b], false) | (PrimOp::Gt, [a, b], true) => {
                self.record_cmp_lt(*a, *b, -1, out);
            }
            (PrimOp::Gt, [a, b], false) | (PrimOp::Le, [a, b], true) => {
                self.record_cmp_lt(*b, *a, 0, out);
            }
            (PrimOp::Ge, [a, b], false) | (PrimOp::Lt, [a, b], true) => {
                self.record_cmp_lt(*b, *a, -1, out);
            }
            (PrimOp::Eq, [a, b], false) => {
                self.record_cmp_lt(*a, *b, -1, out);
                self.record_cmp_lt(*b, *a, -1, out);
            }
            _ => {}
        }
    }

    fn extract_gamma_bool_guard(
        &self,
        branches: IdSpan,
        ins: &[ValueId],
        neg: bool,
        out: &mut RegionFacts,
        d: usize,
    ) {
        let Some([b0, b1]) = self.module.gamma_branches(branches) else {
            return;
        };
        let Some(&sel) = ins.first() else {
            return;
        };
        let (r0, r1) = (
            self.region_single_result(*b0),
            self.region_single_result(*b1),
        );
        if !neg && r0.is_some_and(|v| self.const_bool(v) == Some(false)) {
            self.extract_guard(sel, false, out, d + 1);
            if let Some(v1) = r1 {
                self.extract_guard(v1, false, out, d + 1);
            }
        } else if neg && r1.is_some_and(|v| self.const_bool(v) == Some(true)) {
            self.extract_guard(sel, true, out, d + 1);
            if let Some(v0) = r0 {
                self.extract_guard(v0, true, out, d + 1);
            }
        }
    }

    fn const_bool(&self, v: ValueId) -> Option<bool> {
        let (nid, _) = self.origin(v)?;
        if let NodeKind::Const(cid) = self.module.nodes.get(nid)?.kind
            && let Some(ConstVal::Bool(b)) = self.module.const_val(cid)
        {
            return Some(*b);
        }
        None
    }

    /// Records `lhs + extra < rhs` (where `extra == 0` is `<` and `-1` is `<=`).
    fn record_cmp_lt(&self, lhs: ValueId, rhs: ValueId, extra: i64, out: &mut RegionFacts) {
        let (lb, lo) = self.decompose_affine(lhs, 0);
        let (rb, ro) = self.decompose_affine(rhs, 0);
        let Some(margin) = lo.checked_sub(ro).and_then(|d| d.checked_add(extra)) else {
            return;
        };
        if let Some(k) = self.const_i64(lhs) {
            if let Some(lo_r) = i128::from(k)
                .checked_add(i128::from(extra))
                .and_then(|s| s.checked_add(1))
                .and_then(|s| s.checked_sub(i128::from(ro)))
            {
                out.record_lower(rb, lo_r);
            }
            if let Some(ck) = k.checked_sub(ro).and_then(|d| d.checked_add(extra)) {
                if let Some(arr) = self.array_len_of(rb) {
                    out.record_const_lt_len(arr, ck);
                } else {
                    out.record_const_lt_sym(rb, ck);
                }
            }
        }
        if let Some(arr) = self.array_len_of(rb) {
            out.record_upper_len(lb, arr, margin);
        } else {
            out.record_upper_sym(lb, rb, margin);
        }
    }
}
