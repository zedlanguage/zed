//! Symbolic `0 <= idx < arr.len` bounds-check elision across `Gamma` guards,
//! `ElseHandle` wrappers, and inductive `Theta` loops (`Wave O2-B` / `P1 BCE`).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::ValRepr;
use crate::proof_opts::{ConstScalar, NodeOptInfo, OptStats};

#[path = "proof_opts_bce_loop.rs"]
mod loop_facts;
#[cfg(test)]
use self::loop_facts::find_map_margin;
use self::loop_facts::{bin_prim, induct_map, is_pure_bool, max_ins};

/// Borrowed read-only view of module & constant/bound tables for symbolic BCE.
#[derive(Clone, Copy)]
pub(crate) struct BceView<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) known_consts: &'a DenseMap<ValueId, Option<ConstScalar>>,
    pub(crate) known_bounds: &'a DenseMap<ValueId, Option<(i128, i128)>>,
    pub(crate) val_reprs: &'a DenseMap<ValueId, ValRepr>,
    pub(crate) forced_boxed: &'a [bool],
}

impl BceView<'_> {
    pub(super) fn kb(self, v: ValueId) -> Option<(i128, i128)> {
        self.known_bounds.get(v).copied().flatten()
    }

    pub(super) fn origin(self, v: ValueId) -> Option<(NodeId, u32)> {
        match self.module.values.get(v)?.origin {
            ValueOrigin::NodeOutput { node, index } => Some((node, index)),
            _ => None,
        }
    }

    pub(super) fn kind(self, n: NodeId) -> Option<NodeKind> {
        self.module.nodes.get(n).map(|nd| nd.kind)
    }
}

/// Per-region symbolic bounds facts active throughout a region.
#[derive(Clone, Default)]
pub(crate) struct RegionBceFacts {
    pub(super) upper_lt_len: FastHashMap<(ValueId, ValueId), i64>,
    pub(super) upper_lt_sym: FastHashMap<(ValueId, ValueId), i64>,
    pub(super) lower_ge: FastHashMap<ValueId, i128>,
}

impl RegionBceFacts {
    pub(super) fn record_upper(&mut self, b: ValueId, a: ValueId, m: i64) {
        max_ins(&mut self.upper_lt_len, (b, a), m);
    }

    pub(super) fn record_lower(&mut self, b: ValueId, lo: i128) {
        max_ins(&mut self.lower_ge, b, lo);
    }
}

/// Module-wide symbolic bounds-check elision state threaded through `analyze_region`.
#[derive(Default)]
pub(crate) struct BceContext {
    pub(super) aliases: FastHashMap<ValueId, ValueId>,
    pub(super) len_aliases: FastHashMap<ValueId, ValueId>,
    pub(super) slot_aliases: FastHashMap<(ValueId, i64), ValueId>,
    pub(super) slot_nonneg: FastHashSet<(ValueId, i64)>,
    pub(super) region_facts: FastHashMap<RegionId, RegionBceFacts>,
    pub(super) cryptosafe: FastHashSet<RegionId>,
}

impl BceContext {
    /// Creates a [`BceContext`] seeded with param aliases and `@cryptosafe` regions.
    #[must_use]
    pub(crate) fn new(cryptosafe: FastHashSet<RegionId>, pa: &[Option<ValueId>]) -> Self {
        let mut aliases = FastHashMap::default();
        for (i, o) in pa.iter().enumerate() {
            if let Some(t) = *o
                && t.index() != i
            {
                aliases.insert(ValueId(i as u32), t);
            }
        }
        Self {
            aliases,
            cryptosafe,
            ..Self::default()
        }
    }

    /// Resolves `vid` through region-forwarding, `LoadParam`, and pure slot aliases.
    #[must_use]
    pub(crate) fn resolve(&self, mut v: ValueId) -> ValueId {
        for _ in 0..16 {
            match self.aliases.get(&v) {
                Some(&n) if n != v => v = n,
                _ => break,
            }
        }
        v
    }

    pub(super) fn resolve_len(&self, v: ValueId) -> ValueId {
        let mut c = self.resolve(v);
        for _ in 0..16 {
            match self.len_aliases.get(&c) {
                Some(&n) if n != c => c = self.resolve(n),
                _ => break,
            }
        }
        c
    }

    fn set_alias(&mut self, from: ValueId, to: ValueId) {
        let t = self.resolve(to);
        if t != from {
            self.aliases.insert(from, t);
        }
    }

    /// Dispatches control-flow / parameter-loading alias & guard propagation for one node.
    pub(crate) fn on_node(
        &mut self,
        v: BceView<'_>,
        rid: RegionId,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let m = v.module;
        match kind {
            NodeKind::LoadParam { index } => {
                if let (Some(&o), Some(&p)) = (
                    outs.first(),
                    m.regions
                        .get(rid)
                        .and_then(|r| r.params.get(index as usize)),
                ) {
                    self.set_alias(o, p);
                }
            }
            NodeKind::Prim(PrimOp::ArrayGet) => self.on_array_get(v, rid, ins, outs),
            NodeKind::Prim(PrimOp::ArraySet) => {
                if let (Some(&a), Some(&o)) = (ins.first(), outs.first()) {
                    let t = self.resolve_len(a);
                    if t != o {
                        self.len_aliases.insert(o, t);
                    }
                }
            }
            NodeKind::Gamma { branches } => {
                let _ = self.propagate_gamma(v, rid, branches, ins);
                self.propagate_gamma_len_aliases(v, branches, ins, outs);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                let pf = self.region_facts.get(&rid).cloned().unwrap_or_default();
                self.alias_region_params(m, body, ins);
                self.region_facts.insert(body, pf.clone());
                for arm in m.else_arms(arms).unwrap_or(&[]) {
                    self.region_facts.insert(arm.handler, pf.clone());
                }
                if let Some(d) = default_arm {
                    self.region_facts.insert(d, pf);
                }
                self.propagate_else_len_aliases(v, body, arms, default_arm, ins, outs);
            }
            NodeKind::Theta { body } => {
                let _ = self.propagate_theta(v, rid, body, ins, outs);
            }
            _ => {}
        }
    }

    fn on_array_get(&mut self, v: BceView<'_>, rid: RegionId, ins: &[ValueId], outs: &[ValueId]) {
        if let ([a, i], Some(&o)) = (ins, outs.first())
            && let Some(k) = const_i64_of(v, self.resolve(*i))
        {
            let ca = self.resolve(*a);
            if let Some(&prev) = self.slot_aliases.get(&(ca, k)) {
                self.set_alias(o, prev);
            } else {
                self.slot_aliases.insert((ca, k), o);
            }
            if self.slot_nonneg.contains(&(ca, k)) {
                let t = self.resolve(o);
                self.region_facts.entry(rid).or_default().record_lower(t, 0);
            }
        }
    }

    /// Attempts constant-length or symbolic `0 <= idx < arr.len` bounds-check elision.
    pub(crate) fn check_array_bounds(
        &self,
        v: BceView<'_>,
        klen: &mut DenseMap<ValueId, Option<usize>>,
        (rid, op, out): (RegionId, PrimOp, ValueId),
        ins: &[ValueId],
        info: &mut NodeOptInfo,
        stats: &mut OptStats,
    ) {
        let [arr, idx, ..] = ins else { return };
        let ok_ty = v.val_reprs.get(*idx) == Some(&ValRepr::UnboxedI64)
            || v.module
                .edge_fact(*idx)
                .is_some_and(|f| f.ty == ZirType::Int && f.purity == Purity::Pure);
        if !matches!(op, PrimOp::ArrayGet | PrimOp::ArraySet | PrimOp::BytesGet) || !ok_ty {
            return;
        }
        let cl = klen
            .get(*arr)
            .copied()
            .flatten()
            .or_else(|| klen.get(self.resolve_len(*arr)).copied().flatten());
        let ok_c = cl
            .zip(v.kb(*idx))
            .is_some_and(|(l, (lo, hi))| lo >= 0 && hi < l as i128);
        if ok_c || (!self.cryptosafe.contains(&rid) && self.proves_in_bounds(v, rid, *arr, *idx)) {
            info.elide_bounds = true;
            stats.elided_bounds_checks += 1;
            if op == PrimOp::ArraySet
                && let Some(l) = cl
            {
                klen.insert(out, Some(l));
            }
        }
    }

    fn alias_region_params(&mut self, m: &ZirModule, rid: RegionId, fwd: &[ValueId]) {
        let ps = m
            .regions
            .get(rid)
            .map(|r| r.params.clone())
            .unwrap_or_default();
        for (&p, &i) in ps.iter().zip(fwd) {
            self.set_alias(p, i);
        }
    }

    fn propagate_gamma(
        &mut self,
        v: BceView<'_>,
        prid: RegionId,
        brs: zed_zir::IdSpan,
        ins: &[ValueId],
    ) -> Option<()> {
        let bids = v.module.gamma_branches(brs)?;
        let pf = self.region_facts.get(&prid).cloned().unwrap_or_default();
        for &br in bids {
            self.alias_region_params(v.module, br, ins.get(1..).unwrap_or(&[]));
            self.region_facts.insert(br, pf.clone());
        }
        if let ([b0, b1], Some(&sel)) = (bids, ins.first())
            && is_pure_bool(v, sel)
        {
            for (br, neg) in [(*b0, true), (*b1, false)] {
                let mut f = pf.clone();
                let _ = self.extract_guard(v, sel, neg, &pf, &mut f, 0);
                self.region_facts.insert(br, f);
            }
        }
        Some(())
    }

    fn propagate_theta(
        &mut self,
        v: BceView<'_>,
        prid: RegionId,
        body: RegionId,
        ins: &[ValueId],
        outs: &[ValueId],
    ) -> Option<()> {
        let reg = v.module.regions.get(body)?;
        let (ps, rs) = (reg.params.clone(), reg.results.clone());
        let &pred = rs.first()?;
        let nexts = rs.get(1..).unwrap_or(&[]);
        for (idx, ((&p, &iv), &nv)) in ps.iter().zip(ins).zip(nexts).enumerate() {
            if nv == p {
                self.set_alias(p, iv);
                if let Some(&o) = outs.get(idx) {
                    self.set_alias(o, iv);
                    let t = self.resolve_len(iv);
                    if t != o {
                        self.len_aliases.insert(o, t);
                    }
                }
            } else if self.preserves_len(v.module, nv, p, 0) {
                let t = self.resolve_len(iv);
                if t != p {
                    self.len_aliases.insert(p, t);
                }
                if let Some(&o) = outs.get(idx)
                    && t != o
                {
                    self.len_aliases.insert(o, t);
                }
                let _ = self.mark_nonneg_slots(v, p, iv, nv);
            }
        }
        for &nid in &reg.nodes {
            if let Some(NodeKind::LoadParam { index }) = v.kind(nid)
                && let (Some(&o), Some(&p)) = (
                    v.module.node_outputs(nid).and_then(|os| os.first()),
                    ps.get(index as usize),
                )
            {
                self.set_alias(o, p);
            }
        }
        let pf = self.region_facts.get(&prid).cloned().unwrap_or_default();
        let (mut bf, mut cf) = (pf.clone(), RegionBceFacts::default());
        let has_c = is_pure_bool(v, pred);
        if has_c {
            let _ = self.extract_guard(v, pred, false, &pf, &mut cf, 0);
        }
        for ((&p, &iv), &nv) in ps.iter().zip(ins).zip(nexts) {
            if nv == p {
                continue;
            }
            let ic_v = self.resolve(iv);
            if let Some(lo) = self.lower_of(v, &pf, ic_v, false).filter(|&l| l >= 0)
                && self.is_mono_ge(v, nv, p, 0)
            {
                bf.record_lower(p, lo);
            }
            if has_c {
                let ((nb, no), ic) = (self.decompose_affine(v, nv, 0), const_i64_of(v, ic_v));
                let args = (p, ic_v, ic, nb, no);
                induct_map(
                    v,
                    &cf.upper_lt_len,
                    &pf.upper_lt_len,
                    args,
                    &mut bf.upper_lt_len,
                );
                induct_map(
                    v,
                    &cf.upper_lt_sym,
                    &pf.upper_lt_sym,
                    args,
                    &mut bf.upper_lt_sym,
                );
            }
        }
        self.region_facts.insert(body, bf);
        Some(())
    }

    #[cfg(test)]
    fn extract_true_guard_facts(
        &self,
        v: BceView<'_>,
        p: ValueId,
        o: &mut RegionBceFacts,
        d: usize,
    ) {
        let _ = self.extract_guard(v, p, false, &RegionBceFacts::default(), o, d);
    }

    pub(super) fn decompose_affine(
        &self,
        v: BceView<'_>,
        vid: ValueId,
        depth: usize,
    ) -> (ValueId, i64) {
        let cur = self.resolve(vid);
        if depth >= 6 {
            return (cur, 0);
        }
        let Some((op @ (PrimOp::Add | PrimOp::Sub), a, b)) = bin_prim(self, v.module, cur) else {
            return (cur, 0);
        };
        if let Some(k) = const_i64_of(v, self.resolve(b))
            && let Some(d) = if op == PrimOp::Add {
                Some(k)
            } else {
                k.checked_neg()
            }
        {
            let (base, inner) = self.decompose_affine(v, a, depth + 1);
            if let Some(s) = inner.checked_add(d) {
                return (base, s);
            }
        }
        if op == PrimOp::Add
            && let Some(k) = const_i64_of(v, self.resolve(a))
        {
            let (base, inner) = self.decompose_affine(v, b, depth + 1);
            if let Some(s) = inner.checked_add(k) {
                return (base, s);
            }
        }
        (cur, 0)
    }

    pub(super) fn resolve_array_len_offset(
        &self,
        v: BceView<'_>,
        vid: ValueId,
        d: usize,
    ) -> Option<(ValueId, i64)> {
        let (b, o) = self.decompose_affine(v, vid, d);
        let (node, _) = v.origin(b)?;
        matches!(
            v.kind(node)?,
            NodeKind::Prim(PrimOp::ArrayLen | PrimOp::BytesLen)
        )
        .then(|| Some((self.resolve_len(*v.module.node_inputs(node)?.first()?), o)))
        .flatten()
    }
}

pub(super) fn const_i64_of(v: BceView<'_>, vid: ValueId) -> Option<i64> {
    if let Some(ConstScalar::Int(k)) = v.known_consts.get(vid).copied().flatten() {
        return Some(k);
    }
    let (node, _) = v.origin(vid)?;
    let NodeKind::Const(cid) = v.kind(node)? else {
        return None;
    };
    match v.module.const_val(cid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

#[cfg(test)]
fn find_base_case_margin(
    v: BceView<'_>,
    pf: &RegionBceFacts,
    ic_v: ValueId,
    ic: Option<i64>,
    arr: ValueId,
) -> Option<i64> {
    find_map_margin(v, &pf.upper_lt_len, ic_v, ic, arr)
}

/// Maps `LoadParam` outputs and forwarded `Gamma`/`ElseHandle` region params to inputs.
pub(crate) fn build_param_aliases(m: &ZirModule) -> Vec<Option<ValueId>> {
    let mut al = vec![None; m.values.len()];
    let map_p = |al: &mut [Option<ValueId>], rid: RegionId, fwd: &[ValueId]| {
        for (&p, &i) in m
            .regions
            .get(rid)
            .map_or(&[][..], |r| &r.params)
            .iter()
            .zip(fwd)
        {
            if let Some(s) = al.get_mut(p.index()) {
                *s = Some(i);
            }
        }
    };
    for (nid, node) in m.nodes.iter_enumerated() {
        let ins = m.node_inputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Gamma { branches } => {
                for &b in m.gamma_branches(branches).unwrap_or(&[]) {
                    map_p(&mut al, b, ins.get(1..).unwrap_or(&[]));
                }
            }
            NodeKind::ElseHandle { body, .. } => map_p(&mut al, body, ins),
            NodeKind::LoadParam { index } => {
                if let Some(&p) = m
                    .regions
                    .get(node.region)
                    .and_then(|r| r.params.get(index as usize))
                    && let Some(&o) = m.node_outputs(nid).and_then(|os| os.first())
                    && let Some(s) = al.get_mut(o.index())
                {
                    *s = Some(p);
                }
            }
            _ => {}
        }
    }
    al
}

#[cfg(test)]
#[path = "proof_opts_bce_tests.rs"]
mod tests;
