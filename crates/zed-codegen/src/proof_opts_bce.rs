//! Symbolic `0 <= idx < arr.len` bounds-check elision across `Gamma` guards,
//! `ElseHandle` wrappers, and inductive `Theta` loops (`Wave O2-B`).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::ValRepr;
use crate::proof_opts::{ConstScalar, NodeOptInfo, OptStats};

/// Borrowed read-only view of module & constant/bound tables for symbolic BCE.
#[derive(Clone, Copy)]
pub(crate) struct BceView<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) known_consts: &'a DenseMap<ValueId, Option<ConstScalar>>,
    pub(crate) known_bounds: &'a DenseMap<ValueId, Option<(i128, i128)>>,
    pub(crate) val_reprs: &'a DenseMap<ValueId, ValRepr>,
    pub(crate) forced_boxed: &'a [bool],
}

/// Per-region symbolic bounds facts active throughout a region.
#[derive(Clone, Default)]
pub(crate) struct RegionBceFacts {
    /// `(canonical_base, canonical_arr) -> margin`, meaning `base + margin < arr.len`.
    upper_lt_len: FastHashMap<(ValueId, ValueId), i64>,
    /// `canonical_base -> lo`, meaning `base >= lo`.
    lower_ge: FastHashMap<ValueId, i128>,
}

impl RegionBceFacts {
    fn record_upper(&mut self, base: ValueId, arr: ValueId, margin: i64) {
        let e = self.upper_lt_len.entry((base, arr)).or_insert(margin);
        *e = (*e).max(margin);
    }

    fn record_lower(&mut self, base: ValueId, lo: i128) {
        let e = self.lower_ge.entry(base).or_insert(lo);
        *e = (*e).max(lo);
    }
}

/// Module-wide symbolic bounds-check elision state threaded through `analyze_region`.
#[derive(Default)]
pub(crate) struct BceContext {
    aliases: FastHashMap<ValueId, ValueId>,
    region_facts: FastHashMap<RegionId, RegionBceFacts>,
}

impl BceContext {
    /// Resolves `vid` through region-forwarding and `LoadParam` aliases.
    #[must_use]
    pub(crate) fn resolve(&self, mut vid: ValueId) -> ValueId {
        for _ in 0..16 {
            match self.aliases.get(&vid) {
                Some(&next) if next != vid => vid = next,
                _ => break,
            }
        }
        vid
    }

    /// Dispatches control-flow / parameter-loading alias & guard propagation for one node.
    pub(crate) fn on_node(
        &mut self,
        v: BceView<'_>,
        rid: RegionId,
        kind: NodeKind,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) {
        match kind {
            NodeKind::LoadParam { index } => {
                if let Some(&out) = outputs.first() {
                    self.record_load_param(v.module, rid, index, out);
                }
            }
            NodeKind::Gamma { branches } => self.propagate_gamma(v, rid, branches, inputs),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.propagate_else_handle(v.module, rid, body, arms, default_arm, inputs),
            NodeKind::Theta { body } => self.propagate_theta(v, rid, body, inputs),
            _ => {}
        }
    }

    /// Attempts constant-length or symbolic `0 <= idx < arr.len` bounds-check elision.
    pub(crate) fn check_array_bounds(
        &self,
        v: BceView<'_>,
        known_array_len: &mut DenseMap<ValueId, Option<usize>>,
        (rid, op, out): (RegionId, PrimOp, ValueId),
        inputs: &[ValueId],
        info: &mut NodeOptInfo,
        stats: &mut OptStats,
    ) {
        let [arr, idx, ..] = inputs else {
            return;
        };
        if !matches!(op, PrimOp::ArrayGet | PrimOp::ArraySet | PrimOp::BytesGet)
            || v.val_reprs.get(*idx).copied() != Some(ValRepr::UnboxedI64)
        {
            return;
        }
        let const_len = known_array_len.get(*arr).copied().flatten();
        let bounds = v.known_bounds.get(*idx).copied().flatten();
        let const_ok = const_len
            .zip(bounds)
            .is_some_and(|(len, (lo, hi))| lo >= 0 && hi < len as i128);
        if const_ok || self.proves_in_bounds(v, rid, *arr, *idx) {
            info.elide_bounds = true;
            stats.elided_bounds_checks += 1;
            if op == PrimOp::ArraySet
                && let Some(len) = const_len
            {
                known_array_len.insert(out, Some(len));
            }
        }
    }

    fn record_load_param(&mut self, m: &ZirModule, rid: RegionId, index: u32, out: ValueId) {
        if let Some(&p) = m
            .regions
            .get(rid)
            .and_then(|r| r.params.get(index as usize))
            && let target = self.resolve(p)
            && target != out
        {
            self.aliases.insert(out, target);
        }
    }

    fn alias_region_params(&mut self, m: &ZirModule, rid: RegionId, fwd: &[ValueId]) {
        let Some(params) = m.regions.get(rid).map(|r| r.params.clone()) else {
            return;
        };
        for (&pvid, &iv) in params.iter().zip(fwd) {
            let target = self.resolve(iv);
            if target != pvid {
                self.aliases.insert(pvid, target);
            }
        }
    }

    fn propagate_gamma(
        &mut self,
        v: BceView<'_>,
        parent_rid: RegionId,
        branches: zed_zir::IdSpan,
        inputs: &[ValueId],
    ) {
        let Some(br_ids) = v.module.gamma_branches(branches) else {
            return;
        };
        let parent_facts = self
            .region_facts
            .get(&parent_rid)
            .cloned()
            .unwrap_or_default();
        let fwd = inputs.get(1..).unwrap_or(&[]);
        for &br in br_ids {
            self.alias_region_params(v.module, br, fwd);
            self.region_facts.insert(br, parent_facts.clone());
        }
        if br_ids.len() == 2
            && let Some(&sel) = inputs.first()
            && is_pure_bool_guard(v, sel)
        {
            let mut true_facts = parent_facts;
            self.extract_true_guard_facts(v, sel, &mut true_facts, 0);
            self.region_facts.insert(br_ids[1], true_facts);
        }
    }

    fn propagate_else_handle(
        &mut self,
        m: &ZirModule,
        parent_rid: RegionId,
        body: RegionId,
        arms: zed_zir::IdSpan,
        default_arm: Option<RegionId>,
        inputs: &[ValueId],
    ) {
        let pf = self
            .region_facts
            .get(&parent_rid)
            .cloned()
            .unwrap_or_default();
        self.alias_region_params(m, body, inputs);
        self.region_facts.insert(body, pf.clone());
        for arm in m.else_arms(arms).unwrap_or(&[]) {
            self.region_facts.insert(arm.handler, pf.clone());
        }
        if let Some(def_r) = default_arm {
            self.region_facts.insert(def_r, pf);
        }
    }

    fn propagate_theta(
        &mut self,
        v: BceView<'_>,
        parent_rid: RegionId,
        body: RegionId,
        inputs: &[ValueId],
    ) {
        let Some(reg) = v.module.regions.get(body) else {
            return;
        };
        let (params, results) = (reg.params.clone(), reg.results.clone());
        let Some(&cont_pred) = results.first() else {
            return;
        };
        let next_carried = results.get(1..).unwrap_or(&[]);
        for ((&pvid, &init_v), &next_v) in params.iter().zip(inputs).zip(next_carried) {
            if next_v == pvid {
                let target = self.resolve(init_v);
                if target != pvid {
                    self.aliases.insert(pvid, target);
                }
            }
        }
        for &nid in &reg.nodes {
            if let Some(NodeKind::LoadParam { index }) = v.module.nodes.get(nid).map(|n| n.kind)
                && let Some(&out) = v.module.node_outputs(nid).and_then(|o| o.first())
            {
                self.record_load_param(v.module, body, index, out);
            }
        }
        let parent_facts = self
            .region_facts
            .get(&parent_rid)
            .cloned()
            .unwrap_or_default();
        let mut body_facts = parent_facts.clone();
        if is_pure_bool_guard(v, cont_pred) {
            let mut cont_facts = RegionBceFacts::default();
            self.extract_true_guard_facts(v, cont_pred, &mut cont_facts, 0);
            for ((&pvid, &init_v), &next_v) in params.iter().zip(inputs).zip(next_carried) {
                if next_v == pvid {
                    continue;
                }
                let (init_c, (next_base, next_off)) =
                    (self.resolve(init_v), self.decompose_affine(v, next_v, 0));
                let init_const = const_i64_of(v, init_c);
                for (&(cont_base, arr), &cont_margin) in &cont_facts.upper_lt_len {
                    if cont_base == next_base
                        && let Some(eff_cont) = cont_margin.checked_sub(next_off)
                        && let Some(init_m) =
                            find_base_case_margin(v, &parent_facts, init_c, init_const, arr)
                    {
                        body_facts.record_upper(pvid, arr, init_m.min(eff_cont));
                    }
                }
            }
        }
        self.region_facts.insert(body, body_facts);
    }

    fn proves_in_bounds(&self, v: BceView<'_>, rid: RegionId, arr: ValueId, idx: ValueId) -> bool {
        let Some(facts) = self.region_facts.get(&rid) else {
            return false;
        };
        let canon_arr = self.resolve(arr);
        let (idx_base, idx_off) = self.decompose_affine(v, idx, 0);
        let Some(&margin) = facts.upper_lt_len.get(&(idx_base, canon_arr)) else {
            return false;
        };
        if idx_off > margin {
            return false;
        }
        if v.known_bounds
            .get(idx)
            .copied()
            .flatten()
            .is_some_and(|(lo, _)| lo >= 0)
        {
            return true;
        }
        let mut lo_opt = v
            .known_bounds
            .get(idx_base)
            .copied()
            .flatten()
            .map(|(l, _)| l);
        if let Some(&g_lo) = facts.lower_ge.get(&idx_base) {
            lo_opt = Some(lo_opt.map_or(g_lo, |prev| prev.max(g_lo)));
        }
        lo_opt.is_some_and(|lo| lo.checked_add(i128::from(idx_off)).is_some_and(|s| s >= 0))
    }

    fn extract_true_guard_facts(
        &self,
        v: BceView<'_>,
        pred: ValueId,
        out: &mut RegionBceFacts,
        depth: usize,
    ) {
        if depth >= 8 {
            return;
        }
        let pv = self.resolve(pred);
        let Some(ValueOrigin::NodeOutput { node, .. }) = v.module.values.get(pv).map(|d| d.origin)
        else {
            return;
        };
        let Some(NodeKind::Prim(op)) = v.module.nodes.get(node).map(|n| n.kind) else {
            return;
        };
        let ins = v.module.node_inputs(node).unwrap_or(&[]);
        if op == PrimOp::And && ins.len() == 2 {
            self.extract_true_guard_facts(v, ins[0], out, depth + 1);
            self.extract_true_guard_facts(v, ins[1], out, depth + 1);
            return;
        }
        let (is_strict, lhs, rhs) = match (op, ins) {
            (PrimOp::Lt, [a, b]) => (true, *a, *b),
            (PrimOp::Le, [a, b]) => (false, *a, *b),
            (PrimOp::Gt, [a, b]) => (true, *b, *a),
            (PrimOp::Ge, [a, b]) => (false, *b, *a),
            _ => return,
        };
        if let Some((arr, len_off)) = self.resolve_array_len_offset(v, rhs, 0) {
            let (base, idx_off) = self.decompose_affine(v, lhs, 0);
            let adj = i64::from(!is_strict);
            if let Some(margin) = idx_off
                .checked_sub(len_off)
                .and_then(|m| m.checked_sub(adj))
            {
                out.record_upper(base, arr, margin);
            }
        }
        if let Some(c) = const_i64_of(v, self.resolve(lhs)) {
            let (base, off) = self.decompose_affine(v, rhs, 0);
            out.record_lower(
                base,
                i128::from(c) + i128::from(is_strict) - i128::from(off),
            );
        }
    }

    fn decompose_affine(&self, v: BceView<'_>, vid: ValueId, depth: usize) -> (ValueId, i64) {
        let cur = self.resolve(vid);
        if depth >= 6 {
            return (cur, 0);
        }
        let Some(ValueOrigin::NodeOutput { node, .. }) = v.module.values.get(cur).map(|d| d.origin)
        else {
            return (cur, 0);
        };
        let Some(NodeKind::Prim(op @ (PrimOp::Add | PrimOp::Sub))) =
            v.module.nodes.get(node).map(|n| n.kind)
        else {
            return (cur, 0);
        };
        let Some(&[a, b]) = v
            .module
            .node_inputs(node)
            .and_then(|s| <&[ValueId; 2]>::try_from(s).ok())
        else {
            return (cur, 0);
        };
        if let Some(k) = const_i64_of(v, self.resolve(b)) {
            let delta = if op == PrimOp::Add {
                Some(k)
            } else {
                k.checked_neg()
            };
            if let Some(d) = delta {
                let (base, inner) = self.decompose_affine(v, a, depth + 1);
                if let Some(sum) = inner.checked_add(d) {
                    return (base, sum);
                }
            }
        }
        if op == PrimOp::Add
            && let Some(k) = const_i64_of(v, self.resolve(a))
        {
            let (base, inner) = self.decompose_affine(v, b, depth + 1);
            if let Some(sum) = inner.checked_add(k) {
                return (base, sum);
            }
        }
        (cur, 0)
    }

    fn resolve_array_len_offset(
        &self,
        v: BceView<'_>,
        vid: ValueId,
        depth: usize,
    ) -> Option<(ValueId, i64)> {
        let (base, off) = self.decompose_affine(v, vid, depth);
        let ValueOrigin::NodeOutput { node, .. } = v.module.values.get(base)?.origin else {
            return None;
        };
        if v.module.nodes.get(node)?.kind == NodeKind::Prim(PrimOp::ArrayLen) {
            let arr = *v.module.node_inputs(node)?.first()?;
            Some((self.resolve(arr), off))
        } else {
            None
        }
    }
}

fn is_pure_bool_guard(v: BceView<'_>, vid: ValueId) -> bool {
    !v.forced_boxed.get(vid.index()).copied().unwrap_or(false)
        && v.module
            .edge_fact(vid)
            .is_some_and(|f| f.ty == ZirType::Bool && f.purity == Purity::Pure)
}

fn const_i64_of(v: BceView<'_>, vid: ValueId) -> Option<i64> {
    if let Some(ConstScalar::Int(k)) = v.known_consts.get(vid).copied().flatten() {
        return Some(k);
    }
    let ValueOrigin::NodeOutput { node, .. } = v.module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = v.module.nodes.get(node)?.kind else {
        return None;
    };
    match v.module.const_val(cid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

fn find_base_case_margin(
    v: BceView<'_>,
    parent_facts: &RegionBceFacts,
    init_c: ValueId,
    init_const: Option<i64>,
    arr: ValueId,
) -> Option<i64> {
    let mut best = parent_facts.upper_lt_len.get(&(init_c, arr)).copied();
    if let Some(c0) = init_const {
        for (&(k_vid, k_arr), &g_m) in &parent_facts.upper_lt_len {
            if k_arr == arr
                && let Some(cg) = const_i64_of(v, k_vid)
                && let Some(s) = cg.checked_sub(c0).and_then(|d| d.checked_add(g_m))
            {
                best = Some(best.map_or(s, |prev| prev.max(s)));
            }
        }
    }
    best
}

/// Maps `LoadParam` outputs and forwarded `Gamma`/`ElseHandle` region params to inputs.
pub(crate) fn build_param_aliases(m: &ZirModule) -> Vec<Option<ValueId>> {
    let mut aliases = vec![None; m.values.len()];
    let map_params = |al: &mut [Option<ValueId>], rid: RegionId, fwd: &[ValueId]| {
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
                for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                    map_params(&mut aliases, br, ins.get(1..).unwrap_or(&[]));
                }
            }
            NodeKind::ElseHandle { body, .. } => map_params(&mut aliases, body, ins),
            NodeKind::LoadParam { index } => {
                if let Some(&p) = m
                    .regions
                    .get(node.region)
                    .and_then(|r| r.params.get(index as usize))
                    && let Some(&o) = m.node_outputs(nid).and_then(|os| os.first())
                    && let Some(s) = aliases.get_mut(o.index())
                {
                    *s = Some(p);
                }
            }
            _ => {}
        }
    }
    aliases
}

#[cfg(test)]
#[path = "proof_opts_bce_tests.rs"]
mod tests;
