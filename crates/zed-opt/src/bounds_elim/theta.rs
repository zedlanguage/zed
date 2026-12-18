//! `Theta` induction-variable bounds proof and length-preservation helpers
//! for [`crate::bounds_elim`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId};

use super::analyze::{BoundsCtx, RegionFacts, max_insert_i64};

impl BoundsCtx<'_> {
    pub(super) fn propagate_theta(
        &mut self,
        prid: RegionId,
        body: RegionId,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let Some(reg) = self.module.regions.get(body) else {
            return;
        };
        let (params, results) = (reg.params.clone(), reg.results.clone());
        let Some(&pred) = results.first() else {
            return;
        };
        let nexts = results.get(1..).unwrap_or(&[]);
        let empty_env = FastHashMap::default();
        for (slot, ((&p, &iv), &nv)) in params.iter().zip(ins).zip(nexts).enumerate() {
            if nv == p {
                self.set_alias(p, iv);
                if let Some(&o) = outs.get(slot) {
                    self.set_alias(o, iv);
                    self.set_len_alias(o, iv);
                }
            } else if self.preserves_len(nv, p, &empty_env, 0) {
                self.set_len_alias(p, iv);
                if let Some(&o) = outs.get(slot) {
                    self.set_len_alias(o, iv);
                }
            }
        }
        for &nid in &reg.nodes {
            if let Some(NodeKind::LoadParam { index }) = self.module.nodes.get(nid).map(|n| n.kind)
                && let (Some(&o), Some(&p)) = (
                    self.module.node_outputs(nid).and_then(|os| os.first()),
                    params.get(index as usize),
                )
            {
                self.set_alias(o, p);
            }
        }
        let pf = self.region_facts.get(&prid).cloned().unwrap_or_default();
        let mut bf = pf.clone();
        let mut cf = RegionFacts::default();
        let has_pred = self.is_pure_bool(pred);
        if has_pred {
            self.extract_guard(pred, false, &mut cf, 0);
        }
        for ((&p, &iv), &nv) in params.iter().zip(ins).zip(nexts) {
            if nv != p {
                self.induct_theta_slot(p, iv, nv, has_pred, &pf, &cf, &mut bf);
            }
        }
        self.region_facts.insert(body, bf);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Theta induction combines slot triple, parent facts, continuation facts, and body facts"
    )]
    fn induct_theta_slot(
        &self,
        p: ValueId,
        iv: ValueId,
        nv: ValueId,
        has_pred: bool,
        pf: &RegionFacts,
        cf: &RegionFacts,
        bf: &mut RegionFacts,
    ) {
        let ic_v = self.resolve(iv);
        let empty_env = FastHashMap::default();
        if let Some(lo) = self.lower_of(pf, ic_v).filter(|&l| l >= 0)
            && self.is_mono_ge(nv, p, &empty_env, 0)
        {
            bf.record_lower(p, lo);
        }
        self.induct_array_state_slots(p, ic_v, nv, pf, bf);
        if !has_pred {
            return;
        }
        let (nb, no) = self.decompose_affine(nv, 0);
        let ic = self.const_i64(ic_v);
        induct_upper_map(
            &cf.upper_lt_len,
            &pf.upper_lt_len,
            &pf.const_lt_len,
            (p, ic_v, ic, nv, nb, no),
            |tgt| self.min_len_of(tgt),
            &mut bf.upper_lt_len,
        );
        induct_upper_map(
            &cf.upper_lt_sym,
            &pf.upper_lt_sym,
            &pf.const_lt_sym,
            (p, ic_v, ic, nv, nb, no),
            |_| None,
            &mut bf.upper_lt_sym,
        );
    }

    fn is_mono_ge(
        &self,
        v: ValueId,
        p: ValueId,
        env: &FastHashMap<ValueId, ValueId>,
        depth: usize,
    ) -> bool {
        if depth >= 6 {
            return false;
        }
        let r = self.resolve_with_env(v, env);
        if r == p {
            return true;
        }
        let (base, off) = self.decompose_affine(r, 0);
        if self.resolve_with_env(base, env) == p && off >= 0 {
            return true;
        }
        let Some((nid, out_idx)) = self.origin(r) else {
            return false;
        };
        match self.module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(op @ (PrimOp::Add | PrimOp::Sub))) => {
                let [a, b] = self.module.node_inputs(nid).unwrap_or(&[]) else {
                    return false;
                };
                if let Some(k) = self.const_i64(self.resolve_with_env(*b, env)) {
                    let delta = if op == PrimOp::Add {
                        Some(k)
                    } else {
                        k.checked_neg()
                    };
                    if delta.is_some_and(|d| d >= 0) {
                        return self.is_mono_ge(*a, p, env, depth + 1);
                    }
                }
                if op == PrimOp::Add
                    && self
                        .const_i64(self.resolve_with_env(*a, env))
                        .is_some_and(|k| k >= 0)
                {
                    return self.is_mono_ge(*b, p, env, depth + 1);
                }
                false
            }
            Some(NodeKind::Gamma { branches }) => {
                let bids = self.module.gamma_branches(branches).unwrap_or(&[]);
                let fwd = self
                    .module
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(1..))
                    .unwrap_or(&[]);
                !bids.is_empty()
                    && bids.iter().all(|&br| {
                        let Some(reg) = self.module.regions.get(br) else {
                            return false;
                        };
                        let Some(&rv) = reg.results.get(out_idx as usize) else {
                            return false;
                        };
                        let child_env = self.build_region_env(reg, 0, fwd, env);
                        self.is_mono_ge(rv, p, &child_env, depth + 1)
                    })
            }
            _ => false,
        }
    }

    fn induct_array_state_slots(
        &self,
        p: ValueId,
        ic_v: ValueId,
        nv: ValueId,
        pf: &RegionFacts,
        bf: &mut RegionFacts,
    ) {
        let Some((nid, _)) = self.origin(ic_v) else {
            return;
        };
        if self.module.nodes.get(nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::ArrayMake)) {
            return;
        }
        let empty_env = FastHashMap::default();
        let elems = self.module.node_inputs(nid).unwrap_or(&[]);
        for (slot, &elem) in elems.iter().enumerate() {
            let Ok(k) = i64::try_from(slot) else {
                continue;
            };
            if let Some(lo) = self.lower_of(pf, elem).filter(|&l| l >= 0)
                && self.is_array_slot_mono_ge(nv, p, k, &empty_env, 0)
            {
                bf.array_slot_lower_ge.insert((p, k), lo);
            }
        }
    }

    fn is_array_slot_mono_ge(
        &self,
        v: ValueId,
        p: ValueId,
        slot: i64,
        env: &FastHashMap<ValueId, ValueId>,
        depth: usize,
    ) -> bool {
        if depth >= 8 {
            return false;
        }
        let r = self.resolve_with_env(v, env);
        if r == p {
            return true;
        }
        let Some((nid, out_idx)) = self.origin(r) else {
            return false;
        };
        match self.module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::ArraySet)) => {
                let [base, idx, val] = self.module.node_inputs(nid).unwrap_or(&[]) else {
                    return false;
                };
                match self.const_i64(self.resolve_with_env(*idx, env)) {
                    Some(k) if k != slot => {
                        self.is_array_slot_mono_ge(*base, p, slot, env, depth + 1)
                    }
                    Some(_) => self.is_slot_val_mono_ge(*val, p, slot, env, 0),
                    None => false,
                }
            }
            Some(NodeKind::Gamma { branches }) => {
                let bids = self.module.gamma_branches(branches).unwrap_or(&[]);
                let fwd = self
                    .module
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(1..))
                    .unwrap_or(&[]);
                !bids.is_empty()
                    && bids.iter().all(|&br| {
                        let Some(reg) = self.module.regions.get(br) else {
                            return false;
                        };
                        let Some(&rv) = reg.results.get(out_idx as usize) else {
                            return false;
                        };
                        let child_env = self.build_region_env(reg, 0, fwd, env);
                        self.is_array_slot_mono_ge(rv, p, slot, &child_env, depth + 1)
                    })
            }
            _ => false,
        }
    }

    fn is_slot_val_mono_ge(
        &self,
        v: ValueId,
        p: ValueId,
        slot: i64,
        env: &FastHashMap<ValueId, ValueId>,
        depth: usize,
    ) -> bool {
        if depth >= 6 {
            return false;
        }
        let r = self.resolve_with_env(v, env);
        let Some((nid, _)) = self.origin(r) else {
            return false;
        };
        match self.module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::ArrayGet)) => {
                let [arr, idx] = self.module.node_inputs(nid).unwrap_or(&[]) else {
                    return false;
                };
                self.resolve_with_env(*arr, env) == p
                    && self.const_i64(self.resolve_with_env(*idx, env)) == Some(slot)
            }
            Some(NodeKind::Prim(op @ (PrimOp::Add | PrimOp::Sub))) => {
                let [a, b] = self.module.node_inputs(nid).unwrap_or(&[]) else {
                    return false;
                };
                if let Some(k) = self.const_i64(self.resolve_with_env(*b, env)) {
                    let delta = if op == PrimOp::Add {
                        Some(k)
                    } else {
                        k.checked_neg()
                    };
                    if delta.is_some_and(|d| d >= 0) {
                        return self.is_slot_val_mono_ge(*a, p, slot, env, depth + 1);
                    }
                }
                if op == PrimOp::Add
                    && self
                        .const_i64(self.resolve_with_env(*a, env))
                        .is_some_and(|k| k >= 0)
                {
                    return self.is_slot_val_mono_ge(*b, p, slot, env, depth + 1);
                }
                false
            }
            _ => false,
        }
    }

    fn build_region_env(
        &self,
        reg: &zed_zir::Region,
        skip: usize,
        fwd: &[ValueId],
        parent_env: &FastHashMap<ValueId, ValueId>,
    ) -> FastHashMap<ValueId, ValueId> {
        let mut child_env = parent_env.clone();
        for (&pv, &inp) in reg.params.iter().skip(skip).zip(fwd) {
            child_env.insert(pv, self.resolve_with_env(inp, parent_env));
        }
        for &nid in &reg.nodes {
            if let Some(NodeKind::LoadParam { index }) = self.module.nodes.get(nid).map(|n| n.kind)
                && let (Some(&out), Some(&pv)) = (
                    self.module.node_outputs(nid).and_then(|os| os.first()),
                    reg.params.get(index as usize),
                )
            {
                let target = child_env.get(&pv).copied().unwrap_or(pv);
                child_env.insert(out, target);
            }
        }
        child_env
    }

    fn resolve_with_env(&self, mut v: ValueId, env: &FastHashMap<ValueId, ValueId>) -> ValueId {
        for _ in 0..16 {
            let r = self.resolve(v);
            if let Some(&mapped) = env.get(&r)
                && mapped != r
            {
                v = mapped;
                continue;
            }
            return r;
        }
        self.resolve(v)
    }

    fn preserves_len(
        &self,
        v: ValueId,
        p: ValueId,
        env: &FastHashMap<ValueId, ValueId>,
        depth: usize,
    ) -> bool {
        if depth >= 12 {
            return false;
        }
        let r = self.resolve_with_env(v, env);
        if r == p {
            return true;
        }
        let Some((nid, out_idx)) = self.origin(r) else {
            return false;
        };
        match self.module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::ArraySet)) => self
                .module
                .node_inputs(nid)
                .and_then(|ins| ins.first().copied())
                .is_some_and(|a| self.preserves_len(a, p, env, depth + 1)),
            Some(NodeKind::Gamma { branches }) => {
                let bids = self.module.gamma_branches(branches).unwrap_or(&[]);
                let fwd = self
                    .module
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(1..))
                    .unwrap_or(&[]);
                !bids.is_empty()
                    && bids.iter().all(|&br| {
                        self.region_result_preserves_len(br, 0, fwd, out_idx, p, env, depth)
                    })
            }
            Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) => self.else_preserves_len(nid, body, arms, default_arm, out_idx, p, env, depth),
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "region result length-preservation maps branch/handler params into parent env"
    )]
    fn region_result_preserves_len(
        &self,
        rid: RegionId,
        skip: usize,
        fwd: &[ValueId],
        out_idx: u32,
        p: ValueId,
        parent_env: &FastHashMap<ValueId, ValueId>,
        depth: usize,
    ) -> bool {
        let Some(reg) = self.module.regions.get(rid) else {
            return false;
        };
        let Some(&rv) = reg.results.get(out_idx as usize) else {
            return false;
        };
        let child_env = self.build_region_env(reg, skip, fwd, parent_env);
        self.preserves_len(rv, p, &child_env, depth + 1)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "ElseHandle length-preservation checks body, all arms, and optional default arm"
    )]
    fn else_preserves_len(
        &self,
        eh_nid: NodeId,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        out_idx: u32,
        p: ValueId,
        env: &FastHashMap<ValueId, ValueId>,
        depth: usize,
    ) -> bool {
        let ins = self.module.node_inputs(eh_nid).unwrap_or(&[]);
        let mut regs = vec![(body, 0usize)];
        for arm in self.module.else_arms(arms).unwrap_or(&[]) {
            regs.push((arm.handler, 1usize));
        }
        if let Some(d) = default_arm {
            regs.push((d, 1usize));
        }
        regs.into_iter().all(|(rid, skip)| {
            self.region_result_preserves_len(rid, skip, ins, out_idx, p, env, depth)
        })
    }
}

fn induct_upper_map(
    cf_map: &FastHashMap<(ValueId, ValueId), i64>,
    pf_map: &FastHashMap<(ValueId, ValueId), i64>,
    pf_const: &FastHashMap<ValueId, i64>,
    (p, ic_v, ic, nv, nb, no): (ValueId, ValueId, Option<i64>, ValueId, ValueId, i64),
    min_len_fn: impl Fn(ValueId) -> Option<i128>,
    bf_map: &mut FastHashMap<(ValueId, ValueId), i64>,
) {
    for (&(u, tgt), &mc) in cf_map {
        let cont_m = if u == nv {
            Some(mc)
        } else if nb == p && u == p {
            mc.checked_sub(no)
        } else {
            None
        };
        let Some(cm) = cont_m else {
            continue;
        };
        let init_m = pf_map
            .get(&(ic_v, tgt))
            .copied()
            .or_else(|| ic.and_then(|k| pf_const.get(&tgt).and_then(|&c| c.checked_sub(k))))
            .or_else(|| {
                let k = ic?;
                let ml = min_len_fn(tgt)?;
                let lim = i64::try_from(ml.checked_sub(1)?).ok()?;
                lim.checked_sub(k)
            });
        if let Some(im) = init_m {
            max_insert_i64(bf_map, (p, tgt), cm.min(im));
        }
    }
}
