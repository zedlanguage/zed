//! Order-independent `Gamma`/`Theta`/affine lower-bound helpers for `proof_opts_bce_loop`.

#![forbid(unsafe_code)]

use zed_zir::{NodeKind, PrimOp, Region, ValueId, ValueOrigin};

use super::super::{BceContext, BceView, RegionBceFacts, const_i64_of};
use super::bin_prim;

impl BceContext {
    pub(super) fn lower_of_rec(
        &self,
        v: BceView<'_>,
        f: &RegionBceFacts,
        vid: ValueId,
        mul: bool,
        depth: usize,
    ) -> Option<i128> {
        let c = self.resolve(vid);
        let mut lo = v.kb(c).map(|(l, _)| l);
        if let Some(k) = const_i64_of(v, c) {
            let k128 = i128::from(k);
            lo = Some(lo.map_or(k128, |p| p.max(k128)));
        }
        if let Some(&g) = f.lower_ge.get(&c) {
            lo = Some(lo.map_or(g, |p| p.max(g)));
        }
        if lo.is_none() && depth < 6 {
            lo = self.lower_from_origin(v, f, c, mul, depth);
        }
        lo
    }

    fn lower_from_origin(
        &self,
        v: BceView<'_>,
        f: &RegionBceFacts,
        c: ValueId,
        mul: bool,
        d: usize,
    ) -> Option<i128> {
        let (ab, ao) = self.decompose_affine(v, c, 0);
        if ab != c
            && let Some(blo) = self.lower_of_rec(v, f, ab, false, d + 1)
        {
            return blo.checked_add(i128::from(ao));
        }
        if mul
            && let Some((PrimOp::Mul, a, b)) = bin_prim(self, v.module, c)
            && self
                .lower_of_rec(v, f, a, false, d + 1)
                .is_some_and(|l| l >= 0)
            && self
                .lower_of_rec(v, f, b, false, d + 1)
                .is_some_and(|l| l >= 0)
        {
            return Some(0);
        }
        let (node, idx) = v.origin(c)?;
        let ins = v.module.node_inputs(node)?;
        match v.kind(node)? {
            NodeKind::Gamma { branches } => {
                let (bs, fwd) = (v.module.gamma_branches(branches)?, ins.get(1..)?);
                let mut acc: Option<i128> = None;
                for &br in bs {
                    let rg = v.module.regions.get(br)?;
                    let rv = resolve_gamma_val(v, rg, fwd, *rg.results.get(idx as usize)?);
                    let blo = self.lower_of_rec(v, f, rv, false, d + 1)?;
                    acc = Some(acc.map_or(blo, |a| a.min(blo)));
                }
                acc
            }
            NodeKind::Theta { body } => {
                let rg = v.module.regions.get(body)?;
                let p = *rg.params.get(idx as usize)?;
                let iv = *ins.get(idx as usize)?;
                let nv = *rg.results.get(idx as usize + 1)?;
                let ilo = self.lower_of_rec(v, f, iv, false, d + 1)?;
                self.is_mono_ge(v, nv, p, 0).then_some(ilo)
            }
            _ => None,
        }
    }
}

pub(super) fn is_param_or_load(v: BceView<'_>, b: ValueId, p: ValueId) -> bool {
    is_param_or_load_mod(v.module, b, p)
}

pub(super) fn is_param_or_load_mod(m: &zed_zir::ZirModule, b: ValueId, p: ValueId) -> bool {
    if b == p {
        return true;
    }
    let Some(ValueOrigin::RegionParam { region, index }) = m.values.get(p).map(|x| x.origin) else {
        return false;
    };
    let Some(ValueOrigin::NodeOutput { node, .. }) = m.values.get(b).map(|x| x.origin) else {
        return false;
    };
    m.nodes.get(node).is_some_and(|n| {
        n.kind == NodeKind::LoadParam { index }
            && m.regions
                .get(region)
                .is_some_and(|r| r.nodes.contains(&node))
    })
}

fn resolve_gamma_val(v: BceView<'_>, rg: &Region, fwd: &[ValueId], rv: ValueId) -> ValueId {
    resolve_param_slice(v, &rg.params, fwd, rv)
}

fn resolve_param_slice(
    v: BceView<'_>,
    params: &[ValueId],
    fwd: &[ValueId],
    rv: ValueId,
) -> ValueId {
    params
        .iter()
        .position(|&p| is_param_or_load(v, rv, p))
        .and_then(|pos| fwd.get(pos).copied())
        .unwrap_or(rv)
}

impl BceContext {
    pub(in crate::proof_opts_bce) fn else_preserves_len(
        &self,
        m: &zed_zir::ZirModule,
        node: zed_zir::NodeId,
        index: u32,
        p: ValueId,
        d: usize,
    ) -> bool {
        let Some(NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        }) = m.nodes.get(node).map(|n| n.kind)
        else {
            return false;
        };
        let ins = m.node_inputs(node).unwrap_or(&[]);
        let check_reg = |rid: zed_zir::RegionId, skip: usize| {
            let Some(rg) = m.regions.get(rid) else {
                return false;
            };
            let Some(&rv) = rg.results.get(index as usize) else {
                return false;
            };
            let mapped = rg
                .params
                .get(skip..)
                .unwrap_or(&[])
                .iter()
                .position(|&bp| bp == rv || is_param_or_load_mod(m, rv, bp))
                .and_then(|pos| ins.get(pos).copied())
                .unwrap_or(rv);
            self.preserves_len(m, mapped, p, d + 1)
        };
        check_reg(body, 0)
            && m.else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .all(|a| check_reg(a.handler, 1))
            && default_arm.is_none_or(|dr| check_reg(dr, 1))
    }

    pub(in crate::proof_opts_bce) fn propagate_else_len_aliases(
        &mut self,
        v: BceView<'_>,
        body: zed_zir::RegionId,
        arms: zed_zir::IdSpan,
        default_arm: Option<zed_zir::RegionId>,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let Some(brg) = v.module.regions.get(body) else {
            return;
        };
        for (idx, &o) in outs.iter().enumerate() {
            let Some(&brv) = brg.results.get(idx) else {
                continue;
            };
            let Some(base) = self.region_val_len_base(v, &brg.params, ins, brv, 0) else {
                continue;
            };
            let arms_ok = v
                .module
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .all(|a| self.handler_preserves_base(v, a.handler, ins, idx, base));
            let def_ok =
                default_arm.is_none_or(|d| self.handler_preserves_base(v, d, ins, idx, base));
            if arms_ok && def_ok && base != o {
                self.len_aliases.insert(o, base);
            }
        }
    }

    pub(in crate::proof_opts_bce) fn propagate_gamma_len_aliases(
        &mut self,
        v: BceView<'_>,
        branches: zed_zir::IdSpan,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let (Some(bs), Some(fwd)) = (v.module.gamma_branches(branches), ins.get(1..)) else {
            return;
        };
        if bs.is_empty() {
            return;
        }
        for (idx, &o) in outs.iter().enumerate() {
            let mut common: Option<ValueId> = None;
            let mut ok = true;
            for &br in bs {
                let Some(rg) = v.module.regions.get(br) else {
                    ok = false;
                    break;
                };
                let Some(&rv) = rg.results.get(idx) else {
                    ok = false;
                    break;
                };
                let Some(base) = self.region_val_len_base(v, &rg.params, fwd, rv, 0) else {
                    ok = false;
                    break;
                };
                match common {
                    None => common = Some(base),
                    Some(prev) if prev == base => {}
                    Some(_) => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok
                && let Some(base) = common
                && base != o
            {
                self.len_aliases.insert(o, base);
            }
        }
    }

    fn handler_preserves_base(
        &self,
        v: BceView<'_>,
        rid: zed_zir::RegionId,
        ins: &[ValueId],
        idx: usize,
        base: ValueId,
    ) -> bool {
        let Some(rg) = v.module.regions.get(rid) else {
            return false;
        };
        let Some(&rv) = rg.results.get(idx) else {
            return false;
        };
        let params = rg.params.get(1..).unwrap_or(&[]);
        self.region_val_len_base(v, params, ins, rv, 0) == Some(base)
    }

    fn region_val_len_base(
        &self,
        v: BceView<'_>,
        params: &[ValueId],
        fwd: &[ValueId],
        val: ValueId,
        depth: usize,
    ) -> Option<ValueId> {
        if depth >= 16 {
            return None;
        }
        let mapped = resolve_param_slice(v, params, fwd, val);
        if mapped != val {
            return Some(self.resolve_len(mapped));
        }
        let c = self.resolve(val);
        if let Some((node, idx)) = v.origin(c) {
            match v.kind(node) {
                Some(NodeKind::Prim(PrimOp::ArraySet)) => {
                    let a = *v.module.node_inputs(node)?.first()?;
                    return self.region_val_len_base(v, params, fwd, a, depth + 1);
                }
                Some(NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                }) => {
                    let brg = v.module.regions.get(body)?;
                    let brv = *brg.results.get(idx as usize)?;
                    let eins = v.module.node_inputs(node)?;
                    let b_in = resolve_param_slice(v, &brg.params, eins, brv);
                    let base = self.region_val_len_base(v, params, fwd, b_in, depth + 1)?;
                    let check_h = |hrid| {
                        let hrg = v.module.regions.get(hrid)?;
                        let hrv = *hrg.results.get(idx as usize)?;
                        let h_in =
                            resolve_param_slice(v, hrg.params.get(1..).unwrap_or(&[]), eins, hrv);
                        Some(self.region_val_len_base(v, params, fwd, h_in, depth + 1)? == base)
                    };
                    let arms_ok = v
                        .module
                        .else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .all(|a| check_h(a.handler) == Some(true));
                    let def_ok = default_arm.is_none_or(|d| check_h(d) == Some(true));
                    if arms_ok && def_ok {
                        return Some(base);
                    }
                    return None;
                }
                Some(NodeKind::Theta { body }) => {
                    let trg = v.module.regions.get(body)?;
                    let p = *trg.params.get(idx as usize)?;
                    let iv = *v.module.node_inputs(node)?.get(idx as usize)?;
                    let nv = *trg.results.get(idx as usize + 1)?;
                    if nv == p || self.preserves_len(v.module, nv, p, 0) {
                        return self.region_val_len_base(v, params, fwd, iv, depth + 1);
                    }
                }
                _ => {}
            }
        }
        Some(self.resolve_len(c))
    }
}
