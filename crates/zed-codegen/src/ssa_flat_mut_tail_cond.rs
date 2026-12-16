//! Guard-predicate and loop-invariant parameter helpers for self-tail mutable
//! flat-vector BCE (`Wave O23`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::ssa_flat_mut_bce::const_int_of as const_i64;
use super::{is_const_false_val, resolve_root};
use crate::abi_map::ValRepr;
use crate::proof_opts::ModuleOptPlan;

const MAX_COND_DEPTH: u8 = 6;

pub(super) fn is_unboxed_i64(opt: &ModuleOptPlan, vid: ValueId) -> bool {
    opt.val_reprs.get(vid).copied() == Some(ValRepr::UnboxedI64)
}

pub(super) fn is_nonneg(zir: &ZirModule, vid: ValueId, nonneg: &FastHashSet<ValueId>) -> bool {
    nonneg.contains(&vid) || const_i64(zir, vid).is_some_and(|c| c >= 0)
}

pub(super) fn alias_reg_params(
    zir: &ZirModule,
    rid: RegionId,
    skip: usize,
    nins: &[ValueId],
    aliases: &mut FastHashMap<ValueId, ValueId>,
) {
    if let Some(reg) = zir.regions.get(rid) {
        for (&p, &iv) in reg.params.iter().skip(skip).zip(nins) {
            let r = resolve_root(aliases, iv);
            if r != p {
                aliases.insert(p, r);
            }
        }
    }
}

/// Collects `ValueId`s proven in `[0, bound_pv)` when `sel` evaluates to `want_true`.
#[expect(clippy::too_many_arguments, reason = "guard predicate extraction")]
pub(super) fn collect_lt_bound_from_cond(
    zir: &ZirModule,
    aliases: &FastHashMap<ValueId, ValueId>,
    nonneg: &FastHashSet<ValueId>,
    in_b: &FastHashSet<ValueId>,
    sel: ValueId,
    want_true: bool,
    bound_pv: ValueId,
    out: &mut Vec<(ValueId, i64)>,
    depth: u8,
) {
    if depth >= MAX_COND_DEPTH {
        return;
    }
    let root = resolve_root(aliases, sel);
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(root).map(|v| v.origin) else {
        return;
    };
    let ins = zir.node_inputs(node).unwrap_or(&[]);
    let mut push_if_lt = |cand: ValueId, hi: ValueId, strict_ok: bool| {
        if is_nonneg(zir, cand, nonneg) && (in_b.contains(&hi) || (strict_ok && hi == bound_pv)) {
            out.push((cand, 0));
            if let Some(ValueOrigin::NodeOutput { node: cn, .. }) =
                zir.values.get(cand).map(|v| v.origin)
                && zir.nodes.get(cn).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::Add))
                && let &[cl, cr] = zir.node_inputs(cn).unwrap_or(&[])
            {
                let base = resolve_root(aliases, cl);
                if is_nonneg(zir, base, nonneg)
                    && let Some(k) = const_i64(zir, cr).filter(|&k| k >= 1)
                {
                    out.push((base, k));
                }
            }
        }
    };
    match (zir.nodes.get(node).map(|n| n.kind), ins) {
        (
            Some(NodeKind::Prim(op @ (PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge))),
            &[a, b],
        ) => {
            let (ra, rb) = (resolve_root(aliases, a), resolve_root(aliases, b));
            match (op, want_true) {
                (PrimOp::Lt, true) | (PrimOp::Ge, false) => push_if_lt(ra, rb, true),
                (PrimOp::Gt, true) => push_if_lt(rb, ra, true),
                (PrimOp::Le, true) | (PrimOp::Gt, false) => push_if_lt(ra, rb, false),
                _ => push_if_lt(rb, ra, false),
            }
        }
        (Some(NodeKind::Prim(PrimOp::And)), &[a, b]) if want_true => {
            let d = depth + 1;
            collect_lt_bound_from_cond(zir, aliases, nonneg, in_b, a, true, bound_pv, out, d);
            collect_lt_bound_from_cond(zir, aliases, nonneg, in_b, b, true, bound_pv, out, d);
        }
        (Some(NodeKind::Gamma { branches }), ins) if want_true => {
            let brs = zir.gamma_branches(branches).unwrap_or(&[]);
            if brs.len() == 2
                && let Some(&cond) = ins.first()
                && zir
                    .regions
                    .get(brs[0])
                    .and_then(|r| r.results.first())
                    .is_some_and(|&rv| is_const_false_val(zir, rv))
            {
                collect_lt_bound_from_cond(
                    zir,
                    aliases,
                    nonneg,
                    in_b,
                    cond,
                    true,
                    bound_pv,
                    out,
                    depth + 1,
                );
            }
        }
        _ => {}
    }
}

pub(super) fn cond_proves_nonzero(
    zir: &ZirModule,
    aliases: &FastHashMap<ValueId, ValueId>,
    sel: ValueId,
    want_true: bool,
    idx_pv: ValueId,
) -> bool {
    let root = resolve_root(aliases, sel);
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(root).map(|v| v.origin) else {
        return false;
    };
    let ins = zir.node_inputs(node).unwrap_or(&[]);
    match (zir.nodes.get(node).map(|n| n.kind), ins) {
        (Some(NodeKind::Prim(PrimOp::Eq)), &[a, b]) if !want_true => {
            (resolve_root(aliases, a) == idx_pv && const_i64(zir, b) == Some(0))
                || (resolve_root(aliases, b) == idx_pv && const_i64(zir, a) == Some(0))
        }
        (Some(NodeKind::Prim(PrimOp::Ne)), &[a, b]) if want_true => {
            (resolve_root(aliases, a) == idx_pv && const_i64(zir, b) == Some(0))
                || (resolve_root(aliases, b) == idx_pv && const_i64(zir, a) == Some(0))
        }
        (Some(NodeKind::Prim(PrimOp::Gt)), &[a, b]) if want_true => {
            resolve_root(aliases, a) == idx_pv && const_i64(zir, b).is_some_and(|c| c >= 0)
        }
        (Some(NodeKind::Prim(PrimOp::Ge)), &[a, b]) if want_true => {
            resolve_root(aliases, a) == idx_pv && const_i64(zir, b).is_some_and(|c| c >= 1)
        }
        (Some(NodeKind::Prim(PrimOp::Le)), &[a, b]) if !want_true => {
            resolve_root(aliases, a) == idx_pv && const_i64(zir, b).is_some_and(|c| c >= 0)
        }
        _ => false,
    }
}

pub(super) fn find_invariant_i64_params(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    param_vids: &[ValueId],
    self_tails: &FastHashSet<NodeId>,
    body: RegionId,
) -> Vec<ValueId> {
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut stack = vec![body];
    let mut inv: Vec<bool> = param_vids.iter().map(|&p| is_unboxed_i64(opt, p)).collect();
    while let Some(r) = stack.pop() {
        let Some(reg) = zir.regions.get(r) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            let outs = zir.node_outputs(nid).unwrap_or(&[]);
            if self_tails.contains(&nid) {
                for (i, &pv) in param_vids.iter().enumerate() {
                    if inv[i] && ins.get(i).is_none_or(|&a| resolve_root(&aliases, a) != pv) {
                        inv[i] = false;
                    }
                }
                continue;
            }
            match node.kind {
                NodeKind::LoadParam { index } => {
                    if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), outs.first()) {
                        aliases.insert(ov, resolve_root(&aliases, pv));
                    }
                }
                NodeKind::Gamma { branches } => {
                    let fwd = ins.get(1..).unwrap_or(&[]);
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        alias_reg_params(zir, br, 0, fwd, &mut aliases);
                        stack.push(br);
                    }
                }
                NodeKind::ElseHandle {
                    body: eb,
                    arms,
                    default_arm,
                } => {
                    let hs = zir
                        .else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .map(|a| (a.handler, 1));
                    for (sr, sk) in std::iter::once((eb, 0))
                        .chain(hs)
                        .chain(default_arm.map(|d| (d, 1)))
                    {
                        alias_reg_params(zir, sr, sk, ins, &mut aliases);
                        stack.push(sr);
                    }
                }
                _ => {}
            }
        }
    }
    param_vids
        .iter()
        .enumerate()
        .filter_map(|(i, &p)| inv[i].then_some(p))
        .collect()
}
