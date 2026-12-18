//! Sound, fail-closed key/element injectivity analyzer for `Theta` Map & Set
//! builders (`Phase UMP-4`, Laws M2a, M2c, M3b).
//!
//! Proves strict key uniqueness ONLY for:
//! 1. Direct induction variable `i` (or `RangeGet(rng, i)`) with proven
//!    non-zero constant stride `stride != 0`.
//! 2. Strictly monotone affine function `scale * i + offset` with `scale != 0`
//!    and `iv_stride != 0`.
//! 3. Product/tuple key `TupleMake(..., scale * i + offset, ...)` carrying a
//!    provably injective affine component.
//!
//! Fails closed (`KeyInjectivityProof::NotProven`) on `i % c`, `i / c`,
//! array loads, calls, bitwise ops, non-constant strides, or multi-insert
//! iterations.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::inline_small_clone::push_child_regions;

use super::clone::{collect_subtree_regions, const_i64_of};
use super::role_scan::value_in_keypaths;

/// Maximum AST/region nesting depth when checking induction steps and affine keys.
const MAX_EXPR_DEPTH: usize = 8;

/// Proven key/element injectivity witness for a `Theta` Map or Set builder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum KeyInjectivityProof {
    /// Key is directly `iv` (or `RangeGet(rng, iv)`) stepping by `stride != 0`.
    DirectIv {
        /// Zero-based `Theta` parameter slot of the induction variable.
        iv_slot: usize,
        /// Proven non-zero constant step per iteration.
        stride: i64,
    },
    /// Key is `scale * iv + offset` with `scale != 0` and `iv_stride != 0`.
    AffineIv {
        /// Zero-based `Theta` parameter slot of the induction variable.
        iv_slot: usize,
        /// Proven non-zero constant step of `iv` per iteration.
        iv_stride: i64,
        /// Non-zero multiplicative slope.
        scale: i64,
        /// Additive constant offset.
        offset: i64,
    },
    /// Key is a `TupleMake` whose `tuple_index` component is `scale * iv + offset`.
    TupleIv {
        /// Zero-based `Theta` parameter slot of the induction variable.
        iv_slot: usize,
        /// Proven non-zero constant step of `iv` per iteration.
        iv_stride: i64,
        /// Zero-based tuple component carrying the injective affine key.
        tuple_index: u32,
        /// Non-zero multiplicative slope.
        scale: i64,
        /// Additive constant offset.
        offset: i64,
    },
    /// Injectivity could not be proven (fail-closed).
    NotProven,
}

impl KeyInjectivityProof {
    /// Returns `true` if strict key/element uniqueness was soundly proven.
    pub(super) const fn is_proven(self) -> bool {
        !matches!(self, Self::NotProven)
    }
}

/// Attempts to prove that every key in `keys` inserted inside `theta_body`
/// takes a strictly distinct value across all loop iterations.
///
/// Requires `max_inserts_per_iter == 1` (at most one insert executes per
/// iteration) so two inserts within the same iteration cannot collide.
pub(super) fn prove_theta_keys_injective(
    module: &ZirModule,
    theta_body: RegionId,
    keys: &[ValueId],
    max_inserts_per_iter: usize,
) -> KeyInjectivityProof {
    if keys.is_empty() || max_inserts_per_iter != 1 {
        return KeyInjectivityProof::NotProven;
    }
    let Some(breg) = module.regions.get(theta_body) else {
        return KeyInjectivityProof::NotProven;
    };
    for (iv_slot, &iv_param) in breg.params.iter().enumerate() {
        let Some(&iv_next) = breg.results.get(1 + iv_slot) else {
            continue;
        };
        let Some(iv_stride) = extract_const_stride(module, iv_param, iv_next, 0) else {
            continue;
        };
        if iv_stride == 0 {
            continue;
        }
        if let Some((scale, offset)) = common_affine_for_all(module, keys, iv_param)
            && scale != 0
        {
            return if scale == 1 && offset == 0 {
                KeyInjectivityProof::DirectIv {
                    iv_slot,
                    stride: iv_stride,
                }
            } else {
                KeyInjectivityProof::AffineIv {
                    iv_slot,
                    iv_stride,
                    scale,
                    offset,
                }
            };
        }
        if let Some((tuple_index, scale, offset)) =
            common_tuple_affine_for_all(module, keys, iv_param)
            && scale != 0
        {
            return KeyInjectivityProof::TupleIv {
                iv_slot,
                iv_stride,
                tuple_index,
                scale,
                offset,
            };
        }
    }
    KeyInjectivityProof::NotProven
}

fn extract_const_stride(
    module: &ZirModule,
    iv_param: ValueId,
    iv_next: ValueId,
    depth: usize,
) -> Option<i64> {
    if depth >= MAX_EXPR_DEPTH {
        return None;
    }
    let ValueOrigin::NodeOutput { node, index } =
        module.values.as_slice()[iv_next.0 as usize].origin
    else {
        return None;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match module.nodes.as_slice()[node.0 as usize].kind {
        NodeKind::Prim(PrimOp::Add) if index == 0 && ins.len() == 2 => {
            if ins[0] == iv_param {
                const_i64_of(module, ins[1])
            } else if ins[1] == iv_param {
                const_i64_of(module, ins[0])
            } else {
                None
            }
        }
        NodeKind::Prim(PrimOp::Sub) if index == 0 && ins.len() == 2 => (ins[0] == iv_param)
            .then(|| const_i64_of(module, ins[1]).and_then(i64::checked_neg))
            .flatten(),
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            if brs.is_empty() {
                return None;
            }
            let fwd_iv = ins
                .get(1..)
                .and_then(|f| f.iter().position(|&v| v == iv_param));
            let mut common: Option<i64> = None;
            for &br in brs {
                let r = &module.regions.as_slice()[br.0 as usize];
                let sub_iv = fwd_iv
                    .and_then(|fi| r.params.get(fi).copied())
                    .unwrap_or(iv_param);
                let rv = r.results[index as usize];
                let st = extract_const_stride(module, sub_iv, rv, depth + 1)?;
                if let Some(prev) = common {
                    if prev != st {
                        return None;
                    }
                } else {
                    common = Some(st);
                }
            }
            common
        }
        _ => None,
    }
}

fn common_affine_for_all(
    module: &ZirModule,
    keys: &[ValueId],
    iv_param: ValueId,
) -> Option<(i64, i64)> {
    let first = eval_affine_of_iv(module, keys[0], iv_param, 0)?;
    for &k in &keys[1..] {
        if eval_affine_of_iv(module, k, iv_param, 0)? != first {
            return None;
        }
    }
    Some(first)
}

fn common_tuple_affine_for_all(
    module: &ZirModule,
    keys: &[ValueId],
    iv_param: ValueId,
) -> Option<(u32, i64, i64)> {
    let first_ins = tuple_make_inputs(module, keys[0])?;
    for (ti, &comp0) in first_ins.iter().enumerate() {
        let Some((scale, offset)) = eval_affine_of_iv(module, comp0, iv_param, 0) else {
            continue;
        };
        if scale == 0 {
            continue;
        }
        let all_match = keys[1..].iter().all(|&k| {
            tuple_make_inputs(module, k)
                .and_then(|ins| ins.get(ti).copied())
                .is_some_and(|c| eval_affine_of_iv(module, c, iv_param, 0) == Some((scale, offset)))
        });
        if all_match {
            return Some((ti as u32, scale, offset));
        }
    }
    None
}

fn tuple_make_inputs(module: &ZirModule, vid: ValueId) -> Option<&[ValueId]> {
    let ValueOrigin::NodeOutput { node, index: 0 } =
        module.values.as_slice()[vid.0 as usize].origin
    else {
        return None;
    };
    (module.nodes.as_slice()[node.0 as usize].kind == NodeKind::Prim(PrimOp::TupleMake))
        .then(|| module.node_inputs(node))
        .flatten()
}

pub(super) fn eval_affine_of_iv(
    module: &ZirModule,
    vid: ValueId,
    iv_param: ValueId,
    depth: usize,
) -> Option<(i64, i64)> {
    if depth >= MAX_EXPR_DEPTH {
        return None;
    }
    if vid == iv_param {
        return Some((1, 0));
    }
    if let Some(c) = const_i64_of(module, vid) {
        return Some((0, c));
    }
    let ValueOrigin::NodeOutput { node, index: 0 } =
        module.values.as_slice()[vid.0 as usize].origin
    else {
        return None;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match module.nodes.as_slice()[node.0 as usize].kind {
        NodeKind::Prim(PrimOp::RangeGet) if ins.len() == 2 && ins[1] == iv_param => Some((1, 0)),
        NodeKind::Prim(PrimOp::Add) if ins.len() == 2 => {
            let (a1, b1) = eval_affine_of_iv(module, ins[0], iv_param, depth + 1)?;
            let (a2, b2) = eval_affine_of_iv(module, ins[1], iv_param, depth + 1)?;
            a1.checked_add(a2).zip(b1.checked_add(b2))
        }
        NodeKind::Prim(PrimOp::Sub) if ins.len() == 2 => {
            let (a1, b1) = eval_affine_of_iv(module, ins[0], iv_param, depth + 1)?;
            let (a2, b2) = eval_affine_of_iv(module, ins[1], iv_param, depth + 1)?;
            a1.checked_sub(a2).zip(b1.checked_sub(b2))
        }
        NodeKind::Prim(PrimOp::Mul) if ins.len() == 2 => {
            let (a1, b1) = eval_affine_of_iv(module, ins[0], iv_param, depth + 1)?;
            let (a2, b2) = eval_affine_of_iv(module, ins[1], iv_param, depth + 1)?;
            if a1 == 0 {
                b1.checked_mul(a2).zip(b1.checked_mul(b2))
            } else if a2 == 0 {
                a1.checked_mul(b2).zip(b1.checked_mul(b2))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Returns `true` when `mid` escapes `rid` (returned, used in keypaths, or
/// referenced from another region other than a direct `ElseHandle` body).
pub(super) fn mid_escapes_region(
    module: &ZirModule,
    all_regions: &[RegionId],
    rid: RegionId,
    mid: ValueId,
) -> bool {
    if value_in_keypaths(module, mid)
        || module
            .regions
            .get(rid)
            .is_none_or(|r| r.results.contains(&mid))
    {
        return true;
    }
    let sub_regs: FastHashSet<RegionId> =
        collect_subtree_regions(module, rid).into_iter().collect();
    let lambda_regs = collect_lambda_subregions(module, &sub_regs);
    for &orid in all_regions {
        if orid == rid {
            continue;
        }
        let oreg = &module.regions.as_slice()[orid.0 as usize];
        if oreg.results.contains(&mid) {
            return true;
        }
        let in_safe_sub = sub_regs.contains(&orid) && !lambda_regs.contains(&orid);
        for &on in &oreg.nodes {
            let kind = module.nodes.as_slice()[on.0 as usize].kind;
            if matches!(kind, NodeKind::Return)
                || !module.node_inputs(on).unwrap_or(&[]).contains(&mid)
            {
                continue;
            }
            if !in_safe_sub || !is_safe_nested_coll_use(kind) {
                return true;
            }
        }
    }
    false
}

fn is_safe_nested_coll_use(kind: NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Theta { .. }
            | NodeKind::Gamma { .. }
            | NodeKind::Prim(
                PrimOp::ArrayGet
                    | PrimOp::ArrayLen
                    | PrimOp::MapGet
                    | PrimOp::MapValues
                    | PrimOp::MapKeys
                    | PrimOp::SeqOrderedValues
                    | PrimOp::MapContains
                    | PrimOp::SetContains
                    | PrimOp::MapLen
                    | PrimOp::SetLen
                    | PrimOp::ParFold
            )
    )
}

fn collect_lambda_subregions(
    module: &ZirModule,
    sub_regs: &FastHashSet<RegionId>,
) -> FastHashSet<RegionId> {
    let mut out = FastHashSet::default();
    for &rid in sub_regs {
        let reg = &module.regions.as_slice()[rid.0 as usize];
        for &nid in &reg.nodes {
            if let Some(NodeKind::Lambda { body, .. }) = module.nodes.get(nid).map(|n| n.kind) {
                out.extend(collect_subtree_regions(module, body));
            }
        }
    }
    out
}

/// Lists direct consumer nodes of `mid` inside `rid` (including `ElseHandle`,
/// `Gamma`, and `Theta` nodes whose descendant regions lexically capture `mid`).
pub(super) fn collect_direct_uses_in_region(
    module: &ZirModule,
    rid: RegionId,
    mid: ValueId,
) -> Option<Vec<NodeId>> {
    let reg = module.regions.get(rid)?;
    let mut out = Vec::new();
    for &nid in &reg.nodes {
        let kind = module.nodes.as_slice()[nid.0 as usize].kind;
        if matches!(kind, NodeKind::Return) {
            continue;
        }
        if node_subtree_uses_val(module, nid, mid) {
            out.push(nid);
        }
    }
    Some(out)
}

fn node_subtree_uses_val(module: &ZirModule, nid: NodeId, target: ValueId) -> bool {
    if module.node_inputs(nid).unwrap_or(&[]).contains(&target) {
        return true;
    }
    let node = &module.nodes.as_slice()[nid.0 as usize];
    let mut work = Vec::new();
    push_child_regions(module, node.kind, &mut work);
    while let Some(crid) = work.pop() {
        let creg = &module.regions.as_slice()[crid.0 as usize];
        if creg.results.contains(&target) {
            return true;
        }
        for &cn in &creg.nodes {
            let cnode = &module.nodes.as_slice()[cn.0 as usize];
            if !matches!(cnode.kind, NodeKind::Return)
                && module.node_inputs(cn).unwrap_or(&[]).contains(&target)
            {
                return true;
            }
            push_child_regions(module, cnode.kind, &mut work);
        }
    }
    false
}

/// Returns `true` when `val` is defined strictly before `before_node` in `rid`
/// (or is a region parameter / outer-region value).
pub(super) fn value_available_before(
    module: &ZirModule,
    rid: RegionId,
    val: ValueId,
    before_node: NodeId,
) -> bool {
    let Some(vdata) = module.values.get(val) else {
        return false;
    };
    if vdata.region != rid {
        return true;
    }
    match vdata.origin {
        ValueOrigin::RegionParam { .. } => true,
        ValueOrigin::NodeOutput { node, .. } => {
            let reg = &module.regions.as_slice()[rid.0 as usize];
            let p_val = reg.nodes.iter().position(|&n| n == node);
            let p_lim = reg.nodes.iter().position(|&n| n == before_node);
            matches!((p_val, p_lim), (Some(a), Some(b)) if a < b)
        }
    }
}
