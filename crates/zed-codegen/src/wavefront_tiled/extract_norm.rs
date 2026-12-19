//! LICM pass-through parameter normalization, zero-offset index canonicalization,
//! inner `j`-loop matching, and zero-origin recursive-to-DP `Gamma` splitting
//! for 2D wavefront extraction (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::loop_gen_body::{BodyBinOp, BodyInst, LoopBodyProgram, compute_loop_body_digest};

use super::super::extract::{const_int, is_var_minus_one, is_var_plus_one, prim_node};

/// Resolves a ZIR `ValueId` through LICM pass-through `Theta` parameter aliases.
pub(in crate::wavefront_tiled) fn resolve_alias(
    aliases: &FastHashMap<ValueId, ValueId>,
    mut v: ValueId,
) -> ValueId {
    for _ in 0..16 {
        match aliases.get(&v) {
            Some(&next) if next != v => v = next,
            _ => break,
        }
    }
    v
}

/// Evaluates a constant integer expression through aliases and small `Add`/`Sub`/`Mul`
/// trees (e.g. un-folded `lag * stride = 1 * 1` emitted by recursive-to-DP lowering).
pub(in crate::wavefront_tiled) fn eval_const_int(
    zir: &ZirModule,
    aliases: &FastHashMap<ValueId, ValueId>,
    vid: ValueId,
    depth: u8,
) -> Option<i64> {
    let v = resolve_alias(aliases, vid);
    if let Some(c) = const_int(zir, v) {
        return Some(c);
    }
    if depth == 0 {
        return None;
    }
    let (_, op, ins) = prim_node(zir, v)?;
    if ins.len() != 2 {
        return None;
    }
    let a = eval_const_int(zir, aliases, ins[0], depth - 1)?;
    let b = eval_const_int(zir, aliases, ins[1], depth - 1)?;
    match op {
        PrimOp::Add => a.checked_add(b),
        PrimOp::Sub => a.checked_sub(b),
        PrimOp::Mul => a.checked_mul(b),
        _ => None,
    }
}

/// Validates that trailing `Theta` parameters `start..ins.len()` are pure loop-invariant
/// pass-throughs (`results[k + 1] == params[k]`) and records `params[k] -> resolved(ins[k])`.
pub(in crate::wavefront_tiled) fn collect_passthrough_aliases(
    ins: &[ValueId],
    params: &[ValueId],
    results: &[ValueId],
    start: usize,
    aliases: &mut FastHashMap<ValueId, ValueId>,
) -> bool {
    if params.len() != ins.len() || results.len() != ins.len() + 1 {
        return false;
    }
    for k in start..ins.len() {
        if results[k + 1] != params[k] {
            return false;
        }
        let target = resolve_alias(aliases, ins[k]);
        aliases.insert(params[k], target);
    }
    true
}

/// Strips redundant `v - 0` / `v + 0` wrappers (emitted by zero-origin DP lowering) and aliases.
pub(in crate::wavefront_tiled) fn strip_sub_zero(
    zir: &ZirModule,
    aliases: &FastHashMap<ValueId, ValueId>,
    mut v: ValueId,
) -> ValueId {
    for _ in 0..8 {
        v = resolve_alias(aliases, v);
        let Some((_, op, ins)) = prim_node(zir, v) else {
            break;
        };
        if ins.len() != 2 {
            break;
        }
        let a = resolve_alias(aliases, ins[0]);
        let b = resolve_alias(aliases, ins[1]);
        match op {
            PrimOp::Sub if eval_const_int(zir, aliases, b, 4) == Some(0) => v = a,
            PrimOp::Add if eval_const_int(zir, aliases, b, 4) == Some(0) => v = a,
            PrimOp::Add if eval_const_int(zir, aliases, a, 4) == Some(0) => v = b,
            _ => break,
        }
    }
    resolve_alias(aliases, v)
}

/// Returns `true` iff `vid` normalizes to `target - 1` after alias, zero-offset,
/// and constant-expression folding.
pub(in crate::wavefront_tiled) fn is_var_minus_one_aliased(
    zir: &ZirModule,
    aliases: &FastHashMap<ValueId, ValueId>,
    vid: ValueId,
    target: ValueId,
) -> bool {
    let v = strip_sub_zero(zir, aliases, vid);
    if is_var_minus_one(zir, v, target) {
        return true;
    }
    let Some((_, op, ins)) = prim_node(zir, v) else {
        return false;
    };
    if ins.len() != 2 {
        return false;
    }
    let a = strip_sub_zero(zir, aliases, ins[0]);
    let b = strip_sub_zero(zir, aliases, ins[1]);
    match op {
        PrimOp::Sub => a == target && eval_const_int(zir, aliases, b, 4) == Some(1),
        PrimOp::Add => {
            (a == target && eval_const_int(zir, aliases, b, 4) == Some(-1))
                || (b == target && eval_const_int(zir, aliases, a, 4) == Some(-1))
        }
        _ => false,
    }
}

/// Unwraps the inner `Theta` from either a direct `Theta` output or a `Gamma(1 <= hi1)` guard,
/// recording any forwarded `Gamma` parameters into `aliases`.
pub(in crate::wavefront_tiled) fn unwrap_inner_theta_aliased(
    zir: &ZirModule,
    cur_after: ValueId,
    aliases: &mut FastHashMap<ValueId, ValueId>,
) -> Option<(NodeId, ValueId, ValueId, Option<ValueId>)> {
    let ValueOrigin::NodeOutput { node, index } = zir.values.get(cur_after)?.origin else {
        return None;
    };
    match (zir.nodes.get(node)?.kind, index) {
        (NodeKind::Gamma { branches }, 0) => {
            let (brs, gins) = (zir.gamma_branches(branches)?, zir.node_inputs(node)?);
            if brs.len() != 2 || gins.len() < 2 {
                return None;
            }
            let (_, PrimOp::Le, le_ins) = prim_node(zir, resolve_alias(aliases, gins[0]))? else {
                return None;
            };
            if le_ins.len() != 2 || eval_const_int(zir, aliases, le_ins[0], 4) != Some(1) {
                return None;
            }
            let (br_z, br_r) = (zir.regions.get(brs[0])?, zir.regions.get(brs[1])?);
            let fwd = gins.len() - 1;
            if br_z.params.len() != fwd
                || br_z.results.as_slice() != [br_z.params[0]]
                || br_r.params.len() != fwd
                || br_r.results.len() != 1
            {
                return None;
            }
            for k in 1..fwd {
                let target = resolve_alias(aliases, gins[k + 1]);
                aliases.insert(br_r.params[k], target);
            }
            let ValueOrigin::NodeOutput {
                node: inner_nid,
                index: 1,
            } = zir.values.get(br_r.results[0])?.origin
            else {
                return None;
            };
            Some((
                inner_nid,
                gins[1],
                br_r.params[0],
                Some(resolve_alias(aliases, le_ins[1])),
            ))
        }
        (NodeKind::Theta { .. }, 1) => {
            let i_ins = zir.node_inputs(node)?;
            (i_ins.len() >= 2).then(|| (node, i_ins[1], i_ins[1], None))
        }
        _ => None,
    }
}

/// Matches the inner `j in start_idx..=hi1` `Theta` loop with LICM pass-through normalization.
pub(in crate::wavefront_tiled) fn match_inner_j_loop_aliased(
    zir: &ZirModule,
    cur_after: ValueId,
    start_idx: i64,
    aliases: &mut FastHashMap<ValueId, ValueId>,
) -> Option<(
    NodeId,
    RegionId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
)> {
    let (inner_nid, cur_pre, expected_in1, guard_hi1) =
        unwrap_inner_theta_aliased(zir, cur_after, aliases)?;
    let NodeKind::Theta { body: ibody } = zir.nodes.get(inner_nid)?.kind else {
        return None;
    };
    let i_ins = zir.node_inputs(inner_nid)?;
    if i_ins.len() < 2
        || eval_const_int(zir, aliases, i_ins[0], 4) != Some(start_idx)
        || i_ins[1] != expected_in1
    {
        return None;
    }
    let ireg = zir.regions.get(ibody)?;
    if !collect_passthrough_aliases(i_ins, &ireg.params, &ireg.results, 2, aliases) {
        return None;
    }
    let (p_j, p_cur) = (ireg.params[0], ireg.params[1]);
    if !is_var_plus_one(zir, ireg.results[1], p_j) {
        return None;
    }
    let (_, PrimOp::Le, cj_ins) = prim_node(zir, ireg.results[0])? else {
        return None;
    };
    if cj_ins.len() != 2 || cj_ins[0] != ireg.results[1] {
        return None;
    }
    let hi1_v = resolve_alias(aliases, cj_ins[1]);
    if guard_hi1.is_some_and(|g| g != hi1_v) {
        return None;
    }
    let (_, PrimOp::ArraySet, set_ins) = prim_node(zir, ireg.results[2])? else {
        return None;
    };
    if set_ins.len() != 3 || set_ins[0] != p_cur || strip_sub_zero(zir, aliases, set_ins[1]) != p_j
    {
        return None;
    }
    Some((inner_nid, ibody, cur_pre, hi1_v, p_j, p_cur, set_ins[2]))
}

fn is_var_eq_zero(
    zir: &ZirModule,
    aliases: &FastHashMap<ValueId, ValueId>,
    cond: ValueId,
    target: ValueId,
) -> bool {
    let c = resolve_alias(aliases, cond);
    let Some((_, PrimOp::Eq, ins)) = prim_node(zir, c) else {
        return false;
    };
    if ins.len() != 2 {
        return false;
    }
    let a = strip_sub_zero(zir, aliases, ins[0]);
    let b = strip_sub_zero(zir, aliases, ins[1]);
    (a == target && eval_const_int(zir, aliases, b, 4) == Some(0))
        || (b == target && eval_const_int(zir, aliases, a, 4) == Some(0))
}

fn split_eq_zero_gamma(
    zir: &ZirModule,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    val: ValueId,
    target: ValueId,
) -> Option<(ValueId, ValueId)> {
    let ValueOrigin::NodeOutput { node: g, index: 0 } = zir.values.get(val)?.origin else {
        return None;
    };
    let NodeKind::Gamma { branches } = zir.nodes.get(g)?.kind else {
        return None;
    };
    let (brs, ins) = (zir.gamma_branches(branches)?, zir.node_inputs(g)?);
    if brs.len() != 2 || ins.is_empty() || !is_var_eq_zero(zir, aliases, ins[0], target) {
        return None;
    }
    let (rf, rt) = (zir.regions.get(brs[0])?, zir.regions.get(brs[1])?);
    if rf.results.len() != 1
        || rt.results.len() != 1
        || rf.params.len() + 1 != ins.len()
        || rt.params.len() + 1 != ins.len()
    {
        return None;
    }
    for (&p, &v) in rt.params.iter().zip(&ins[1..]) {
        aliases.insert(p, resolve_alias(aliases, v));
    }
    for (&p, &v) in rf.params.iter().zip(&ins[1..]) {
        aliases.insert(p, resolve_alias(aliases, v));
    }
    Some((rt.results[0], rf.results[0]))
}

/// Splits a zero-origin 2D DP nested `Gamma` in either `(i == 0) -> (j == 0)` or
/// transposed `(j == 0) -> (i == 0)` order into `(row0_expr, col0_expr, cell_expr, j_outer)`.
pub(in crate::wavefront_tiled) fn match_zero_based_gamma_split(
    zir: &ZirModule,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    rhs_val: ValueId,
    p_i: ValueId,
    p_j: ValueId,
) -> Option<(ValueId, ValueId, ValueId, bool)> {
    if let Some((row0_expr, non_row0)) = split_eq_zero_gamma(zir, aliases, rhs_val, p_i)
        && let Some((col0_expr, cell_expr)) = split_eq_zero_gamma(zir, aliases, non_row0, p_j)
    {
        return Some((row0_expr, col0_expr, cell_expr, false));
    }
    let (col0_expr, non_col0) = split_eq_zero_gamma(zir, aliases, rhs_val, p_j)?;
    let (row0_expr, cell_expr) = split_eq_zero_gamma(zir, aliases, non_col0, p_i)?;
    Some((row0_expr, col0_expr, cell_expr, true))
}

/// When a zero-origin 2D DP checks `j == 0` before `i == 0`, ensures `row0(0)` evaluates
/// `col0(0, extras...)` while `row0(j > 0)` evaluates `row0(j, extras...)`.
pub(in crate::wavefront_tiled) fn wrap_row0_origin_override(
    row0: LoopBodyProgram,
    col0: &LoopBodyProgram,
) -> LoopBodyProgram {
    let mut insts = row0.insts;
    let base = insts.len() as u32;
    let zero_slot = base;
    insts.push(BodyInst::ConstInt(0));
    let off = base + 1;
    for &inst in &col0.insts {
        let mapped = match inst {
            BodyInst::Param(0) => BodyInst::ConstInt(0),
            BodyInst::Un(op, a) => BodyInst::Un(op, a + off),
            BodyInst::Bin(op, a, b) => BodyInst::Bin(op, a + off, b + off),
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => BodyInst::Select {
                cond: cond + off,
                then_val: then_val + off,
                else_val: else_val + off,
            },
            BodyInst::GuardFail {
                cond,
                fail_on_true,
                atom_id,
            } => BodyInst::GuardFail {
                cond: cond + off,
                fail_on_true,
                atom_id,
            },
            other => other,
        };
        insts.push(mapped);
    }
    let col0_at_0 = col0.result_slot + off;
    let j_slot = insts.len() as u32;
    insts.push(BodyInst::Param(0));
    let is_zero = insts.len() as u32;
    insts.push(BodyInst::Bin(BodyBinOp::Eq, j_slot, zero_slot));
    let res_slot = insts.len() as u32;
    insts.push(BodyInst::Select {
        cond: is_zero,
        then_val: col0_at_0,
        else_val: row0.result_slot,
    });
    let has_guard_fail = row0.has_guard_fail || col0.has_guard_fail;
    let digest = compute_loop_body_digest(
        row0.kind,
        row0.param_count,
        &insts,
        res_slot,
        has_guard_fail,
        row0.module_alpha_digest,
    );
    LoopBodyProgram {
        kind: row0.kind,
        param_count: row0.param_count,
        insts,
        result_slot: res_slot,
        has_guard_fail,
        module_alpha_digest: row0.module_alpha_digest,
        digest,
    }
}

#[cfg(test)]
#[path = "o33_cov_tests.rs"]
mod o33_cov_tests;
