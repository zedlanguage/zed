//! Wave O13 branchless nested `select`/`cmov`/`csel` lowering for small pure
//! side-effect-free scalar `Gamma` diamonds (including `clamp`, 3-way `signum`,
//! and `@cryptosafe` functions).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_module::Module;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::ssa_fast_div::resolve_const_i64;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim::{emit_const, emit_prim};
use crate::ssa_range_opt::{
    emit_fused_range, extract_i64_cmp_bound, region_const_bool, shl_const_fits_i64,
};

/// Maximum nesting depth for speculative branchless `select` lowering of pure
/// scalar `Gamma` diamonds (depth 2 covers `clamp(x, lo, hi)` and 3-way `signum`).
const MAX_SELECT_GAMMA_DEPTH: u8 = 3;

/// Maximum cheap non-constant ALU ops per arm of a branchless `select` `Gamma`.
const MAX_SELECT_ARM_OPS: usize = 3;

/// Maximum total ZIR nodes (including zero-cost `Const` literals) per arm.
const MAX_SELECT_ARM_NODES: usize = 6;

const fn is_select_scalar_repr(repr: ValRepr) -> bool {
    matches!(
        repr,
        ValRepr::UnboxedBool
            | ValRepr::UnboxedI64
            | ValRepr::UnboxedAtom
            | ValRepr::UnboxedF32
            | ValRepr::UnboxedF64
            | ValRepr::NichedPtr(_)
    )
}

enum SelectOp {
    Const(zed_zir::ConstId),
    Prim(PrimOp),
    Gamma(zed_zir::IdSpan),
}

fn classify_select_node<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    depth: u8,
) -> Option<SelectOp> {
    let node = fl.mctx.zir.nodes.get(nid)?;
    let opt = fl.mctx.opt.node(nid);
    let has_rc = fl
        .mctx
        .rc
        .node(nid)
        .is_some_and(|o| !o.pre.is_empty() || !o.post.is_empty());
    if has_rc
        || fl.mctx.share.has_node_promotions(nid)
        || opt.is_dead
        || opt.cse_alias.is_some()
        || opt.const_fold.is_some()
    {
        return None;
    }
    let outs = fl.mctx.zir.node_outputs(nid)?;
    let unboxed = outs
        .iter()
        .all(|&v| fl.mctx.opt.repr(v) != ValRepr::BoxedWord);
    match node.kind {
        NodeKind::Const(cid) if unboxed => Some(SelectOp::Const(cid)),
        NodeKind::Gamma { branches }
            if depth > 0 && outs.len() == 1 && is_select_scalar_repr(fl.mctx.opt.repr(outs[0])) =>
        {
            let ins = fl.mctx.zir.node_inputs(nid)?;
            let brs = fl.mctx.zir.gamma_branches(branches)?;
            (ins.first()
                .is_some_and(|&s| fl.mctx.opt.repr(s) == ValRepr::UnboxedBool)
                && brs.len() == 2
                && brs
                    .iter()
                    .all(|&r| is_pure_select_region(fl, r, depth - 1).is_some()))
            .then_some(SelectOp::Gamma(branches))
        }
        NodeKind::Prim(op) if unboxed => {
            let ins = fl.mctx.zir.node_inputs(nid)?;
            is_pure_select_prim(fl, op, ins, outs, opt.elide_overflow).then_some(SelectOp::Prim(op))
        }
        _ => None,
    }
}

fn is_pure_select_prim<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    ins: &[ValueId],
    outs: &[ValueId],
    elide_overflow: bool,
) -> bool {
    if !ins
        .iter()
        .all(|&v| fl.mctx.opt.repr(v) != ValRepr::BoxedWord)
    {
        return false;
    }
    match op {
        PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Neg | PrimOp::Abs => {
            elide_overflow
                || outs.first().is_some_and(|&v| {
                    matches!(
                        fl.mctx.opt.repr(v),
                        ValRepr::UnboxedF32 | ValRepr::UnboxedF64
                    )
                })
        }
        PrimOp::Shr => ins
            .get(1)
            .and_then(|&v| resolve_const_i64(fl, v))
            .is_some_and(|k| (0..64).contains(&k)),
        PrimOp::Shl => ins
            .first()
            .zip(ins.get(1))
            .is_some_and(|(&l, &r)| shl_const_fits_i64(fl, l, r, elide_overflow).is_some()),
        PrimOp::BitAnd
        | PrimOp::BitOr
        | PrimOp::BitXor
        | PrimOp::BitNot
        | PrimOp::Eq
        | PrimOp::Ne
        | PrimOp::Lt
        | PrimOp::Le
        | PrimOp::Gt
        | PrimOp::Ge
        | PrimOp::And
        | PrimOp::Or
        | PrimOp::Not
        | PrimOp::Xor => true,
        _ => false,
    }
}

fn is_pure_select_region<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    depth: u8,
) -> Option<(ValueId, Vec<(NodeId, SelectOp)>)> {
    let (reg, rplan) = fl.mctx.zir.regions.get(rid).zip(fl.mctx.rc.region(rid))?;
    let params_unboxed = reg
        .params
        .iter()
        .all(|&p| fl.mctx.opt.repr(p) != ValRepr::BoxedWord);
    let dirty = reg.results.len() != 1
        || !params_unboxed
        || !rplan.entry_ops.is_empty()
        || !rplan.exit_ops.is_empty()
        || !fl.mctx.rc.region_refills(rid).is_empty()
        || fl.mctx.share.has_region_exit_promotions(rid)
        || rplan.node_order.len() > MAX_SELECT_ARM_NODES;
    if dirty {
        return None;
    }
    let mut ops = Vec::with_capacity(rplan.node_order.len());
    let mut alu_ops = 0usize;
    for &nid in &rplan.node_order {
        let op = classify_select_node(fl, nid, depth)?;
        if !matches!(op, SelectOp::Const(_)) {
            alu_ops += 1;
            if alu_ops > MAX_SELECT_ARM_OPS {
                return None;
            }
        }
        ops.push((nid, op));
    }
    Some((reg.results[0], ops))
}

fn eval_pure_select_region<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    fwd_vals: &[SsaVal],
    res_vid: ValueId,
    ops: Vec<(NodeId, SelectOp)>,
    out_repr: ValRepr,
) -> Result<Value, CodegenError> {
    crate::ssa_ctrl::bind_region_params(fl, rid, fwd_vals);
    for (nid, op) in ops {
        let opt = fl.mctx.opt.node(nid);
        let ovid = fl.mctx.zir.node_outputs(nid).unwrap_or(&[])[0];
        let repr = fl.mctx.opt.repr(ovid);
        let val = match op {
            SelectOp::Const(cid) => emit_const(fl, cid, Some(ovid), repr)?,
            SelectOp::Prim(pop) => {
                let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
                emit_prim(fl, nid, pop, &ins, repr, opt)?
            }
            SelectOp::Gamma(branches) => {
                let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
                let brs = fl.mctx.zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
                let mut c_vals = Vec::with_capacity(1);
                fl.val(ins[0]).push_values(&mut c_vals);
                let nested_fwd: Vec<SsaVal> = ins[1..].iter().map(|&v| fl.val(v)).collect();
                try_emit_nested_select_gamma(fl, c_vals[0], brs[0], brs[1], &nested_fwd, repr)?
                    .unwrap_or(SsaVal::Unit)
            }
        };
        fl.set_val(ovid, val);
    }
    let raw_res = fl.val(res_vid);
    let mut out = Vec::with_capacity(1);
    convert_repr(&mut fl.builder, raw_res, out_repr).push_values(&mut out);
    Ok(out[0])
}

/// Lowers a branchless `select` to bitwise `band`/`bor` for `UnboxedBool` when one arm is a
/// known boolean identity (`cond ? rt : false` => `cond & rt`, `cond ? true : rf` => `cond | rf`).
pub(crate) fn emit_bool_or_select<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cond: Value,
    br_false: RegionId,
    br_true: RegionId,
    rt: Value,
    rf: Value,
    out_repr: ValRepr,
) -> Value {
    if out_repr == ValRepr::UnboxedBool {
        if crate::ssa_range_opt::region_const_bool(fl, br_false) == Some(false) {
            return fl.builder.ins().band(cond, rt);
        }
        if crate::ssa_range_opt::region_const_bool(fl, br_true) == Some(true) {
            return fl.builder.ins().bor(cond, rf);
        }
    }
    fl.builder.ins().select(cond, rt, rf)
}

/// Lowers pure side-effect-free nested scalar `Gamma` diamonds (such as `clamp(x, lo, hi)`
/// and 3-way `signum(x)`) up to depth [`MAX_SELECT_GAMMA_DEPTH`] directly to branchless
/// Cranelift `select` (`cmov`/`csel`) instructions, preserving `@cryptosafe` timing.
pub(crate) fn try_emit_nested_select_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cond: Value,
    br_false: RegionId,
    br_true: RegionId,
    fwd_vals: &[SsaVal],
    out_repr: ValRepr,
) -> Result<Option<SsaVal>, CodegenError> {
    let (Some((res_f, ops_f)), Some((res_t, ops_t))) = (
        is_pure_select_region(fl, br_false, MAX_SELECT_GAMMA_DEPTH - 1),
        is_pure_select_region(fl, br_true, MAX_SELECT_GAMMA_DEPTH - 1),
    ) else {
        return Ok(None);
    };
    let rf = eval_pure_select_region(fl, br_false, fwd_vals, res_f, ops_f, out_repr)?;
    let rt = eval_pure_select_region(fl, br_true, fwd_vals, res_t, ops_t, out_repr)?;
    let chosen = emit_bool_or_select(fl, cond, br_false, br_true, rt, rf, out_repr);
    Ok(Some(match out_repr {
        ValRepr::UnboxedBool => SsaVal::Bool(chosen),
        ValRepr::UnboxedI64 => SsaVal::I64(chosen),
        ValRepr::UnboxedAtom => SsaVal::Atom(chosen),
        ValRepr::UnboxedF32 => SsaVal::F32(chosen),
        ValRepr::NichedPtr(sentinel) => SsaVal::NichedPtr(chosen, sentinel),
        _ => SsaVal::F64(chosen),
    }))
}

fn pure_range_region_result<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
) -> Option<ValueId> {
    let (reg, rplan) = (fl.mctx.zir.regions.get(rid)?, fl.mctx.rc.region(rid)?);
    if reg.results.len() != 1
        || !rplan.entry_ops.is_empty()
        || !rplan.exit_ops.is_empty()
        || !fl.mctx.rc.region_refills(rid).is_empty()
        || fl.mctx.share.has_region_exit_promotions(rid)
    {
        return None;
    }
    let pure = rplan.node_order.iter().all(|&nid| {
        let has_rc = fl
            .mctx
            .rc
            .node(nid)
            .is_some_and(|o| !o.pre.is_empty() || !o.post.is_empty());
        !has_rc
            && !fl.mctx.share.has_node_promotions(nid)
            && fl.mctx.zir.nodes.get(nid).is_some_and(|n| {
                matches!(
                    n.kind,
                    NodeKind::Const(_)
                        | NodeKind::Prim(PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge)
                )
            })
    });
    pure.then(|| reg.results[0])
}

/// Fuses short-circuiting `Gamma` range checks (`if x >= lo then x <= hi else false`
/// and `if x < lo then true else x > hi`) into a single unsigned compare when both
/// branch regions are pure, side-effect-free, and RC-op-free.
pub(crate) fn try_emit_gamma_range_check<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_vid: ValueId,
    br_ids: &[RegionId],
    fwd_vids: &[ValueId],
    out_reprs: &[ValRepr],
) -> Option<SsaVal> {
    let ([br_false, br_true], &[ValRepr::UnboxedBool]) = (br_ids, out_reprs) else {
        return None;
    };
    let (res_f, res_t) = (
        pure_range_region_result(fl, *br_false)?,
        pure_range_region_result(fl, *br_true)?,
    );
    let lhs = extract_i64_cmp_bound(fl, sel_vid)?;
    let (is_and, active_br, res) = if region_const_bool(fl, *br_false) == Some(false) {
        (true, *br_true, res_t)
    } else if region_const_bool(fl, *br_true) == Some(true) {
        (false, *br_false, res_f)
    } else {
        return None;
    };
    let (rx, rop, rc) = extract_i64_cmp_bound(fl, res)?;
    let resolved_x = match fl.mctx.zir.values.get(rx).map(|v| v.origin) {
        Some(zed_zir::ValueOrigin::RegionParam { region, index }) if region == active_br => {
            *fwd_vids.get(index as usize)?
        }
        _ => rx,
    };
    emit_fused_range(fl, is_and, lhs, (resolved_x, rop, rc))
}
