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
use crate::ssa_range_opt::shl_const_fits_i64;

/// Maximum nesting depth for speculative branchless `select` lowering of pure
/// scalar `Gamma` diamonds (depth 2 covers `clamp(x, lo, hi)` and 3-way `signum`).
const MAX_SELECT_GAMMA_DEPTH: u8 = 2;

/// Maximum cheap ALU nodes per arm of a branchless `select` `Gamma`.
const MAX_SELECT_ARM_OPS: usize = 3;

const fn is_select_scalar_repr(repr: ValRepr) -> bool {
    matches!(
        repr,
        ValRepr::UnboxedBool
            | ValRepr::UnboxedI64
            | ValRepr::UnboxedAtom
            | ValRepr::UnboxedF32
            | ValRepr::UnboxedF64
    )
}

fn is_pure_select_node<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, nid: NodeId, depth: u8) -> bool {
    fl.mctx.zir.nodes.get(nid).is_some_and(|node| {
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
            return false;
        }
        let outs = fl.mctx.zir.node_outputs(nid).unwrap_or(&[]);
        let unboxed = outs
            .iter()
            .all(|&v| fl.mctx.opt.repr(v) != ValRepr::BoxedWord);
        match node.kind {
            NodeKind::Const(_) => unboxed,
            NodeKind::Gamma { branches }
                if depth > 0
                    && outs.len() == 1
                    && is_select_scalar_repr(fl.mctx.opt.repr(outs[0])) =>
            {
                let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]);
                let brs = fl.mctx.zir.gamma_branches(branches).unwrap_or(&[]);
                ins.first()
                    .is_some_and(|&s| fl.mctx.opt.repr(s) == ValRepr::UnboxedBool)
                    && brs.len() == 2
                    && brs
                        .iter()
                        .all(|&r| is_pure_select_region(fl, r, depth - 1).is_some())
            }
            NodeKind::Prim(op) if unboxed => {
                let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]);
                ins.iter()
                    .all(|&v| fl.mctx.opt.repr(v) != ValRepr::BoxedWord)
                    && match op {
                        PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Neg | PrimOp::Abs => {
                            opt.elide_overflow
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
                        PrimOp::Shl => ins.first().zip(ins.get(1)).is_some_and(|(&l, &r)| {
                            shl_const_fits_i64(fl, l, r, opt.elide_overflow).is_some()
                        }),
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
            _ => false,
        }
    })
}

fn is_pure_select_region<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    depth: u8,
) -> Option<ValueId> {
    fl.mctx
        .zir
        .regions
        .get(rid)
        .zip(fl.mctx.rc.region(rid))
        .and_then(|(reg, rplan)| {
            let dirty = reg.results.len() != 1
                || !reg.params.is_empty()
                || !rplan.entry_ops.is_empty()
                || !rplan.exit_ops.is_empty()
                || !fl.mctx.rc.region_refills(rid).is_empty()
                || fl.mctx.share.has_region_exit_promotions(rid)
                || rplan.node_order.len() > MAX_SELECT_ARM_OPS;
            (!dirty
                && rplan
                    .node_order
                    .iter()
                    .all(|&n| is_pure_select_node(fl, n, depth)))
            .then(|| reg.results[0])
        })
}

fn eval_pure_select_region<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    res_vid: ValueId,
    out_repr: ValRepr,
) -> Result<Value, CodegenError> {
    let nodes = fl
        .mctx
        .rc
        .region(rid)
        .map_or_else(Vec::new, |rp| rp.node_order.clone());
    for nid in nodes {
        let opt = fl.mctx.opt.node(nid);
        let ovid = fl.mctx.zir.node_outputs(nid).unwrap_or(&[])[0];
        let kind = fl.mctx.zir.nodes.get(nid).map(|n| n.kind);
        let repr = fl.mctx.opt.repr(ovid);
        let val = match kind {
            Some(NodeKind::Const(cid)) => emit_const(fl, cid, Some(ovid), repr)?,
            Some(NodeKind::Prim(op)) => {
                let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
                emit_prim(fl, nid, op, &ins, repr, opt)?
            }
            Some(NodeKind::Gamma { branches }) => {
                let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
                let brs = fl.mctx.zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
                let mut c_vals = Vec::with_capacity(1);
                fl.val(ins[0]).push_values(&mut c_vals);
                try_emit_nested_select_gamma(fl, c_vals[0], brs[0], brs[1], &[], repr)?
                    .unwrap_or(SsaVal::Unit)
            }
            _ => SsaVal::Unit,
        };
        fl.set_val(ovid, val);
    }
    let raw_res = fl.val(res_vid);
    let mut out = Vec::with_capacity(1);
    convert_repr(&mut fl.builder, raw_res, out_repr).push_values(&mut out);
    Ok(out[0])
}

/// Lowers pure side-effect-free nested scalar `Gamma` diamonds (such as `clamp(x, lo, hi)`
/// and 3-way `signum(x)`) up to depth [`MAX_SELECT_GAMMA_DEPTH`] directly to branchless
/// Cranelift `select` (`cmov`/`csel`) instructions, preserving `@cryptosafe` timing.
pub(crate) fn try_emit_nested_select_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cond: Value,
    br_false: RegionId,
    br_true: RegionId,
    _fwd_vals: &[SsaVal],
    out_repr: ValRepr,
) -> Result<Option<SsaVal>, CodegenError> {
    if !is_select_scalar_repr(out_repr) {
        return Ok(None);
    }
    let (Some(res_f), Some(res_t)) = (
        is_pure_select_region(fl, br_false, MAX_SELECT_GAMMA_DEPTH - 1),
        is_pure_select_region(fl, br_true, MAX_SELECT_GAMMA_DEPTH - 1),
    ) else {
        return Ok(None);
    };
    let rf = eval_pure_select_region(fl, br_false, res_f, out_repr)?;
    let rt = eval_pure_select_region(fl, br_true, res_t, out_repr)?;
    let chosen = fl.builder.ins().select(cond, rt, rf);
    Ok(Some(match out_repr {
        ValRepr::UnboxedBool => SsaVal::Bool(chosen),
        ValRepr::UnboxedI64 => SsaVal::I64(chosen),
        ValRepr::UnboxedAtom => SsaVal::Atom(chosen),
        ValRepr::UnboxedF32 => SsaVal::F32(chosen),
        _ => SsaVal::F64(chosen),
    }))
}
