//! Inline Cranelift SSA byte extraction for `SmallString` (`tag::SMALL_STR = 6`) /
//! `SmallBytes` (`tag::SMALL_BYTES = 7`), unboxed `Gamma` merge representation
//! refinement, and tight small-region branchless `Gamma` inline lowering.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::{SMALL_INLINE_CAP, Word, tag};
use zed_zir::{
    ConstVal, ModuleRcPlan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_ctrl_branch::FuncValMap;
use crate::ssa_lower::{FuncLowerCtx, lower_node};
use crate::ssa_range_opt::emit_bool_or_select;
use crate::ssa_share::ShareLowerIndex;

const SMALL_TAG_MASK: i64 = 0xFF;
const SMALL_TAG_BYTES: i64 = 6;
const SMALL_TAG_DATA_OFF: i64 = 2;
const SHIFT_MOD64_MASK: i64 = 63;

const MAX_INLINE_OUTS: usize = 4;
const MAX_ARM_NODES: usize = 8;
const MAX_ARM_ALU_OPS: usize = 3;
const MAX_SINGLE_COMBINED_ALU: usize = 5;
const MAX_FUSED_COMBINED_ALU: usize = 8;
const MAX_INLINE_DEPTH: u8 = 2;

const _: () = {
    assert!(SMALL_INLINE_CAP == 14 && tag::SMALL_STR == 6 && tag::SMALL_BYTES == 7);
    assert!(matches!(
        Word::small_str("0123456789abcd"),
        Some(ws) if (ws.tag() & 0xFF) == tag::SMALL_STR && ws.small_len() == 14
            && ((ws.tag() >> 16) & 0xFF) == b'0' as u64 && ((ws.tag() >> 56) & 0xFF) == b'5' as u64
            && (ws.payload_bits() & 0xFF) == b'6' as u64 && ((ws.payload_bits() >> 56) & 0xFF) == b'd' as u64
    ));
    assert!(matches!(Word::small_bytes(b"abc"), Some(wb) if wb.small_len() == 3));
};

/// Branchlessly extracts byte `idx` (`0 <= idx < 14`) from an inline `SmallString`
/// or `SmallBytes` `(wt, wp)` pair using a single `select` and mod-64 bit shift:
/// `((idx + 2) << 3) & 63` maps `0..6 -> 16..=56` and `6..14 -> 0..=56`.
pub(crate) fn extract_small_inline_byte(
    b: &mut FunctionBuilder<'_>,
    wt: Value,
    wp: Value,
    idx: Value,
) -> Value {
    let in_tag = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThan, idx, SMALL_TAG_BYTES);
    let src_word = b.ins().select(in_tag, wt, wp);
    let shift_bytes = b.ins().iadd_imm_s(idx, SMALL_TAG_DATA_OFF);
    let shift_bits = b.ins().ishl_imm_u(shift_bytes, 3);
    let masked_bits = b.ins().band_imm_u(shift_bits, SHIFT_MOD64_MASK);
    let shifted = b.ins().ushr(src_word, masked_bits);
    b.ins().band_imm_u(shifted, SMALL_TAG_MASK)
}

/// Returns `true` when `repr` is a non-RC unboxed scalar SSA representation.
#[inline]
#[must_use]
pub(crate) const fn is_non_rc_unboxed_repr(repr: ValRepr) -> bool {
    use ValRepr::{UnboxedAtom, UnboxedBool, UnboxedF32, UnboxedF64, UnboxedI64, UnboxedUnit};
    matches!(
        repr,
        UnboxedUnit | UnboxedBool | UnboxedI64 | UnboxedF32 | UnboxedF64 | UnboxedAtom
    )
}

fn branch_slot_unboxed_repr(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    val_map: &FuncValMap,
    br_rid: RegionId,
    fwd_vals: &[SsaVal],
    slot: usize,
) -> Option<ValRepr> {
    let res_vid = *zir.regions.get(br_rid)?.results.get(slot)?;
    let opt_r = opt.repr(res_vid);
    if is_non_rc_unboxed_repr(opt_r) {
        return Some(opt_r);
    }
    let param_idx = match zir.values.get(res_vid).map(|v| v.origin) {
        Some(ValueOrigin::RegionParam { region, index }) if region == br_rid => Some(index),
        Some(ValueOrigin::NodeOutput { node, .. }) => match zir.nodes.get(node) {
            Some(n) if n.region == br_rid => match n.kind {
                NodeKind::LoadParam { index } => Some(index),
                _ => return None,
            },
            _ => None,
        },
        _ => None,
    };
    let cand = match param_idx {
        Some(idx) => fwd_vals.get(idx as usize).map(|v| v.repr()),
        None => val_map.get(res_vid).map(|v| v.repr()),
    };
    cand.filter(|&r| is_non_rc_unboxed_repr(r))
}

/// Refines `ValRepr::BoxedWord` `Gamma` merge slots to a common non-RC unboxed
/// scalar `ValRepr` whenever every branch statically yields that exact scalar repr.
pub(crate) fn refine_gamma_merge_reprs(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    val_map: &FuncValMap,
    br_ids: &[RegionId],
    fwd_vals: &[SsaVal],
    out_reprs: &[ValRepr],
    allow_refine: bool,
) -> Vec<ValRepr> {
    let Some((&b0, rest)) = br_ids.split_first() else {
        return out_reprs.to_vec();
    };
    if !opt.enabled || !allow_refine {
        return out_reprs.to_vec();
    }
    out_reprs
        .iter()
        .enumerate()
        .map(|(slot, &out_r)| {
            if out_r != ValRepr::BoxedWord {
                return out_r;
            }
            let Some(ur) = branch_slot_unboxed_repr(zir, opt, val_map, b0, fwd_vals, slot) else {
                return ValRepr::BoxedWord;
            };
            let ok = rest.iter().all(|&br| {
                branch_slot_unboxed_repr(zir, opt, val_map, br, fwd_vals, slot) == Some(ur)
            });
            if ok { ur } else { ValRepr::BoxedWord }
        })
        .collect()
}

#[derive(Clone, Copy)]
enum SelCond {
    Bool(Value),
    NonZeroI64(Value),
}

fn classify_sel_cond(val: SsaVal) -> Option<SelCond> {
    match val {
        SsaVal::Bool(b) => Some(SelCond::Bool(b)),
        SsaVal::I64(v) => Some(SelCond::NonZeroI64(v)),
        _ => None,
    }
}

fn materialize_sel_cond(b: &mut FunctionBuilder<'_>, sc: SelCond) -> Value {
    match sc {
        SelCond::Bool(c) => c,
        SelCond::NonZeroI64(v) => b.ins().icmp_imm_s(IntCC::NotEqual, v, 0),
    }
}

pub(crate) struct SmallArmPlan {
    nodes: Vec<NodeId>,
    pub(crate) cost: usize,
}

pub(crate) struct InlinePlanEnv<'a> {
    pub(crate) zir: &'a ZirModule,
    pub(crate) opt: &'a ModuleOptPlan,
    pub(crate) rc: &'a ModuleRcPlan,
    pub(crate) share: &'a ShareLowerIndex,
}

fn const_i64(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    let ConstVal::Int(n) = zir.const_val(cid)? else {
        return None;
    };
    n.to_i64()
}

fn is_inline_prim_safe(
    mctx: &InlinePlanEnv<'_>,
    op: PrimOp,
    ins: &[ValueId],
    out_repr: ValRepr,
    elide_overflow: bool,
    in_cryptosafe: bool,
) -> bool {
    use PrimOp::{
        Abs, Add, And, AtomIs, BitAnd, BitNot, BitOr, BitXor, Eq, Ge, Gt, IsAnyAtom, Le, Lt, Mul,
        Ne, Neg, Not, Or, Shl, Shr, Sub, Xor,
    };
    let is_float_out = matches!(out_repr, ValRepr::UnboxedF32 | ValRepr::UnboxedF64);
    if in_cryptosafe && is_float_out {
        return false;
    }
    if !ins
        .iter()
        .all(|&v| is_non_rc_unboxed_repr(mctx.opt.repr(v)))
    {
        return false;
    }
    match op {
        Add | Sub | Mul | Neg | Abs => elide_overflow || is_float_out,
        Shr => ins
            .get(1)
            .and_then(|&v| const_i64(mctx.zir, v))
            .is_some_and(|k| (0..64).contains(&k)),
        Shl => {
            elide_overflow
                && ins
                    .get(1)
                    .and_then(|&v| const_i64(mctx.zir, v))
                    .is_some_and(|k| (0..64).contains(&k))
        }
        BitAnd | BitOr | BitXor | BitNot | And | Or | Not | Xor | AtomIs(_) | IsAnyAtom => true,
        Eq | Ne | Lt | Le | Gt | Ge => true,
        _ => false,
    }
}

fn classify_inline_cost(
    mctx: &InlinePlanEnv<'_>,
    nid: NodeId,
    depth: u8,
    in_cs: bool,
) -> Option<usize> {
    let node = mctx.zir.nodes.get(nid)?;
    let nopt = mctx.opt.node(nid);
    let has_rc = mctx
        .rc
        .node(nid)
        .is_some_and(|o| !o.pre.is_empty() || !o.post.is_empty());
    if has_rc || mctx.share.has_node_promotions(nid) {
        return None;
    }
    if nopt.is_dead && !matches!(node.kind, NodeKind::Prim(PrimOp::WriteHoleSlot)) {
        return Some(0);
    }
    let outs = mctx.zir.node_outputs(nid)?;
    if outs.is_empty()
        || outs.len() > MAX_INLINE_OUTS
        || outs.iter().any(|&v| mctx.opt.repr(v) == ValRepr::BoxedWord)
    {
        return None;
    }
    if (nopt.cse_alias.is_some() || nopt.const_fold.is_some()) && outs.len() == 1 {
        return Some(0);
    }
    match node.kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } if outs.len() == 1 => Some(0),
        NodeKind::Prim(op) if outs.len() == 1 => {
            let ins = mctx.zir.node_inputs(nid)?;
            is_inline_prim_safe(
                mctx,
                op,
                ins,
                mctx.opt.repr(outs[0]),
                nopt.elide_overflow,
                in_cs,
            )
            .then_some(1)
        }
        NodeKind::Gamma { branches } if depth > 0 => {
            let ins = mctx.zir.node_inputs(nid)?;
            let &[bf, bt] = mctx.zir.gamma_branches(branches)? else {
                return None;
            };
            let sel_r = mctx.opt.repr(*ins.first()?);
            if !matches!(
                sel_r,
                ValRepr::UnboxedBool | ValRepr::UnboxedI64 | ValRepr::NichedPtr(_)
            ) {
                return None;
            }
            let pf = plan_small_pure_arm(mctx, bf, ins.len() - 1, outs.len(), depth - 1, in_cs)?;
            let pt = plan_small_pure_arm(mctx, bt, ins.len() - 1, outs.len(), depth - 1, in_cs)?;
            let nested_cost = 1 + pf.cost + pt.cost;
            (nested_cost <= MAX_ARM_ALU_OPS).then_some(nested_cost)
        }
        _ => None,
    }
}

pub(crate) fn plan_small_pure_arm(
    mctx: &InlinePlanEnv<'_>,
    rid: RegionId,
    fwd_len: usize,
    want_outs: usize,
    depth: u8,
    in_cs: bool,
) -> Option<SmallArmPlan> {
    let (reg, rplan) = mctx.zir.regions.get(rid).zip(mctx.rc.region(rid))?;
    if reg.results.len() != want_outs
        || reg.params.len() > fwd_len
        || !rplan.entry_ops.is_empty()
        || !rplan.exit_ops.is_empty()
        || !mctx.rc.region_refills(rid).is_empty()
        || mctx.share.has_region_exit_promotions(rid)
        || rplan.node_order.len() > MAX_ARM_NODES
    {
        return None;
    }
    let (mut nodes, mut cost) = (Vec::with_capacity(rplan.node_order.len()), 0usize);
    for &nid in &rplan.node_order {
        cost += classify_inline_cost(mctx, nid, depth, in_cs)?;
        if cost > MAX_ARM_ALU_OPS {
            return None;
        }
        nodes.push(nid);
    }
    Some(SmallArmPlan { nodes, cost })
}

fn eval_inline_node<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    nid: NodeId,
) -> Result<(), CodegenError> {
    if let Some(NodeKind::Gamma { branches }) = fl.mctx.zir.nodes.get(nid).map(|n| n.kind) {
        let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outs = fl.mctx.zir.node_outputs(nid).unwrap_or(&[]).to_vec();
        let brs = fl.mctx.zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
        let n_fwd = fl.vals(&ins[1..]);
        let n_reprs: Vec<ValRepr> = outs.iter().map(|&v| fl.mctx.opt.repr(v)).collect();
        if let Some(nv) =
            try_emit_small_inline_gamma(fl, Some(rid), ins[0], &brs, &n_fwd, &n_reprs)?
        {
            for (&ov, v) in outs.iter().zip(nv) {
                fl.set_val(ov, v);
            }
            return Ok(());
        }
    }
    lower_node(fl, rid, nid)
}

pub(crate) fn eval_small_pure_arm<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    fwd_vals: &[SsaVal],
    plan: &SmallArmPlan,
    merge_reprs: &[ValRepr],
) -> Result<Vec<SsaVal>, CodegenError> {
    crate::ssa_ctrl::bind_region_params(fl, rid, fwd_vals);
    fl.rc_ledger.enter_region(fl.mctx.zir, fl.mctx.rc, rid);
    let eval_res = plan
        .nodes
        .iter()
        .try_for_each(|&nid| eval_inline_node(fl, rid, nid));
    fl.rc_ledger.pop_scope();
    eval_res?;
    let results = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.results.clone());
    Ok(results
        .into_iter()
        .zip(merge_reprs.iter().copied())
        .map(|(vid, mr)| {
            let v = fl.val(vid);
            convert_repr(&mut fl.builder, v, mr)
        })
        .collect())
}

pub(crate) fn select_ssa_slot<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (cond, br_false, br_true): (Value, RegionId, RegionId),
    (val_t, val_f): (SsaVal, SsaVal),
    (merge_repr, out_repr): (ValRepr, ValRepr),
) -> SsaVal {
    if merge_repr == ValRepr::UnboxedUnit {
        return convert_repr(&mut fl.builder, SsaVal::Unit, out_repr);
    }
    let (mut raw_t, mut raw_f) = (Vec::with_capacity(1), Vec::with_capacity(1));
    convert_repr(&mut fl.builder, val_t, merge_repr).push_values(&mut raw_t);
    convert_repr(&mut fl.builder, val_f, merge_repr).push_values(&mut raw_f);
    let (rt, rf) = (raw_t[0], raw_f[0]);
    let chosen = if rt == rf {
        rt
    } else {
        emit_bool_or_select(fl, cond, br_false, br_true, rt, rf, merge_repr)
    };
    let merged = match merge_repr {
        ValRepr::UnboxedBool => SsaVal::Bool(chosen),
        ValRepr::UnboxedI64 => SsaVal::I64(chosen),
        ValRepr::UnboxedF32 => SsaVal::F32(chosen),
        ValRepr::UnboxedF64 => SsaVal::F64(chosen),
        ValRepr::UnboxedAtom => SsaVal::Atom(chosen),
        ValRepr::NichedPtr(s) => SsaVal::NichedPtr(chosen, s),
        ValRepr::BoxedWord | ValRepr::UnboxedUnit => SsaVal::Unit,
    };
    convert_repr(&mut fl.builder, merged, out_repr)
}

/// Lowers pure small 1..=4-output (and forwarded-param / `I64` / `NichedPtr`-selector)
/// 2-branch `Gamma` diamonds directly to branchless Cranelift `select` instructions.
pub(crate) fn try_emit_small_inline_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    parent_rid: Option<RegionId>,
    sel_vid: ValueId,
    br_ids: &[RegionId],
    fwd_vals: &[SsaVal],
    out_reprs: &[ValRepr],
) -> Result<Option<Vec<SsaVal>>, CodegenError> {
    if !fl.mctx.opt.enabled || out_reprs.is_empty() || out_reprs.len() > MAX_INLINE_OUTS {
        return Ok(None);
    }
    let &[br_false, br_true] = br_ids else {
        return Ok(None);
    };
    let Some(sel_cond) = classify_sel_cond(fl.val(sel_vid)) else {
        return Ok(None);
    };
    let merge_reprs = refine_gamma_merge_reprs(
        fl.mctx.zir,
        fl.mctx.opt,
        &fl.val_map,
        br_ids,
        fwd_vals,
        out_reprs,
        true,
    );
    if merge_reprs.contains(&ValRepr::BoxedWord)
        || merge_reprs.iter().all(|&r| r == ValRepr::UnboxedUnit)
    {
        return Ok(None);
    }
    let in_cs = parent_rid.is_some_and(|r| fl.mctx.ct_rc_scopes.is_cryptosafe_switch(r))
        || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(br_false);
    let (flen, mlen) = (fwd_vals.len(), merge_reprs.len());
    let env = InlinePlanEnv {
        zir: fl.mctx.zir,
        opt: fl.mctx.opt,
        rc: fl.mctx.rc,
        share: &fl.mctx.share,
    };
    let (Some(plan_f), Some(plan_t)) = (
        plan_small_pure_arm(&env, br_false, flen, mlen, MAX_INLINE_DEPTH, in_cs),
        plan_small_pure_arm(&env, br_true, flen, mlen, MAX_INLINE_DEPTH, in_cs),
    ) else {
        return Ok(None);
    };
    if plan_f.cost + plan_t.cost > MAX_SINGLE_COMBINED_ALU {
        return Ok(None);
    }
    let cond = materialize_sel_cond(&mut fl.builder, sel_cond);
    let vals_f = eval_small_pure_arm(fl, br_false, fwd_vals, &plan_f, &merge_reprs)?;
    let vals_t = eval_small_pure_arm(fl, br_true, fwd_vals, &plan_t, &merge_reprs)?;
    let hdr = (cond, br_false, br_true);
    let out = (0..out_reprs.len())
        .map(|k| {
            select_ssa_slot(
                fl,
                hdr,
                (vals_t[k], vals_f[k]),
                (merge_reprs[k], out_reprs[k]),
            )
        })
        .collect();
    Ok(Some(out))
}

/// Checks whether the combined ALU cost of 4 fused `Gamma` arms fits the branchless cap.
#[inline]
#[must_use]
pub(crate) const fn fits_fused_branchless_budget(c: [usize; 4]) -> bool {
    c[0] + c[1] + c[2] + c[3] <= MAX_FUSED_COMBINED_ALU
}
