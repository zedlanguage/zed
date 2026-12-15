//! Critical-path `min` reassociation for loop-carried `UnboxedI64` `Gamma`
//! recurrences (`0` `unsafe`).
//!
//! Applies two exact integer identities (guarded by `opt.elide_overflow` on
//! distributed `Add` nodes):
//! - `min(a, b) + c == min(a + c, b + c)`
//! - `min(min(a, b), c) == min(min(a, c), b)`
//!
//! When a `min`-chain inside a `Theta` body combines `>= 2` loop-independent
//! terms with a loop-carried `Theta` parameter `p` (e.g., DP `left' =
//! min(min(min(up, left) + 1, diag + cost), cap)`), folds all loop-independent
//! terms first off the critical path and folds the loop-carried term last,
//! shrinking the loop-carried latency chain to a single `add + cmp + cmovl`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncLowerCtx;

const MAX_MIN_TERMS: usize = 6;
const MAX_MIN_DEPTH: usize = 6;

/// One leaf term in a flattened `min` chain: `base` or `base + offset` (no-overflow `i64`).
#[derive(Clone, Copy)]
struct MinTerm {
    base: ValueId,
    offset: Option<ValueId>,
    is_carried: bool,
}

/// Attempts to emit a critical-path-reassociated branchless `min` for a 2-branch
/// `UnboxedI64` `Gamma` inside a `Theta` body.
pub(crate) fn try_emit_reassoc_min_gamma<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sel_vid: ValueId,
    br_ids: &[RegionId],
    fwd_vids: &[ValueId],
    out_reprs: &[ValRepr],
) -> Option<SsaVal> {
    if fl.mctx.ext.theta_depth == 0 || !fl.mctx.opt.enabled {
        return None;
    }
    let ([br_false, br_true], &[ValRepr::UnboxedI64]) = (br_ids, out_reprs) else {
        return None;
    };
    let (a, b) = match_min_gamma_parts(fl.mctx.zir, sel_vid, *br_false, *br_true, fwd_vids)?;
    let theta_rid = fl.mctx.zir.values.get(sel_vid)?.region;
    if fl.mctx.zir.regions.get(theta_rid)?.kind != zed_zir::RegionKind::ThetaBody {
        return None;
    }

    let mut terms = Vec::with_capacity(MAX_MIN_TERMS);
    collect_min_terms(fl, a, None, theta_rid, 0, &mut terms)?;
    collect_min_terms(fl, b, None, theta_rid, 0, &mut terms)?;
    if terms.len() < 3 {
        return None;
    }
    let indep_count = terms.iter().filter(|t| !t.is_carried).count();
    let carried_count = terms.len() - indep_count;
    if carried_count == 0 || indep_count < 2 {
        return None;
    }

    // Fold all loop-independent terms first (off the loop-carried critical path),
    // then fold loop-carried terms last.
    let mut acc: Option<Value> = None;
    for t in &terms {
        if let Some(off) = t.offset
            && !no_i64_add_overflow(fl.mctx.zir, t.base, off)
        {
            return None;
        }
    }
    for t in terms.iter().filter(|t| !t.is_carried) {
        let v = eval_min_term(fl, *t)?;
        acc = Some(match acc {
            None => v,
            Some(cur) => emit_i64_min(fl, cur, v),
        });
    }
    for t in terms.iter().filter(|t| t.is_carried) {
        let v = eval_min_term(fl, *t)?;
        acc = Some(acc.map_or(v, |cur| emit_i64_min(fl, cur, v)));
    }
    acc.map(SsaVal::I64)
}

fn value_i64_bounds(zir: &ZirModule, vid: ValueId) -> Option<(i64, i64)> {
    if let Some(iv) = zir
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref())
        && let (Some(lo), Some(hi)) = (
            iv.lo.as_ref().and_then(zed_num::Int::to_i64),
            iv.hi.as_ref().and_then(zed_num::Int::to_i64),
        )
    {
        return Some((lo, hi));
    }
    if let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin)
        && let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind)
        && let Some(zed_zir::ConstVal::Int(n)) = zir.consts.get(cid)
        && let Some(v) = n.to_i64()
    {
        return Some((v, v));
    }
    None
}

fn no_i64_add_overflow(zir: &ZirModule, a: ValueId, b: ValueId) -> bool {
    let (Some((lo_a, hi_a)), Some((lo_b, hi_b))) =
        (value_i64_bounds(zir, a), value_i64_bounds(zir, b))
    else {
        return false;
    };
    let sum_lo = i128::from(lo_a) + i128::from(lo_b);
    let sum_hi = i128::from(hi_a) + i128::from(hi_b);
    sum_lo >= i128::from(i64::MIN) && sum_hi <= i128::from(i64::MAX)
}

fn eval_min_term<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, t: MinTerm) -> Option<Value> {
    let SsaVal::I64(base_v) = fl.val(t.base) else {
        return None;
    };
    match t.offset {
        None => Some(base_v),
        Some(off_id) => {
            let SsaVal::I64(off_v) = fl.val(off_id) else {
                return None;
            };
            Some(fl.builder.ins().iadd(base_v, off_v))
        }
    }
}

fn emit_i64_min<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, a: Value, b: Value) -> Value {
    let lt = fl.builder.ins().icmp(IntCC::SignedLessThan, a, b);
    fl.builder.ins().select(lt, a, b)
}

fn collect_min_terms<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    pending_add: Option<ValueId>,
    theta_rid: RegionId,
    depth: usize,
    out: &mut Vec<MinTerm>,
) -> Option<()> {
    if out.len() >= MAX_MIN_TERMS || depth >= MAX_MIN_DEPTH {
        return None;
    }
    let zir = fl.mctx.zir;
    if fl.mctx.opt.repr(vid) != ValRepr::UnboxedI64 {
        return None;
    }
    if let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin)
        && let Some(n) = zir.nodes.get(node)
    {
        match n.kind {
            NodeKind::Gamma { branches } => {
                if let Some([br_f, br_t]) = zir.gamma_branches(branches)
                    && let Some((&sel, fwd)) = zir.node_inputs(node).and_then(|s| s.split_first())
                    && let Some((x, y)) = match_min_gamma_parts(zir, sel, *br_f, *br_t, fwd)
                {
                    collect_min_terms(fl, x, pending_add, theta_rid, depth + 1, out)?;
                    return collect_min_terms(fl, y, pending_add, theta_rid, depth + 1, out);
                }
            }
            NodeKind::Prim(PrimOp::Add)
                if pending_add.is_none() && fl.mctx.opt.node(node).elide_overflow =>
            {
                if let Some([x, y]) = zir.node_inputs(node) {
                    if is_min_gamma_val(zir, *x) && fl.mctx.opt.repr(*y) == ValRepr::UnboxedI64 {
                        return collect_min_terms(fl, *x, Some(*y), theta_rid, depth + 1, out);
                    }
                    if is_min_gamma_val(zir, *y) && fl.mctx.opt.repr(*x) == ValRepr::UnboxedI64 {
                        return collect_min_terms(fl, *y, Some(*x), theta_rid, depth + 1, out);
                    }
                }
            }
            _ => {}
        }
    }
    let is_carried = is_theta_carried_term(zir, vid, theta_rid)
        || pending_add.is_some_and(|off| is_theta_carried_term(zir, off, theta_rid));
    out.push(MinTerm {
        base: vid,
        offset: pending_add,
        is_carried,
    });
    Some(())
}

fn is_theta_carried_term(zir: &ZirModule, vid: ValueId, theta_rid: RegionId) -> bool {
    let Some(origin) = zir.values.get(vid).map(|v| v.origin) else {
        return false;
    };
    match origin {
        ValueOrigin::RegionParam { region, .. } => region == theta_rid,
        ValueOrigin::NodeOutput { node, .. } => {
            matches!(
                zir.nodes.get(node).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::Add | PrimOp::Sub))
            ) && zir.node_inputs(node).unwrap_or(&[]).iter().any(|&op| {
                matches!(
                    zir.values.get(op).map(|v| v.origin),
                    Some(ValueOrigin::RegionParam { region, .. }) if region == theta_rid
                )
            })
        }
    }
}

fn is_min_gamma_val(zir: &ZirModule, vid: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin) else {
        return false;
    };
    let Some(NodeKind::Gamma { branches }) = zir.nodes.get(node).map(|n| n.kind) else {
        return false;
    };
    let (Some([br_f, br_t]), Some((&sel, fwd))) = (
        zir.gamma_branches(branches),
        zir.node_inputs(node).and_then(|s| s.split_first()),
    ) else {
        return false;
    };
    match_min_gamma_parts(zir, sel, *br_f, *br_t, fwd).is_some()
}

fn match_min_gamma_parts(
    zir: &ZirModule,
    sel: ValueId,
    br_false: RegionId,
    br_true: RegionId,
    fwd: &[ValueId],
) -> Option<(ValueId, ValueId)> {
    let false_v = pure_param_result(zir, br_false, fwd)?;
    let true_v = pure_param_result(zir, br_true, fwd)?;
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(sel).map(|v| v.origin) else {
        return None;
    };
    let (Some(NodeKind::Prim(op)), [lhs, rhs]) = (
        zir.nodes.get(node).map(|n| n.kind),
        zir.node_inputs(node).unwrap_or(&[]),
    ) else {
        return None;
    };
    let is_min = matches!(op, PrimOp::Lt | PrimOp::Le)
        && same_pure_expr(zir, *lhs, true_v)
        && same_pure_expr(zir, *rhs, false_v)
        || matches!(op, PrimOp::Gt | PrimOp::Ge)
            && same_pure_expr(zir, *lhs, false_v)
            && same_pure_expr(zir, *rhs, true_v);
    is_min.then_some((true_v, false_v))
}

fn same_pure_expr(zir: &ZirModule, a: ValueId, b: ValueId) -> bool {
    if a == b {
        return true;
    }
    let (
        Some(ValueOrigin::NodeOutput { node: na, .. }),
        Some(ValueOrigin::NodeOutput { node: nb, .. }),
    ) = (
        zir.values.get(a).map(|v| v.origin),
        zir.values.get(b).map(|v| v.origin),
    )
    else {
        return false;
    };
    let (Some(ka), Some(kb)) = (
        zir.nodes.get(na).map(|n| n.kind),
        zir.nodes.get(nb).map(|n| n.kind),
    ) else {
        return false;
    };
    match (ka, kb) {
        (NodeKind::Const(ca), NodeKind::Const(cb)) => zir.consts.get(ca) == zir.consts.get(cb),
        (NodeKind::Prim(pa @ (PrimOp::Add | PrimOp::Sub)), NodeKind::Prim(pb)) if pa == pb => {
            let (Some(&[a0, a1]), Some(&[b0, b1])) = (zir.node_inputs(na), zir.node_inputs(nb))
            else {
                return false;
            };
            (same_pure_expr(zir, a0, b0) && same_pure_expr(zir, a1, b1))
                || (pa == PrimOp::Add && same_pure_expr(zir, a0, b1) && same_pure_expr(zir, a1, b0))
        }
        _ => false,
    }
}

fn pure_param_result(zir: &ZirModule, br: RegionId, fwd: &[ValueId]) -> Option<ValueId> {
    let reg = zir.regions.get(br)?;
    if !reg.nodes.is_empty() || reg.results.len() != 1 {
        return None;
    }
    let rv = reg.results[0];
    if let Some(ValueOrigin::RegionParam { region, index }) = zir.values.get(rv).map(|v| v.origin)
        && region == br
    {
        return fwd.get(index as usize).copied();
    }
    zir.values
        .get(rv)
        .is_some_and(|v| v.region != br)
        .then_some(rv)
}

/// Writes unboxed `FlatI64`/`FlatF64` seed elements directly into a freshly
/// preallocated flat array header, bypassing per-element `inc_rc` and `pvec_push`.
pub(crate) fn try_emit_inline_flat_seed_stores<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    kind: u8,
    at: Value,
    ap: Value,
    seed_elems: &[ValueId],
) -> bool {
    let (want_tag, vals): (u8, Vec<Value>) = match kind {
        zed_rt::ARRAY_PREALLOC_FLAT_I64 => {
            let mut v = Vec::with_capacity(seed_elems.len());
            for &ev in seed_elems {
                let SsaVal::I64(x) = fl.val(ev) else {
                    return false;
                };
                v.push(x);
            }
            (zed_rt::ObjTag::FlatI64 as u8, v)
        }
        zed_rt::ARRAY_PREALLOC_FLAT_F64 => {
            let mut v = Vec::with_capacity(seed_elems.len());
            for &ev in seed_elems {
                let SsaVal::F64(x) = fl.val(ev) else {
                    return false;
                };
                v.push(crate::abi_map::canonicalize_f64_ssa(&mut fl.builder, x));
            }
            (zed_rt::ObjTag::FlatF64 as u8, v)
        }
        _ => return false,
    };
    let flags = MachMemFlags::trusted();
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, at, zed_rt::tag::HEAP_PTR as i64);
    let fast_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    fl.builder.ins().brif(is_heap, fast_blk, &[], done_blk, &[]);
    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let tag_v = fl.builder.ins().uload8(types::I64, flags, ap, FLAT_TAG_OFF);
    let tag_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, tag_v, i64::from(want_tag));
    let cap_v = fl.builder.ins().uload32(flags, ap, FLAT_CAP_OFF);
    let cap_ok =
        fl.builder
            .ins()
            .icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, cap_v, vals.len() as i64);
    let ok = fl.builder.ins().band(tag_ok, cap_ok);
    let write_blk = fl.builder.create_block();
    fl.builder.ins().brif(ok, write_blk, &[], done_blk, &[]);
    fl.builder.switch_to_block(write_blk);
    fl.builder.seal_block(write_blk);
    for (idx, val) in vals.iter().copied().enumerate() {
        let off = FLAT_DATA_OFF + (idx as i32) * 8;
        fl.builder.ins().store(flags, val, ap, off);
    }
    let len_v = fl.builder.ins().iconst(types::I32, vals.len() as i64);
    fl.builder.ins().store(flags, len_v, ap, FLAT_LEN_OFF);
    fl.builder.ins().jump(done_blk, &[]);
    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
    true
}

#[cfg(test)]
mod bounds_tests {
    use super::*;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, RegionKind,
        ZirType,
    };

    #[test]
    fn min_reassoc_bounds_pure_expr_carried_and_gt_gamma() {
        let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
        let fi = EdgeFact::typed(ZirType::Int);
        let fb = EdgeFact::typed(ZirType::Bool);
        let safe = fi
            .clone()
            .with_domain(DomainSummary::from_interval(IntInterval::closed(
                Int::from(0),
                Int::from(100),
            )));
        let near = fi
            .clone()
            .with_domain(DomainSummary::from_interval(IntInterval::closed(
                Int::from(0),
                Int::from(i64::MAX),
            )));
        let ps_in = [
            ParamSpec::new(safe),
            ParamSpec::new(near),
            ParamSpec::new(fi.clone()),
        ];
        let (_, r, ps) = b
            .begin_function(it.intern("f"), &ps_in, false, sp)
            .expect("fn");
        let (tb, tps) = b
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi.clone())])
            .expect("tb");
        let c1a = b
            .emit_const(tb, ConstVal::Int(Int::from(1)), fi.clone(), sp)
            .expect("c1a")
            .1;
        let c1b = b
            .emit_const(tb, ConstVal::Int(Int::from(1)), fi.clone(), sp)
            .expect("c1b")
            .1;
        let c2 = b
            .emit_const(tb, ConstVal::Int(Int::from(2)), fi.clone(), sp)
            .expect("c2")
            .1;
        let add1 = b
            .emit_prim(tb, PrimOp::Add, &[tps[0], c1a], fi.clone(), sp)
            .expect("add1")
            .1;
        let add2 = b
            .emit_prim(tb, PrimOp::Add, &[c1b, tps[0]], fi.clone(), sp)
            .expect("add2")
            .1;
        let sub1 = b
            .emit_prim(tb, PrimOp::Sub, &[ps[0], c1a], fi.clone(), sp)
            .expect("sub1")
            .1;
        let sub2 = b
            .emit_prim(tb, PrimOp::Sub, &[ps[0], c1b], fi.clone(), sp)
            .expect("sub2")
            .1;
        let mul1 = b
            .emit_prim(tb, PrimOp::Mul, &[ps[0], c2], fi.clone(), sp)
            .expect("mul1")
            .1;
        let gt = b
            .emit_prim(tb, PrimOp::Gt, &[add1, sub1], fb.clone(), sp)
            .expect("gt")
            .1;
        let (bf, bfp) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])
            .expect("bf");
        b.set_region_results(bf, &[bfp[0]]).expect("bf res");
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("bt");
        b.set_region_results(bt, &[sub2]).expect("bt res");
        let g_out = b
            .emit_gamma(tb, gt, &[add2], &[bf, bt], std::slice::from_ref(&fi), sp)
            .expect("gamma")
            .1;
        let dn = b
            .emit_const(tb, ConstVal::Bool(false), fb, sp)
            .expect("dn")
            .1;
        b.set_region_results(tb, &[dn, g_out[0]]).expect("tb res");
        let th = b
            .emit_theta(r, tb, &[ps[0]], std::slice::from_ref(&fi), sp)
            .expect("theta")
            .1;
        b.set_region_results(r, &[th[0]]).expect("r res");
        let m = b.finish();
        assert!(no_i64_add_overflow(&m, ps[0], c1a));
        assert!(!no_i64_add_overflow(&m, ps[1], c1a) && !no_i64_add_overflow(&m, ps[2], c1a));
        assert!(same_pure_expr(&m, c1a, c1b) && !same_pure_expr(&m, c1a, c2));
        assert!(same_pure_expr(&m, add1, add2) && same_pure_expr(&m, sub1, sub2));
        assert!(!same_pure_expr(&m, add1, mul1) && !same_pure_expr(&m, ps[0], add1));
        assert!(is_theta_carried_term(&m, tps[0], tb) && is_theta_carried_term(&m, add1, tb));
        assert!(!is_theta_carried_term(&m, sub1, tb) && !is_theta_carried_term(&m, ps[0], tb));
        assert!(is_min_gamma_val(&m, g_out[0]) && !is_min_gamma_val(&m, add1));
        assert!(!is_min_gamma_val(&m, ps[0]));
        assert_eq!(
            match_min_gamma_parts(&m, gt, bf, bt, &[add2]),
            Some((sub2, add2))
        );
    }
}
