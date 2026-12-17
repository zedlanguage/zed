//! Guarded `FusedElse` prefix evaluation (`Shr`/`Shl`, checked `Add`/`Sub`) (`0` `unsafe`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::proof_opts::{ConstScalar, ModuleOptPlan};
use crate::ssa_ctrl::bind_region_params;
use crate::ssa_flat_mut_licm::FusedElse;
use crate::ssa_flat_vec::guard_step;
use crate::ssa_lower::{FuncLowerCtx, lower_region};
use crate::ssa_prim::{emit_const, emit_const_scalar, emit_prim};

pub(crate) const SHIFT_BITS_LIMIT: i64 = 64;

/// Resolves a statically known `0..64` constant shift count for `vid`, if any.
#[must_use]
pub(crate) fn const_shift_0_63(zir: &ZirModule, opt: &ModuleOptPlan, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    if let Some(ConstScalar::Int(k)) = opt.node(node).const_fold {
        return (0..SHIFT_BITS_LIMIT).contains(&k).then_some(k);
    }
    if let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Int(k)) = zir.const_val(cid)
    {
        return k.to_i64().filter(|n| (0..SHIFT_BITS_LIMIT).contains(n));
    }
    None
}

fn unbox_int_guarded(b: &mut FunctionBuilder<'_>, sv: SsaVal, slow_blk: Block) -> Option<Value> {
    match sv {
        SsaVal::I64(v) => Some(v),
        SsaVal::Word(t, p) => {
            let ok = b.ins().icmp_imm_s(IntCC::Equal, t, tag::INT as i64);
            guard_step(b, ok, slow_blk);
            Some(p)
        }
        _ => None,
    }
}

fn guard_no_ovf(b: &mut FunctionBuilder<'_>, of: Value, slow_blk: Block) {
    let next = b.create_block();
    b.ins().brif(of, slow_blk, &[], next, &[]);
    b.switch_to_block(next);
    b.seal_block(next);
}

fn try_emit_guarded_int_op<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    slow_blk: Block,
) -> Option<SsaVal> {
    let elide = fl.mctx.opt.node(nid).elide_overflow;
    let (&va, &vb) = (ins.first()?, ins.get(1)?);
    let (sva, svb) = (fl.val(va), fl.val(vb));
    let ck = const_shift_0_63(fl.mctx.zir, fl.mctx.opt, vb);
    let b = &mut fl.builder;
    let (a, bv) = (
        unbox_int_guarded(b, sva, slow_blk)?,
        unbox_int_guarded(b, svb, slow_blk)?,
    );
    let res = match op {
        PrimOp::Add if elide => b.ins().iadd(a, bv),
        PrimOp::Sub if elide => b.ins().isub(a, bv),
        PrimOp::Add => {
            let (r, of) = b.ins().sadd_overflow(a, bv);
            guard_no_ovf(b, of, slow_blk);
            r
        }
        PrimOp::Sub => {
            let (r, of) = b.ins().ssub_overflow(a, bv);
            guard_no_ovf(b, of, slow_blk);
            r
        }
        PrimOp::Shr => {
            if let Some(k) = ck {
                b.ins().sshr_imm_s(a, k)
            } else {
                let ok = b
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedLessThan, bv, SHIFT_BITS_LIMIT);
                guard_step(b, ok, slow_blk);
                b.ins().sshr(a, bv)
            }
        }
        PrimOp::Shl => {
            let r = if let Some(k) = ck {
                b.ins().ishl_imm_s(a, k)
            } else {
                let ok = b
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedLessThan, bv, SHIFT_BITS_LIMIT);
                guard_step(b, ok, slow_blk);
                b.ins().ishl(a, bv)
            };
            if !elide {
                let back = if let Some(k) = ck {
                    b.ins().sshr_imm_s(r, k)
                } else {
                    b.ins().sshr(r, bv)
                };
                let exact = b.ins().icmp(IntCC::Equal, back, a);
                guard_step(b, exact, slow_blk);
            }
            r
        }
        PrimOp::BitAnd => b.ins().band(a, bv),
        PrimOp::BitOr => b.ins().bor(a, bv),
        PrimOp::BitXor => b.ins().bxor(a, bv),
        _ => return None,
    };
    Some(SsaVal::I64(res))
}

/// Evaluates a `FusedElse` prefix (with optional `slow_blk` for guarded integer ops).
pub(crate) fn eval_fused_prefix<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    fwd_vals: &[SsaVal],
    nodes: &[NodeId],
    slow_blk: Option<Block>,
) -> Result<(), CodegenError> {
    let params = fl
        .mctx
        .zir
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.params.clone());
    for (&pvid, &val) in params.iter().zip(fwd_vals) {
        let conv = convert_repr(&mut fl.builder, val, fl.mctx.opt.repr(pvid));
        fl.set_val(pvid, conv);
    }
    for &nid in nodes {
        let nopt = fl.mctx.opt.node(nid);
        let (Some(kind), Some(&ovid)) = (
            (!nopt.is_dead)
                .then(|| fl.mctx.zir.nodes.get(nid).map(|n| n.kind))
                .flatten(),
            fl.mctx.zir.node_outputs(nid).and_then(|o| o.first()),
        ) else {
            continue;
        };
        let repr = fl.mctx.opt.repr(ovid);
        let val = if let Some(alias) = nopt.cse_alias {
            let v = fl.val(alias);
            convert_repr(&mut fl.builder, v, repr)
        } else if let Some(cs) = nopt.const_fold {
            emit_const_scalar(fl, cs, repr)
        } else {
            match kind {
                NodeKind::LoadParam { index } => {
                    let raw = params
                        .get(index as usize)
                        .map_or(SsaVal::Unit, |&p| fl.val(p));
                    convert_repr(&mut fl.builder, raw, repr)
                }
                NodeKind::Const(cid) => emit_const(fl, cid, Some(ovid), repr)?,
                NodeKind::Prim(op) => {
                    let ins = fl.mctx.zir.node_inputs(nid).unwrap_or(&[]).to_vec();
                    let is_flt = matches!(repr, ValRepr::UnboxedF64 | ValRepr::UnboxedF32);
                    if !is_flt
                        && let Some(sb) = slow_blk
                        && let Some(v) = try_emit_guarded_int_op(fl, nid, op, &ins, sb)
                    {
                        v
                    } else {
                        emit_prim(fl, nid, op, &ins, repr, nopt)?
                    }
                }
                _ => SsaVal::Unit,
            }
        };
        fl.set_val(ovid, val);
    }
    Ok(())
}

/// Joins the cold `prefix_slow_blk` (full un-fused `lower_region` fallback) with the tail op.
pub(crate) fn finish_guarded_prefix_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    fwd_vals: &[SsaVal],
    p_slow: Block,
    (merge_blk, bt, bp): (Block, Value, Value),
) -> Result<FusedElse, CodegenError> {
    let j = fl.builder.create_block();
    fl.builder.set_cold_block(j);
    fl.builder.append_block_param(j, types::I64);
    fl.builder.append_block_param(j, types::I64);
    fl.builder.ins().jump(j, &[bt.into(), bp.into()]);
    fl.builder.switch_to_block(p_slow);
    fl.builder.seal_block(p_slow);
    bind_region_params(fl, body, fwd_vals);
    let res = lower_region(fl, body)?;
    let (st, sp) = box_to_word(
        &mut fl.builder,
        res.first().copied().unwrap_or(SsaVal::Unit),
    );
    let b = &mut fl.builder;
    b.ins().jump(j, &[st.into(), sp.into()]);
    b.switch_to_block(j);
    b.seal_block(j);
    let ps = b.block_params(j);
    Ok(FusedElse::Guarded(merge_blk, ps[0], ps[1]))
}

pub(crate) fn prefix_needs_guard(zir: &ZirModule, opt: &ModuleOptPlan, prefix: &[NodeId]) -> bool {
    for &nid in prefix {
        let nopt = opt.node(nid);
        if nopt.is_dead || nopt.cse_alias.is_some() || nopt.const_fold.is_some() {
            continue;
        }
        let Some(NodeKind::Prim(op)) = zir.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let (outs, ins) = (
            zir.node_outputs(nid).unwrap_or(&[]),
            zir.node_inputs(nid).unwrap_or(&[]),
        );
        if outs
            .iter()
            .chain(ins)
            .any(|&v| opt.repr(v) == ValRepr::BoxedWord)
        {
            return true;
        }
        let is_flt = outs
            .first()
            .is_some_and(|&v| matches!(opt.repr(v), ValRepr::UnboxedF64 | ValRepr::UnboxedF32));
        let const_sh = ins
            .get(1)
            .and_then(|&v| const_shift_0_63(zir, opt, v))
            .is_some();
        match op {
            PrimOp::Add | PrimOp::Sub if !nopt.elide_overflow && !is_flt => return true,
            PrimOp::Shr if !const_sh => return true,
            PrimOp::Shl if !const_sh || !nopt.elide_overflow => return true,
            _ => {}
        }
    }
    false
}

/// Returns `true` when `ops` is empty or contains only `RcOp::Drop` of values
/// guaranteed to be unboxed non-heap scalars on the guarded `FusedElse` fast path.
pub(crate) fn rc_ops_only_nonheap_drops(ops: &[zed_zir::RcOp], nonheap: &[ValueId]) -> bool {
    ops.iter()
        .all(|op| matches!(op, zed_zir::RcOp::Drop(v) if nonheap.contains(v)))
}

/// Returns `true` if `nid` produces only unboxed non-heap scalars on the guarded fast path.
pub(crate) fn prefix_node_is_nonheap_on_fast_path(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    nid: NodeId,
) -> bool {
    let nopt = opt.node(nid);
    if nopt.is_dead || nopt.cse_alias.is_some() || nopt.const_fold.is_some() {
        return true;
    }
    let outs = zir.node_outputs(nid).unwrap_or(&[]);
    let all_unboxed = outs.iter().all(|&v| {
        matches!(
            opt.repr(v),
            ValRepr::UnboxedI64 | ValRepr::UnboxedF64 | ValRepr::UnboxedF32 | ValRepr::UnboxedBool
        )
    });
    if all_unboxed {
        return true;
    }
    matches!(
        zir.nodes.get(nid).map(|n| n.kind),
        Some(NodeKind::Prim(
            PrimOp::Add
                | PrimOp::Sub
                | PrimOp::Shr
                | PrimOp::Shl
                | PrimOp::BitAnd
                | PrimOp::BitOr
                | PrimOp::BitXor
                | PrimOp::BitNot
        ))
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_opts::NodeOptInfo;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec};

    #[test]
    fn const_shift_and_prefix_needs_guard_cover_all_ops() {
        let mut mb = ModuleBuilder::new();
        let sp = Span::synthetic();
        let mut it = Interner::new();
        let unk = EdgeFact::unknown();
        let pspec = [ParamSpec {
            name: None,
            fact: unk.clone(),
        }];
        let (_, r0, ps) = mb.begin_function(it.intern("f"), &pspec, true, sp).unwrap();
        let p0 = ps[0];
        let (n_c8, v_c8) = mb
            .emit_const(r0, ConstVal::Int(8.into()), unk.clone(), sp)
            .unwrap();
        let (n_add, v_add) = mb
            .emit_prim(r0, PrimOp::Add, &[p0, v_c8], unk.clone(), sp)
            .unwrap();
        let (n_sub, v_sub) = mb
            .emit_prim(r0, PrimOp::Sub, &[p0, v_c8], unk.clone(), sp)
            .unwrap();
        let (n_shr_dyn, v_shr) = mb
            .emit_prim(r0, PrimOp::Shr, &[p0, p0], unk.clone(), sp)
            .unwrap();
        let (n_shl_const, v_shl) = mb
            .emit_prim(r0, PrimOp::Shl, &[p0, v_c8], unk.clone(), sp)
            .unwrap();
        let (n_and, v_and) = mb
            .emit_prim(r0, PrimOp::BitAnd, &[p0, v_c8], unk, sp)
            .unwrap();
        mb.set_region_results(r0, &[v_and]).unwrap();
        let zir = mb.finish();

        let mut opt =
            crate::proof_opts::analyze_module_opts(&zir, &zed_zir::ModuleRcPlan::default(), false);
        assert_eq!(const_shift_0_63(&zir, &opt, p0), None);
        assert_eq!(const_shift_0_63(&zir, &opt, v_c8), Some(8));
        opt.node_opts.insert(
            n_c8,
            NodeOptInfo {
                const_fold: Some(ConstScalar::Int(12)),
                ..NodeOptInfo::default()
            },
        );
        assert_eq!(const_shift_0_63(&zir, &opt, v_c8), Some(12));
        opt.node_opts.insert(
            n_c8,
            NodeOptInfo {
                const_fold: Some(ConstScalar::Int(64)),
                ..NodeOptInfo::default()
            },
        );
        assert_eq!(const_shift_0_63(&zir, &opt, v_c8), None);

        let mut opt2 =
            crate::proof_opts::analyze_module_opts(&zir, &zed_zir::ModuleRcPlan::default(), false);
        for v in [p0, v_c8, v_add, v_sub, v_shr, v_shl, v_and] {
            opt2.val_reprs.insert(v, ValRepr::UnboxedI64);
        }
        assert!(prefix_needs_guard(&zir, &opt2, &[n_add]));
        assert!(prefix_needs_guard(&zir, &opt2, &[n_sub]));
        assert!(prefix_needs_guard(&zir, &opt2, &[n_shr_dyn]));
        assert!(prefix_needs_guard(&zir, &opt2, &[n_shl_const]));
        assert!(!prefix_needs_guard(&zir, &opt2, &[n_and]));
        assert!(rc_ops_only_nonheap_drops(&[zed_zir::RcOp::Drop(p0)], &[p0]));
        assert!(!rc_ops_only_nonheap_drops(&[zed_zir::RcOp::Dup(p0)], &[p0]));
        assert!(prefix_node_is_nonheap_on_fast_path(&zir, &opt2, n_add));

        assert!(prefix_node_is_nonheap_on_fast_path(&zir, &opt, n_c8));
        let mut func = cranelift_codegen::ir::Function::new();
        let mut fb_ctx = cranelift_frontend::FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let entry = b.create_block();
        let slow = b.create_block();
        b.switch_to_block(entry);
        b.seal_block(entry);
        let c1 = b.ins().iconst(types::I64, 1);
        let c2 = b.ins().iconst(types::I64, 2);
        assert!(unbox_int_guarded(&mut b, SsaVal::I64(c1), slow).is_some());
        assert!(unbox_int_guarded(&mut b, SsaVal::Word(c1, c2), slow).is_some());
        assert!(unbox_int_guarded(&mut b, SsaVal::Unit, slow).is_none());
        b.ins().jump(slow, &[]);
        b.switch_to_block(slow);
        b.seal_block(slow);
        b.ins().return_(&[]);
    }
}
