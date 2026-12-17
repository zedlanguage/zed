//! Fast inline `PrimOp::ArrayPush` lowering and static-array heap-tag guard
//! helper (`Wave O21`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::tag;
use zed_zir::{NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_vec::{
    FLAT_CAP_OFF, FLAT_LEN_OFF, FlatElemSsa, create_slow_merge, emit_flat_elem_store,
    finish_word_merge, guard_heap_pre, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;

/// Returns `true` when `vid` is a non-tainted, non-fresh-alloc `ZirType::Array(_)`.
#[must_use]
pub(crate) fn is_guaranteed_heap_array(
    opt: &crate::proof_opts::ModuleOptPlan,
    zir: &ZirModule,
    vid: ValueId,
) -> bool {
    let ok_ty = opt.enabled
        && !opt.atom_tainted.get(vid.index()).copied().unwrap_or(true)
        && zir
            .edge_fact(vid)
            .is_some_and(|f| matches!(f.ty, ZirType::Array(_)));
    let fresh = matches!(
        zir.values.get(vid).map(|d| d.origin),
        Some(ValueOrigin::NodeOutput { node, .. })
            if matches!(
                zir.nodes.get(node).map(|n| n.kind),
                Some(NodeKind::Prim(
                    PrimOp::ArrayMake | PrimOp::ArrayPush | PrimOp::ArraySlice | PrimOp::ArrayConcat
                ))
            )
    );
    ok_ty && !fresh
}

fn call_array_push_slow_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    at: Value,
    ap: Value,
    val_v: SsaVal,
) -> (Value, Value) {
    let (vt, vp) = box_to_word(&mut fl.builder, val_v);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.coll.pvec_push, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, at, ap, vt, vp]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

/// Emits `PrimOp::ArrayPush` with an inline Perceus `rc == 1 && len < cap`
/// `FlatI64`/`FlatF64` fast path and cold growth/promotion fallback.
fn classify_push_elem<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    val_v: SsaVal,
    vvid: Option<ValueId>,
) -> Option<FlatElemSsa> {
    if let (SsaVal::Word(_, vp), Some(vid)) = (val_v, vvid)
        && fl.mctx.opt.enabled
        && !fl
            .mctx
            .opt
            .atom_tainted
            .get(vid.index())
            .copied()
            .unwrap_or(true)
        && matches!(
            fl.mctx.zir.edge_fact(vid).map(|f| &f.ty),
            Some(ZirType::Int)
        )
    {
        return Some(FlatElemSsa::I64(vp));
    }
    FlatElemSsa::from_ssa(val_v)
}

fn try_emit_fast_loop_push<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    at: Value,
    ap: Value,
    elem: FlatElemSsa,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let pvid = inputs.first()?;
    if !fl.mctx.ext.o15b.fast_loop_pushes.contains(pvid) {
        return None;
    }
    let g = fl.mctx.ext.o15b.fast_push_guards.get(pvid).copied()?;
    let SsaVal::I64(iv) = fl.val(g.iv_pvid) else {
        return None;
    };
    let elem_tag = match elem {
        FlatElemSsa::I64(_) => zed_rt::ObjTag::FlatI64,
        FlatElemSsa::F64(_) => zed_rt::ObjTag::FlatF64,
        FlatElemSsa::Word(_, _) => zed_rt::ObjTag::Array,
    };
    if g.want_tag != elem_tag {
        return None;
    }
    if fl.mctx.ext.o15b.fast_loop_opt.capture_push.is_some() {
        let raw = match elem {
            FlatElemSsa::I64(v) | FlatElemSsa::Word(_, v) => v,
            FlatElemSsa::F64(v) => crate::abi_map::canonicalize_f64_ssa(&mut fl.builder, v),
        };
        fl.mctx.ext.o15b.fast_loop_opt.capture_push = Some(Some(raw));
        return Some(unbox_from_word(&mut fl.builder, out_repr, at, ap));
    }
    if let Some(&write_base) = fl.mctx.ext.o15b.fast_loop_opt.pinned_push_bases.get(pvid) {
        let off = fl.builder.ins().ishl_imm_s(iv, 3);
        let ptr = fl.builder.ins().iadd(write_base, off);
        let mf = MachMemFlags::trusted();
        match elem {
            FlatElemSsa::I64(v) | FlatElemSsa::Word(_, v) => {
                fl.builder.ins().store(mf, v, ptr, 0);
            }
            FlatElemSsa::F64(v) => {
                let canon = crate::abi_map::canonicalize_f64_ssa(&mut fl.builder, v);
                fl.builder.ins().store(mf, canon, ptr, 0);
            }
        }
        return Some(unbox_from_word(&mut fl.builder, out_repr, at, ap));
    }
    let idx = fl.builder.ins().iadd(g.base_off, iv);
    let off = fl.builder.ins().ishl_imm_s(idx, 3);
    let ptr = fl.builder.ins().iadd(ap, off);
    emit_flat_elem_store(&mut fl.builder, ptr, elem);
    Some(unbox_from_word(&mut fl.builder, out_repr, at, ap))
}

pub(crate) fn emit_array_push_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let arr_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let val_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (at, ap) = box_to_word(&mut fl.builder, arr_v);
    let Some(elem) = classify_push_elem(fl, val_v, inputs.get(1).copied())
        .filter(|_| crate::ssa_flat_mut::in_hot_loop_or_small_module(fl))
    else {
        let (rt, rp) = call_array_push_slow_word(fl, at, ap, val_v);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    };
    if let Some(res) = try_emit_fast_loop_push(fl, inputs, at, ap, elem, out_repr) {
        return res;
    }
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let mf = MachMemFlags::trusted();
    let len =
        if let Some(l) = crate::ssa_o15b_push::try_fast_push_len(fl, inputs, elem, ap, slow_blk) {
            l
        } else {
            guard_heap_pre(&mut fl.builder, at, None, slow_blk);
            crate::ssa_lower_ext::ssa_ump_elide::guard_uniq_and_tag_ump(
                fl,
                None,
                inputs.first().copied(),
                at,
                ap,
                elem,
                slow_blk,
            );
            let l = fl.builder.ins().uload32(mf, ap, FLAT_LEN_OFF);
            let cap = fl.builder.ins().uload32(mf, ap, FLAT_CAP_OFF);
            let has_cap = fl.builder.ins().icmp(IntCC::UnsignedLessThan, l, cap);
            guard_step(&mut fl.builder, has_cap, slow_blk);
            l
        };
    let off = fl.builder.ins().ishl_imm_s(len, 3);
    let ptr = fl.builder.ins().iadd(ap, off);
    emit_flat_elem_store(&mut fl.builder, ptr, elem);
    let next_len64 = fl.builder.ins().iadd_imm_s(len, 1);
    let next_len32 = fl.builder.ins().ireduce(types::I32, next_len64);
    fl.builder.ins().store(mf, next_len32, ap, FLAT_LEN_OFF);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(at), BlockArg::Value(ap)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_array_push_slow_word(fl, at, ap, val_v);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    finish_word_merge(fl, merge_blk, out_repr)
}

pub(crate) fn extract_fused_index(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    idx_v: SsaVal,
    elide_bounds: bool,
) -> (Option<Value>, Value, bool) {
    match idx_v {
        SsaVal::I64(i) => (None, i, elide_bounds),
        _ => {
            let (it, ip) = box_to_word(b, idx_v);
            (
                Some(b.ins().icmp_imm_s(IntCC::Equal, it, tag::INT as i64)),
                ip,
                false,
            )
        }
    }
}

pub(crate) fn extract_fused_elem(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    v: SsaVal,
) -> FlatElemSsa {
    match v {
        SsaVal::I64(x) => FlatElemSsa::I64(x),
        SsaVal::F64(x) => FlatElemSsa::F64(x),
        _ => {
            let (vt, vp) = box_to_word(b, v);
            FlatElemSsa::Word(vt, vp)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ModuleRcPlan};

    #[test]
    fn is_guaranteed_heap_array_rejects_fresh_alloc_and_accepts_other_node_output() {
        let sp = Span::synthetic();
        let mut it = Interner::new();
        let mut mb = ModuleBuilder::new();
        let (_, r0, _) = mb
            .begin_function(it.intern("f"), &[], true, sp)
            .expect("fn");
        let arr_fact = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let (_, v_make) = mb
            .emit_prim(r0, PrimOp::ArrayMake, &[], arr_fact.clone(), sp)
            .expect("make");
        let (_, v_set) = mb
            .emit_prim(r0, PrimOp::ArraySet, &[], arr_fact, sp)
            .expect("set");
        mb.set_region_results(r0, &[v_set]).expect("res");
        let zir = mb.finish();
        let rc = ModuleRcPlan::default();
        let mut opt = crate::proof_opts::analyze_module_opts(&zir, &rc, true);
        opt.atom_tainted = vec![false; zir.values.len()];
        assert!(!is_guaranteed_heap_array(&opt, &zir, v_make));
        assert!(is_guaranteed_heap_array(&opt, &zir, v_set));
    }

    #[test]
    fn extract_fused_elem_handles_i64_f64_and_boxed_words() {
        let mut func = cranelift_codegen::ir::Function::new();
        let mut fb_ctx = cranelift_frontend::FunctionBuilderContext::new();
        let mut b = cranelift_frontend::FunctionBuilder::new(&mut func, &mut fb_ctx);
        let blk = b.create_block();
        b.switch_to_block(blk);
        b.seal_block(blk);
        let i_v = b.ins().iconst(types::I64, 7);
        let f_v = b.ins().f64const(1.5);
        let b_v = b.ins().iconst(types::I8, 1);
        assert!(matches!(
            extract_fused_elem(&mut b, SsaVal::I64(i_v)),
            FlatElemSsa::I64(_)
        ));
        assert!(matches!(
            extract_fused_elem(&mut b, SsaVal::F64(f_v)),
            FlatElemSsa::F64(_)
        ));
        assert!(matches!(
            extract_fused_elem(&mut b, SsaVal::Bool(b_v)),
            FlatElemSsa::Word(_, _)
        ));
        b.ins().return_(&[]);
    }
}
