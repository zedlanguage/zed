//! Fast inline `PrimOp::ArrayPush` lowering for `FlatI64`, `FlatF64`, and boxed
//! `ObjTag::Array` (`Word`), plus static-array heap-tag guard helper (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::{
    ARRAY_PREALLOC_BOXED, ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, ObjTag, Word, tag,
};
use zed_zir::{NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_flat_vec::{
    FLAT_CAP_OFF, FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, FlatElemSsa, create_slow_merge,
    emit_flat_elem_store, finish_word_merge, guard_heap_pre, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;

const _: () = {
    assert!(std::mem::size_of::<Word>() == 16);
};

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

/// Classifies `val_v` into unboxed `FlatI64`/`FlatF64` when statically known,
/// or `None` when it should use the boxed `ObjTag::Array` + flat fallback fast path.
fn classify_unboxed_flat_elem<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    val_v: SsaVal,
    vvid: Option<ValueId>,
) -> Option<FlatElemSsa> {
    match val_v {
        SsaVal::I64(x) => return Some(FlatElemSsa::I64(x)),
        SsaVal::F64(x) => return Some(FlatElemSsa::F64(x)),
        SsaVal::Word(_, vp) => {
            if let Some(vid) = vvid
                && fl.mctx.opt.enabled
                && !fl
                    .mctx
                    .opt
                    .atom_tainted
                    .get(vid.index())
                    .copied()
                    .unwrap_or(true)
                && let Some(ZirType::Int) = fl.mctx.zir.edge_fact(vid).map(|f| &f.ty)
            {
                return Some(FlatElemSsa::I64(vp));
            }
        }
        _ => {}
    }
    None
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
        FlatElemSsa::I64(_) => ObjTag::FlatI64,
        FlatElemSsa::F64(_) => ObjTag::FlatF64,
        FlatElemSsa::Word(_, _) => ObjTag::Array,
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

/// Emits an inline `rc == 1 && len < cap` fast path for boxed `Word` pushes into
/// `ObjTag::Array` (16-byte `Word` stride, with self-cycle guard) and dynamically
/// boxed `Int`/`F64` pushes into `FlatI64`/`FlatF64`, falling back coldly on growth,
/// `rc > 1`, `PVec`, or self-push.
fn emit_boxed_array_push_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    (at, ap): (Value, Value),
    val_v: SsaVal,
    out_repr: ValRepr,
) -> SsaVal {
    let (vt, vp) = box_to_word(&mut fl.builder, val_v);
    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let mf = MachMemFlags::trusted();
    let ro = mf.with_readonly();

    guard_heap_pre(&mut fl.builder, at, None, slow_blk);
    crate::ssa_lower_ext::ssa_ump_elide::emit_ump_cow_guard_or_elide(
        fl,
        None,
        inputs.first().copied(),
        at,
        ap,
        false,
        slow_blk,
    );
    let b = &mut fl.builder;
    let len = b.ins().uload32(mf, ap, FLAT_LEN_OFF);
    let cap = b.ins().uload32(ro, ap, FLAT_CAP_OFF);
    let has_cap = b.ins().icmp(IntCC::UnsignedLessThan, len, cap);
    guard_step(b, has_cap, slow_blk);
    let obj_tag = b.ins().uload8(types::I64, ro, ap, FLAT_TAG_OFF);
    let is_arr = b
        .ins()
        .icmp_imm_s(IntCC::Equal, obj_tag, ObjTag::Array as i64);
    let (boxed_blk, flat_blk) = (b.create_block(), b.create_block());
    b.ins().brif(is_arr, boxed_blk, &[], flat_blk, &[]);

    b.switch_to_block(boxed_blk);
    b.seal_block(boxed_blk);
    let is_heap_v = b.ins().icmp_imm_s(IntCC::Equal, vt, tag::HEAP_PTR as i64);
    let is_same = b.ins().icmp(IntCC::Equal, vp, ap);
    let is_self = b.ins().band(is_heap_v, is_same);
    let not_self = b.ins().icmp_imm_s(IntCC::Equal, is_self, 0);
    guard_step(b, not_self, slow_blk);
    let boff = b.ins().ishl_imm_s(len, 4);
    let bptr = b.ins().iadd(ap, boff);
    b.ins().store(mf, vt, bptr, FLAT_DATA_OFF);
    b.ins().store(mf, vp, bptr, FLAT_DATA_OFF + 8);
    let next_b = b.ins().iadd_imm_s(len, 1);
    let next_b32 = b.ins().ireduce(types::I32, next_b);
    b.ins().store(mf, next_b32, ap, FLAT_LEN_OFF);
    b.ins()
        .jump(merge_blk, &[BlockArg::Value(at), BlockArg::Value(ap)]);

    b.switch_to_block(flat_blk);
    b.seal_block(flat_blk);
    let delta = b.ins().iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
    let is_flat = b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1);
    let exp_vt = b
        .ins()
        .iadd_imm_s(obj_tag, (tag::INT as i64) - (ObjTag::FlatI64 as i64));
    let vt_ok = b.ins().icmp(IntCC::Equal, vt, exp_vt);
    let flat_ok = b.ins().band(is_flat, vt_ok);
    guard_step(b, flat_ok, slow_blk);
    let foff = b.ins().ishl_imm_s(len, 3);
    let fptr = b.ins().iadd(ap, foff);
    b.ins().store(mf, vp, fptr, FLAT_DATA_OFF);
    let next_f = b.ins().iadd_imm_s(len, 1);
    let next_f32 = b.ins().ireduce(types::I32, next_f);
    b.ins().store(mf, next_f32, ap, FLAT_LEN_OFF);
    b.ins()
        .jump(merge_blk, &[BlockArg::Value(at), BlockArg::Value(ap)]);

    b.switch_to_block(slow_blk);
    b.seal_block(slow_blk);
    let (rt, rp) = call_array_push_slow_word(fl, at, ap, val_v);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    finish_word_merge(fl, merge_blk, out_repr)
}

/// Emits `PrimOp::ArrayPush` with an inline Perceus `rc == 1 && len < cap` fast path
/// for `FlatI64`, `FlatF64`, and boxed `ObjTag::Array` (`Word`), plus cold growth fallback.
pub(crate) fn emit_array_push_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let arr_v = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let val_v = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (at, ap) = box_to_word(&mut fl.builder, arr_v);
    if !fl.mctx.opt.enabled || !crate::ssa_flat_mut::in_hot_loop_or_small_module(fl) {
        let (rt, rp) = call_array_push_slow_word(fl, at, ap, val_v);
        return unbox_from_word(&mut fl.builder, out_repr, rt, rp);
    }
    let Some(elem) = classify_unboxed_flat_elem(fl, val_v, inputs.get(1).copied()) else {
        return emit_boxed_array_push_fast(fl, inputs, (at, ap), val_v, out_repr);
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
            let cap = fl
                .builder
                .ins()
                .uload32(mf.with_readonly(), ap, FLAT_CAP_OFF);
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

fn classify_prealloc_kind(
    zir: &ZirModule,
    opt: &crate::proof_opts::ModuleOptPlan,
    out_param: ValueId,
    elem_vid: ValueId,
) -> u8 {
    match opt.repr(elem_vid) {
        ValRepr::UnboxedF64 => return ARRAY_PREALLOC_FLAT_F64,
        ValRepr::UnboxedI64 => return ARRAY_PREALLOC_FLAT_I64,
        _ => {}
    }
    let untainted = !opt
        .atom_tainted
        .get(elem_vid.index())
        .copied()
        .unwrap_or(true);
    let ty = untainted
        .then(|| zir.edge_fact(elem_vid).map(|f| &f.ty))
        .flatten()
        .or_else(|| match zir.edge_fact(out_param).map(|f| &f.ty) {
            Some(ZirType::Array(inner)) => Some(inner.as_ref()),
            _ => None,
        });
    match ty {
        Some(ZirType::F64) => ARRAY_PREALLOC_FLAT_F64,
        Some(ZirType::Int) => ARRAY_PREALLOC_FLAT_I64,
        _ => ARRAY_PREALLOC_BOXED,
    }
}

pub(crate) fn release_replaced_empty_array<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    old_val: SsaVal,
) {
    let (ot, op) = box_to_word(&mut fl.builder, old_val);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ot, tag::HEAP_PTR as i64);
    let (drop_blk, cont_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.ins().brif(is_heap, drop_blk, &[], cont_blk, &[]);
    fl.builder.switch_to_block(drop_blk);
    fl.builder.seal_block(drop_blk);
    let dec = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.dec_rc, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, ot, op]);
    fl.builder.ins().jump(cont_blk, &[]);
    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}

fn push_elem_of(zir: &ZirModule, arr_vid: ValueId, cand_vid: ValueId) -> Option<ValueId> {
    let nid = crate::ssa_loop_prealloc::origin_node(zir, cand_vid)?;
    if !matches!(
        zir.nodes.get(nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::ArrayPush))
    ) {
        return None;
    }
    let pins = zir.node_inputs(nid).unwrap_or(&[]);
    (pins.len() == 2 && pins[0] == arr_vid).then_some(pins[1])
}

pub(crate) fn extract_push_kind_from_next(
    zir: &ZirModule,
    opt: &crate::proof_opts::ModuleOptPlan,
    pvid: ValueId,
    nvid: ValueId,
) -> Option<u8> {
    if let Some(ev) = push_elem_of(zir, pvid, nvid) {
        return Some(classify_prealloc_kind(zir, opt, pvid, ev));
    }
    let Some(ValueOrigin::NodeOutput { node, index }) = zir.values.get(nvid).map(|v| v.origin)
    else {
        return None;
    };
    let NodeKind::Gamma { branches } = zir.nodes.get(node)?.kind else {
        return None;
    };
    let fwd = zir.node_inputs(node)?.get(1..)?;
    let mut found: Option<u8> = None;
    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
        let breg = zir.regions.get(br)?;
        let &bres = breg.results.get(index as usize)?;
        let alias = fwd
            .iter()
            .position(|&v| v == pvid)
            .and_then(|pos| breg.params.get(pos).copied())
            .unwrap_or(pvid);
        if bres == alias || bres == pvid {
            continue;
        }
        let ev = push_elem_of(zir, alias, bres).or_else(|| push_elem_of(zir, pvid, bres))?;
        let k = classify_prealloc_kind(zir, opt, pvid, ev);
        found = Some(if found.is_some_and(|p| p != k) {
            ARRAY_PREALLOC_BOXED
        } else {
            k
        });
    }
    found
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
