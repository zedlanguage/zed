//! Wave O15-B preallocated `Theta` fast-push lowering (`0` `unsafe`):
//! - Preallocates small non-empty seed `ArrayMake([e0..ek])` (`1 <= k <= 4`)
//!   `Theta` loop builders.
//! - Installs preheader-verified `FastPushGuard`s with induction-derived
//!   `base_off = init_len - iv0`, eliminating per-iteration `len` loads and
//!   store-to-load forwarding stalls on unconditional single-use `ArrayPush`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::{ARRAY_PREALLOC_BOXED, ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, ObjTag, tag};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_flat_vec::{FLAT_CAP_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncLowerCtx;

const MAX_SEED_ARRAY_LEN: usize = 4;

/// Active single-use preallocated `FlatI64`/`FlatF64` fast-push guard for a `Theta` param.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FastPushGuard {
    pub(crate) fast_ok: Value,
    pub(crate) want_tag: ObjTag,
    pub(crate) iv_pvid: ValueId,
    pub(crate) base_off: Value,
}

/// Restoration token returned by [`setup_prealloc_fast_pushes`].
pub(crate) struct FastPushScope {
    saved: Vec<ValueId>,
}

/// Restores prior fast-push entries after lowering a `Theta` body.
pub(crate) fn restore_fast_pushes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    scope: FastPushScope,
) {
    for vid in scope.saved.into_iter().rev() {
        fl.mctx.ext.o15b.fast_push_guards.remove(&vid);
    }
}

/// Preallocates small non-empty seed `ArrayMake([e0..ek])` (`1 <= k <= 4`)
/// `Theta` loop builders and installs preheader-verified `FastPushGuard`s for
/// single-use preallocated `FlatI64`/`FlatF64` loop builders.
pub(crate) fn setup_prealloc_fast_pushes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &mut [SsaVal],
) -> FastPushScope {
    if !fl.mctx.opt.enabled {
        return FastPushScope { saved: Vec::new() };
    }
    let zir = fl.mctx.zir;
    let Some((iv_idx, bound_vid, inclusive, next_vids)) =
        detect_simple_induction(zir, body, body_params)
    else {
        return FastPushScope { saved: Vec::new() };
    };
    let iv_pvid = body_params[iv_idx];
    let Some(SsaVal::I64(iv0)) = init_vals.get(iv_idx).copied() else {
        return FastPushScope { saved: Vec::new() };
    };
    let Some(bound_v) = resolve_bound_i64(fl, body_params, init_vals, bound_vid) else {
        return FastPushScope { saved: Vec::new() };
    };
    let trips = compute_trip_count(fl, iv0, bound_v, inclusive);
    let mut saved = Vec::new();
    for (idx, (&inp, (&pvid, &nvid))) in inputs
        .iter()
        .zip(body_params.iter().zip(next_vids.iter()))
        .enumerate()
    {
        let Some(seed_elems) = small_array_make_elems(zir, inp) else {
            continue;
        };
        let Some(push_nid) = single_array_push_use(zir, body, pvid, nvid) else {
            continue;
        };
        let Some(elem_vid) = zir.node_inputs(push_nid).and_then(|s| s.get(1).copied()) else {
            continue;
        };
        let kind = classify_flat_kind(zir, fl.mctx.opt, pvid, elem_vid);
        if !seed_elems.is_empty() {
            prealloc_seeded_array(fl, idx, kind, &seed_elems, trips, init_vals);
        }
        let want_tag = match kind {
            ARRAY_PREALLOC_FLAT_I64 => ObjTag::FlatI64,
            ARRAY_PREALLOC_FLAT_F64 => ObjTag::FlatF64,
            _ => continue,
        };
        let (pt, pp) = box_to_word(&mut fl.builder, init_vals[idx]);
        let (fast_ok, base_off) = emit_fast_push_preheader_guard(fl, pt, pp, want_tag, trips, iv0);
        let guard = FastPushGuard {
            fast_ok,
            want_tag,
            iv_pvid,
            base_off,
        };
        fl.mctx.ext.o15b.fast_push_guards.insert(pvid, guard);
        saved.push(pvid);
    }
    FastPushScope { saved }
}

fn prealloc_seeded_array<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    slot_idx: usize,
    kind: u8,
    seed_elems: &[ValueId],
    trips: Value,
    init_vals: &mut [SsaVal],
) {
    let cap_v = fl.builder.ins().iadd_imm_s(trips, seed_elems.len() as i64);
    let kind_v = fl.builder.ins().iconst(types::I64, i64::from(kind));
    let atoms_ptr = fl.atoms_ptr_val();
    let alloc_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.array_with_capacity, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(alloc_fn, &[fl.ctx_val, atoms_ptr, kind_v, cap_v]);
    let (mut at, mut ap) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    let push_fn = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.coll.pvec_push, fl.builder.func);
    for &ev in seed_elems {
        let ev_val = fl.val(ev);
        let (vt, vp) = box_to_word(&mut fl.builder, ev_val);
        retain_seed_word(fl, vt, vp);
        let pc = fl
            .builder
            .ins()
            .call(push_fn, &[fl.ctx_val, atoms_ptr, at, ap, vt, vp]);
        let r = fl.builder.inst_results(pc);
        at = r[0];
        ap = r[1];
    }
    release_old_word(fl, init_vals[slot_idx]);
    init_vals[slot_idx] = SsaVal::Word(at, ap);
}

fn retain_seed_word<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, vt: Value, vp: Value) {
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, vt, tag::HEAP_PTR as i64);
    let inc_blk = fl.builder.create_block();
    let cont_blk = fl.builder.create_block();
    fl.builder.ins().brif(is_heap, inc_blk, &[], cont_blk, &[]);
    fl.builder.switch_to_block(inc_blk);
    fl.builder.seal_block(inc_blk);
    let inc = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.inc_rc, fl.builder.func);
    fl.builder.ins().call(inc, &[fl.ctx_val, vt, vp]);
    fl.builder.ins().jump(cont_blk, &[]);
    fl.builder.switch_to_block(cont_blk);
    fl.builder.seal_block(cont_blk);
}

fn release_old_word<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, old_val: SsaVal) {
    let (ot, op) = box_to_word(&mut fl.builder, old_val);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ot, tag::HEAP_PTR as i64);
    let drop_blk = fl.builder.create_block();
    let cont_blk = fl.builder.create_block();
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

fn emit_fast_push_preheader_guard<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    pt: Value,
    pp: Value,
    want_tag: ObjTag,
    trips: Value,
    iv0: Value,
) -> (Value, Value) {
    let false_v = fl.builder.ins().iconst(types::I8, 0);
    let zero_v = fl.builder.ins().iconst(types::I64, 0);
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, pt, tag::HEAP_PTR as i64);
    let chk_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    fl.builder.append_block_param(done_blk, types::I8);
    fl.builder.append_block_param(done_blk, types::I64);
    fl.builder.ins().brif(
        is_heap,
        chk_blk,
        &[],
        done_blk,
        &[BlockArg::Value(false_v), BlockArg::Value(zero_v)],
    );

    fl.builder.switch_to_block(chk_blk);
    fl.builder.seal_block(chk_blk);
    let mf = MachMemFlags::trusted();
    let rc = fl.builder.ins().load(types::I64, mf, pp, FLAT_RC_OFF);
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, pp, FLAT_TAG_OFF);
    let rc_diff = fl.builder.ins().bxor_imm_s(rc, 1);
    let tag_diff = fl.builder.ins().bxor_imm_s(obj_tag, want_tag as i64);
    let hdr_diff = fl.builder.ins().bor(rc_diff, tag_diff);
    let hdr_ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, hdr_diff, 0);
    let len = fl.builder.ins().uload32(mf, pp, FLAT_LEN_OFF);
    let cap = fl.builder.ins().uload32(mf, pp, FLAT_CAP_OFF);
    let need = fl.builder.ins().iadd(len, trips);
    let cap_ok = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThanOrEqual, need, cap);
    let both = fl.builder.ins().band(hdr_ok, cap_ok);
    let base_off = fl.builder.ins().isub(len, iv0);
    fl.builder.ins().jump(
        done_blk,
        &[BlockArg::Value(both), BlockArg::Value(base_off)],
    );

    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
    let params = fl.builder.block_params(done_blk);
    (params[0], params[1])
}

fn compute_trip_count<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    iv0: Value,
    bound_v: Value,
    inclusive: bool,
) -> Value {
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let diff = fl.builder.ins().isub(bound_v, iv0);
    let raw = if inclusive {
        fl.builder.ins().iadd_imm_s(diff, 1)
    } else {
        diff
    };
    let cc = if inclusive {
        IntCC::SignedLessThanOrEqual
    } else {
        IntCC::SignedLessThan
    };
    let ok = fl.builder.ins().icmp(cc, iv0, bound_v);
    fl.builder.ins().select(ok, raw, zero)
}

fn unwrap_gamma_param(zir: &ZirModule, mut vid: ValueId) -> ValueId {
    for _ in 0..4 {
        let Some(ValueOrigin::RegionParam { region, index }) =
            zir.values.get(vid).map(|v| v.origin)
        else {
            break;
        };
        let mut found = None;
        for (gnid, gnode) in zir.nodes.iter_enumerated() {
            if let NodeKind::Gamma { branches } = gnode.kind
                && zir
                    .gamma_branches(branches)
                    .is_some_and(|b| b.contains(&region))
            {
                found = zir
                    .node_inputs(gnid)
                    .and_then(|ins| ins.get(1 + index as usize))
                    .copied();
                break;
            }
        }
        let Some(outer) = found else { break };
        vid = outer;
    }
    vid
}

fn small_array_make_elems(zir: &ZirModule, vid: ValueId) -> Option<Vec<ValueId>> {
    let v = unwrap_gamma_param(zir, vid);
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(v).map(|val| val.origin) else {
        return None;
    };
    if !matches!(
        zir.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::ArrayMake))
    ) {
        return None;
    }
    let elems = zir.node_inputs(node).unwrap_or(&[]);
    (elems.len() <= MAX_SEED_ARRAY_LEN).then(|| elems.to_vec())
}

fn single_array_push_use(
    zir: &ZirModule,
    body: RegionId,
    pvid: ValueId,
    nvid: ValueId,
) -> Option<NodeId> {
    let Some(ValueOrigin::NodeOutput { node: push_nid, .. }) =
        zir.values.get(nvid).map(|v| v.origin)
    else {
        return None;
    };
    if !matches!(
        zir.nodes.get(push_nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::ArrayPush))
    ) {
        return None;
    }
    let pins = zir.node_inputs(push_nid).unwrap_or(&[]);
    if pins.len() != 2 || pins[0] != pvid {
        return None;
    }
    let mut uses = 0usize;
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            for &inp in zir.node_inputs(nid).unwrap_or(&[]) {
                if inp == pvid {
                    uses += 1;
                }
            }
            if let Some(node) = zir.nodes.get(nid) {
                crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
            }
        }
    }
    (uses == 1).then_some(push_nid)
}

fn classify_flat_kind(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    out_param: ValueId,
    elem_vid: ValueId,
) -> u8 {
    match opt.repr(elem_vid) {
        ValRepr::UnboxedI64 => ARRAY_PREALLOC_FLAT_I64,
        ValRepr::UnboxedF64 => ARRAY_PREALLOC_FLAT_F64,
        _ => match zir.edge_fact(out_param).map(|f| &f.ty) {
            Some(ZirType::Array(inner)) if **inner == ZirType::Int => ARRAY_PREALLOC_FLAT_I64,
            Some(ZirType::Array(inner)) if **inner == ZirType::F64 => ARRAY_PREALLOC_FLAT_F64,
            _ => ARRAY_PREALLOC_BOXED,
        },
    }
}

fn detect_simple_induction(
    zir: &ZirModule,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<(usize, ValueId, bool, Vec<ValueId>)> {
    let reg = zir.regions.get(body)?;
    let (&cond_vid, next_vids) = reg.results.split_first()?;
    if next_vids.len() != body_params.len() {
        return None;
    }
    let Some(ValueOrigin::NodeOutput { node: cond_nid, .. }) =
        zir.values.get(cond_vid).map(|v| v.origin)
    else {
        return None;
    };
    let inclusive = match zir.nodes.get(cond_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::Lt)) => false,
        Some(NodeKind::Prim(PrimOp::Le)) => true,
        _ => return None,
    };
    let &[lhs, rhs] = zir.node_inputs(cond_nid)?.first_chunk::<2>()?;
    let iv_idx = body_params
        .iter()
        .zip(next_vids.iter())
        .enumerate()
        .find_map(|(i, (&p, &n))| (n == lhs && is_add_one(zir, p, n)).then_some(i))?;
    Some((iv_idx, rhs, inclusive, next_vids.to_vec()))
}

fn is_add_one(zir: &ZirModule, p: ValueId, next: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(next).map(|v| v.origin) else {
        return false;
    };
    if !matches!(
        zir.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::Add))
    ) {
        return false;
    }
    let is_one = |v: ValueId| {
        let Some(ValueOrigin::NodeOutput { node: cn, .. }) = zir.values.get(v).map(|x| x.origin)
        else {
            return false;
        };
        let c1 =
            |cid| matches!(zir.const_val(cid), Some(ConstVal::Int(n)) if n.to_i64() == Some(1));
        matches!(zir.nodes.get(cn).map(|n| n.kind), Some(NodeKind::Const(cid)) if c1(cid))
    };
    matches!(
        zir.node_inputs(node),
        Some([a, b]) if (*a == p && is_one(*b)) || (*b == p && is_one(*a))
    )
}

fn resolve_bound_i64<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    bound_vid: ValueId,
) -> Option<Value> {
    if let Some(pos) = body_params.iter().position(|&p| p == bound_vid) {
        return match init_vals.get(pos).copied() {
            Some(SsaVal::I64(v)) => Some(v),
            _ => None,
        };
    }
    match fl.val(bound_vid) {
        SsaVal::I64(v) => Some(v),
        _ => None,
    }
}

/// Resolves the pre-verified `FastPushGuard` length (via `base_off + iv`) if active.
pub(crate) fn try_fast_push_len<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    elem: crate::ssa_flat_vec::FlatElemSsa,
    _ap: Value,
    slow_blk: cranelift_codegen::ir::Block,
) -> Option<Value> {
    let g = inputs
        .first()
        .and_then(|v| fl.mctx.ext.o15b.fast_push_guards.get(v).copied())
        .filter(|g| {
            g.want_tag
                == match elem {
                    crate::ssa_flat_vec::FlatElemSsa::I64(_) => ObjTag::FlatI64,
                    crate::ssa_flat_vec::FlatElemSsa::F64(_) => ObjTag::FlatF64,
                    crate::ssa_flat_vec::FlatElemSsa::Word(_, _) => ObjTag::Array,
                }
        })?;
    let SsaVal::I64(iv) = fl.val(g.iv_pvid) else {
        return None;
    };
    crate::ssa_flat_vec::guard_step(&mut fl.builder, g.fast_ok, slow_blk);
    Some(fl.builder.ins().iadd(g.base_off, iv))
}

/// Runs both standard `Theta` preallocation and Wave O15-B fast-push guard setup.
pub(crate) fn setup_theta_prealloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &mut [SsaVal],
) -> FastPushScope {
    crate::ssa_loop_prealloc::prealloc_theta_builders(fl, body, inputs, body_params, init_vals);
    setup_prealloc_fast_pushes(fl, body, inputs, body_params, init_vals)
}

/// Restores both `FlatLicmScope` and `FastPushScope` after a `Theta` body.
pub(crate) fn restore_theta_scopes<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    licm_arr: crate::ssa_flat_licm::FlatLicmScope,
    fp_scope: FastPushScope,
) {
    fl.mctx.ext.active_frame_slots.flat_licm.restore(licm_arr);
    restore_fast_pushes(fl, fp_scope);
}
