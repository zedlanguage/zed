//! Contiguous `FlatF64`/`FlatI64` 128-bit SIMD vector load/store matching and
//! Cranelift SSA emission for [`super`].

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{BlockArg, ConstantData, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_rt::{CANON_NAN_BITS, ObjTag};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_coll::emit_array_get_slow;
use crate::ssa_flat_vec::{
    FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF, call_array_set_slow_word,
    create_slow_merge, finish_word_merge, guard_heap_pre, guard_step,
};
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_restitute::compute_call_restitute_mask;

use super::plan::{RawCand, visit_node_uses};
use super::{
    RegionSlpPlan, RegionSlpState, ScheduledPack, SlpCarrier, SlpCgOp, assemble_operand_vec,
    resolve_lane_ssa,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum IndexBase {
    Const,
    Rel(ValueId),
}

type LoadBucketKey = (ValueId, IndexBase, SlpCarrier);
type LoadBucketMap =
    FastHashMap<LoadBucketKey, Vec<(i64, u32, usize, NodeId, ValueId, ValueId, bool)>>;

fn const_i64_of(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin)
        && let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Int(i)) = zir.const_val(cid)
    {
        return i.to_i64();
    }
    None
}

fn classify_index(zir: &ZirModule, vid: ValueId) -> (IndexBase, i64) {
    if let Some(k) = const_i64_of(zir, vid) {
        return (IndexBase::Const, k);
    }
    if let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin)
        && let Some(kind) = zir.nodes.get(node).map(|n| n.kind)
        && let Some(&[a, b]) = zir.node_inputs(node)
    {
        match kind {
            NodeKind::Prim(PrimOp::Add) => {
                if let Some(k) = const_i64_of(zir, b) {
                    return (IndexBase::Rel(a), k);
                }
                if let Some(k) = const_i64_of(zir, a) {
                    return (IndexBase::Rel(b), k);
                }
            }
            NodeKind::Prim(PrimOp::Sub) => {
                if let Some(k) = const_i64_of(zir, b)
                    && let Some(neg) = k.checked_neg()
                {
                    return (IndexBase::Rel(a), neg);
                }
            }
            _ => {}
        }
    }
    (IndexBase::Rel(vid), 0)
}

fn flat_carrier_of(repr: ValRepr) -> Option<SlpCarrier> {
    match repr {
        ValRepr::UnboxedF64 => Some(SlpCarrier::F64X2),
        ValRepr::UnboxedI64 => Some(SlpCarrier::I64X2),
        _ => None,
    }
}

fn has_intervening_mem_write(zir: &ZirModule, node_order: &[NodeId], lo: usize, hi: usize) -> bool {
    let (a, b) = (lo.min(hi), lo.max(hi));
    node_order[a..=b].iter().any(|&nid| {
        matches!(
            zir.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArraySet))
        )
    })
}

fn node_mem_eligible<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    nid: NodeId,
    tail_nid: Option<NodeId>,
) -> bool {
    if tail_nid == Some(nid) {
        return false;
    }
    let nopt = mctx.opt.node(nid);
    if nopt.is_dead || nopt.cse_alias.is_some() || nopt.const_fold.is_some() {
        return false;
    }
    !mctx
        .rc
        .node(nid)
        .is_some_and(|rc| !rc.pre.is_empty() || !rc.post.is_empty())
}

/// Collects consecutive `FlatF64`/`FlatI64` `ArrayGet` and `ArraySet` SLP candidates.
pub(super) fn collect_cg_mem_cands<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    rid: RegionId,
    node_order: &[NodeId],
    tail_nid: Option<NodeId>,
    reg_crypto: bool,
    depths: &[u32],
) -> Vec<RawCand> {
    if reg_crypto {
        return Vec::new();
    }
    let mut cands = collect_cg_load_cands(mctx, node_order, tail_nid, depths);
    cands.extend(collect_cg_store_cands(
        mctx, rid, node_order, tail_nid, depths,
    ));
    cands
}

fn collect_cg_load_cands<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    node_order: &[NodeId],
    tail_nid: Option<NodeId>,
    depths: &[u32],
) -> Vec<RawCand> {
    let mut buckets: LoadBucketMap = FastHashMap::default();
    let mut keys: Vec<LoadBucketKey> = Vec::new();
    for (pos, &nid) in node_order.iter().enumerate() {
        if !node_mem_eligible(mctx, nid, tail_nid)
            || mctx.zir.nodes.get(nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::ArrayGet))
        {
            continue;
        }
        let (Some(&[out_vid]), Some(&[arr_vid, idx_vid])) =
            (mctx.zir.node_outputs(nid), mctx.zir.node_inputs(nid))
        else {
            continue;
        };
        let Some(carrier) = flat_carrier_of(mctx.opt.repr(out_vid)) else {
            continue;
        };
        if mctx
            .zir
            .edge_fact(out_vid)
            .is_none_or(|f| f.purity == Purity::Impure)
        {
            continue;
        }
        if mctx.opt.repr(idx_vid) != ValRepr::UnboxedI64 {
            continue;
        }
        let (base, off) = classify_index(mctx.zir, idx_vid);
        if base == IndexBase::Const && off < 0 {
            continue;
        }
        let key = (arr_vid, base, carrier);
        let elide = mctx.opt.node(nid).elide_bounds;
        buckets
            .entry(key)
            .or_insert_with(|| {
                keys.push(key);
                Vec::new()
            })
            .push((off, depths[pos], pos, nid, out_vid, idx_vid, elide));
    }
    keys.sort_unstable();
    let mut cands = Vec::new();
    for key in keys {
        if let Some(items) = buckets.get_mut(&key) {
            items.sort_unstable_by_key(|&(off, _, pos, ..)| (off, pos));
            let mut i = 0usize;
            while i + 1 < items.len() {
                let (o0, d0, p0, n0, v0, idx0, e0) = items[i];
                let (o1, d1, p1, n1, v1, idx1, e1) = items[i + 1];
                if o1 == o0.saturating_add(1)
                    && !has_intervening_mem_write(mctx.zir, node_order, p0, p1)
                {
                    cands.push(RawCand {
                        topo_depth: d0.max(d1),
                        op: SlpCgOp::VecLoad,
                        carrier: key.2,
                        nodes: vec![n0, n1],
                        outputs: vec![v0, v1],
                        inputs: vec![vec![key.0, key.0], vec![idx0, idx1]],
                        elide_bounds: e0 && e1,
                    });
                    i += 2;
                } else {
                    i += 1;
                }
            }
        }
    }
    cands
}

fn collect_cg_store_cands<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    rid: RegionId,
    node_order: &[NodeId],
    tail_nid: Option<NodeId>,
    depths: &[u32],
) -> Vec<RawCand> {
    let mut use_counts: FastHashMap<ValueId, usize> = FastHashMap::default();
    if let Some(reg) = mctx.zir.regions.get(rid) {
        for &rv in &reg.results {
            *use_counts.entry(rv).or_insert(0) += 2;
        }
    }
    for &nid in node_order {
        visit_node_uses(mctx.zir, mctx.opt, nid, |iv| {
            *use_counts.entry(iv).or_insert(0) += 1;
        });
    }
    let mut cands = Vec::new();
    let mut pos = 0usize;
    while pos + 1 < node_order.len() {
        let pair = (node_order[pos], node_order[pos + 1]);
        if let Some(cand) =
            try_match_vec_store_pair(mctx, tail_nid, &use_counts, pair, depths[pos + 1])
        {
            cands.push(cand);
            pos += 2;
        } else {
            pos += 1;
        }
    }
    cands
}

fn try_match_vec_store_pair<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    tail_nid: Option<NodeId>,
    use_counts: &FastHashMap<ValueId, usize>,
    (n0, n1): (NodeId, NodeId),
    topo_depth: u32,
) -> Option<RawCand> {
    let ok_set = |n| {
        node_mem_eligible(mctx, n, tail_nid)
            && mctx.zir.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(PrimOp::ArraySet))
    };
    if !ok_set(n0) || !ok_set(n1) {
        return None;
    }
    let (Some(&[arr0, idx0, val0]), Some(&[arr1_in, idx1, val1]), Some(&[arr1]), Some(&[arr2])) = (
        mctx.zir.node_inputs(n0),
        mctx.zir.node_inputs(n1),
        mctx.zir.node_outputs(n0),
        mctx.zir.node_outputs(n1),
    ) else {
        return None;
    };
    let (Some(c0), Some(c1)) = (
        flat_carrier_of(mctx.opt.repr(val0)),
        flat_carrier_of(mctx.opt.repr(val1)),
    ) else {
        return None;
    };
    let ((b0, o0), (b1, o1)) = (
        classify_index(mctx.zir, idx0),
        classify_index(mctx.zir, idx1),
    );
    let ok = arr1_in == arr1
        && use_counts.get(&arr1).copied().unwrap_or(0) == 1
        && mctx.opt.repr(idx0) == ValRepr::UnboxedI64
        && mctx.opt.repr(idx1) == ValRepr::UnboxedI64
        && c0 == c1
        && b0 == b1
        && !(b0 == IndexBase::Const && o0 < 0)
        && o1 == o0.saturating_add(1);
    ok.then(|| RawCand {
        topo_depth,
        op: SlpCgOp::VecStore,
        carrier: c0,
        nodes: vec![n0, n1],
        outputs: vec![arr2],
        inputs: vec![vec![arr0], vec![idx0, idx1], vec![val0, val1]],
        elide_bounds: mctx.opt.node(n0).elide_bounds && mctx.opt.node(n1).elide_bounds,
    })
}

fn extract_ssa_lane<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vec: Value,
    carrier: SlpCarrier,
    lane: u8,
) -> SsaVal {
    let v = fl.builder.ins().extractlane(vec, lane);
    if carrier == SlpCarrier::F64X2 {
        SsaVal::F64(v)
    } else {
        SsaVal::I64(v)
    }
}

fn emit_vec_bounds_guard<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    idx0_reg: Value,
    len: Value,
    slow_blk: cranelift_codegen::ir::Block,
) {
    let in0 = fl
        .builder
        .ins()
        .icmp(IntCC::UnsignedLessThan, idx0_reg, len);
    let idx_hi = fl.builder.ins().iadd_imm_s(idx0_reg, 1);
    let in1 = fl.builder.ins().icmp(IntCC::UnsignedLessThan, idx_hi, len);
    let both = fl.builder.ins().band(in0, in1);
    guard_step(&mut fl.builder, both, slow_blk);
}

/// Emits a contiguous 128-bit `FlatF64`/`FlatI64` vector load with cold scalar fallback.
pub(super) fn emit_vec_load_pack<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    pack: &ScheduledPack,
) -> Option<Value> {
    let (&[arr_vid, ..], &[idx0_vid, idx1_vid]) =
        (pack.inputs[0].as_slice(), pack.inputs[1].as_slice())
    else {
        return None;
    };
    let (idx0_reg, idx1_reg) = resolve_lane_ssa(fl, SlpCarrier::I64X2, idx0_vid)
        .zip(resolve_lane_ssa(fl, SlpCarrier::I64X2, idx1_vid))?;
    let arr_v = fl.val(arr_vid);
    let (ct, cp) = box_to_word(&mut fl.builder, arr_v);
    let repr = pack.carrier.repr();
    let v_ty = pack.carrier.vec_ty();
    let hoisted = fl.mctx.ext.hoisted_flat_vecs.get(cp);
    let hoisted_arr = fl
        .mctx
        .ext
        .active_frame_slots
        .flat_licm
        .lookup(arr_vid, repr);

    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, v_ty);

    let mf = MachMemFlags::trusted();
    if hoisted.is_none() && hoisted_arr.is_none() {
        guard_heap_pre(&mut fl.builder, ct, None, slow_blk);
    }
    if hoisted_arr.is_none() {
        let obj_tag = if let Some(h) = hoisted {
            h.obj_tag
        } else {
            fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF)
        };
        let expected = if pack.carrier == SlpCarrier::F64X2 {
            ObjTag::FlatF64
        } else {
            ObjTag::FlatI64
        } as i64;
        let tag_ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, obj_tag, expected);
        guard_step(&mut fl.builder, tag_ok, slow_blk);
    }
    if !pack.elide_bounds {
        let len = if let Some(h) = hoisted_arr {
            h.eff_len
        } else if let Some(h) = hoisted {
            h.len
        } else {
            fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF)
        };
        emit_vec_bounds_guard(fl, idx0_reg, len, slow_blk);
    }
    let base_p = hoisted_arr.map_or(cp, |h| h.ptr);
    let off = fl.builder.ins().ishl_imm_s(idx0_reg, 3);
    let ptr = fl.builder.ins().iadd(base_p, off);
    let fast_vec = fl.builder.ins().load(v_ty, mf, ptr, FLAT_DATA_OFF);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(fast_vec)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let s0 = emit_array_get_slow(fl, ct, cp, SsaVal::I64(idx0_reg), repr, pack.elide_bounds);
    let s1 = emit_array_get_slow(fl, ct, cp, SsaVal::I64(idx1_reg), repr, pack.elide_bounds);
    let (SsaVal::F64(v0) | SsaVal::I64(v0)) = s0 else {
        return None;
    };
    let (SsaVal::F64(v1) | SsaVal::I64(v1)) = s1 else {
        return None;
    };
    let sv0 = fl.builder.ins().splat(v_ty, v0);
    let slow_vec = fl.builder.ins().insertlane(sv0, v1, 1);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(slow_vec)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    Some(fl.builder.block_params(merge_blk)[0])
}

/// Emits a contiguous 128-bit `FlatF64`/`FlatI64` vector store with NaN canonicalization.
pub(super) fn emit_vec_store_pack<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &RegionSlpPlan,
    state: &RegionSlpState,
    pack: &ScheduledPack,
) -> Option<()> {
    let (&[arr0_vid], &[idx0_vid, idx1_vid], val_lanes, &[out_vid], Some([n0, n1])) = (
        pack.inputs[0].as_slice(),
        pack.inputs[1].as_slice(),
        pack.inputs[2].as_slice(),
        pack.outputs.as_slice(),
        pack.mem_nodes,
    ) else {
        return None;
    };
    let val_vec = assemble_operand_vec(fl, plan, state, pack.carrier, val_lanes)?;
    let (idx0_reg, idx1_reg) = resolve_lane_ssa(fl, SlpCarrier::I64X2, idx0_vid)
        .zip(resolve_lane_ssa(fl, SlpCarrier::I64X2, idx1_vid))?;
    let arr0_v = fl.val(arr0_vid);
    let (at, ap) = box_to_word(&mut fl.builder, arr0_v);
    let out_repr = fl.mctx.opt.repr(out_vid);

    let (slow_blk, merge_blk) = create_slow_merge(fl, ValRepr::BoxedWord);
    let mf = MachMemFlags::trusted();
    guard_heap_pre(&mut fl.builder, at, None, slow_blk);
    let rc = fl.builder.ins().load(types::I64, mf, ap, FLAT_RC_OFF);
    let uniq = fl.builder.ins().icmp_imm_s(IntCC::Equal, rc, 1);
    guard_step(&mut fl.builder, uniq, slow_blk);
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, ap, FLAT_TAG_OFF);
    let expected = if pack.carrier == SlpCarrier::F64X2 {
        ObjTag::FlatF64
    } else {
        ObjTag::FlatI64
    } as i64;
    let tag_ok = fl.builder.ins().icmp_imm_s(IntCC::Equal, obj_tag, expected);
    guard_step(&mut fl.builder, tag_ok, slow_blk);
    if !pack.elide_bounds {
        let len = fl.builder.ins().uload32(mf, ap, FLAT_LEN_OFF);
        emit_vec_bounds_guard(fl, idx0_reg, len, slow_blk);
    }
    let store_vec = if pack.carrier == SlpCarrier::F64X2 {
        let is_nan = fl.builder.ins().fcmp(FloatCC::Unordered, val_vec, val_vec);
        let mut bytes = [0u8; 16];
        let nb = CANON_NAN_BITS.to_le_bytes();
        bytes[..8].copy_from_slice(&nb);
        bytes[8..].copy_from_slice(&nb);
        let h = fl
            .builder
            .func
            .dfg
            .constants
            .insert(ConstantData::from(bytes.as_slice()));
        let canon = fl.builder.ins().vconst(types::I64X2, h);
        let val_bits = fl
            .builder
            .ins()
            .bitcast(types::I64X2, MachMemFlags::new(), val_vec);
        fl.builder.ins().bitselect(is_nan, canon, val_bits)
    } else {
        val_vec
    };
    let off = fl.builder.ins().ishl_imm_s(idx0_reg, 3);
    let ptr = fl.builder.ins().iadd(ap, off);
    fl.builder.ins().store(mf, store_vec, ptr, FLAT_DATA_OFF);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(at), BlockArg::Value(ap)]);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let s0 = extract_ssa_lane(fl, val_vec, pack.carrier, 0);
    let s1 = extract_ssa_lane(fl, val_vec, pack.carrier, 1);
    let m0 = compute_call_restitute_mask(fl, n0);
    let m1 = compute_call_restitute_mask(fl, n1);
    let (t1, p1) = call_array_set_slow_word(fl, m0, at, ap, SsaVal::I64(idx0_reg), s0);
    let (t2, p2) = call_array_set_slow_word(fl, m1, t1, p1, SsaVal::I64(idx1_reg), s1);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(t2), BlockArg::Value(p2)]);

    let res = finish_word_merge(fl, merge_blk, out_repr);
    fl.set_val(out_vid, res);
    Some(())
}
