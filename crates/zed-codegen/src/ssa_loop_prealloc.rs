//! Wave O10 loop optimizations:
//! 1. Static trip-count loop-builder capacity preallocation (`FlatI64`, `FlatF64`,

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_rt::{ARRAY_PREALLOC_BOXED, ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, tag};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::proof_opts::{NodeOptInfo, OptStats};
use crate::ssa_lower::FuncLowerCtx;

#[derive(Clone, Copy)]
pub(crate) struct InductionInfo {
    pub(crate) iv_idx: usize,
    pub(crate) bound_vid: ValueId,
    pub(crate) inclusive: bool,
    pub(crate) checks_next: bool,
}

type GammaParentMap = FastHashMap<RegionId, (NodeId, usize)>;

fn build_gamma_parent_map(zir: &ZirModule) -> GammaParentMap {
    let mut map = GammaParentMap::default();
    for (gnid, gnode) in zir.nodes.iter_enumerated() {
        if let NodeKind::Gamma { branches } = gnode.kind {
            for (bidx, &br) in zir
                .gamma_branches(branches)
                .unwrap_or(&[])
                .iter()
                .enumerate()
            {
                map.entry(br).or_insert((gnid, bidx));
            }
        }
    }
    map
}

fn unwrap_gamma_param_with(
    zir: &ZirModule,
    gmap: Option<&GammaParentMap>,
    mut vid: ValueId,
) -> ValueId {
    for _ in 0..4 {
        let Some(ValueOrigin::RegionParam { region, index }) =
            zir.values.get(vid).map(|v| v.origin)
        else {
            break;
        };
        let gnid = match gmap {
            Some(m) => m.get(&region).map(|&(n, _)| n),
            None => zir.nodes.iter_enumerated().find_map(|(n, node)| {
                let NodeKind::Gamma { branches } = node.kind else {
                    return None;
                };
                zir.gamma_branches(branches)
                    .is_some_and(|b| b.contains(&region))
                    .then_some(n)
            }),
        };
        let Some(outer) = gnid
            .and_then(|n| zir.node_inputs(n))
            .and_then(|ins| ins.get(1 + index as usize))
            .copied()
        else {
            break;
        };
        vid = outer;
    }
    vid
}

fn origin_node(zir: &ZirModule, vid: ValueId) -> Option<NodeId> {
    let v = unwrap_gamma_param_with(zir, None, vid);
    match zir.values.get(v).map(|val| val.origin) {
        Some(ValueOrigin::NodeOutput { node, .. }) => Some(node),
        _ => None,
    }
}

fn const_i64_of(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    let NodeKind::Const(cid) = zir.nodes.get(origin_node(zir, vid)?)?.kind else {
        return None;
    };
    match zir.const_val(cid) {
        Some(ConstVal::Int(n)) => n.to_i64(),
        _ => None,
    }
}

fn is_inc_by_one(zir: &ZirModule, iv_param: ValueId, next_vid: ValueId) -> bool {
    let Some(nid) = origin_node(zir, next_vid) else {
        return false;
    };
    if !matches!(
        zir.nodes.get(nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::Add))
    ) {
        return false;
    }
    matches!(
        zir.node_inputs(nid),
        Some([a, b])
            if (*a == iv_param && const_i64_of(zir, *b) == Some(1))
                || (*b == iv_param && const_i64_of(zir, *a) == Some(1))
    )
}

fn is_empty_array_origin(zir: &ZirModule, vid: ValueId) -> bool {
    let Some(nid) = origin_node(zir, vid) else {
        return false;
    };
    match zir.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::ArrayMake)) => zir.node_inputs(nid).unwrap_or(&[]).is_empty(),
        _ => false,
    }
}

pub(crate) fn detect_theta_induction<'a>(
    zir: &'a ZirModule,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<(InductionInfo, &'a [ValueId])> {
    let reg = zir.regions.get(body)?;
    let (&cond_vid, next_vids) = reg.results.split_first()?;
    let cond_nid = origin_node(zir, cond_vid)?;
    let inclusive = match zir.nodes.get(cond_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::Lt)) => false,
        Some(NodeKind::Prim(PrimOp::Le)) => true,
        _ => return None,
    };
    let &[lhs, rhs] = zir
        .node_inputs(cond_nid)
        .and_then(|s| s.first_chunk::<2>())?;
    for (idx, (&pvid, &nvid)) in body_params.iter().zip(next_vids.iter()).enumerate() {
        if (lhs == pvid || lhs == nvid) && is_inc_by_one(zir, pvid, nvid) {
            return Some((
                InductionInfo {
                    iv_idx: idx,
                    bound_vid: rhs,
                    inclusive,
                    checks_next: lhs == nvid,
                },
                next_vids,
            ));
        }
    }
    None
}

pub(crate) fn resolve_invariant_i64<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    vid: ValueId,
) -> Option<Value> {
    let zir = fl.mctx.zir;
    if let Some(k) = const_i64_of(zir, vid) {
        return Some(fl.builder.ins().iconst(types::I64, k));
    }
    if let Some(pos) = body_params.iter().position(|&p| p == vid) {
        let next = zir
            .regions
            .get(body)
            .and_then(|r| r.results.get(1 + pos))
            .copied();
        if next != Some(vid) {
            return None;
        }
        return match init_vals.get(pos).copied() {
            Some(SsaVal::I64(v)) => Some(v),
            _ => None,
        };
    }
    if let Some(nid) = origin_node(zir, vid)
        && zir.nodes.get(nid).is_some_and(|n| n.region == body)
    {
        return None;
    }
    match fl.val(vid) {
        SsaVal::I64(v) => Some(v),
        _ => None,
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
    if let Some(ZirType::Array(elem_ty)) = zir.edge_fact(out_param).map(|f| &f.ty) {
        match elem_ty.as_ref() {
            ZirType::F64 => return ARRAY_PREALLOC_FLAT_F64,
            ZirType::Int => return ARRAY_PREALLOC_FLAT_I64,
            _ => {}
        }
    }
    ARRAY_PREALLOC_BOXED
}

fn release_replaced_empty_array<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, old_val: SsaVal) {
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

fn collect_prealloc_targets(
    zir: &ZirModule,
    opt: &crate::proof_opts::ModuleOptPlan,
    inputs: &[ValueId],
    body_params: &[ValueId],
    next_vids: &[ValueId],
) -> Vec<(usize, u8)> {
    let mut targets = Vec::new();
    for (idx, (&inp, (&pvid, &nvid))) in inputs
        .iter()
        .zip(body_params.iter().zip(next_vids.iter()))
        .enumerate()
    {
        if !is_empty_array_origin(zir, inp) {
            continue;
        }
        let Some(push_nid) = origin_node(zir, nvid) else {
            continue;
        };
        if !matches!(
            zir.nodes.get(push_nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayPush))
        ) {
            continue;
        }
        let pins = zir.node_inputs(push_nid).unwrap_or(&[]);
        if pins.len() == 2 && pins[0] == pvid {
            targets.push((idx, classify_prealloc_kind(zir, opt, pvid, pins[1])));
        }
    }
    targets
}

/// Rewrites loop-entry empty array initializers in `init_vals` to budget-clamped
/// preallocated `FlatI64`/`FlatF64`/`Array` buffers when the `Theta` loop has a
/// loop-invariant trip count `n` and pushes once per iteration into `out`.
pub(crate) fn prealloc_theta_builders<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    inputs: &[ValueId],
    body_params: &[ValueId],
    init_vals: &mut [SsaVal],
) {
    if !fl.mctx.opt.enabled {
        return;
    }
    let zir = fl.mctx.zir;
    let Some((ind, next_vids)) = detect_theta_induction(zir, body, body_params) else {
        return;
    };
    let Some(SsaVal::I64(iv0)) = init_vals.get(ind.iv_idx).copied() else {
        return;
    };
    let Some(bound_v) = resolve_invariant_i64(fl, body, body_params, init_vals, ind.bound_vid)
    else {
        return;
    };
    let targets = collect_prealloc_targets(zir, fl.mctx.opt, inputs, body_params, next_vids);
    if targets.is_empty() {
        return;
    }
    let zero = fl.builder.ins().iconst(types::I64, 0);
    let diff = fl.builder.ins().isub(bound_v, iv0);
    let raw_cap = if ind.inclusive {
        fl.builder.ins().iadd_imm_s(diff, 1)
    } else {
        diff
    };
    let cmp_cc = if ind.inclusive {
        IntCC::SignedLessThanOrEqual
    } else {
        IntCC::SignedLessThan
    };
    let has_iters = fl.builder.ins().icmp(cmp_cc, iv0, bound_v);
    let cap_v = fl.builder.ins().select(has_iters, raw_cap, zero);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.array_with_capacity, fl.builder.func);
    for (slot_idx, kind) in targets {
        let kind_v = fl.builder.ins().iconst(types::I64, i64::from(kind));
        let call = fl
            .builder
            .ins()
            .call(callee, &[fl.ctx_val, atoms_ptr, kind_v, cap_v]);
        let r = fl.builder.inst_results(call);
        let (pt, pp) = (r[0], r[1]);
        release_replaced_empty_array(fl, init_vals[slot_idx]);
        init_vals[slot_idx] = SsaVal::Word(pt, pp);
    }
}

fn len_owner_seq(zir: &ZirModule, len_vid: ValueId) -> Option<ValueId> {
    let nid = origin_node(zir, len_vid)?;
    match zir.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::ArrayLen | PrimOp::BytesLen)) => {
            zir.node_inputs(nid).and_then(|s| s.first().copied())
        }
        _ => None,
    }
}

fn theta_guarded_by_entry_lt(
    zir: &ZirModule,
    gmap: &GammaParentMap,
    parent_rid: RegionId,
    init_iv: ValueId,
    outer_bound: ValueId,
    seq_root: ValueId,
) -> bool {
    let Some(&(gnid, 1)) = gmap.get(&parent_rid) else {
        return false;
    };
    let Some(snid) = zir
        .node_inputs(gnid)
        .and_then(|s| s.first().copied())
        .and_then(|sel| origin_node(zir, sel))
    else {
        return false;
    };
    if !matches!(
        zir.nodes.get(snid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::Lt))
    ) {
        return false;
    }
    let Some(&[s0, s1]) = zir.node_inputs(snid).and_then(|s| s.first_chunk::<2>()) else {
        return false;
    };
    let rhs_ok = unwrap_gamma_param_with(zir, Some(gmap), s1)
        == unwrap_gamma_param_with(zir, Some(gmap), outer_bound)
        || len_owner_seq(zir, s1).map(|v| unwrap_gamma_param_with(zir, Some(gmap), v))
            == Some(seq_root);
    let lhs_ok = unwrap_gamma_param_with(zir, Some(gmap), s0)
        == unwrap_gamma_param_with(zir, Some(gmap), init_iv)
        || (const_i64_of(zir, s0) == Some(0) && const_i64_of(zir, init_iv) == Some(0));
    rhs_ok && lhs_ok
}

fn find_guarded_theta_seq(
    zir: &ZirModule,
    gmap: &GammaParentMap,
    parent_rid: RegionId,
    body: RegionId,
    inputs: &[ValueId],
    known_bounds: &DenseMap<ValueId, Option<(i128, i128)>>,
) -> Option<(ValueId, Option<ValueId>, ValueId)> {
    let reg = zir.regions.get(body)?;
    let (ind, _) = detect_theta_induction(zir, body, &reg.params)?;
    if ind.inclusive || !ind.checks_next {
        return None;
    }
    let iv_param = reg.params[ind.iv_idx];
    let init_iv = *inputs.get(ind.iv_idx)?;
    let init_nonneg = known_bounds
        .get(init_iv)
        .copied()
        .flatten()
        .is_some_and(|(lo, _)| lo >= 0)
        || const_i64_of(zir, init_iv).is_some_and(|k| k >= 0);
    let outer_bound = init_nonneg.then(|| {
        reg.params
            .iter()
            .position(|&p| p == ind.bound_vid)
            .map_or(Some(ind.bound_vid), |bpos| {
                (reg.results.get(1 + bpos).copied() == Some(ind.bound_vid))
                    .then(|| inputs.get(bpos).copied())
                    .flatten()
            })
    })??;
    let raw_seq = len_owner_seq(zir, outer_bound)?;
    let (seq_outer, seq_inner) = match reg.params.iter().position(|&p| p == raw_seq) {
        Some(spos) if reg.results.get(1 + spos).copied() == Some(raw_seq) => {
            (*inputs.get(spos)?, Some(raw_seq))
        }
        Some(_) => return None,
        None => (
            raw_seq,
            inputs.iter().position(|&v| v == raw_seq).and_then(|pos| {
                (reg.results.get(1 + pos).copied() == reg.params.get(pos).copied())
                    .then(|| reg.params[pos])
            }),
        ),
    };
    let seq_root = unwrap_gamma_param_with(zir, Some(gmap), seq_outer);
    theta_guarded_by_entry_lt(zir, gmap, parent_rid, init_iv, outer_bound, seq_root)
        .then_some((seq_root, seq_inner, iv_param))
}

/// Propagates `0 <= iv < seq.len` bounds-check elision into `Theta` bodies.
pub(crate) fn propagate_theta_loop_bounds(
    zir: &ZirModule,
    known_bounds: &DenseMap<ValueId, Option<(i128, i128)>>,
    node_opts: &mut DenseMap<NodeId, NodeOptInfo>,
    stats: &mut OptStats,
) {
    let gmap = build_gamma_parent_map(zir);
    for (tnid, tnode) in zir.nodes.iter_enumerated() {
        let NodeKind::Theta { body } = tnode.kind else {
            continue;
        };
        let ins = zir.node_inputs(tnid).unwrap_or(&[]);
        if let Some(seq) = find_guarded_theta_seq(zir, &gmap, tnode.region, body, ins, known_bounds)
        {
            mark_region_seq_gets(zir, &gmap, body, seq, node_opts, stats);
        }
    }
}

fn mark_region_seq_gets(
    zir: &ZirModule,
    gmap: &GammaParentMap,
    rid: RegionId,
    (seq_outer, seq_inner, iv_param): (ValueId, Option<ValueId>, ValueId),
    node_opts: &mut DenseMap<NodeId, NodeOptInfo>,
    stats: &mut OptStats,
) {
    for &nid in zir.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
        match zir.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArraySet | PrimOp::BytesGet)) => {
                if let Some(&[seq_v, idx_v]) =
                    zir.node_inputs(nid).and_then(|s| s.first_chunk::<2>())
                    && idx_v == iv_param
                    && (unwrap_gamma_param_with(zir, Some(gmap), seq_v) == seq_outer
                        || seq_inner == Some(seq_v))
                {
                    let mut info = node_opts.get(nid).copied().unwrap_or_default();
                    if !info.elide_bounds {
                        info.elide_bounds = true;
                        node_opts.insert(nid, info);
                        stats.elided_bounds_checks += 1;
                    }
                }
            }
            Some(NodeKind::ElseHandle { body, .. }) => {
                let eh_ins = zir.node_inputs(nid).unwrap_or(&[]);
                if let Some(ereg) = zir.regions.get(body) {
                    let param_of = |pred: &dyn Fn(ValueId) -> bool| {
                        eh_ins
                            .iter()
                            .position(|&v| pred(v))
                            .and_then(|p| ereg.params.get(p).copied())
                    };
                    let mapped_iv = param_of(&|v| v == iv_param).unwrap_or(iv_param);
                    let mapped_seq = param_of(&|v| {
                        unwrap_gamma_param_with(zir, Some(gmap), v) == seq_outer
                            || seq_inner == Some(v)
                    });
                    mark_region_seq_gets(
                        zir,
                        gmap,
                        body,
                        (seq_outer, mapped_seq.or(seq_inner), mapped_iv),
                        node_opts,
                        stats,
                    );
                }
            }
            _ => {}
        }
    }
}
