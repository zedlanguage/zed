//! Static eligibility analysis for outer-`Theta` Perceus ping-pong buffer reuse.

#![forbid(unsafe_code)]

#[path = "ssa_theta_pingpong_alias.rs"]
pub(super) mod alias;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_rt::{ARRAY_PREALLOC_FLAT_F64, ARRAY_PREALLOC_FLAT_I64, ObjTag};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use self::alias::{prev_is_readonly_and_single_dropped, seed_only_used_by_step};
use crate::abi_map::{SsaVal, ValRepr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::push_child_regions;

const MAX_PINGPONG_SEED_ELEMS: usize = 4;

#[derive(Clone, Copy)]
pub(super) enum BoundSource {
    Const(i64),
    Value(ValueId),
}

pub(super) struct OuterCandidate {
    pub(super) want_tag: ObjTag,
    pub(super) kind: u8,
    pub(super) seed_nid: NodeId,
    pub(super) seed_elems: Vec<ValueId>,
    pub(super) inner_body: RegionId,
    pub(super) inner_slot: usize,
    pub(super) iv0: BoundSource,
    pub(super) bound: BoundSource,
    pub(super) inclusive: bool,
}

struct InnerMatch {
    step_nid: NodeId,
    step_pos: usize,
    inner_nid: NodeId,
    inner_body: RegionId,
    inner_slot: usize,
    inner_pvid: ValueId,
    inner_nvid: ValueId,
    seed_vid: ValueId,
    else_br: Option<RegionId>,
    iv0: BoundSource,
    bound: BoundSource,
    inclusive: bool,
}

fn val_node(zir: &ZirModule, vid: ValueId) -> Option<(NodeId, usize)> {
    match zir.values.get(vid)?.origin {
        ValueOrigin::NodeOutput { node, index } => Some((node, index as usize)),
        ValueOrigin::RegionParam { .. } => None,
    }
}

fn node_kind_ins(zir: &ZirModule, nid: NodeId) -> Option<(NodeKind, &[ValueId])> {
    Some((zir.nodes.get(nid)?.kind, zir.node_inputs(nid)?))
}

pub(super) fn match_outer_slot<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    breg: &Region,
    prev_pvid: ValueId,
    next_vid: ValueId,
) -> Option<OuterCandidate> {
    let zir = fl.mctx.zir;
    if next_vid == prev_pvid || breg.results.contains(&prev_pvid) {
        return None;
    }
    let step_vid = peel_record_get(zir, next_vid);
    let im = match_inner_step(zir, breg, step_vid)?;
    let (seed_nid, _) = val_node(zir, im.seed_vid)?;
    let seed_pos = breg.nodes.iter().position(|&n| n == seed_nid)?;
    let (seed_kind, seed_ins) = node_kind_ins(zir, seed_nid)?;
    if seed_pos >= im.step_pos
        || seed_kind != NodeKind::Prim(PrimOp::ArrayMake)
        || seed_ins.len() > MAX_PINGPONG_SEED_ELEMS
        || !bound_available_at_seed(zir, fl.mctx.opt, outer_body, breg, seed_pos, im.iv0)
        || !bound_available_at_seed(zir, fl.mctx.opt, outer_body, breg, seed_pos, im.bound)
        || !seed_only_used_by_step(
            fl,
            outer_body,
            im.seed_vid,
            im.step_nid,
            im.inner_nid,
            im.else_br,
        )
    {
        return None;
    }
    let elem_vid = find_single_push_elem(zir, im.inner_body, im.inner_pvid, im.inner_nvid)?;
    let (kind, want_tag) = classify_flat_pair(zir, fl.mctx.opt, im.inner_pvid, elem_vid)?;
    if !prev_is_readonly_and_single_dropped(fl, outer_body, im.step_nid, im.step_pos, prev_pvid) {
        return None;
    }
    Some(OuterCandidate {
        want_tag,
        kind,
        seed_nid,
        seed_elems: seed_ins.to_vec(),
        inner_body: im.inner_body,
        inner_slot: im.inner_slot,
        iv0: im.iv0,
        bound: im.bound,
        inclusive: im.inclusive,
    })
}

fn peel_record_get(zir: &ZirModule, vid: ValueId) -> ValueId {
    if let Some((get_nid, _)) = val_node(zir, vid)
        && let Some((NodeKind::Prim(PrimOp::RecordGet(field_sym)), [rec_vid])) =
            node_kind_ins(zir, get_nid)
        && let Some((mk_nid, _)) = val_node(zir, *rec_vid)
        && let Some((NodeKind::Prim(PrimOp::RecordMake), mk_ins)) = node_kind_ins(zir, mk_nid)
    {
        for pair in mk_ins.as_chunks::<2>().0 {
            if let Some((kn, _)) = val_node(zir, pair[0])
                && let Some(NodeKind::Const(cid)) = zir.nodes.get(kn).map(|n| n.kind)
                && matches!(zir.const_val(cid), Some(ConstVal::Atom(s)) if *s == field_sym)
            {
                return pair[1];
            }
        }
    }
    vid
}

struct StepLoc {
    step_nid: NodeId,
    step_pos: usize,
    inner_nid: NodeId,
    inner_body: RegionId,
    inner_slot: usize,
    else_br: Option<RegionId>,
}

fn match_theta_body(
    zir: &ZirModule,
    loc: StepLoc,
    theta_ins: &[ValueId],
    unmap: impl Fn(ValueId) -> ValueId,
) -> Option<InnerMatch> {
    let StepLoc {
        step_nid,
        step_pos,
        inner_nid,
        inner_body,
        inner_slot,
        else_br,
    } = loc;
    let (Some(ireg), Some(&seed_in)) = (zir.regions.get(inner_body), theta_ins.get(inner_slot))
    else {
        return None;
    };
    let (iv_idx, bound_vid, inclusive) = detect_inner_iv(zir, ireg)?;
    let (Some(&inner_pvid), Some(&inner_nvid), Some(&iv_in)) = (
        ireg.params.get(inner_slot),
        ireg.results.get(inner_slot + 1),
        theta_ins.get(iv_idx),
    ) else {
        return None;
    };
    let seed_vid = unmap(seed_in);
    let iv0 = resolve_const_or_outer(zir, unmap(iv_in));
    let bound_raw = if let Some(pos) = ireg.params.iter().position(|&p| p == bound_vid) {
        *theta_ins.get(pos)?
    } else if zir
        .values
        .get(bound_vid)
        .is_some_and(|v| v.region != inner_body)
    {
        bound_vid
    } else {
        return None;
    };
    let bound = resolve_const_or_outer(zir, unmap(bound_raw));
    Some(InnerMatch {
        step_nid,
        step_pos,
        inner_nid,
        inner_body,
        inner_slot,
        inner_pvid,
        inner_nvid,
        seed_vid,
        else_br,
        iv0,
        bound,
        inclusive,
    })
}

fn match_inner_step(zir: &ZirModule, breg: &Region, next_vid: ValueId) -> Option<InnerMatch> {
    let (step_nid, out_idx) = val_node(zir, next_vid)?;
    let step_pos = breg.nodes.iter().position(|&n| n == step_nid)?;
    let (step_kind, step_ins) = node_kind_ins(zir, step_nid)?;
    match step_kind {
        NodeKind::Theta { body: inner_body } => match_theta_body(
            zir,
            StepLoc {
                step_nid,
                step_pos,
                inner_nid: step_nid,
                inner_body,
                inner_slot: out_idx,
                else_br: None,
            },
            step_ins,
            |v| v,
        ),
        NodeKind::Gamma { branches } => {
            match_gamma_wrapped_theta(zir, step_nid, step_pos, out_idx, step_ins, branches)
        }
        _ => None,
    }
}

fn unmap_gamma_param(reg: &Region, gamma_fwd: &[ValueId], v: ValueId) -> ValueId {
    reg.params
        .iter()
        .position(|&p| p == v)
        .and_then(|pos| gamma_fwd.get(pos).copied())
        .unwrap_or(v)
}

fn match_gamma_wrapped_theta(
    zir: &ZirModule,
    gamma_nid: NodeId,
    gamma_pos: usize,
    out_idx: usize,
    gamma_ins: &[ValueId],
    branches: zed_zir::IdSpan,
) -> Option<InnerMatch> {
    let Some(&[b0, b1]) = zir.gamma_branches(branches) else {
        return None;
    };
    let gfwd = gamma_ins.get(1..).unwrap_or(&[]);
    for (else_br, then_br) in [(b0, b1), (b1, b0)] {
        if let Some(im) =
            match_gamma_pair(zir, gamma_nid, gamma_pos, out_idx, gfwd, else_br, then_br)
        {
            return Some(im);
        }
    }
    None
}

fn match_gamma_pair(
    zir: &ZirModule,
    gamma_nid: NodeId,
    gamma_pos: usize,
    out_idx: usize,
    gfwd: &[ValueId],
    else_br: RegionId,
    then_br: RegionId,
) -> Option<InnerMatch> {
    let (Some(ereg), Some(treg)) = (zir.regions.get(else_br), zir.regions.get(then_br)) else {
        return None;
    };
    let (Some(&else_res), Some(&then_res)) = (ereg.results.get(out_idx), treg.results.get(out_idx))
    else {
        return None;
    };
    let (inner_nid, inner_slot) = val_node(zir, then_res)?;
    let Some((NodeKind::Theta { body: inner_body }, theta_ins)) = node_kind_ins(zir, inner_nid)
    else {
        return None;
    };
    let im = match_theta_body(
        zir,
        StepLoc {
            step_nid: gamma_nid,
            step_pos: gamma_pos,
            inner_nid,
            inner_body,
            inner_slot,
            else_br: Some(else_br),
        },
        theta_ins,
        |v| unmap_gamma_param(treg, gfwd, v),
    )?;
    (unmap_gamma_param(ereg, gfwd, else_res) == im.seed_vid).then_some(im)
}

fn resolve_const_or_outer(zir: &ZirModule, vid: ValueId) -> BoundSource {
    if let Some((node, _)) = val_node(zir, vid)
        && let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Int(n)) = zir.const_val(cid)
        && let Some(k) = n.to_i64()
    {
        return BoundSource::Const(k);
    }
    BoundSource::Value(vid)
}

fn detect_inner_iv(zir: &ZirModule, ireg: &Region) -> Option<(usize, ValueId, bool)> {
    let (&cond_vid, next_vids) = ireg.results.split_first()?;
    let (cn, _) = val_node(zir, cond_vid)?;
    let Some((kind, [lhs, rhs])) = node_kind_ins(zir, cn) else {
        return None;
    };
    let inclusive = match kind {
        NodeKind::Prim(PrimOp::Lt) => false,
        NodeKind::Prim(PrimOp::Le) => true,
        _ => return None,
    };
    for (idx, (&pvid, &nvid)) in ireg.params.iter().zip(next_vids.iter()).enumerate() {
        if (*lhs == nvid || *lhs == pvid) && is_add_one(zir, pvid, nvid) {
            return Some((idx, *rhs, inclusive));
        }
    }
    None
}

fn is_add_one(zir: &ZirModule, p: ValueId, next: ValueId) -> bool {
    let Some((node, _)) = val_node(zir, next) else {
        return false;
    };
    let Some((NodeKind::Prim(PrimOp::Add), [a, b])) = node_kind_ins(zir, node) else {
        return false;
    };
    let Some(other) = (*a == p).then_some(*b).or_else(|| (*b == p).then_some(*a)) else {
        return false;
    };
    val_node(zir, other)
        .and_then(|(cn, _)| zir.nodes.get(cn))
        .is_some_and(|n| {
            matches!(
                n.kind,
                NodeKind::Const(cid)
                    if matches!(zir.const_val(cid), Some(ConstVal::Int(k)) if k.to_i64() == Some(1))
            )
        })
}

fn find_single_push_elem(
    zir: &ZirModule,
    inner_body: RegionId,
    pvid: ValueId,
    nvid: ValueId,
) -> Option<ValueId> {
    let (push_nid, _) = val_node(zir, nvid)?;
    let Some((NodeKind::Prim(PrimOp::ArrayPush), [arr, elem])) = node_kind_ins(zir, push_nid)
    else {
        return None;
    };
    if *arr != pvid {
        return None;
    }
    let mut uses = 0usize;
    let mut stack = vec![inner_body];
    while let Some(rid) = stack.pop() {
        if let Some(reg) = zir.regions.get(rid) {
            for &nid in &reg.nodes {
                for &inp in zir.node_inputs(nid).unwrap_or(&[]) {
                    if inp == pvid {
                        uses += 1;
                    }
                }
                if let Some(n) = zir.nodes.get(nid) {
                    push_child_regions(zir, n.kind, &mut stack);
                }
            }
        }
    }
    (uses == 1).then_some(*elem)
}

fn classify_flat_pair(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    out_param: ValueId,
    elem_vid: ValueId,
) -> Option<(u8, ObjTag)> {
    match opt.repr(elem_vid) {
        ValRepr::UnboxedI64 => Some((ARRAY_PREALLOC_FLAT_I64, ObjTag::FlatI64)),
        ValRepr::UnboxedF64 => Some((ARRAY_PREALLOC_FLAT_F64, ObjTag::FlatF64)),
        _ => match zir.edge_fact(out_param).map(|f| &f.ty) {
            Some(ZirType::Array(inner)) if **inner == ZirType::Int => {
                Some((ARRAY_PREALLOC_FLAT_I64, ObjTag::FlatI64))
            }
            Some(ZirType::Array(inner)) if **inner == ZirType::F64 => {
                Some((ARRAY_PREALLOC_FLAT_F64, ObjTag::FlatF64))
            }
            _ => None,
        },
    }
}

pub(super) fn eval_bound_source<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    src: BoundSource,
) -> Option<Value> {
    match src {
        BoundSource::Const(k) => Some(fl.builder.ins().iconst(types::I64, k)),
        BoundSource::Value(vid) => match fl.val(vid) {
            SsaVal::I64(v) => Some(v),
            _ => None,
        },
    }
}

pub(super) fn compute_trip_count<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    iv0: Value,
    bound_v: Value,
    inclusive: bool,
) -> Value {
    let b = &mut fl.builder;
    let zero = b.ins().iconst(types::I64, 0);
    let ovf = b.ins().iconst(types::I64, i64::MAX - 8);
    let diff = b.ins().isub(bound_v, iv0);
    let raw = if inclusive {
        b.ins().iadd_imm_s(diff, 1)
    } else {
        diff
    };
    let no_ovf = b.ins().icmp_imm_s(IntCC::SignedGreaterThan, raw, 0);
    let safe_raw = b.ins().select(no_ovf, raw, ovf);
    let cc = if inclusive {
        IntCC::SignedLessThanOrEqual
    } else {
        IntCC::SignedLessThan
    };
    let ok = b.ins().icmp(cc, iv0, bound_v);
    b.ins().select(ok, safe_raw, zero)
}

fn bound_available_at_seed(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    outer_body: RegionId,
    breg: &Region,
    seed_pos: usize,
    src: BoundSource,
) -> bool {
    let BoundSource::Value(vid) = src else {
        return true;
    };
    if opt.repr(vid) != ValRepr::UnboxedI64 {
        return false;
    }
    let Some(v) = zir.values.get(vid) else {
        return false;
    };
    if v.region != outer_body {
        return !region_contains(zir, outer_body, v.region);
    }
    match v.origin {
        ValueOrigin::RegionParam { .. } => true,
        ValueOrigin::NodeOutput { node, .. } => breg
            .nodes
            .iter()
            .position(|&n| n == node)
            .is_some_and(|p| p < seed_pos),
    }
}

fn region_contains(zir: &ZirModule, root: RegionId, target: RegionId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if rid == target {
            return true;
        }
        if let Some(reg) = zir.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(n) = zir.nodes.get(nid) {
                    push_child_regions(zir, n.kind, &mut stack);
                }
            }
        }
    }
    false
}
