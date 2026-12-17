//! Fast-loop register pinning, pre-offset push pointers, constant index-offset
//! folding, and adjacent-read shift-register promotion (`0` `unsafe`).
//!
//! Operates strictly inside preheader-verified, call-free `FastLoopPlan` `Theta`
//! fast paths (`ssa_theta_fast_loop`):
//! 1. **Zero-spill invariant pinning**: threads loop-invariant array pointers,
//!    pre-offset push write pointers (`ap + (base_off << 3) + FLAT_DATA_OFF`),
//!    and hot invariant scalars (`I64`/`F64`) as fresh `fast_header` block
//!    parameters so Cranelift `regalloc2` keeps them in registers across the
//!    entire inner loop without stack-slot reloads.
//! 2. **Constant index-offset folding**: lowers `arr[iv + c]` (`1 <= c <= 8`)
//!    directly as `load [pinned_ptr + (iv << 3) + (FLAT_DATA_OFF + c * 8)]`
//!    by matching `idx_reg == iv + c` on Cranelift's DFG (covering both
//!    `ssa_flat_vec` and `ssa_flat_else`).
//! 3. **Adjacent-read shift-register promotion** (Callahan-Carr-Kennedy scalar
//!    replacement): when a call-free `iv' = iv + 1` fast loop reads both
//!    `arr[iv + c]` and `arr[iv + c + 1]` from the same read-only hoisted flat
//!    array, preloads `arr[iv0 + c]` in `fast_entry` and carries it in a
//!    register across iterations, eliminating one memory load per iteration.

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_opt_emit.rs"]
pub(super) mod emit;

pub(crate) use emit::{
    and_shift_alias_guards, append_fast_header_opt_params, emit_fast_branch_with_opt,
    emit_fast_entry_opt_args, emit_fast_loop_array_get, enter_fast_header_opt, pack_ssa_block_args,
};

use super::MAX_CONST_IDX_OFFSET;
use cranelift_codegen::ir::{BlockArg, Value};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::ObjTag;
use zed_zir::{ConstVal, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::push_child_regions;
use crate::ssa_o15b_push::FastPushGuard;

const MAX_PINNED_EXTRA_PARAMS: usize = 8;
pub(super) const MAX_SHIFT_OFFSET: i64 = 8;

/// Planned adjacent-read shift register (`arr[iv + c]` fed by `arr[iv + c + 1]`).
#[derive(Clone, Copy)]
pub(crate) struct ShiftRegPlan {
    pub(crate) arr_ptr: Value,
    pub(crate) lo_off: i64,
    pub(crate) want_tag: ObjTag,
}

/// Complete fast-loop register-pinning and shift-register plan for one `Theta`.
#[derive(Default)]
pub(crate) struct FastLoopOptPlan {
    pub(crate) iv_pvid: Option<ValueId>,
    pub(crate) pinned_arr_ptrs: Vec<Value>,
    pub(crate) pinned_pushes: Vec<(ValueId, Value, Value)>,
    pub(crate) pinned_scalars: Vec<(ValueId, SsaVal)>,
    pub(crate) shifts: Vec<ShiftRegPlan>,
    pub(crate) alias_check_pairs: Vec<(Value, Value)>,
}

/// Active per-`(arr_ptr, offset)` action for shift-register promotion inside `fast_header`.
#[derive(Clone, Copy)]
pub(crate) enum ShiftReadAction {
    UseCarried(Value, ObjTag),
    LoadAndFeed {
        slot: usize,
        disp: i32,
        want_tag: ObjTag,
    },
}

/// Active fast-loop optimization tables installed while lowering `fast_header`.
#[derive(Default)]
pub(crate) struct FastLoopOptState {
    pub(crate) iv_val: Option<Value>,
    pub(crate) pinned_arr_ptrs: FastHashMap<Value, Value>,
    pub(crate) pinned_push_bases: FastHashMap<ValueId, Value>,
    pub(crate) shift_reads: FastHashMap<(Value, i64), ShiftReadAction>,
    pub(crate) shift_next: Vec<Option<Value>>,
    pub(crate) capture_push: Option<Option<Value>>,
}

impl FastLoopOptState {
    pub(crate) fn clear(&mut self) {
        self.iv_val = None;
        self.pinned_arr_ptrs.clear();
        self.pinned_push_bases.clear();
        self.shift_reads.clear();
        self.shift_next.clear();
        self.capture_push = None;
    }
}

/// Active handle returned by [`enter_fast_header_opt`] to build backedge args
/// and restore outer state on exit.
pub(crate) struct FastHeaderOptScope {
    prev_state: FastLoopOptState,
    saved_scalars: Vec<(ValueId, SsaVal)>,
    invariant_params: Vec<Value>,
    shift_params: Vec<Value>,
}

impl FastHeaderOptScope {
    /// Appends invariant and shift-register backedge arguments to `back_args`.
    pub(crate) fn append_backedge_args<M: Module>(
        &self,
        fl: &FuncLowerCtx<'_, '_, M>,
        back_args: &mut Vec<BlockArg>,
    ) {
        for &v in &self.invariant_params {
            back_args.push(BlockArg::Value(v));
        }
        for (idx, &fallback) in self.shift_params.iter().enumerate() {
            let next_v = fl
                .mctx
                .ext
                .o15b
                .fast_loop_opt
                .shift_next
                .get(idx)
                .copied()
                .flatten()
                .unwrap_or(fallback);
            back_args.push(BlockArg::Value(next_v));
        }
    }

    /// Restores saved scalar bindings and outer `FastLoopOptState`.
    pub(crate) fn restore<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) {
        for (vid, orig) in self.saved_scalars {
            fl.set_val(vid, orig);
        }
        fl.mctx.ext.o15b.fast_loop_opt = self.prev_state;
    }
}

/// Analyzes a `FastLoopPlan` body for register pinning, pre-offset push bases,
/// constant index-offset folding, and adjacent-read shift-register promotion.
pub(crate) fn plan_fast_loop_opt<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    iv_pvid: ValueId,
    pushes: &[(usize, ValueId, FastPushGuard)],
    arrays: &[(Value, Value, i64)],
) -> FastLoopOptPlan {
    let zir = fl.mctx.zir;
    let ok = fl.mctx.ext.active_fuel.is_none()
        && zir
            .regions
            .get(body)
            .and_then(|r| r.results.first())
            .is_some_and(|&c| fl.mctx.opt.repr(c) == ValRepr::UnboxedBool);
    if !ok {
        return FastLoopOptPlan::default();
    }

    let mut plan = FastLoopOptPlan {
        iv_pvid: Some(iv_pvid),
        ..FastLoopOptPlan::default()
    };
    let mut budget = MAX_PINNED_EXTRA_PARAMS;

    let mut push_ptrs: FastHashSet<Value> = FastHashSet::default();
    for &(slot, pvid, guard) in pushes {
        if let Some(SsaVal::Word(_, ap)) = init_vals.get(slot).copied() {
            push_ptrs.insert(ap);
            if budget > 0 {
                plan.pinned_pushes.push((pvid, ap, guard.base_off));
                budget -= 1;
            }
        }
    }

    let mut arr_set: FastHashSet<Value> = FastHashSet::default();
    for &(aptr, _, _) in arrays {
        if arr_set.insert(aptr) && budget > 0 {
            plan.pinned_arr_ptrs.push(aptr);
            budget -= 1;
        }
    }

    let scan = scan_body_opt_facts(fl, body, body_params, iv_pvid, &arr_set);
    if !scan.has_array_set {
        for cand in scan.shift_candidates {
            if budget == 0 || push_ptrs.contains(&cand.arr_ptr) {
                continue;
            }
            for &pp in &push_ptrs {
                plan.alias_check_pairs.push((cand.arr_ptr, pp));
            }
            plan.shifts.push(cand);
            budget -= 1;
        }
    }

    for (vid, sv) in scan.inv_scalars {
        if budget == 0 {
            break;
        }
        plan.pinned_scalars.push((vid, sv));
        budget -= 1;
    }

    plan
}

struct BodyOptScan {
    shift_candidates: Vec<ShiftRegPlan>,
    inv_scalars: Vec<(ValueId, SsaVal)>,
    has_array_set: bool,
}

fn push_opt_child_regions(
    zir: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    is_uncond: bool,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    stack: &mut Vec<(RegionId, bool)>,
) {
    match kind {
        NodeKind::Gamma { branches } => {
            let fwd = ins.get(1..).unwrap_or(&[]);
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                record_param_aliases(zir, br, fwd, aliases);
                stack.push((br, false));
            }
        }
        NodeKind::ElseHandle {
            body: eb,
            arms,
            default_arm,
        } => {
            record_param_aliases(zir, eb, ins, aliases);
            stack.push((eb, is_uncond));
            for a in zir.else_arms(arms).unwrap_or(&[]) {
                record_param_aliases(zir, a.handler, ins, aliases);
                stack.push((a.handler, false));
            }
            if let Some(da) = default_arm {
                record_param_aliases(zir, da, ins, aliases);
                stack.push((da, false));
            }
        }
        k => {
            let mut kids = Vec::new();
            push_child_regions(zir, k, &mut kids);
            kids.into_iter().for_each(|r| stack.push((r, false)));
        }
    }
}

fn scan_body_opt_facts<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    iv_pvid: ValueId,
    arr_set: &FastHashSet<Value>,
) -> BodyOptScan {
    let zir = fl.mctx.zir;
    let mut defined_inside: FastHashSet<ValueId> = body_params.iter().copied().collect();
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut inv_seen: FastHashSet<ValueId> = FastHashSet::default();
    let mut inv_scalars: Vec<(ValueId, SsaVal)> = Vec::new();
    let mut uncond_reads: FastHashMap<(Value, i64), ObjTag> = FastHashMap::default();
    let mut has_array_set = false;

    let mut stack = vec![(body, true)];
    while let Some((rid, is_uncond)) = stack.pop() {
        let (params, nodes) = zir
            .regions
            .get(rid)
            .map_or((&[][..], &[][..]), |r| (&r.params[..], &r.nodes[..]));
        defined_inside.extend(params.iter().copied());
        for &nid in nodes {
            let kind = zir.nodes.get(nid).map(|n| n.kind);
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            let outs = zir.node_outputs(nid).unwrap_or(&[]);
            defined_inside.extend(outs.iter().copied());

            for &iv in ins {
                if !defined_inside.contains(&iv) && inv_seen.insert(iv) && !is_const_value(zir, iv)
                {
                    let sv = fl.val(iv);
                    if matches!(sv, SsaVal::I64(_) | SsaVal::F64(_)) {
                        inv_scalars.push((iv, sv));
                    }
                }
            }

            match kind {
                Some(NodeKind::Prim(PrimOp::ArraySet)) => has_array_set = true,
                Some(NodeKind::Prim(PrimOp::ArrayGet)) => {
                    record_opt_array_get(
                        fl,
                        ins,
                        outs,
                        iv_pvid,
                        is_uncond,
                        arr_set,
                        &aliases,
                        &mut uncond_reads,
                    );
                }
                Some(k) => push_opt_child_regions(zir, k, ins, is_uncond, &mut aliases, &mut stack),
                None => {}
            }
        }
    }

    BodyOptScan {
        shift_candidates: collect_shift_candidates(&uncond_reads),
        inv_scalars,
        has_array_set,
    }
}

fn collect_shift_candidates(uncond_reads: &FastHashMap<(Value, i64), ObjTag>) -> Vec<ShiftRegPlan> {
    let mut shift_candidates = Vec::new();
    let mut used_keys: FastHashSet<(Value, i64)> = FastHashSet::default();
    let mut keys: Vec<(Value, i64)> = uncond_reads.keys().copied().collect();
    keys.sort_by_key(|&(p, off)| (p.as_u32(), off));
    for (arr_ptr, lo_off) in keys {
        if used_keys.contains(&(arr_ptr, lo_off)) {
            continue;
        }
        if let (Some(&lo_tag), Some(&hi_tag)) = (
            uncond_reads.get(&(arr_ptr, lo_off)),
            uncond_reads.get(&(arr_ptr, lo_off + 1)),
        ) && lo_tag == hi_tag
            && matches!(lo_tag, ObjTag::FlatI64 | ObjTag::FlatF64)
        {
            used_keys.insert((arr_ptr, lo_off));
            used_keys.insert((arr_ptr, lo_off + 1));
            shift_candidates.push(ShiftRegPlan {
                arr_ptr,
                lo_off,
                want_tag: lo_tag,
            });
        }
    }
    shift_candidates
}

#[expect(
    clippy::too_many_arguments,
    reason = "ArrayGet opt scanner records unconditional shift-register read offsets"
)]
fn record_opt_array_get<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    ins: &[ValueId],
    outs: &[ValueId],
    iv_pvid: ValueId,
    is_uncond: bool,
    arr_set: &FastHashSet<Value>,
    aliases: &FastHashMap<ValueId, ValueId>,
    uncond_reads: &mut FastHashMap<(Value, i64), ObjTag>,
) {
    if !is_uncond {
        return;
    }
    let (Some(&arr_v), Some(&idx_v), Some(&out_v)) = (ins.first(), ins.get(1), outs.first()) else {
        return;
    };
    let out_repr = fl.mctx.opt.repr(out_v);
    let Some(h) = fl
        .mctx
        .ext
        .active_frame_slots
        .flat_licm
        .lookup(arr_v, out_repr)
    else {
        return;
    };
    if !arr_set.contains(&h.ptr) {
        return;
    }
    if let Some(off) = match_iv_plus_const(fl.mctx.zir, idx_v, iv_pvid, aliases) {
        uncond_reads.entry((h.ptr, off)).or_insert(h.want_tag);
    }
}

fn is_const_value(zir: &ZirModule, vid: ValueId) -> bool {
    matches!(
        zir.values.get(vid).map(|d| d.origin),
        Some(ValueOrigin::NodeOutput { node, .. })
            if matches!(zir.nodes.get(node).map(|n| n.kind), Some(NodeKind::Const(_)))
    )
}

pub(crate) fn record_param_aliases(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    aliases: &mut FastHashMap<ValueId, ValueId>,
) {
    for (&pvid, &outer) in zir
        .regions
        .get(rid)
        .map_or(&[][..], |r| &r.params)
        .iter()
        .zip(fwd.iter())
    {
        let root = resolve_alias(outer, aliases);
        aliases.insert(pvid, root);
    }
}

pub(crate) fn resolve_alias(mut vid: ValueId, aliases: &FastHashMap<ValueId, ValueId>) -> ValueId {
    for _ in 0..8 {
        match aliases.get(&vid) {
            Some(&next) if next != vid => vid = next,
            _ => break,
        }
    }
    vid
}

pub(crate) fn match_iv_plus_const(
    zir: &ZirModule,
    vid: ValueId,
    iv_pvid: ValueId,
    aliases: &FastHashMap<ValueId, ValueId>,
) -> Option<i64> {
    let v = resolve_alias(vid, aliases);
    if v == iv_pvid {
        return Some(0);
    }
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(v).map(|d| d.origin) else {
        return None;
    };
    let (Some(NodeKind::Prim(PrimOp::Add)), [a, b]) = (
        zir.nodes.get(node).map(|n| n.kind),
        zir.node_inputs(node).unwrap_or(&[]),
    ) else {
        return None;
    };
    let ra = resolve_alias(*a, aliases);
    let rb = resolve_alias(*b, aliases);
    if ra == iv_pvid {
        const_small_offset(zir, rb)
    } else if rb == iv_pvid {
        const_small_offset(zir, ra)
    } else {
        None
    }
}

fn const_small_offset(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|d| d.origin) else {
        return None;
    };
    let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind) else {
        return None;
    };
    let Some(ConstVal::Int(n)) = zir.const_val(cid) else {
        return None;
    };
    n.to_i64()
        .filter(|k| (0..=MAX_CONST_IDX_OFFSET).contains(k))
}
