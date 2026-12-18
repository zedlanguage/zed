//! Preheader affine bounds-check elision & `invariant_ok` certification for hoisted
//! mutable flat vectors in `Theta` loops (`Wave O25`, `#![forbid(unsafe_code)]`).
//!
//! Supports both ascending (`iv' = iv + step`, `1 <= step <= 1024`) and decrementing
//! (`iv' = iv - step`) induction variables with invariant bounds, including
//! loop-invariant `base + iv + c` 2D row/grid offsets, emitting one overflow-safe
//! preheader check per vector. Failing loops fall back to the exact checked slow
//! path (never an unchecked access).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::ObjTag;
use zed_zir::{ConstVal, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::HoistedMutFlat;
use super::ssa_flat_mut_nested::affine_base_offset;
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_loop_prealloc::{detect_theta_induction, resolve_invariant_i64};
use crate::ssa_lower::FuncLowerCtx;

/// Largest `|c|` accepted in `iv + c` so preheader limit arithmetic never overflows.
pub(super) const MAX_AFFINE_OFFSET: i64 = 1 << 20;
/// Largest constant stride `|step|` accepted for strided/decrementing `Theta` BCE.
const MAX_THETA_STRIDE: i64 = 1024;

/// Active per-loop table mapping ZIR `ValueId`s to their preheader-verified
/// [`HoistedMutFlat`] header, plus the `(index, pre_ptr)` pairs whose bounds the
/// preheader already proved.
#[derive(Default)]
pub(crate) struct HoistedMutFlatTable {
    entries: FastHashMap<ValueId, HoistedMutFlat>,
    bce: FastHashSet<(ValueId, Value)>,
    scope_undo: Vec<(ValueId, Option<HoistedMutFlat>)>,
    unswitched: bool,
}

impl HoistedMutFlatTable {
    #[must_use]
    pub(crate) fn get(&self, vid: ValueId) -> Option<HoistedMutFlat> {
        self.entries.get(&vid).copied()
    }
    pub(crate) fn insert(&mut self, vid: ValueId, hdr: HoistedMutFlat) -> Option<HoistedMutFlat> {
        self.entries.insert(vid, hdr)
    }
    pub(crate) fn insert_scoped(&mut self, vid: ValueId, hdr: HoistedMutFlat) {
        let prev = self.entries.insert(vid, hdr);
        self.scope_undo.push((vid, prev));
    }
    #[must_use]
    pub(crate) fn save_scope(&self) -> usize {
        self.scope_undo.len()
    }
    pub(crate) fn restore_scope(&mut self, mark: usize) {
        let tail = self.scope_undo.split_off(mark);
        self.restore(tail);
    }
    pub(super) fn insert_bce(&mut self, idx: ValueId, pre_ptr: Value) {
        self.bce.insert((idx, pre_ptr));
    }
    pub(crate) fn clear(&mut self) {
        self.entries.clear();
        self.bce.clear();
        self.scope_undo.clear();
        self.unswitched = false;
    }
    #[must_use]
    pub(crate) fn is_unswitched(&self) -> bool {
        self.unswitched
    }
    pub(crate) fn set_unswitched(&mut self, v: bool) {
        self.unswitched = v;
    }

    #[must_use]
    pub(crate) fn invariant_ok_values(&self) -> Vec<Value> {
        let mut out: Vec<Value> = self
            .entries
            .values()
            .filter_map(|h| h.invariant_ok)
            .collect();
        out.sort_by_key(|v| v.as_u32());
        out.dedup();
        out
    }

    pub(crate) fn restore(&mut self, undo: Vec<(ValueId, Option<HoistedMutFlat>)>) {
        for (vid, prev) in undo.into_iter().rev() {
            if let Some(h) = prev {
                self.entries.insert(vid, h);
            } else {
                self.entries.remove(&vid);
            }
        }
    }

    /// Returns `true` when index `idx` against header `mh` was proven in-bounds by
    /// the preheader (valid only on the `cp == mh.pre_ptr` fast path).
    #[must_use]
    pub(crate) fn proves_idx(&self, idx: Option<ValueId>, mh: HoistedMutFlat) -> bool {
        idx.is_some_and(|i| self.bce.contains(&(i, mh.pre_ptr)))
    }
}

/// Scope guard returned by [`super::hoist_theta_mut_flat_headers`].
#[derive(Default)]
pub(crate) struct ThetaMutLicmState {
    pub(super) undo: Vec<(ValueId, Option<HoistedMutFlat>)>,
    bce_added: Vec<(ValueId, Value)>,
}

impl ThetaMutLicmState {
    pub(crate) fn restore<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) {
        let tbl = &mut fl.mctx.ext.hoisted_mut_flat_vecs;
        for key in self.bce_added {
            tbl.bce.remove(&key);
        }
        tbl.restore(self.undo);
    }
}

pub(super) fn const_int_of(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(vid).map(|v| v.origin) else {
        return None;
    };
    let Some(NodeKind::Const(cid)) = zir.nodes.get(node).map(|n| n.kind) else {
        return None;
    };
    match zir.const_val(cid) {
        Some(ConstVal::Int(n)) => n.to_i64(),
        _ => None,
    }
}

pub(super) fn outer_of_region_param(
    zir: &ZirModule,
    region: RegionId,
    index: usize,
) -> Option<ValueId> {
    zir.nodes.iter_enumerated().find_map(|(nid, node)| {
        let ins = zir.node_inputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::ElseHandle { body, .. } if body == region => ins.get(index).copied(),
            NodeKind::Gamma { branches }
                if zir
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .contains(&region) =>
            {
                ins.get(1 + index).copied()
            }
            _ => None,
        }
    })
}

/// Resolves `vid` to `iv + c`, returning `c` (`None` when not provably affine in `iv`).
pub(crate) fn affine_offset(zir: &ZirModule, vid: ValueId, iv: ValueId) -> Option<i64> {
    affine_base_offset(zir, vid, iv, |_| false).map(|(_, c)| c)
}

pub(super) struct ThetaInd {
    iv_idx: usize,
    bound_vid: ValueId,
    step: i64,
    inclusive: bool,
    checks_next: bool,
    is_ne: bool,
}

fn unwrap_load_param(zir: &ZirModule, mut v: ValueId) -> ValueId {
    for _ in 0..4 {
        let Some(ValueOrigin::NodeOutput { node, .. }) = zir.values.get(v).map(|x| x.origin) else {
            break;
        };
        let Some(nd) = zir.nodes.get(node) else { break };
        if let NodeKind::LoadParam { index } = nd.kind
            && let Some(p) = zir
                .regions
                .get(nd.region)
                .and_then(|r| r.params.get(index as usize))
        {
            v = *p;
        } else {
            break;
        }
    }
    v
}

/// Detects general ascending (`step > 0`) or decrementing (`step < 0`) `Theta`
/// induction variables when `detect_theta_induction` (`step == +1`) does not match.
pub(super) fn detect_general_theta_ind(
    zir: &ZirModule,
    body: RegionId,
    body_params: &[ValueId],
) -> Option<ThetaInd> {
    if let Some((ind, _)) = detect_theta_induction(zir, body, body_params) {
        return Some(ThetaInd {
            iv_idx: ind.iv_idx,
            bound_vid: ind.bound_vid,
            step: 1,
            inclusive: ind.inclusive,
            checks_next: ind.checks_next,
            is_ne: false,
        });
    }
    let reg = zir.regions.get(body)?;
    let &cond = reg.results.first()?;
    let ValueOrigin::NodeOutput { node: cn, .. } = zir.values.get(cond)?.origin else {
        return None;
    };
    let NodeKind::Prim(op @ (PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge | PrimOp::Ne)) =
        zir.nodes.get(cn)?.kind
    else {
        return None;
    };
    let &[lhs, rhs] = zir.node_inputs(cn).unwrap_or(&[]) else {
        return None;
    };
    let (rl, rr) = (unwrap_load_param(zir, lhs), unwrap_load_param(zir, rhs));
    for (iv_idx, &pv) in body_params.iter().enumerate() {
        let Some(&next_v) = reg.results.get(1 + iv_idx) else {
            continue;
        };
        let Some(step) = affine_offset(zir, next_v, pv) else {
            continue;
        };
        if step == 0 || step.abs() > MAX_THETA_STRIDE {
            continue;
        }
        let next_u = unwrap_load_param(zir, next_v);
        let (checks_next, bound_vid, cmp_lt, inclusive, is_ne) = match (op, step > 0) {
            (PrimOp::Lt | PrimOp::Le, true) if rl == pv || rl == next_u => {
                (rl == next_u, rr, true, op == PrimOp::Le, false)
            }
            (PrimOp::Gt | PrimOp::Ge, true) if rr == pv || rr == next_u => {
                (rr == next_u, rl, true, op == PrimOp::Ge, false)
            }
            (PrimOp::Gt | PrimOp::Ge, false) if rl == pv || rl == next_u => {
                (rl == next_u, rr, false, op == PrimOp::Ge, false)
            }
            (PrimOp::Lt | PrimOp::Le, false) if rr == pv || rr == next_u => {
                (rr == next_u, rl, false, op == PrimOp::Le, false)
            }
            (PrimOp::Ne, false) if rl == pv || rl == next_u => {
                (rl == next_u, rr, false, false, true)
            }
            (PrimOp::Ne, false) if rr == pv || rr == next_u => {
                (rr == next_u, rl, false, false, true)
            }
            _ => continue,
        };
        if cmp_lt == (step > 0) {
            return Some(ThetaInd {
                iv_idx,
                bound_vid,
                step,
                inclusive,
                checks_next,
                is_ne,
            });
        }
    }
    None
}

struct FlatAccesses {
    all: Vec<(ValueId, ValueId)>,
    sets: Vec<(ValueId, ValueId, ValueId)>,
}

fn collect_flat_accesses(zir: &ZirModule, rid: RegionId) -> FlatAccesses {
    let mut acc = FlatAccesses {
        all: Vec::new(),
        sets: Vec::new(),
    };
    let mut stack = vec![rid];
    while let Some(r) = stack.pop() {
        let Some(reg) = zir.regions.get(r) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = zir.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            match kind {
                NodeKind::Prim(PrimOp::ArrayGet) if ins.len() >= 2 => {
                    acc.all.push((ins[0], ins[1]));
                }
                NodeKind::Prim(PrimOp::ArraySet) if ins.len() >= 3 => {
                    acc.all.push((ins[0], ins[1]));
                    acc.sets.push((ins[0], ins[1], ins[2]));
                }
                NodeKind::ElseHandle { body, .. } => stack.push(body),
                NodeKind::Gamma { branches } => {
                    stack.extend(zir.gamma_branches(branches).unwrap_or(&[]).iter().copied());
                }
                NodeKind::Theta { body } => stack.push(body),
                _ => {}
            }
        }
    }
    acc
}

fn emit_affine_range_cond(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    eff_len: Value,
    ind: &ThetaInd,
    (init, bound): (Value, Value),
    (c_min, c_max): (i64, i64),
) -> Value {
    let lo_init = b
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, init, -c_min);
    let lim_hi = b.ins().iadd_imm_s(eff_len, -c_max);
    let hi_init = b.ins().icmp(IntCC::SignedLessThan, init, lim_hi);
    let mut ok = b.ins().band(lo_init, hi_init);
    if ind.step > 0 {
        let k = i64::from(ind.inclusive) + if ind.checks_next { 0 } else { ind.step } - 1;
        let lim_b = b.ins().iadd_imm_s(eff_len, -c_max - k);
        let b_ok = b.ins().icmp(IntCC::SignedLessThan, bound, lim_b);
        ok = b.ins().band(ok, b_ok);
    } else {
        let abs_s = -ind.step;
        let lo_margin = if ind.checks_next {
            i64::from(!ind.inclusive)
        } else {
            i64::from(!ind.inclusive) - abs_s
        };
        let min_b = -c_min - lo_margin;
        let b_ok = b
            .ins()
            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, bound, min_b);
        ok = b.ins().band(ok, b_ok);
        if ind.is_ne {
            let ord = b.ins().icmp(IntCC::SignedGreaterThanOrEqual, init, bound);
            ok = b.ins().band(ok, ord);
        }
    }
    ok
}

fn emit_group_range_ok<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    hdr: HoistedMutFlat,
    ind: &ThetaInd,
    (init, bound): (Value, Value),
    ranges: &[(Option<Value>, i64, i64)],
) -> Value {
    let b = &mut fl.builder;
    let mut all_ok: Option<Value> = None;
    for &(base_opt, c_min, c_max) in ranges {
        let ok = if let Some(base_val) = base_opt {
            let base_ok = b
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, base_val, hdr.len);
            let eff_len = b.ins().isub(hdr.len, base_val);
            let r_ok = emit_affine_range_cond(b, eff_len, ind, (init, bound), (c_min, c_max));
            b.ins().band(base_ok, r_ok)
        } else {
            emit_affine_range_cond(b, hdr.len, ind, (init, bound), (c_min, c_max))
        };
        all_ok = Some(match all_ok {
            Some(prev) => b.ins().band(prev, ok),
            None => ok,
        });
    }
    let bad = b.ins().iconst(types::I64, 1);
    match all_ok {
        Some(ok) => b.ins().select(ok, hdr.pre_ptr, bad),
        None => bad,
    }
}

struct BceGroup {
    hdr: HoistedMutFlat,
    ranges: Vec<(Option<Value>, i64, i64)>,
    idxs: Vec<ValueId>,
}

/// Narrows this `Theta`'s hoisted mutable flat headers so in-loop `base + iv + c`
/// accesses skip their per-iteration bounds checks and certifies `invariant_ok`.
pub(super) fn narrow_theta_mut_flat_bce<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    state: &mut ThetaMutLicmState,
) {
    let zir = fl.mctx.zir;
    let Some(ind) = detect_general_theta_ind(zir, body, body_params) else {
        return;
    };
    let (Some(&iv), Some(&SsaVal::I64(init))) =
        (body_params.get(ind.iv_idx), init_vals.get(ind.iv_idx))
    else {
        return;
    };
    let Some(bound) = resolve_invariant_i64(fl, body, body_params, init_vals, ind.bound_vid) else {
        return;
    };
    let acc = collect_flat_accesses(zir, body);
    let mut groups: Vec<BceGroup> = Vec::new();
    for &(v, idx) in &acc.all {
        let Some(hdr) = fl.mctx.ext.hoisted_mut_flat_vecs.get(v) else {
            continue;
        };
        if !state.undo.iter().any(|&(u, _)| u == v) {
            continue;
        }
        let Some((base_vid, c)) = affine_base_offset(zir, idx, iv, |cand| {
            cand != iv && resolve_invariant_i64(fl, body, body_params, init_vals, cand).is_some()
        }) else {
            continue;
        };
        let base_val =
            base_vid.and_then(|bv| resolve_invariant_i64(fl, body, body_params, init_vals, bv));
        if base_vid.is_some() && base_val.is_none() {
            continue;
        }
        match groups.iter_mut().find(|g| g.hdr.pre_ptr == hdr.pre_ptr) {
            Some(g) => {
                match g.ranges.iter_mut().find(|r| r.0 == base_val) {
                    Some(r) => (r.1, r.2) = (r.1.min(c), r.2.max(c)),
                    None => g.ranges.push((base_val, c, c)),
                }
                g.idxs.push(idx);
            }
            None => groups.push(BceGroup {
                hdr,
                ranges: vec![(base_val, c, c)],
                idxs: vec![idx],
            }),
        }
    }
    apply_bce_groups(fl, &ind, (init, bound), &acc.sets, groups, state);
}

fn apply_bce_groups<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ind: &ThetaInd,
    (init, bound): (Value, Value),
    sets: &[(ValueId, ValueId, ValueId)],
    groups: Vec<BceGroup>,
    state: &mut ThetaMutLicmState,
) {
    for BceGroup { hdr, ranges, idxs } in groups {
        let pre_ptr = emit_group_range_ok(fl, hdr, ind, (init, bound), &ranges);
        let want_repr = hdr.known_tag.map(|kt| match kt {
            ObjTag::FlatF64 => ValRepr::UnboxedF64,
            _ => ValRepr::UnboxedI64,
        });
        let all_sets_safe = want_repr.is_some_and(|wr| {
            sets.iter()
                .filter(|&&(a, _, _)| {
                    fl.mctx
                        .ext
                        .hoisted_mut_flat_vecs
                        .get(a)
                        .is_some_and(|h| h.pre_ptr == hdr.pre_ptr)
                })
                .all(|&(_, i, val)| {
                    idxs.contains(&i)
                        && fl.mctx.opt.val_reprs.get(i).copied() == Some(ValRepr::UnboxedI64)
                        && fl.mctx.opt.val_reprs.get(val).copied() == Some(wr)
                })
        });
        let invariant_ok =
            all_sets_safe.then(|| fl.builder.ins().icmp_imm_s(IntCC::NotEqual, pre_ptr, 1));
        let narrowed = HoistedMutFlat {
            pre_ptr,
            invariant_ok,
            ..hdr
        };
        let tbl = &mut fl.mctx.ext.hoisted_mut_flat_vecs;
        for &(vid, _) in &state.undo {
            if tbl.get(vid).is_some_and(|h| h.pre_ptr == hdr.pre_ptr) {
                tbl.insert(vid, narrowed);
            }
        }
        for idx in idxs {
            if tbl.bce.insert((idx, pre_ptr)) {
                state.bce_added.push((idx, pre_ptr));
            }
        }
    }
}

#[cfg(test)]
#[path = "ssa_flat_mut_p2b_tests.rs"]
mod p2b_tests;
#[cfg(test)]
#[path = "ssa_flat_mut_bce_tests.rs"]
mod tests;
