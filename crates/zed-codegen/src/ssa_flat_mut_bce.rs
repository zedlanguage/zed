//! Preheader affine bounds-check elision for hoisted mutable flat vectors (`Wave O25`).
//!
//! For a `Theta` whose induction variable `iv` starts at `init`, steps by `+1`, and
//! exits on an invariant `iv(') < bound` / `<= bound`, every body index `iv + c` of a
//! preheader-hoisted fixed-length `FlatI64`/`FlatF64` vector stays inside
//! `[init + c, max(init, bound + k) + c]`. One preheader check per vector proves all
//! such indices in-bounds; on failure the hoisted `pre_ptr` becomes the `1` sentinel,
//! so the in-loop `cp == pre_ptr` guard (already required for uniqueness) also
//! certifies bounds and every per-iteration `idx < len` compare disappears. Failing
//! loops fall back to the exact checked slow path (never an unchecked access).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ConstVal, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::HoistedMutFlat;
use crate::abi_map::SsaVal;
use crate::ssa_loop_prealloc::{detect_theta_induction, resolve_invariant_i64};
use crate::ssa_lower::FuncLowerCtx;

/// Largest `|c|` accepted in `iv + c` so preheader limit arithmetic never overflows.
const MAX_AFFINE_OFFSET: i64 = 1 << 20;

/// Active per-loop table mapping ZIR `ValueId`s to their preheader-verified
/// [`HoistedMutFlat`] header, plus the `(index, pre_ptr)` pairs whose bounds the
/// preheader already proved.
#[derive(Default)]
pub(crate) struct HoistedMutFlatTable {
    entries: FastHashMap<ValueId, HoistedMutFlat>,
    bce: FastHashSet<(ValueId, Value)>,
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

    pub(super) fn insert_bce(&mut self, idx: ValueId, pre_ptr: Value) {
        self.bce.insert((idx, pre_ptr));
    }

    pub(crate) fn clear(&mut self) {
        self.entries.clear();
        self.bce.clear();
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

/// Maps a nested `ElseHandle`/`Gamma` region parameter to the outer value bound to it.
fn outer_of_region_param(zir: &ZirModule, region: RegionId, index: usize) -> Option<ValueId> {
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
    let (mut cur, mut acc) = (vid, 0i64);
    for _ in 0..8 {
        if cur == iv {
            return Some(acc);
        }
        match zir.values.get(cur)?.origin {
            ValueOrigin::RegionParam { region, index } => {
                cur = outer_of_region_param(zir, region, index as usize)?;
            }
            ValueOrigin::NodeOutput { node, .. } => {
                let ins = zir.node_inputs(node).unwrap_or(&[]);
                let node_def = zir.nodes.get(node)?;
                let (next, delta) = match (node_def.kind, ins) {
                    (NodeKind::LoadParam { index }, _) => {
                        let reg = zir.regions.get(node_def.region)?;
                        (*reg.params.get(index as usize)?, 0)
                    }
                    (NodeKind::Prim(PrimOp::Add), &[x, y]) => match const_int_of(zir, y) {
                        Some(c) => (x, c),
                        None => (y, const_int_of(zir, x)?),
                    },
                    (NodeKind::Prim(PrimOp::Sub), &[x, y]) => {
                        (x, const_int_of(zir, y)?.checked_neg()?)
                    }
                    _ => return None,
                };
                cur = next;
                acc = acc.checked_add(delta)?;
            }
        }
        if acc.abs() > MAX_AFFINE_OFFSET {
            return None;
        }
    }
    None
}

/// Collects `(vector, index)` input pairs of every `ArrayGet`/`ArraySet` under `rid`.
fn collect_flat_accesses(zir: &ZirModule, rid: RegionId) -> Vec<(ValueId, ValueId)> {
    let (mut out, mut stack) = (Vec::new(), vec![rid]);
    while let Some(r) = stack.pop() {
        let Some(reg) = zir.regions.get(r) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = zir.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArraySet) => {
                    if let Some(&[v, i]) = zir.node_inputs(nid).and_then(|s| s.first_chunk::<2>()) {
                        out.push((v, i));
                    }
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
    out
}

/// Emits the preheader `init >= -c_min && max(init, bound + k) + c_max < len` check,
/// returning the narrowed `pre_ptr` (`1` sentinel when any affine index may fail).
fn emit_affine_range_ok<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    hdr: HoistedMutFlat,
    (init, bound, k): (Value, Value, i64),
    (c_min, c_max): (i64, i64),
) -> Value {
    let b = &mut fl.builder;
    let lo_ok = b
        .ins()
        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, init, -c_min);
    let lim = b.ins().iadd_imm_s(hdr.len, -c_max);
    let init_ok = b.ins().icmp(IntCC::SignedLessThan, init, lim);
    let lim_b = b.ins().iadd_imm_s(hdr.len, -c_max - k);
    let bound_ok = b.ins().icmp(IntCC::SignedLessThan, bound, lim_b);
    let both = b.ins().band(lo_ok, init_ok);
    let ok = b.ins().band(both, bound_ok);
    let bad = b.ins().iconst(types::I64, 1);
    b.ins().select(ok, hdr.pre_ptr, bad)
}

/// Narrows this `Theta`'s hoisted mutable flat headers so in-loop `iv + c` accesses
/// skip their per-iteration bounds checks (see module docs).
pub(super) fn narrow_theta_mut_flat_bce<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
    state: &mut ThetaMutLicmState,
) {
    let zir = fl.mctx.zir;
    let Some((ind, _)) = detect_theta_induction(zir, body, body_params) else {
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
    let k = i64::from(ind.inclusive) + i64::from(!ind.checks_next) - 1;
    let mut groups: Vec<(HoistedMutFlat, i64, i64, Vec<ValueId>)> = Vec::new();
    for (v, idx) in collect_flat_accesses(zir, body) {
        let Some(hdr) = fl.mctx.ext.hoisted_mut_flat_vecs.get(v) else {
            continue;
        };
        if !state.undo.iter().any(|&(u, _)| u == v) {
            continue;
        }
        let Some(c) = affine_offset(zir, idx, iv) else {
            continue;
        };
        match groups.iter_mut().find(|g| g.0.pre_ptr == hdr.pre_ptr) {
            Some(g) => {
                (g.1, g.2) = (g.1.min(c), g.2.max(c));
                g.3.push(idx);
            }
            None => groups.push((hdr, c, c, vec![idx])),
        }
    }
    for (hdr, c_min, c_max, idxs) in groups {
        let pre_ptr = emit_affine_range_ok(fl, hdr, (init, bound, k), (c_min, c_max));
        let narrowed = HoistedMutFlat { pre_ptr, ..hdr };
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
#[path = "ssa_flat_mut_bce_tests.rs"]
mod tests;
