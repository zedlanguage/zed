//! Preheader symbolic bounds-check elision & pointer-invariant fast-path certification
//! for self-tail-recursive mutable flat-vector loops (`Wave O23`, `#![forbid(unsafe_code)]`).
//!
//! Recognizes two general-purpose inductive index invariants on self-tail loops:
//! 1. **Invariant upper bound**: a loop-invariant `i64` parameter `bound` with preheader
//!    `bound <= arr.len` and carried `idx` with `0 <= idx < bound` preserved across
//!    every self-tail call (e.g. binary-heap sift-down, tree/segment walks).
//! 2. **Strictly decreasing non-negative index**: a carried `i64` parameter `idx` with
//!    preheader `0 <= init_idx < arr.len` whose self-tail updates strictly decrease while
//!    staying `>= 0` (e.g. `(idx - 1) div 2` or `idx - 1` guarded by `idx != 0` / `idx > 0`).
//!
//! When every `ArraySet` on a hoisted `known_tag` mutable vector is proven in-bounds
//! with matching element representation under the preheader guard, the vector pointer
//! stays loop-invariant on the fast path, so `invariant_ok` replaces per-access
//! pointer, tag, and bounds checks with a single preheader-computed boolean test.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::ObjTag;
use zed_zir::{NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ZirModule};

use super::ssa_flat_mut_bce::const_int_of as const_i64;
use super::ssa_flat_mut_tail_cond::{
    alias_reg_params, collect_lt_bound_from_cond, cond_proves_nonzero, find_invariant_i64_params,
    is_unboxed_i64,
};
use super::{HoistedMutFlat, HoistedMutFlatTable, resolve_root};
use crate::abi_map::{SsaVal, ValRepr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::FuncValMap;

/// Maximum positive multiplier/addend accepted when proving `a * c + d >= 0` without overflow.
const MAX_SAFE_NONNEG_MUL: i64 = 16;
const MAX_SAFE_SHIFT: i64 = 4;

#[derive(Clone, Copy)]
enum BceMode {
    Bound { bound_pv: ValueId, idx_slot: usize },
    Decr { idx_slot: usize },
}

struct WalkCtx<'a> {
    zir: &'a ZirModule,
    param_vids: &'a [ValueId],
    self_tails: &'a FastHashSet<NodeId>,
    mode: BceMode,
    aliases: FastHashMap<ValueId, ValueId>,
    tail_idx_ok: bool,
    proven_access_idxs: FastHashSet<ValueId>,
    all_sets: Vec<(ValueId, ValueId, ValueId)>,
}

impl WalkCtx<'_> {
    fn walk(
        &mut self,
        rid: RegionId,
        mut nonneg: FastHashSet<ValueId>,
        in_b: &mut FastHashSet<ValueId>,
        slack: &mut FastHashMap<ValueId, i64>,
        gt_zero: FastHashSet<ValueId>,
    ) {
        let Some(reg) = self.zir.regions.get(rid) else {
            return;
        };
        for &nid in &reg.nodes {
            let Some(node) = self.zir.nodes.get(nid) else {
                continue;
            };
            let ins = self.zir.node_inputs(nid).unwrap_or(&[]);
            let outs = self.zir.node_outputs(nid).unwrap_or(&[]);
            if self.self_tails.contains(&nid) {
                self.check_self_tail_arg(ins, in_b);
                continue;
            }
            match node.kind {
                NodeKind::Gamma { branches } => {
                    self.visit_gamma(branches, ins, outs, &mut nonneg, in_b, slack, &gt_zero);
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    self.visit_else(body, arms, default_arm, ins, &nonneg, in_b, slack, &gt_zero);
                }
                _ => self.visit_prim(
                    reg,
                    node.kind,
                    ins,
                    outs,
                    &mut nonneg,
                    in_b,
                    slack,
                    &gt_zero,
                ),
            }
        }
    }

    fn check_self_tail_arg(&mut self, ins: &[ValueId], in_b: &FastHashSet<ValueId>) {
        let idx_slot = match self.mode {
            BceMode::Bound { idx_slot, .. } | BceMode::Decr { idx_slot } => idx_slot,
        };
        let ok = ins.get(idx_slot).is_some_and(|&arg| {
            let r = resolve_root(&self.aliases, arg);
            match self.mode {
                BceMode::Bound { .. } => in_b.contains(&r),
                BceMode::Decr { .. } => r != self.param_vids[idx_slot] && in_b.contains(&r),
            }
        });
        if !ok {
            self.tail_idx_ok = false;
        }
    }

    #[expect(clippy::too_many_arguments, reason = "arithmetic BCE transfer")]
    fn visit_arith(
        &self,
        op: PrimOp,
        ins: &[ValueId],
        outs: &[ValueId],
        nonneg: &mut FastHashSet<ValueId>,
        in_b: &mut FastHashSet<ValueId>,
        slack: &mut FastHashMap<ValueId, i64>,
        gt_zero: &FastHashSet<ValueId>,
    ) {
        let (Some(&ov), &[lhs, rhs]) = (outs.first(), ins) else {
            return;
        };
        let a = resolve_root(&self.aliases, lhs);
        match op {
            PrimOp::Add
                if (in_b.contains(&a) || nonneg.contains(&a))
                    && const_i64(self.zir, rhs)
                        .is_some_and(|c| (0..=MAX_SAFE_NONNEG_MUL).contains(&c)) =>
            {
                nonneg.insert(ov);
                if let Some(c) = const_i64(self.zir, rhs)
                    && let Some(&s) = slack.get(&a)
                    && s >= c
                {
                    in_b.insert(ov);
                    insert_slack(slack, ov, s - c);
                }
            }
            PrimOp::Mul | PrimOp::Shl => {
                let lim = if op == PrimOp::Shl {
                    MAX_SAFE_SHIFT
                } else {
                    MAX_SAFE_NONNEG_MUL
                };
                if in_b.contains(&a)
                    && const_i64(self.zir, rhs).is_some_and(|c| (0..=lim).contains(&c))
                {
                    nonneg.insert(ov);
                }
            }
            PrimOp::Sub if const_i64(self.zir, rhs) == Some(1) && gt_zero.contains(&a) => {
                nonneg.insert(ov);
                if in_b.contains(&a) {
                    in_b.insert(ov);
                }
            }
            PrimOp::Div | PrimOp::Shr => {
                let min_d = if op == PrimOp::Shr { 1 } else { 2 };
                if in_b.contains(&a) && const_i64(self.zir, rhs).is_some_and(|c| c >= min_d) {
                    nonneg.insert(ov);
                    in_b.insert(ov);
                }
            }
            _ => {}
        }
    }

    #[expect(clippy::too_many_arguments, reason = "primitive BCE transfer")]
    fn visit_prim(
        &mut self,
        reg: &Region,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
        nonneg: &mut FastHashSet<ValueId>,
        in_b: &mut FastHashSet<ValueId>,
        slack: &mut FastHashMap<ValueId, i64>,
        gt_zero: &FastHashSet<ValueId>,
    ) {
        let is_decr = matches!(self.mode, BceMode::Decr { .. });
        match kind {
            NodeKind::LoadParam { index } => {
                if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), outs.first()) {
                    self.aliases.insert(ov, resolve_root(&self.aliases, pv));
                }
            }
            NodeKind::Prim(
                op @ (PrimOp::Add
                | PrimOp::Mul
                | PrimOp::Shl
                | PrimOp::Sub
                | PrimOp::Div
                | PrimOp::Shr),
            ) => {
                self.visit_arith(op, ins, outs, nonneg, in_b, slack, gt_zero);
            }
            NodeKind::Prim(PrimOp::ArrayGet) if ins.len() >= 2 => {
                let ri = resolve_root(&self.aliases, ins[1]);
                if in_b.contains(&ri) || (is_decr && const_i64(self.zir, ri) == Some(0)) {
                    self.proven_access_idxs.insert(ins[1]);
                }
            }
            NodeKind::Prim(PrimOp::ArraySet) if ins.len() >= 3 => {
                let ri = resolve_root(&self.aliases, ins[1]);
                if in_b.contains(&ri) || (is_decr && const_i64(self.zir, ri) == Some(0)) {
                    self.proven_access_idxs.insert(ins[1]);
                }
                self.all_sets.push((ins[0], ins[1], ins[2]));
            }
            _ => {}
        }
    }

    #[expect(clippy::too_many_arguments, reason = "Gamma BCE propagation")]
    fn visit_gamma(
        &mut self,
        branches: zed_zir::IdSpan,
        ins: &[ValueId],
        outs: &[ValueId],
        nonneg: &mut FastHashSet<ValueId>,
        in_b: &mut FastHashSet<ValueId>,
        slack: &FastHashMap<ValueId, i64>,
        gt_zero: &FastHashSet<ValueId>,
    ) {
        let fwd = ins.get(1..).unwrap_or(&[]);
        let brs = self.zir.gamma_branches(branches).unwrap_or(&[]);
        let mut br_flags: Vec<Vec<bool>> = Vec::with_capacity(brs.len());
        for (bi, &br) in brs.iter().enumerate() {
            alias_reg_params(self.zir, br, 0, fwd, &mut self.aliases);
            let mut b_in = in_b.clone();
            let mut b_slack = slack.clone();
            let mut b_gt = gt_zero.clone();
            if brs.len() == 2
                && let Some(&sel) = ins.first()
            {
                match self.mode {
                    BceMode::Bound { bound_pv, .. } => {
                        let mut extra = Vec::new();
                        collect_lt_bound_from_cond(
                            self.zir,
                            &self.aliases,
                            nonneg,
                            in_b,
                            sel,
                            bi == 1,
                            bound_pv,
                            &mut extra,
                            0,
                        );
                        for (v, sk) in extra {
                            b_in.insert(v);
                            insert_slack(&mut b_slack, v, sk);
                        }
                    }
                    BceMode::Decr { idx_slot } => {
                        let idx_pv = self.param_vids[idx_slot];
                        if cond_proves_nonzero(self.zir, &self.aliases, sel, bi == 1, idx_pv) {
                            b_gt.insert(idx_pv);
                        }
                    }
                }
            }
            let mut b_nn = nonneg.clone();
            b_nn.extend(b_in.iter().copied());
            self.walk(br, b_nn, &mut b_in, &mut b_slack, b_gt);
            let flags = self
                .zir
                .regions
                .get(br)
                .map_or(&[][..], |r| &r.results)
                .iter()
                .map(|&rv| {
                    let rr = resolve_root(&self.aliases, rv);
                    b_in.contains(&rr)
                })
                .collect();
            br_flags.push(flags);
        }
        if !brs.is_empty() {
            for (oi, &ov) in outs.iter().enumerate() {
                if br_flags.iter().all(|f| f.get(oi).copied().unwrap_or(false)) {
                    in_b.insert(ov);
                    nonneg.insert(ov);
                }
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "ElseHandle BCE propagation")]
    fn visit_else(
        &mut self,
        eb: RegionId,
        arms: zed_zir::IdSpan,
        default_arm: Option<RegionId>,
        ins: &[ValueId],
        nonneg: &FastHashSet<ValueId>,
        in_b: &FastHashSet<ValueId>,
        slack: &FastHashMap<ValueId, i64>,
        gt_zero: &FastHashSet<ValueId>,
    ) {
        let handlers = self
            .zir
            .else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .map(|a| (a.handler, 1));
        for (r, skip) in std::iter::once((eb, 0))
            .chain(handlers)
            .chain(default_arm.map(|d| (d, 1)))
        {
            alias_reg_params(self.zir, r, skip, ins, &mut self.aliases);
            let mut sub_in = in_b.clone();
            let mut sub_slack = slack.clone();
            self.walk(
                r,
                nonneg.clone(),
                &mut sub_in,
                &mut sub_slack,
                gt_zero.clone(),
            );
        }
    }
}

fn insert_slack(slack: &mut FastHashMap<ValueId, i64>, vid: ValueId, k: i64) {
    if k > 0 {
        slack
            .entry(vid)
            .and_modify(|s| *s = (*s).max(k))
            .or_insert(k);
    }
}

type BestTailBce = (
    BceMode,
    Value,
    FastHashSet<ValueId>,
    Vec<(ValueId, ValueId, ValueId)>,
);

fn select_best_tail_bce(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    body: RegionId,
    param_vids: &[ValueId],
    val_map: &FuncValMap,
    self_tails: &FastHashSet<NodeId>,
) -> Option<BestTailBce> {
    let inv_i64 = find_invariant_i64_params(zir, opt, param_vids, self_tails, body);
    let carried: Vec<usize> = param_vids
        .iter()
        .enumerate()
        .filter_map(|(i, &p)| (is_unboxed_i64(opt, p) && !inv_i64.contains(&p)).then_some(i))
        .collect();
    let mut best: Option<BestTailBce> = None;
    for idx_slot in carried {
        let Some(&SsaVal::I64(init_idx)) = val_map.get(param_vids[idx_slot]) else {
            continue;
        };
        let mut modes: Vec<(BceMode, Value)> = vec![(BceMode::Decr { idx_slot }, init_idx)];
        for &bpv in &inv_i64 {
            if let Some(&SsaVal::I64(bval)) = val_map.get(bpv) {
                modes.push((
                    BceMode::Bound {
                        bound_pv: bpv,
                        idx_slot,
                    },
                    bval,
                ));
            }
        }
        for (mode, cmp_v) in modes {
            let mut w = WalkCtx {
                zir,
                param_vids,
                self_tails,
                mode,
                aliases: FastHashMap::default(),
                tail_idx_ok: true,
                proven_access_idxs: FastHashSet::default(),
                all_sets: Vec::new(),
            };
            let mut nn = FastHashSet::default();
            let mut ib = FastHashSet::default();
            nn.insert(param_vids[idx_slot]);
            ib.insert(param_vids[idx_slot]);
            w.walk(
                body,
                nn,
                &mut ib,
                &mut FastHashMap::default(),
                FastHashSet::default(),
            );
            if w.tail_idx_ok
                && !w.proven_access_idxs.is_empty()
                && best
                    .as_ref()
                    .is_none_or(|b| w.proven_access_idxs.len() > b.2.len())
            {
                best = Some((mode, cmp_v, w.proven_access_idxs, w.all_sets));
            }
        }
    }
    best
}

/// Narrows hoisted self-tail mutable flat-vector headers with preheader symbolic BCE
/// and certifies `invariant_ok` when every `ArraySet` is proven in-bounds.
#[expect(clippy::too_many_arguments, reason = "self-tail mutable flat-vec BCE")]
pub(super) fn narrow_self_tail_mut_flat_bce(
    builder: &mut FunctionBuilder<'_>,
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    body: RegionId,
    param_vids: &[ValueId],
    val_map: &FuncValMap,
    self_tails: &FastHashSet<NodeId>,
    arr_aliases: &FastHashMap<ValueId, ValueId>,
    hoisted_roots: &mut FastHashMap<ValueId, HoistedMutFlat>,
    table: &mut HoistedMutFlatTable,
) {
    let Some((mode, cmp_v, proven_idxs, all_sets)) =
        select_best_tail_bce(zir, opt, body, param_vids, val_map, self_tails)
    else {
        return;
    };
    let idx_slot = match mode {
        BceMode::Bound { idx_slot, .. } | BceMode::Decr { idx_slot } => idx_slot,
    };
    let Some(&SsaVal::I64(init_idx)) = val_map.get(param_vids[idx_slot]) else {
        return;
    };
    let bad = builder.ins().iconst(types::I64, 1);
    for (&pv, hdr) in hoisted_roots.iter_mut() {
        let bce_ok = match mode {
            BceMode::Decr { .. } => builder
                .ins()
                .icmp(IntCC::UnsignedLessThan, init_idx, hdr.len),
            BceMode::Bound { .. } => {
                let b_ok = builder
                    .ins()
                    .icmp(IntCC::UnsignedLessThanOrEqual, cmp_v, hdr.len);
                let i_ok = builder.ins().icmp(IntCC::UnsignedLessThan, init_idx, cmp_v);
                builder.ins().band(b_ok, i_ok)
            }
        };
        let pre_ptr = builder.ins().select(bce_ok, hdr.pre_ptr, bad);
        let want_repr = hdr.known_tag.map(|kt| match kt {
            ObjTag::FlatF64 => ValRepr::UnboxedF64,
            _ => ValRepr::UnboxedI64,
        });
        let all_sets_safe = want_repr.is_some_and(|wr| {
            all_sets
                .iter()
                .filter(|&&(a, _, _)| resolve_root(arr_aliases, a) == pv)
                .all(|&(_, i, val)| {
                    proven_idxs.contains(&i)
                        && is_unboxed_i64(opt, i)
                        && opt.val_reprs.get(val).copied() == Some(wr)
                })
        });
        let invariant_ok =
            all_sets_safe.then(|| builder.ins().icmp_imm_s(IntCC::NotEqual, pre_ptr, 1));
        *hdr = HoistedMutFlat {
            pre_ptr,
            invariant_ok,
            ..*hdr
        };
        table.insert(pv, *hdr);
        for &idx_vid in &proven_idxs {
            table.insert_bce(idx_vid, pre_ptr);
        }
    }
}
