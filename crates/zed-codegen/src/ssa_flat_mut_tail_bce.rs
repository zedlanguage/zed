//! Preheader symbolic bounds-check elision & pointer-invariant fast-path certification
//! for self-tail-recursive mutable flat-vector loops (`Wave O23`, `#![forbid(unsafe_code)]`).
//!
//! Recognizes two general-purpose inductive index invariants on self-tail loops:
//! 1. **Invariant upper bound**: a loop-invariant `i64` parameter `bound` with preheader
//!    `bound <= arr.len` and carried `idx` with `0 <= idx <= bound` (or `< bound`).
//! 2. **Strictly decreasing non-negative index**: a carried `i64` parameter `idx` with
//!    preheader `0 <= init_idx <= arr.len` (or `< arr.len`) whose self-tail updates
//!    strictly decrease while staying `>= 0`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::ObjTag;
use zed_zir::{NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ZirModule};

use super::ssa_flat_mut_bce::const_int_of as const_i64;
use super::ssa_flat_mut_tail_cond::{
    BceFacts, BceMode, alias_reg_params, collect_lt_bound_from_cond, cond_proves_min_val,
    find_invariant_i64_params, is_unboxed_i64,
};
use super::{HoistedMutFlat, HoistedMutFlatTable, resolve_root};
use crate::abi_map::{SsaVal, ValRepr};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::FuncValMap;

/// Maximum positive multiplier/addend accepted when proving `a * c + d >= 0` without overflow.
const MAX_SAFE_NONNEG_MUL: i64 = 16;
const MAX_SAFE_SHIFT: i64 = 4;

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
    fn walk(&mut self, rid: RegionId, facts: &mut BceFacts) {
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
                self.check_self_tail_arg(ins, facts);
                continue;
            }
            match node.kind {
                NodeKind::Gamma { branches } => self.visit_gamma(branches, ins, outs, facts),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    self.visit_else(body, arms, default_arm, ins, facts);
                }
                _ => self.visit_prim(reg, node.kind, ins, outs, facts),
            }
        }
    }

    fn check_self_tail_arg(&mut self, ins: &[ValueId], facts: &BceFacts) {
        let idx_slot = self.mode.idx_slot();
        let ok = ins.get(idx_slot).is_some_and(|&arg| {
            let r = resolve_root(&self.aliases, arg);
            match self.mode {
                BceMode::Bound {
                    entry_in_bound: true,
                    ..
                } => facts.in_b.contains(&r),
                BceMode::Bound {
                    entry_in_bound: false,
                    ..
                } => facts.in_b.contains(&r) || facts.le_bound.contains(&r),
                BceMode::Decr { .. } => r != self.param_vids[idx_slot] && facts.in_b.contains(&r),
            }
        });
        if !ok {
            self.tail_idx_ok = false;
        }
    }

    fn visit_arith(&self, op: PrimOp, ins: &[ValueId], outs: &[ValueId], facts: &mut BceFacts) {
        let (Some(&ov), &[lhs, rhs]) = (outs.first(), ins) else {
            return;
        };
        let a = resolve_root(&self.aliases, lhs);
        match op {
            PrimOp::Add => {
                let (base, c) = match const_i64(self.zir, rhs) {
                    Some(c) => (a, c),
                    None => match const_i64(self.zir, lhs) {
                        Some(c) => (resolve_root(&self.aliases, rhs), c),
                        None => return,
                    },
                };
                if !(0..=MAX_SAFE_NONNEG_MUL).contains(&c) {
                    return;
                }
                if facts.in_b.contains(&base)
                    || facts.le_bound.contains(&base)
                    || facts.nonneg.contains(&base)
                {
                    facts.nonneg.insert(ov);
                }
                if facts.in_b.contains(&base) {
                    let s = facts.slack.get(&base).copied().unwrap_or(0);
                    if s >= c {
                        facts.in_b.insert(ov);
                        facts.le_bound.insert(ov);
                        insert_max(&mut facts.slack, ov, s - c);
                    } else if c == s + 1 {
                        facts.le_bound.insert(ov);
                    }
                }
            }
            PrimOp::Mul | PrimOp::Shl => {
                let lim = if op == PrimOp::Shl {
                    MAX_SAFE_SHIFT
                } else {
                    MAX_SAFE_NONNEG_MUL
                };
                if facts.in_b.contains(&a)
                    && const_i64(self.zir, rhs).is_some_and(|c| (0..=lim).contains(&c))
                {
                    facts.nonneg.insert(ov);
                }
            }
            PrimOp::Sub => {
                if let Some(c) = const_i64(self.zir, rhs)
                    && (1..=MAX_SAFE_NONNEG_MUL).contains(&c)
                    && let Some(&mv) = facts.min_val.get(&a)
                    && mv >= c
                {
                    facts.nonneg.insert(ov);
                    if facts.in_b.contains(&a) || facts.le_bound.contains(&a) {
                        facts.in_b.insert(ov);
                        facts.le_bound.insert(ov);
                    }
                    insert_max(&mut facts.min_val, ov, mv - c);
                }
            }
            PrimOp::Div | PrimOp::Shr => {
                let valid = const_i64(self.zir, rhs).is_some_and(|c| {
                    if op == PrimOp::Shr {
                        (1..=63).contains(&c)
                    } else {
                        c >= 2
                    }
                });
                if facts.in_b.contains(&a) && valid {
                    facts.nonneg.insert(ov);
                    facts.in_b.insert(ov);
                    facts.le_bound.insert(ov);
                }
            }
            _ => {}
        }
    }

    fn visit_prim(
        &mut self,
        reg: &Region,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
        facts: &mut BceFacts,
    ) {
        let decr_strict = matches!(
            self.mode,
            BceMode::Decr {
                entry_in_bound: true,
                ..
            }
        );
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
            ) => self.visit_arith(op, ins, outs, facts),
            NodeKind::Prim(PrimOp::ArrayGet) if ins.len() >= 2 => {
                let ri = resolve_root(&self.aliases, ins[1]);
                if facts.in_b.contains(&ri) || (decr_strict && const_i64(self.zir, ri) == Some(0)) {
                    self.proven_access_idxs.insert(ins[1]);
                }
            }
            NodeKind::Prim(PrimOp::ArraySet) if ins.len() >= 3 => {
                let ri = resolve_root(&self.aliases, ins[1]);
                if facts.in_b.contains(&ri) || (decr_strict && const_i64(self.zir, ri) == Some(0)) {
                    self.proven_access_idxs.insert(ins[1]);
                }
                self.all_sets.push((ins[0], ins[1], ins[2]));
            }
            _ => {}
        }
    }

    fn visit_gamma(
        &mut self,
        branches: zed_zir::IdSpan,
        ins: &[ValueId],
        outs: &[ValueId],
        facts: &mut BceFacts,
    ) {
        let fwd = ins.get(1..).unwrap_or(&[]);
        let brs = self.zir.gamma_branches(branches).unwrap_or(&[]);
        let mut br_flags: Vec<Vec<(bool, bool)>> = Vec::with_capacity(brs.len());
        for (bi, &br) in brs.iter().enumerate() {
            alias_reg_params(self.zir, br, 0, fwd, &mut self.aliases);
            let mut bf = facts.clone();
            if brs.len() == 2
                && let Some(&sel) = ins.first()
            {
                self.refine_branch_facts(sel, bi == 1, &mut bf);
            }
            bf.nonneg.extend(bf.in_b.iter().copied());
            bf.le_bound.extend(bf.in_b.iter().copied());
            self.walk(br, &mut bf);
            let flags = self
                .zir
                .regions
                .get(br)
                .map_or(&[][..], |r| &r.results)
                .iter()
                .map(|&rv| {
                    let rr = resolve_root(&self.aliases, rv);
                    (bf.in_b.contains(&rr), bf.le_bound.contains(&rr))
                })
                .collect();
            br_flags.push(flags);
        }
        if !brs.is_empty() {
            for (oi, &ov) in outs.iter().enumerate() {
                if br_flags.iter().all(|f| f.get(oi).is_some_and(|x| x.0)) {
                    facts.in_b.insert(ov);
                    facts.le_bound.insert(ov);
                    facts.nonneg.insert(ov);
                } else if br_flags.iter().all(|f| f.get(oi).is_some_and(|x| x.1)) {
                    facts.le_bound.insert(ov);
                    facts.nonneg.insert(ov);
                }
            }
        }
    }

    fn refine_branch_facts(&self, sel: ValueId, want_true: bool, bf: &mut BceFacts) {
        match self.mode {
            BceMode::Bound { bound_pv, .. } => {
                let mut extra = Vec::new();
                collect_lt_bound_from_cond(
                    self.zir,
                    &self.aliases,
                    &bf.nonneg,
                    &bf.in_b,
                    sel,
                    want_true,
                    bound_pv,
                    &mut extra,
                    0,
                );
                for (v, sk) in extra {
                    bf.in_b.insert(v);
                    insert_max(&mut bf.slack, v, sk);
                }
            }
            BceMode::Decr { idx_slot, .. } => {
                let idx_pv = self.param_vids[idx_slot];
                if let Some(k) =
                    cond_proves_min_val(self.zir, &self.aliases, sel, want_true, idx_pv, 0)
                {
                    insert_max(&mut bf.min_val, idx_pv, k);
                }
            }
        }
    }

    fn visit_else(
        &mut self,
        eb: RegionId,
        arms: zed_zir::IdSpan,
        default_arm: Option<RegionId>,
        ins: &[ValueId],
        facts: &BceFacts,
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
            let mut sub = facts.clone();
            self.walk(r, &mut sub);
        }
    }
}

fn insert_max(map: &mut FastHashMap<ValueId, i64>, vid: ValueId, k: i64) {
    if k > 0 {
        map.entry(vid).and_modify(|s| *s = (*s).max(k)).or_insert(k);
    }
}

type BestTailBce = (
    BceMode,
    Value,
    FastHashSet<ValueId>,
    Vec<(ValueId, ValueId, ValueId)>,
    usize,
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
        let mut modes: Vec<(BceMode, Value)> = vec![
            (
                BceMode::Decr {
                    idx_slot,
                    entry_in_bound: false,
                },
                init_idx,
            ),
            (
                BceMode::Decr {
                    idx_slot,
                    entry_in_bound: true,
                },
                init_idx,
            ),
        ];
        for &bpv in &inv_i64 {
            if let Some(&SsaVal::I64(bval)) = val_map.get(bpv) {
                for entry_in_bound in [false, true] {
                    modes.push((
                        BceMode::Bound {
                            bound_pv: bpv,
                            idx_slot,
                            entry_in_bound,
                        },
                        bval,
                    ));
                }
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
            let mut facts = BceFacts::default();
            let pv = param_vids[idx_slot];
            facts.nonneg.insert(pv);
            facts.le_bound.insert(pv);
            if mode.entry_in_bound() {
                facts.in_b.insert(pv);
            }
            w.walk(body, &mut facts);
            let proven_sets = w
                .all_sets
                .iter()
                .filter(|&&(_, i, _)| w.proven_access_idxs.contains(&i))
                .count();
            let cand_key = (
                proven_sets,
                !mode.entry_in_bound(),
                w.proven_access_idxs.len(),
            );
            if w.tail_idx_ok
                && !w.proven_access_idxs.is_empty()
                && best
                    .as_ref()
                    .is_none_or(|b| cand_key > (b.4, !b.0.entry_in_bound(), b.2.len()))
            {
                best = Some((mode, cmp_v, w.proven_access_idxs, w.all_sets, proven_sets));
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
    let Some((mode, cmp_v, proven_idxs, all_sets, _)) =
        select_best_tail_bce(zir, opt, body, param_vids, val_map, self_tails)
    else {
        return;
    };
    let Some(&SsaVal::I64(init_idx)) = val_map.get(param_vids[mode.idx_slot()]) else {
        return;
    };
    let bad = builder.ins().iconst(types::I64, 1);
    for (&pv, hdr) in hoisted_roots.iter_mut() {
        let cc = if mode.entry_in_bound() {
            IntCC::UnsignedLessThan
        } else {
            IntCC::UnsignedLessThanOrEqual
        };
        let bce_ok = match mode {
            BceMode::Decr { .. } => builder.ins().icmp(cc, init_idx, hdr.len),
            BceMode::Bound { .. } => {
                let b_ok = builder
                    .ins()
                    .icmp(IntCC::UnsignedLessThanOrEqual, cmp_v, hdr.len);
                let i_ok = builder.ins().icmp(cc, init_idx, cmp_v);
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
