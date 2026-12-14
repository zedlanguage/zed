//! Scalar/call node rewrite methods (`Const`, `LoadParam`, `Prim`, `Apply`)
//! and remap/keypath metadata migration for [`ResidualRewriter`].

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_num::DEFAULT_POW_MAX_BITS;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, KeyPath, KeyStep, NodeId, PrimOp, RegionId, ValueId,
    ZirError,
};

use crate::StageLimits;
use crate::eval_ops::{const_val_mem_bytes, eval_zir_prim_const};
use crate::residual::{StageTag, folded_const_edge_fact};
use crate::residual_fold::fold_direct_pure_call;
use crate::residual_rewrite::{ConstRef, RegionWork, ResidualRewriter};

/// Deterministic work and byte budget governing optional residual ZIR folding.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ResidualBudget {
    steps_used: u64,
    work_limit: u64,
    mem_used: usize,
    mem_limit: usize,
}

impl ResidualBudget {
    pub(crate) const fn new(limits: StageLimits) -> Self {
        Self {
            steps_used: 0,
            work_limit: limits.work_limit,
            mem_used: 0,
            mem_limit: limits.mem_limit_bytes,
        }
    }

    pub(crate) fn tick(&mut self) -> bool {
        self.steps_used = self.steps_used.saturating_add(1);
        self.steps_used <= self.work_limit
    }

    pub(crate) fn can_fit_val(&self, val: &ConstVal) -> bool {
        self.mem_used.saturating_add(const_val_mem_bytes(val)) <= self.mem_limit
    }

    pub(crate) fn charge_bytes(&mut self, bytes: usize) -> bool {
        let next = self.mem_used.saturating_add(bytes);
        if next > self.mem_limit {
            return false;
        }
        self.mem_used = next;
        true
    }

    pub(crate) fn charge_val(&mut self, val: &ConstVal) -> bool {
        self.charge_bytes(const_val_mem_bytes(val))
    }

    pub(crate) fn release_bytes(&mut self, bytes: usize) {
        self.mem_used = self.mem_used.saturating_sub(bytes);
    }

    pub(crate) fn max_pow_bits(&self) -> u64 {
        let rem = self.mem_limit.saturating_sub(self.mem_used);
        let payload_bytes = rem.saturating_sub(16);
        (payload_bytes as u64)
            .saturating_mul(8)
            .min(DEFAULT_POW_MAX_BITS)
    }
}

fn int_heap_payload_bytes(n: &zed_num::Int) -> usize {
    if n.as_small().is_some() {
        0
    } else {
        (n.bit_len() as usize).div_ceil(8).max(8)
    }
}

fn const_val_heap_payload_bytes(val: &ConstVal) -> usize {
    match val {
        ConstVal::Int(n) => int_heap_payload_bytes(n),
        ConstVal::Rat(r) => {
            int_heap_payload_bytes(r.num_ref()) + int_heap_payload_bytes(r.den_ref())
        }
        ConstVal::Str(s) => s.len(),
        ConstVal::Bytes(b) => b.len(),
        ConstVal::Unit
        | ConstVal::Bool(_)
        | ConstVal::F64(_)
        | ConstVal::F32(_)
        | ConstVal::Atom(_) => 0,
    }
}

fn lookup_const_ref<'a>(
    src: &'a zed_zir::ZirModule,
    side_table: &'a zed_ds::DenseMap<ValueId, StageTag>,
    cref: ConstRef,
) -> Option<&'a ConstVal> {
    match cref {
        ConstRef::Src(cid) => src.const_val(cid),
        ConstRef::SideTable(vid) => match side_table.get(vid) {
            Some(StageTag::StaticConst(val)) => Some(val),
            _ => None,
        },
    }
}

impl ResidualRewriter<'_> {
    pub(crate) fn const_ref_val(&self, cref: ConstRef) -> Option<&ConstVal> {
        lookup_const_ref(self.src, &self.side_table, cref)
    }

    pub(crate) fn val_const(&self, vid: ValueId) -> Option<&ConstVal> {
        self.val_consts
            .get(&vid)
            .and_then(|&cref| self.const_ref_val(cref))
    }

    pub(crate) fn record_side_table_const(&mut self, vid: ValueId, cref: ConstRef) -> bool {
        let Some(cval_ref) = self.const_ref_val(cref) else {
            return false;
        };
        if !self.budget.can_fit_val(cval_ref) {
            return false;
        }
        let payload_bytes = const_val_heap_payload_bytes(cval_ref);
        let cval = cval_ref.clone();
        let _ = self.budget.charge_bytes(payload_bytes);
        let _ = self.side_table.insert(vid, StageTag::StaticConst(cval));
        true
    }

    pub(crate) fn record_charged_folded_const(&mut self, vid: ValueId, cval: ConstVal) {
        let _ = self.side_table.insert(vid, StageTag::StaticConst(cval));
        self.val_consts.insert(vid, ConstRef::SideTable(vid));
        self.folded_values += 1;
    }

    pub(crate) fn step_const(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        cid: ConstId,
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let Some(cval) = self.src.const_val(cid).cloned() else {
            let err = ZirError::ConstOutOfBounds {
                constant: cid,
                count: self.src.consts.len(),
            };
            self.latch(Err::<(), _>(err), ());
            return;
        };
        if let Some(impure_fact) = out_facts
            .first()
            .filter(|f| f.purity == zed_zir::Purity::Impure)
        {
            let res = self
                .builder
                .emit_const(dst_region, cval, impure_fact.clone(), span);
            let (new_nid, new_out) = self.latch(res, (NodeId(0), ValueId(0)));
            self.record_node_outs(nid, new_nid, old_outs, &[new_out]);
            return;
        }
        let fact = folded_const_edge_fact(&cval, self.src.edge_fact(old_outs[0]));
        let res = self.builder.emit_const(dst_region, cval, fact, span);
        let (new_nid, new_out) = self.latch(res, (NodeId(0), ValueId(0)));
        self.record_node_outs(nid, new_nid, old_outs, &[new_out]);
        let cref = ConstRef::Src(cid);
        if self.record_side_table_const(old_outs[0], cref) {
            self.val_consts.insert(old_outs[0], cref);
        }
    }

    pub(crate) fn step_load_param(
        &mut self,
        rw: &RegionWork,
        nid: NodeId,
        index: u32,
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let src_pvid = self
            .src
            .regions
            .get(rw.src_region)
            .and_then(|r| r.params.get(index as usize))
            .copied();
        if rw.spliced {
            self.val_map[old_outs[0].index()] = Some(rw.spliced_params[index as usize]);
        } else {
            let res =
                self.builder
                    .emit_load_param(rw.dst_region, index, out_facts[0].clone(), span);
            let (new_nid, new_out) = self.latch(res, (NodeId(0), ValueId(0)));
            self.record_node_outs(nid, new_nid, old_outs, &[new_out]);
        }
        if let Some(pvid) = src_pvid
            && let Some(&cref) = self.val_consts.get(&pvid)
        {
            self.val_consts.insert(old_outs[0], cref);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "prim rewrite threads region, node id, op, inputs, outputs, facts, and span"
    )]
    pub(crate) fn step_prim(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        if !old_outs.is_empty()
            && old_ins.iter().all(|v| self.val_consts.contains_key(v))
            && self.budget.tick()
            && let Some(cval) = eval_zir_prim_const(
                op,
                old_ins,
                |v| self.val_const(v),
                self.budget.max_pow_bits(),
            )
            && self.budget.charge_val(&cval)
        {
            self.emit_folded_const(dst_region, nid, old_outs, cval, span);
            return;
        }
        let new_ins = self.map_vals(old_ins);
        let res = self
            .builder
            .emit_prim(dst_region, op, &new_ins, out_facts[0].clone(), span);
        let (new_nid, new_out) = self.latch(res, (NodeId(0), ValueId(0)));
        self.record_node_outs(nid, new_nid, old_outs, &[new_out]);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "apply rewrite threads region, node id, target, inputs, outputs, facts, and span"
    )]
    pub(crate) fn step_apply(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        target: ApplyTarget,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        if let ApplyTarget::Direct(old_fid) = target
            && old_outs.len() == 1
            && self
                .func_is_pure
                .get(old_fid.index())
                .copied()
                .unwrap_or(false)
        {
            let folded = if old_ins.is_empty()
                && let Some(cval_ref) = self.settled_fn_consts.get(&old_fid)
            {
                (self.budget.can_fit_val(cval_ref) && self.budget.tick()).then(|| cval_ref.clone())
            } else if old_ins.iter().all(|v| self.val_consts.contains_key(v)) {
                let src = self.src;
                let val_consts = &self.val_consts;
                let side_table = &self.side_table;
                fold_direct_pure_call(
                    src,
                    old_fid,
                    old_ins,
                    |v| {
                        val_consts
                            .get(&v)
                            .copied()
                            .and_then(|cref| lookup_const_ref(src, side_table, cref))
                    },
                    self.settled_fn_consts,
                    &self.func_is_pure,
                    self.interner,
                    &mut self.fold_cache,
                    &mut self.budget,
                )
            } else {
                None
            };
            if let Some(cval) = folded
                && self.budget.charge_val(&cval)
            {
                self.emit_folded_const(dst_region, nid, old_outs, cval, span);
                return;
            }
        }
        let new_ins = self.map_vals(old_ins);
        let new_target = match target {
            ApplyTarget::Direct(fid) => ApplyTarget::Direct(self.func_map[fid.index()]),
            ApplyTarget::Indirect => ApplyTarget::Indirect,
        };
        let res = self
            .builder
            .emit_apply(dst_region, new_target, &new_ins, out_facts, span);
        let (new_nid, outs) = self.latch(res, (NodeId(0), Vec::new()));
        self.record_node_outs(nid, new_nid, old_outs, &outs);
    }

    fn emit_folded_const(
        &mut self,
        dst_region: RegionId,
        nid: NodeId,
        old_outs: &[ValueId],
        cval: ConstVal,
        span: Span,
    ) {
        let fact = folded_const_edge_fact(&cval, self.src.edge_fact(old_outs[0]));
        let res = self
            .builder
            .emit_const(dst_region, cval.clone(), fact, span);
        let (new_nid, new_out) = self.latch(res, (NodeId(0), ValueId(0)));
        self.record_node_outs(nid, new_nid, old_outs, &[new_out]);
        self.record_charged_folded_const(old_outs[0], cval);
    }

    pub(crate) fn copy_metadata(&mut self) {
        for tag in &self.src.intrinsics {
            if let Some(&new_fid) = self.func_map.get(tag.func.index()) {
                self.builder.record_intrinsic(new_fid, tag.id);
            }
        }
        for &fid in &self.src.cryptosafe_funcs {
            if let Some(&new_fid) = self.func_map.get(fid.index()) {
                self.builder.record_cryptosafe(new_fid);
            }
        }
        self.builder
            .copy_ffi_metadata_from(self.src, |fid| self.func_map.get(fid.index()).copied());
        for &fid in &self.src.memoized_funcs {
            if let Some(&new_fid) = self.func_map.get(fid.index()) {
                self.builder.record_memoized(new_fid);
            }
        }
        self.builder
            .copy_linalg_ad_metadata(self.src, &self.func_map);
        for info in &self.src.remaps {
            if let Some(new_nid) = self.node_map.get(info.node.index()).copied().flatten() {
                let mut cloned = info.clone();
                cloned.node = new_nid;
                let res = self.builder.attach_remap(cloned);
                self.latch(res, ());
            }
        }
        self.copy_keypaths();
        let val_map = &self.val_map;
        let func_map = &self.func_map;
        zed_zir::copy_attached_plans_into_builder(
            self.src,
            &mut self.builder,
            |v| val_map.get(v.index()).copied().flatten(),
            |f| func_map.get(f.index()).copied(),
        );
    }

    fn copy_keypaths(&mut self) {
        let mut seen_kp: FastHashSet<ValueId> = FastHashSet::default();
        for kp in &self.src.keypaths {
            let Some(new_vid) = self.val_map.get(kp.value.index()).copied().flatten() else {
                continue;
            };
            if !seen_kp.insert(new_vid) {
                continue;
            }
            let mut cloned = kp.clone();
            cloned.value = new_vid;
            let mut all_ok = true;
            if let Some(src_vid) = cloned.source {
                if let Some(mapped_src) = self.val_map.get(src_vid.index()).copied().flatten() {
                    if mapped_src == new_vid {
                        cloned.source = None;
                        cloned.transform = zed_zir::LineageTransform::Root;
                    } else {
                        cloned.source = Some(mapped_src);
                    }
                } else {
                    all_ok = false;
                }
            }
            let mut new_steps = Vec::with_capacity(kp.keypath.len());
            for step in kp.keypath.as_slice() {
                if let KeyStep::DynamicKey(dv) = step {
                    if let Some(mapped) = self.val_map.get(dv.index()).copied().flatten()
                        && mapped != new_vid
                    {
                        new_steps.push(KeyStep::DynamicKey(mapped));
                    } else {
                        all_ok = false;
                        break;
                    }
                } else {
                    new_steps.push(step.clone());
                }
            }
            if all_ok {
                cloned.keypath = KeyPath::from_steps(new_steps);
                let res = self.builder.attach_keypath(cloned);
                self.latch(res, ());
            }
        }
    }
}
