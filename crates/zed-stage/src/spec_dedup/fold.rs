//! Strictly iterative `O(V + E)` candidate ZIR specialization state and lazy
//! constant materializer for [`crate::spec_dedup`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_zir::{ConstVal, FuncId, ModuleBuilder, NodeId, RegionId, ValueId, ZirError, ZirModule};

use crate::eval_ops::const_val_mem_bytes;
use crate::residual::folded_const_edge_fact;
use crate::residual_fold::{FoldCache, compute_pure_funcs};
use crate::spec::SpecId;
use crate::spec_dedup::SpecDedupInput;
use crate::spec_dedup::fold_regions::StructuredFinish;
use crate::spec_dedup::meta::{
    DeclMeta, DedupBudget, NODE_MEM_BYTES, build_callsite_index, index_src_metadata, scan_decl_meta,
};
use crate::spec_dedup::rec_cert::RecCertPolicy;
use crate::{StageError, StageLimits};

/// Candidate specialized module produced by Pass 1 before α-invariant hashing.
pub(crate) struct CandidateOutput {
    pub(crate) module: ZirModule,
    pub(crate) base_count: usize,
    pub(crate) base_cand_fids: Vec<FuncId>,
    pub(crate) clone_cand_fids: Vec<Option<FuncId>>,
    pub(crate) clone_surviving_params: Vec<Vec<usize>>,
    pub(crate) clone_base_arity: Vec<usize>,
    pub(crate) unsimplified_clones: Vec<usize>,
    pub(crate) decl_meta: DeclMeta,
}

#[derive(Clone, Debug)]
pub(crate) struct LazyConst {
    pub(crate) val: ConstVal,
    pub(crate) dst_region: RegionId,
    pub(crate) span: Span,
    pub(crate) from_param: bool,
}

pub(crate) struct RegionWork {
    pub(crate) src_region: RegionId,
    pub(crate) dst_region: RegionId,
    pub(crate) nodes: Vec<NodeId>,
    pub(crate) cursor: usize,
    pub(crate) is_fn_root: bool,
    pub(crate) spliced: bool,
    pub(crate) spliced_params: Vec<ValueId>,
    pub(crate) splice_outputs: Option<Vec<ValueId>>,
    pub(crate) return_span: Option<Span>,
}

impl RegionWork {
    pub(crate) fn normal(
        src_region: RegionId,
        dst_region: RegionId,
        nodes: Vec<NodeId>,
        is_fn_root: bool,
    ) -> Self {
        Self {
            src_region,
            dst_region,
            nodes,
            cursor: 0,
            is_fn_root,
            spliced: false,
            spliced_params: Vec::new(),
            splice_outputs: None,
            return_span: None,
        }
    }
}

pub(crate) enum WorkItem {
    Region(RegionWork),
    Finish(StructuredFinish),
}

pub(crate) struct CandidateFolder<'a> {
    pub(crate) input: &'a SpecDedupInput<'a>,
    pub(crate) src: &'a ZirModule,
    pub(crate) interner: &'a Interner,
    pub(crate) func_is_pure: Vec<bool>,
    pub(crate) fold_cache: FoldCache,
    pub(crate) budget: DedupBudget,
    pub(crate) builder: ModuleBuilder,
    pub(crate) base_cand_fids: Vec<FuncId>,
    pub(crate) base_new_bodies: Vec<RegionId>,
    pub(crate) clone_cand_fids: Vec<Option<FuncId>>,
    pub(crate) clone_new_bodies: Vec<Option<RegionId>>,
    pub(crate) clone_surviving_params: Vec<Vec<usize>>,
    pub(crate) clone_param_remaps: Vec<Vec<Option<u32>>>,
    pub(crate) clone_base_arity: Vec<usize>,
    pub(crate) callsite_index: FastHashMap<(Option<SpecId>, Span, FuncId), Option<SpecId>>,
    pub(crate) remaps_by_node: FastHashMap<NodeId, usize>,
    pub(crate) keypaths_by_region: FastHashMap<RegionId, Vec<usize>>,
    pub(crate) val_stamp: Vec<u32>,
    pub(crate) val_map: Vec<ValueId>,
    pub(crate) node_stamp: Vec<u32>,
    pub(crate) node_map: Vec<NodeId>,
    pub(crate) cur_stamp: u32,
    pub(crate) lazy_consts: FastHashMap<ValueId, LazyConst>,
    pub(crate) touched_consts: Vec<ValueId>,
    pub(crate) closure_params: FastHashMap<ValueId, DefId>,
    pub(crate) tuple_elems: FastHashMap<ValueId, (RegionId, Vec<ValueId>)>,
    pub(crate) record_fields: FastHashMap<ValueId, (RegionId, Vec<(SymId, ValueId)>)>,
    pub(crate) active_caller_spec: Option<SpecId>,
    pub(crate) active_param_remap: Option<Vec<Option<u32>>>,
    pub(crate) suppress_callsite_rewrite: bool,
    pub(crate) cur_func_cryptosafe: bool,
    pub(crate) active_clone_simplified: bool,
    pub(crate) clone_intrinsic_simplified: Vec<bool>,
    pub(crate) clone_call_edges: Vec<Vec<usize>>,
    pub(crate) unsimplified_clones: Vec<usize>,
    pub(crate) touched_remaps: Vec<NodeId>,
    pub(crate) touched_keypaths: Vec<RegionId>,
    pub(crate) stack: Vec<WorkItem>,
    pub(crate) first_err: Option<StageError>,
}

pub(crate) fn build_candidate_module(
    input: &SpecDedupInput<'_>,
    limits: StageLimits,
    policy: &RecCertPolicy,
    interner: &Interner,
) -> Result<CandidateOutput, StageError> {
    let src = input.pre_spec;
    let decl_meta = scan_decl_meta(input.ast, input.top_decls, input.resolved, interner);
    let callsite_index = build_callsite_index(input);
    let (remaps_by_node, keypaths_by_region) = index_src_metadata(src);

    let mut folder = CandidateFolder::new(
        input,
        limits,
        interner,
        callsite_index,
        remaps_by_node,
        keypaths_by_region,
    );

    folder.preregister_base_funcs()?;
    folder.preregister_clone_funcs(&decl_meta, &policy.preserve_base)?;
    folder.lower_base_funcs(&policy.protected_base_fids);
    folder.lower_clone_funcs();
    folder.finalize_unsimplified_clones();
    folder.propagate_intrinsic_and_cryptosafe_tags();
    let base_fids = &folder.base_cand_fids;
    zed_zir::copy_attached_plans_into_builder(
        folder.src,
        &mut folder.builder,
        |_| None,
        |f| base_fids.get(f.index()).copied(),
    );
    if let Some(err) = folder.first_err {
        return Err(err);
    }
    let mut module = folder.builder.finish();
    module.stream_plans = src.stream_plans.clone();
    Ok(CandidateOutput {
        module,
        base_count: src.funcs.len(),
        base_cand_fids: folder.base_cand_fids,
        clone_cand_fids: folder.clone_cand_fids,
        clone_surviving_params: folder.clone_surviving_params,
        clone_base_arity: folder.clone_base_arity,
        unsimplified_clones: folder.unsimplified_clones,
        decl_meta,
    })
}

impl<'a> CandidateFolder<'a> {
    fn new(
        input: &'a SpecDedupInput<'a>,
        limits: StageLimits,
        interner: &'a Interner,
        callsite_index: FastHashMap<(Option<SpecId>, Span, FuncId), Option<SpecId>>,
        remaps_by_node: FastHashMap<NodeId, usize>,
        keypaths_by_region: FastHashMap<RegionId, Vec<usize>>,
    ) -> Self {
        let (src, n_specs) = (input.pre_spec, input.spec.specs.len());
        Self {
            input,
            src,
            interner,
            func_is_pure: compute_pure_funcs(src, interner, input.extra_impure),
            fold_cache: FoldCache::new(src),
            budget: DedupBudget::new(limits),
            builder: ModuleBuilder::new(),
            base_cand_fids: Vec::with_capacity(src.funcs.len()),
            base_new_bodies: Vec::with_capacity(src.funcs.len()),
            clone_cand_fids: Vec::with_capacity(n_specs),
            clone_new_bodies: Vec::with_capacity(n_specs),
            clone_surviving_params: Vec::with_capacity(n_specs),
            clone_param_remaps: Vec::with_capacity(n_specs),
            clone_base_arity: Vec::with_capacity(n_specs),
            callsite_index,
            remaps_by_node,
            keypaths_by_region,
            val_stamp: vec![0u32; src.values.len()],
            val_map: vec![ValueId(0); src.values.len()],
            node_stamp: vec![0u32; src.nodes.len()],
            node_map: vec![NodeId(0); src.nodes.len()],
            cur_stamp: 0,
            lazy_consts: FastHashMap::default(),
            touched_consts: Vec::new(),
            closure_params: FastHashMap::default(),
            tuple_elems: FastHashMap::default(),
            record_fields: FastHashMap::default(),
            active_caller_spec: None,
            active_param_remap: None,
            suppress_callsite_rewrite: false,
            cur_func_cryptosafe: false,
            active_clone_simplified: false,
            clone_intrinsic_simplified: vec![false; n_specs],
            clone_call_edges: vec![Vec::new(); n_specs],
            unsimplified_clones: Vec::new(),
            touched_remaps: Vec::new(),
            touched_keypaths: Vec::new(),
            stack: Vec::new(),
            first_err: None,
        }
    }
}

impl CandidateFolder<'_> {
    fn propagate_intrinsic_and_cryptosafe_tags(&mut self) {
        for tag in &self.src.intrinsics {
            if let Some(&cfid) = self.base_cand_fids.get(tag.func.index()) {
                self.builder.record_intrinsic(cfid, tag.id);
            }
        }
        let crypto_fids: zed_hash::FastHashSet<FuncId> =
            self.src.cryptosafe_funcs.iter().copied().collect();
        for &fid in &self.src.cryptosafe_funcs {
            if let Some(&cfid) = self.base_cand_fids.get(fid.index()) {
                self.builder.record_cryptosafe(cfid);
            }
        }
        self.builder.copy_ffi_metadata_from(self.src, |fid| {
            self.base_cand_fids.get(fid.index()).copied()
        });
        let memo_fids: zed_hash::FastHashSet<FuncId> =
            self.src.memoized_funcs.iter().copied().collect();
        for &fid in &self.src.memoized_funcs {
            if let Some(&cfid) = self.base_cand_fids.get(fid.index()) {
                self.builder.record_memoized(cfid);
            }
        }
        for (ci, outcome) in self.input.spec.specs.iter().enumerate() {
            if let Some(cfid) = self.clone_cand_fids[ci]
                && let Some(&base_fid) = self.input.func_ids.get(outcome.def)
            {
                if crypto_fids.contains(&base_fid) {
                    self.builder.record_cryptosafe(cfid);
                }
                if memo_fids.contains(&base_fid) {
                    self.builder.record_memoized(cfid);
                }
            }
        }
        self.builder
            .copy_linalg_ad_metadata(self.src, &self.base_cand_fids);
    }
    pub(crate) fn latch_zir<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.first_err.is_none() {
                    self.first_err = Some(StageError::InvalidZir(e));
                }
                fallback
            }
        }
    }

    pub(crate) fn charge_node(&mut self, extra_bytes: usize) -> bool {
        if self.first_err.is_some() {
            return false;
        }
        if let Err(e) = self
            .budget
            .charge_step()
            .and_then(|()| self.budget.charge_bytes(NODE_MEM_BYTES + extra_bytes))
        {
            self.first_err = Some(e);
            return false;
        }
        true
    }

    pub(crate) fn begin_fn_stamp(&mut self) {
        self.cur_stamp = self.cur_stamp.saturating_add(1);
        for vid in self.touched_consts.drain(..) {
            self.lazy_consts.remove(&vid);
        }
        self.closure_params.clear();
        self.tuple_elems.clear();
        self.record_fields.clear();
        self.touched_remaps.clear();
        self.touched_keypaths.clear();
    }

    pub(crate) fn set_val(&mut self, old: ValueId, new: ValueId) {
        let idx = old.index();
        if idx < self.val_stamp.len() {
            self.val_stamp[idx] = self.cur_stamp;
            self.val_map[idx] = new;
        }
    }

    pub(crate) fn get_val(&self, old: ValueId) -> Option<ValueId> {
        let idx = old.index();
        (idx < self.val_stamp.len() && self.val_stamp[idx] == self.cur_stamp)
            .then(|| self.val_map[idx])
    }

    pub(crate) fn set_node(&mut self, old: NodeId, new: NodeId) {
        let idx = old.index();
        if idx < self.node_stamp.len() {
            self.node_stamp[idx] = self.cur_stamp;
            self.node_map[idx] = new;
        }
        if self.remaps_by_node.contains_key(&old) {
            self.touched_remaps.push(old);
        }
    }

    pub(crate) fn get_node(&self, old: NodeId) -> Option<NodeId> {
        let idx = old.index();
        (idx < self.node_stamp.len() && self.node_stamp[idx] == self.cur_stamp)
            .then(|| self.node_map[idx])
    }

    pub(crate) fn record_lazy_const(
        &mut self,
        old_vid: ValueId,
        val: ConstVal,
        dst_region: RegionId,
        span: Span,
    ) {
        self.record_lazy_const_tagged(old_vid, val, dst_region, span, false);
    }

    pub(crate) fn record_lazy_const_tagged(
        &mut self,
        old_vid: ValueId,
        val: ConstVal,
        dst_region: RegionId,
        span: Span,
        from_param: bool,
    ) {
        if !self.lazy_consts.contains_key(&old_vid) {
            self.touched_consts.push(old_vid);
        }
        self.lazy_consts.insert(
            old_vid,
            LazyConst {
                val,
                dst_region,
                span,
                from_param,
            },
        );
    }

    pub(crate) fn any_const_from_param(&self, vids: &[ValueId]) -> bool {
        vids.iter()
            .any(|v| self.lazy_consts.get(v).is_some_and(|lc| lc.from_param))
    }

    pub(crate) fn lookup_const(&self, old_vid: ValueId) -> Option<&ConstVal> {
        self.lazy_consts.get(&old_vid).map(|lc| &lc.val)
    }

    pub(crate) fn materialize_val(&mut self, old: ValueId) -> ValueId {
        if let Some(v) = self.get_val(old) {
            return v;
        }
        if let Some(lc) = self.lazy_consts.get(&old).cloned() {
            let extra = const_val_mem_bytes(&lc.val);
            if !self.charge_node(extra) {
                return ValueId(0);
            }
            let fact = folded_const_edge_fact(&lc.val, self.src.edge_fact(old));
            let res = self
                .builder
                .emit_const(lc.dst_region, lc.val, fact, lc.span);
            let (_, new_vid) = self.latch_zir(res, (NodeId(0), ValueId(0)));
            self.set_val(old, new_vid);
            return new_vid;
        }
        self.latch_zir(
            Err::<ValueId, _>(ZirError::ValueOutOfBounds {
                value: old,
                count: self.src.values.len(),
            }),
            ValueId(0),
        )
    }

    pub(crate) fn materialize_vals(&mut self, olds: &[ValueId]) -> Vec<ValueId> {
        olds.iter().map(|&v| self.materialize_val(v)).collect()
    }

    pub(crate) fn builder_region_params(&self, rid: RegionId) -> Vec<ValueId> {
        self.builder
            .module()
            .regions
            .get(rid)
            .map(|r| r.params.clone())
            .unwrap_or_default()
    }

    pub(crate) fn record_node_outs(
        &mut self,
        old_nid: NodeId,
        new_nid: NodeId,
        old_outs: &[ValueId],
        new_outs: &[ValueId],
    ) {
        self.set_node(old_nid, new_nid);
        for (&ov, &nv) in old_outs.iter().zip(new_outs.iter()) {
            self.set_val(ov, nv);
        }
    }

    pub(crate) fn record_touched_region_keypaths(&mut self, src_rid: RegionId) {
        if self.keypaths_by_region.contains_key(&src_rid) {
            self.touched_keypaths.push(src_rid);
        }
    }
}
