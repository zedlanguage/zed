//! `ElseHandle` lowering and pure constant atom/non-atom splicing for
//! [`CandidateFolder`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, IdSpan, NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirModule,
};

use crate::spec_dedup::fold::{CandidateFolder, LazyConst, RegionWork, WorkItem};
use crate::spec_dedup::fold_regions::{ElseFinish, StructuredFinish, empty_region_work};

impl CandidateFolder<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "else-handle lowering threads frame, node, body, arms, default, inputs, outputs, facts, and span"
    )]
    pub(crate) fn step_else_handle(
        &mut self,
        rw: &mut RegionWork,
        nid: NodeId,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let old_arms = self.src.else_arms(arms).unwrap_or(&[]).to_vec();
        if self.try_splice_pure_else(rw, body, &old_arms, default_arm, old_fwd, old_outs, span) {
            self.active_clone_simplified = true;
            return;
        }
        let dst_region = rw.dst_region;
        let new_fwd = self.materialize_vals(old_fwd);
        let new_body = self.create_mapped_region(RegionKind::ElseBody, body, old_fwd, true);
        let mut child_frames = vec![(body, new_body)];
        let mut new_arms = Vec::with_capacity(old_arms.len());
        for arm in &old_arms {
            let nr = self.create_mapped_region(RegionKind::ElseHandler, arm.handler, &[], false);
            new_arms.push(ElseArm {
                atom: arm.atom,
                handler: nr,
            });
            child_frames.push((arm.handler, nr));
        }
        let new_default = default_arm.map(|def_rid| {
            let nr = self.create_mapped_region(RegionKind::ElseHandler, def_rid, &[], false);
            child_frames.push((def_rid, nr));
            nr
        });
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        self.stack
            .push(WorkItem::Finish(StructuredFinish::Else(ElseFinish {
                old_nid: nid,
                dst_region,
                new_body,
                new_arms,
                new_default,
                new_fwd,
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
                span,
            })));
        for (src_r, dst_r) in child_frames.into_iter().rev() {
            let nodes = self.fold_cache.topo_vec(self.src, src_r);
            self.record_touched_region_keypaths(src_r);
            self.stack.push(WorkItem::Region(RegionWork::normal(
                src_r, dst_r, nodes, false,
            )));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "pure else splicing threads frame, body, arms, default, inputs, outputs, and span"
    )]
    fn try_splice_pure_else(
        &mut self,
        rw: &mut RegionWork,
        body: RegionId,
        old_arms: &[ElseArm],
        default_arm: Option<RegionId>,
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
        span: Span,
    ) -> bool {
        if self.cur_func_cryptosafe || old_outs.len() != 1 {
            return false;
        }
        let Some(cval) = self.eval_pure_else_body_const(body, old_fwd) else {
            return false;
        };
        let out_vid = old_outs[0];
        match &cval {
            ConstVal::Atom(sym) => {
                let handler_rid = old_arms
                    .iter()
                    .find(|a| a.atom == *sym)
                    .map(|a| a.handler)
                    .or(default_arm);
                if let Some(hrid) = handler_rid {
                    self.splice_else_handler(rw, hrid, cval, old_fwd, old_outs, span);
                    return true;
                }
                false
            }
            _ => {
                self.record_lazy_const(out_vid, cval, rw.dst_region, span);
                let parent = std::mem::replace(rw, empty_region_work());
                self.stack.push(WorkItem::Region(parent));
                true
            }
        }
    }

    fn eval_pure_else_body_const(&self, body: RegionId, old_fwd: &[ValueId]) -> Option<ConstVal> {
        eval_pure_else_region(self.src, body, old_fwd, &self.lazy_consts)
    }

    fn splice_else_handler(
        &mut self,
        rw: &mut RegionWork,
        handler_rid: RegionId,
        atom_val: ConstVal,
        old_fwd: &[ValueId],
        old_outs: &[ValueId],
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let mut spliced_params = Vec::with_capacity(old_fwd.len() + 1);
        if let Some(h_reg) = self.src.regions.get(handler_rid) {
            let hparams = h_reg.params.clone();
            if let Some(&atom_param) = hparams.first() {
                self.record_lazy_const(atom_param, atom_val, dst_region, span);
                spliced_params.push(ValueId(0));
            }
            for (&hp, &of) in hparams.iter().skip(1).zip(old_fwd.iter()) {
                if let Some(lc) = self.lazy_consts.get(&of).cloned() {
                    self.record_lazy_const_tagged(hp, lc.val, dst_region, lc.span, lc.from_param);
                    spliced_params.push(ValueId(0));
                } else {
                    let nf = self.materialize_val(of);
                    self.set_val(hp, nf);
                    spliced_params.push(nf);
                }
            }
        }
        let parent = std::mem::replace(rw, empty_region_work());
        self.stack.push(WorkItem::Region(parent));
        let nodes = self.fold_cache.topo_vec(self.src, handler_rid);
        self.record_touched_region_keypaths(handler_rid);
        self.stack.push(WorkItem::Region(RegionWork {
            src_region: handler_rid,
            dst_region,
            nodes,
            cursor: 0,
            is_fn_root: false,
            spliced: true,
            spliced_params,
            splice_outputs: Some(old_outs.to_vec()),
            return_span: None,
        }));
    }
}

fn eval_pure_else_region(
    src: &ZirModule,
    body: RegionId,
    old_fwd: &[ValueId],
    lazy_consts: &FastHashMap<ValueId, LazyConst>,
) -> Option<ConstVal> {
    let reg = src.regions.get(body)?;
    if reg.results.len() != 1 {
        return None;
    }
    let res = reg.results[0];
    let mut local_consts: Vec<(ValueId, ConstVal)> = Vec::new();
    for &nid in &reg.nodes {
        let node = src.nodes.get(nid)?;
        let out = src.node_outputs(nid)?.first().copied()?;
        match node.kind {
            NodeKind::Const(cid) => local_consts.push((out, src.const_val(cid)?.clone())),
            NodeKind::LoadParam { index } => {
                let src_v = old_fwd.get(index as usize).copied()?;
                local_consts.push((out, lazy_consts.get(&src_v)?.val.clone()));
            }
            _ => return None,
        }
    }
    if let Some((_, v)) = local_consts.iter().find(|(id, _)| *id == res) {
        return Some(v.clone());
    }
    if let Some(pos) = reg.params.iter().position(|&p| p == res) {
        return old_fwd
            .get(pos)
            .and_then(|&fv| lazy_consts.get(&fv))
            .map(|lc| lc.val.clone());
    }
    lazy_consts.get(&res).map(|lc| lc.val.clone())
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec};

    use super::*;

    #[test]
    fn eval_pure_else_region_guards_missing_and_dynamic_inputs() {
        let mut interner = Interner::new();
        let (f0, f1, f2) = (
            interner.intern("f0"),
            interner.intern("f1"),
            interner.intern("f2"),
        );
        let sp = Span::synthetic();
        let mut lazy = FastHashMap::default();

        let empty_mod = ModuleBuilder::new().finish();
        assert!(eval_pure_else_region(&empty_mod, RegionId(99), &[], &lazy).is_none());

        let mut mb = ModuleBuilder::new();
        let ps = [ParamSpec::new(EdgeFact::default())];
        if let Ok((_, b0, p0)) = mb.begin_function(f0, &ps, true, sp)
            && let Ok((_, b1, p1)) = mb.begin_function(f1, &ps, false, sp)
            && let Ok((_, b2, _)) = mb.begin_function(f2, &ps, false, sp)
            && let Ok((_, out)) = mb.emit_load_param(b2, 0, EdgeFact::default(), sp)
        {
            let _ = mb.set_region_results(b1, &[p1[0]]);
            let _ = mb.set_region_results(b2, &[out]);
            let m = mb.finish();
            assert!(eval_pure_else_region(&m, b0, &[], &lazy).is_none());
            assert!(eval_pure_else_region(&m, b1, &[], &lazy).is_none());
            assert!(eval_pure_else_region(&m, b1, &[p0[0]], &lazy).is_none());
            assert!(eval_pure_else_region(&m, b2, &[], &lazy).is_none());
            assert!(eval_pure_else_region(&m, b2, &[p0[0]], &lazy).is_none());
            lazy.insert(
                p0[0],
                LazyConst {
                    val: ConstVal::Bool(true),
                    dst_region: b0,
                    span: sp,
                    from_param: true,
                },
            );
            assert_eq!(
                eval_pure_else_region(&m, b1, &[p0[0]], &lazy),
                Some(ConstVal::Bool(true))
            );
            assert_eq!(
                eval_pure_else_region(&m, b2, &[p0[0]], &lazy),
                Some(ConstVal::Bool(true))
            );
        }
    }
}
