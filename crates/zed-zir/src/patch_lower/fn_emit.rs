//! Lightweight fallible RVSDG node and region emitter for [`super::fn_overlay`]
//! and [`super::fn_folds`], supporting `RegionKind::Lambda` and
//! `NodeKind::Lambda` / `NodeKind::Apply` directly on [`ZirModule`].

use zed_ds::Id;
use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{
    ConstId, ConstVal, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind,
    ValueDef, ValueId, ValueOrigin, ZirModule, arena_push, checked_u32,
};
use crate::theta_lower::pure_int_fact;

pub(super) struct FnEmitter<'a> {
    pub(super) m: &'a mut ZirModule,
    pub(super) err: Option<ZirError>,
}

impl<'a> FnEmitter<'a> {
    pub(super) const fn new(m: &'a mut ZirModule) -> Self {
        Self { m, err: None }
    }

    fn record_err(&mut self, e: ZirError) {
        if self.err.is_none() {
            self.err = Some(e);
        }
    }

    pub(super) fn record<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                self.record_err(e);
                fallback
            }
        }
    }

    pub(super) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let rid_res = arena_push(
            &mut self.m.regions,
            Region {
                kind,
                params: Vec::with_capacity(params.len()),
                nodes: Vec::new(),
                results: Vec::new(),
            },
            "regions",
        );
        let rid = self.record(rid_res, RegionId(0));
        let mut pids = Vec::with_capacity(params.len());
        for (idx, spec) in params.iter().enumerate() {
            let slot = self.record(checked_u32(idx, "params"), 0);
            pids.push(self.push_val(
                ValueDef {
                    region: rid,
                    origin: ValueOrigin::RegionParam {
                        region: rid,
                        index: slot,
                    },
                    name: spec.name,
                },
                spec.fact.clone(),
            ));
        }
        if let Some(reg) = self.m.regions.get_mut(rid) {
            reg.params.clone_from(&pids);
        }
        (rid, pids)
    }

    pub(super) fn set_results(&mut self, region: RegionId, results: &[ValueId]) {
        if let Some(reg) = self.m.regions.get_mut(region) {
            reg.results.clear();
            reg.results.extend_from_slice(results);
        } else if self.err.is_none() {
            self.err = Some(ZirError::RegionOutOfBounds {
                region,
                count: self.m.regions.len(),
            });
        }
    }

    pub(super) fn emit_const(
        &mut self,
        r: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let cid_res = arena_push(&mut self.m.consts, val, "consts");
        let cid = self.record(cid_res, ConstId(0));
        self.emit_node(r, NodeKind::Const(cid), &[], &[fact], sp)[0]
    }

    pub(super) fn emit_int(&mut self, r: RegionId, n: i64, sp: Span) -> ValueId {
        self.emit_const(r, ConstVal::Int(Int::from(n)), pure_int_fact(), sp)
    }

    pub(super) fn emit_prim(
        &mut self,
        r: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        fact: EdgeFact,
        sp: Span,
    ) -> ValueId {
        self.emit_node(r, NodeKind::Prim(op), ins, &[fact], sp)[0]
    }

    pub(super) fn emit_gamma(
        &mut self,
        r: RegionId,
        pred: ValueId,
        fwd: &[ValueId],
        brs: &[RegionId],
        outs: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let s = self.record(checked_u32(self.m.region_pool.len(), "region_pool"), 0);
        let l = self.record(checked_u32(brs.len(), "region_pool"), 0);
        self.m.region_pool.extend_from_slice(brs);
        let mut ins = Vec::with_capacity(1 + fwd.len());
        ins.push(pred);
        ins.extend_from_slice(fwd);
        self.emit_node(
            r,
            NodeKind::Gamma {
                branches: IdSpan::new(s, l),
            },
            &ins,
            outs,
            sp,
        )
    }

    pub(super) fn emit_node(
        &mut self,
        r: RegionId,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let in_s = self.record(checked_u32(self.m.value_pool.len(), "value_pool"), 0);
        let in_l = self.record(checked_u32(ins.len(), "value_pool"), 0);
        self.m.value_pool.extend_from_slice(ins);
        let nid = NodeId(self.record(checked_u32(self.m.nodes.len(), "nodes"), 0));
        let mut out_ids = Vec::with_capacity(outs.len());
        for (idx, fact) in outs.iter().enumerate() {
            let slot = self.record(checked_u32(idx, "outputs"), 0);
            out_ids.push(self.push_val(
                ValueDef {
                    region: r,
                    origin: ValueOrigin::NodeOutput {
                        node: nid,
                        index: slot,
                    },
                    name: None,
                },
                fact.clone(),
            ));
        }
        let out_s = self.record(checked_u32(self.m.value_pool.len(), "value_pool"), 0);
        let out_l = self.record(checked_u32(out_ids.len(), "value_pool"), 0);
        self.m.value_pool.extend_from_slice(&out_ids);
        let pushed = arena_push(
            &mut self.m.nodes,
            Node {
                region: r,
                kind,
                inputs: IdSpan::new(in_s, in_l),
                outputs: IdSpan::new(out_s, out_l),
            },
            "nodes",
        );
        let actual = self.record(pushed, NodeId(0));
        self.m.node_spans.push(sp);
        if let Some(reg) = self.m.regions.get_mut(r) {
            reg.nodes.push(actual);
        }
        out_ids
    }

    fn push_val(&mut self, def: ValueDef, fact: EdgeFact) -> ValueId {
        let vid_res = arena_push(&mut self.m.values, def, "values");
        let vid = self.record(vid_res, ValueId(0));
        if self.m.edge_facts.len() == vid.index() {
            self.m.edge_facts.push(fact);
        }
        vid
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fn_emitter_records_first_error_and_returns_fallback() {
        let mut m = ZirModule::new();
        let mut em = FnEmitter::new(&mut m);
        em.set_results(RegionId(99), &[]);
        assert!(matches!(em.err, Some(ZirError::RegionOutOfBounds { .. })));
        em.err = None;
        assert_eq!(em.record(Err(ZirError::EmptyGraph), 11u32), 11);
        assert_eq!(
            em.record(
                Err(ZirError::InvalidResult {
                    region: RegionId(0),
                    result: NodeId(0),
                }),
                22u32,
            ),
            22
        );
        assert!(matches!(em.err, Some(ZirError::EmptyGraph)));
    }
}
