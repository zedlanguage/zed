//! Structured region (`Gamma`, `Lambda`, `Theta`, `ElseHandle`) copy helpers
//! for [`CompactEmitter`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{
    EdgeFact, ElseArm, IdSpan, NodeId, NodeKind, ParBoolOp, RegionId, RegionKind, ValueId,
};

use crate::residual_topo::{param_specs_for, topo_order_region_nodes_with_deps};
use crate::spec_dedup::emit::CompactEmitter;

pub(crate) enum CopyItem {
    Region(CopyRegion),
    Finish(Box<CopyFinish>),
}

pub(crate) struct CopyRegion {
    pub(crate) src_rid: RegionId,
    pub(crate) dst_rid: RegionId,
    pub(crate) nodes: Vec<NodeId>,
    pub(crate) cursor: usize,
    pub(crate) return_span: Option<Span>,
}

pub(crate) enum CopyFinish {
    Gamma {
        old_nid: NodeId,
        dst_rid: RegionId,
        new_pred: ValueId,
        new_fwd: Vec<ValueId>,
        new_branches: Vec<RegionId>,
        old_outs: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
        span: Span,
    },
    Lambda {
        old_nid: NodeId,
        dst_rid: RegionId,
        new_body: RegionId,
        param_count: u32,
        result_count: u32,
        new_caps: Vec<ValueId>,
        old_out: ValueId,
        out_fact: EdgeFact,
        span: Span,
    },
    Theta {
        old_nid: NodeId,
        dst_rid: RegionId,
        new_body: RegionId,
        new_carried: Vec<ValueId>,
        old_outs: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
        span: Span,
    },
    Else {
        old_nid: NodeId,
        dst_rid: RegionId,
        new_body: RegionId,
        new_arms: Vec<ElseArm>,
        new_default: Option<RegionId>,
        new_fwd: Vec<ValueId>,
        old_outs: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
        span: Span,
    },
    ParBool {
        old_nid: NodeId,
        dst_rid: RegionId,
        op: ParBoolOp,
        full_scan: bool,
        new_fwd: Vec<ValueId>,
        new_branches: Vec<RegionId>,
        old_out: ValueId,
        out_fact: EdgeFact,
        span: Span,
    },
}

impl CompactEmitter<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "structured copy threads region frame, node, kind, operands, facts, and span"
    )]
    pub(crate) fn step_copy_structured(
        &mut self,
        cr: &mut CopyRegion,
        nid: NodeId,
        kind: NodeKind,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> bool {
        match kind {
            NodeKind::Gamma { branches } => {
                self.push_gamma_copy(cr, nid, branches, old_ins, old_outs, out_facts, span);
            }
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } => self.push_lambda_copy(
                cr,
                nid,
                (body, param_count, result_count),
                old_ins,
                old_outs[0],
                out_facts[0].clone(),
                span,
            ),
            NodeKind::Theta { body } => {
                let (dst_rid, new_carried) = (cr.dst_rid, self.map_vals(old_ins));
                let new_body = self.create_child_region(RegionKind::ThetaBody, body);
                self.stack
                    .push(CopyItem::Region(std::mem::replace(cr, empty_copy_region())));
                self.stack
                    .push(CopyItem::Finish(Box::new(CopyFinish::Theta {
                        old_nid: nid,
                        dst_rid,
                        new_body,
                        new_carried,
                        old_outs: old_outs.to_vec(),
                        out_facts: out_facts.to_vec(),
                        span,
                    })));
                self.push_region_copy(body, new_body);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                self.push_else_copy(
                    cr,
                    nid,
                    body,
                    arms,
                    default_arm,
                    old_ins,
                    old_outs,
                    out_facts,
                    span,
                );
            }
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => {
                self.push_par_bool_copy(
                    cr,
                    nid,
                    (op, full_scan, branches),
                    old_ins,
                    old_outs[0],
                    out_facts[0].clone(),
                    span,
                );
            }
            _ => return false,
        }
        true
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "lambda copy threads frame, node, metadata, captures, output, fact, and span"
    )]
    fn push_lambda_copy(
        &mut self,
        cr: &mut CopyRegion,
        nid: NodeId,
        meta: (RegionId, u32, u32),
        old_ins: &[ValueId],
        old_out: ValueId,
        out_fact: EdgeFact,
        span: Span,
    ) {
        let (body, param_count, result_count) = meta;
        let (dst_rid, new_caps) = (cr.dst_rid, self.map_vals(old_ins));
        let new_body = self.create_child_region(RegionKind::Lambda, body);
        self.stack
            .push(CopyItem::Region(std::mem::replace(cr, empty_copy_region())));
        self.stack
            .push(CopyItem::Finish(Box::new(CopyFinish::Lambda {
                old_nid: nid,
                dst_rid,
                new_body,
                param_count,
                result_count,
                new_caps,
                old_out,
                out_fact,
                span,
            })));
        self.push_region_copy(body, new_body);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "gamma copy threads frame, node, branches, inputs, outputs, facts, and span"
    )]
    fn push_gamma_copy(
        &mut self,
        cr: &mut CopyRegion,
        nid: NodeId,
        branches: IdSpan,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let dst_rid = cr.dst_rid;
        let br_ids = self.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
        let new_pred = self.map_val(old_ins[0]);
        let new_fwd = self.map_vals(&old_ins[1..]);
        let mut new_branches = Vec::with_capacity(br_ids.len());
        for &br in &br_ids {
            new_branches.push(self.create_child_region(RegionKind::GammaBranch, br));
        }
        let parent = std::mem::replace(cr, empty_copy_region());
        self.stack.push(CopyItem::Region(parent));
        self.stack
            .push(CopyItem::Finish(Box::new(CopyFinish::Gamma {
                old_nid: nid,
                dst_rid,
                new_pred,
                new_fwd,
                new_branches: new_branches.clone(),
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
                span,
            })));
        for (&src_r, &dst_r) in br_ids.iter().zip(new_branches.iter()).rev() {
            self.push_region_copy(src_r, dst_r);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "else copy threads frame, node, body, arms, default, inputs, outputs, facts, and span"
    )]
    fn push_else_copy(
        &mut self,
        cr: &mut CopyRegion,
        nid: NodeId,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let dst_rid = cr.dst_rid;
        let new_fwd = self.map_vals(old_ins);
        let old_arms = self.src.else_arms(arms).unwrap_or(&[]).to_vec();
        let new_body = self.create_child_region(RegionKind::ElseBody, body);
        let mut children = vec![(body, new_body)];
        let mut new_arms = Vec::with_capacity(old_arms.len());
        for arm in &old_arms {
            let nr = self.create_child_region(RegionKind::ElseHandler, arm.handler);
            new_arms.push(ElseArm {
                atom: arm.atom,
                handler: nr,
            });
            children.push((arm.handler, nr));
        }
        let new_default = default_arm.map(|d| {
            let nr = self.create_child_region(RegionKind::ElseHandler, d);
            children.push((d, nr));
            nr
        });
        let parent = std::mem::replace(cr, empty_copy_region());
        self.stack.push(CopyItem::Region(parent));
        self.stack.push(CopyItem::Finish(Box::new(CopyFinish::Else {
            old_nid: nid,
            dst_rid,
            new_body,
            new_arms,
            new_default,
            new_fwd,
            old_outs: old_outs.to_vec(),
            out_facts: out_facts.to_vec(),
            span,
        })));
        for (src_r, dst_r) in children.into_iter().rev() {
            self.push_region_copy(src_r, dst_r);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "ParBool copy threads frame, node, metadata, inputs, output, fact, and span"
    )]
    fn push_par_bool_copy(
        &mut self,
        cr: &mut CopyRegion,
        nid: NodeId,
        meta: (ParBoolOp, bool, IdSpan),
        old_ins: &[ValueId],
        old_out: ValueId,
        out_fact: EdgeFact,
        span: Span,
    ) {
        let (op, full_scan, branches) = meta;
        let dst_rid = cr.dst_rid;
        let br_ids = self.src.par_bool_branches(branches).unwrap_or(&[]).to_vec();
        let new_fwd = self.map_vals(old_ins);
        let mut new_branches = Vec::with_capacity(br_ids.len());
        for &br in &br_ids {
            new_branches.push(self.create_child_region(RegionKind::ParBoolBranch, br));
        }
        let parent = std::mem::replace(cr, empty_copy_region());
        self.stack.push(CopyItem::Region(parent));
        self.stack
            .push(CopyItem::Finish(Box::new(CopyFinish::ParBool {
                old_nid: nid,
                dst_rid,
                op,
                full_scan,
                new_fwd,
                new_branches: new_branches.clone(),
                old_out,
                out_fact,
                span,
            })));
        for (&src_r, &dst_r) in br_ids.iter().zip(new_branches.iter()).rev() {
            self.push_region_copy(src_r, dst_r);
        }
    }

    fn finish_multi_out(
        &mut self,
        old_nid: NodeId,
        old_outs: &[ValueId],
        res: Result<(NodeId, Vec<ValueId>), zed_zir::ZirError>,
    ) {
        let (new_nid, outs) = self.latch(res, (NodeId(0), Vec::new()));
        self.record_outs(old_nid, new_nid, old_outs, &outs);
    }

    pub(crate) fn finish_copy_structured(&mut self, fin: CopyFinish) {
        match fin {
            CopyFinish::Gamma {
                old_nid,
                dst_rid,
                new_pred,
                new_fwd,
                new_branches,
                old_outs,
                out_facts,
                span,
            } => {
                let res = self.builder.emit_gamma(
                    dst_rid,
                    new_pred,
                    &new_fwd,
                    &new_branches,
                    &out_facts,
                    span,
                );
                self.finish_multi_out(old_nid, &old_outs, res);
            }
            CopyFinish::Lambda {
                old_nid,
                dst_rid,
                new_body,
                param_count,
                result_count,
                new_caps,
                old_out,
                out_fact,
                span,
            } => {
                let res = self.builder.emit_lambda(
                    dst_rid,
                    new_body,
                    param_count,
                    result_count,
                    &new_caps,
                    out_fact,
                    span,
                );
                let (new_nid, out) = self.latch(res, (NodeId(0), ValueId(0)));
                self.record_outs(old_nid, new_nid, &[old_out], &[out]);
            }
            other => self.finish_copy_theta_or_else(other),
        }
    }

    fn finish_copy_theta_or_else(&mut self, fin: CopyFinish) {
        match fin {
            CopyFinish::Theta {
                old_nid,
                dst_rid,
                new_body,
                new_carried,
                old_outs,
                out_facts,
                span,
            } => {
                let res =
                    self.builder
                        .emit_theta(dst_rid, new_body, &new_carried, &out_facts, span);
                self.finish_multi_out(old_nid, &old_outs, res);
            }
            CopyFinish::Else {
                old_nid,
                dst_rid,
                new_body,
                new_arms,
                new_default,
                new_fwd,
                old_outs,
                out_facts,
                span,
            } => {
                let res = self.builder.emit_else_handle(
                    dst_rid,
                    new_body,
                    &new_arms,
                    new_default,
                    &new_fwd,
                    &out_facts,
                    span,
                );
                self.finish_multi_out(old_nid, &old_outs, res);
            }
            CopyFinish::ParBool {
                old_nid,
                dst_rid,
                op,
                full_scan,
                new_fwd,
                new_branches,
                old_out,
                out_fact,
                span,
            } => {
                let res = self.builder.emit_par_bool(
                    dst_rid,
                    op,
                    full_scan,
                    &new_fwd,
                    &new_branches,
                    out_fact,
                    span,
                );
                let (new_nid, out) = self.latch(res, (NodeId(0), ValueId(0)));
                self.record_outs(old_nid, new_nid, &[old_out], &[out]);
            }
            CopyFinish::Gamma { .. } | CopyFinish::Lambda { .. } => {}
        }
    }

    fn create_child_region(&mut self, kind: RegionKind, src_rid: RegionId) -> RegionId {
        let Some(old_reg) = self.src.regions.get(src_rid) else {
            return RegionId(0);
        };
        let specs = param_specs_for(self.src, &old_reg.params);
        let res = self.builder.create_region(kind, &specs);
        let (new_rid, new_params) = self.latch(res, (RegionId(0), Vec::new()));
        for (&op, &np) in old_reg.params.iter().zip(new_params.iter()) {
            self.val_map[op.index()] = Some(np);
        }
        new_rid
    }

    fn push_region_copy(&mut self, src_rid: RegionId, dst_rid: RegionId) {
        let nodes = topo_order_region_nodes_with_deps(self.src, src_rid, &self.topo_deps);
        self.stack.push(CopyItem::Region(CopyRegion {
            src_rid,
            dst_rid,
            nodes,
            cursor: 0,
            return_span: None,
        }));
    }
}

pub(crate) fn empty_copy_region() -> CopyRegion {
    CopyRegion {
        src_rid: RegionId(0),
        dst_rid: RegionId(0),
        nodes: Vec::new(),
        cursor: 0,
        return_span: None,
    }
}
