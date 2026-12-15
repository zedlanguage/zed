//! Single-pass explicit-stack iterative RVSDG [`ZirModule`] rewriter for
//! dominator-based tail-lambda contification.

use zed_ds::Id;
use zed_span::Span;

use crate::attached_plans::copy_attached_plans;
use crate::builder::{ModuleBuilder, ParamSpec};
use crate::contify::{PlannedContify, rid_idx};
use crate::contify_lower::{ExitId, ExitSpec, ExitTable, WrapStep, vid_idx};
use crate::contify_meta::{ContifyMetaIndex, TailReachIndex};
use crate::contify_par::{DagScheduleFinish, ParBoolFinish, ParForkFinish};
use crate::contify_region_ops::{make_param_specs, pair_params};
use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{
    ApplyTarget, ConstVal, ElseArm, FuncId, Node, NodeId, NodeKind, Region, RegionId, RegionKind,
    ValueId, ZirModule,
};

/// Rewrites `module` according to `planned` in a single iterative `O(V + E)` pass.
pub(crate) fn rewrite_module(
    module: &ZirModule,
    planned: &PlannedContify,
) -> Result<ZirModule, ZirError> {
    let mut rw = Rewriter::new(module, planned)?;
    rw.rewrite_all_functions();
    if let Some(err) = rw.first_err {
        return Err(err);
    }
    rw.builder
        .copy_ffi_metadata_from(module, |fid| rw.func_map.get(fid.index()).copied());
    let func_remap: Vec<Option<FuncId>> = rw.func_map.iter().copied().map(Some).collect();
    let mut out = rw.builder.finish();
    crate::intrinsics_tiers::remap_intrinsics_metadata(module, &func_remap, &mut out);
    crate::linalg_ad_meta::remap_linalg_ad_metadata(module, &func_remap, &mut out);
    let ev = &rw.ever_val_map;
    copy_attached_plans(
        module,
        &mut out,
        |v| ev.get(vid_idx(v)).copied().flatten(),
        |fid| func_remap.get(fid.index()).copied().flatten(),
    );
    Ok(out)
}

pub(crate) struct Rewriter<'a> {
    pub(crate) src: &'a ZirModule,
    pub(crate) planned: &'a PlannedContify,
    pub(crate) builder: ModuleBuilder,
    pub(crate) first_err: Option<ZirError>,
    pub(crate) exits: ExitTable,
    pub(crate) func_map: Vec<FuncId>,
    pub(crate) region_map: Vec<Option<RegionId>>,
    pub(crate) val_map: Vec<Option<ValueId>>,
    pub(crate) ever_val_map: Vec<Option<ValueId>>,
    pub(crate) undo: Vec<(ValueId, Option<ValueId>)>,
    pub(crate) stack: Vec<WorkFrame>,
    pub(crate) meta: ContifyMetaIndex,
    pub(crate) tail_reach: TailReachIndex,
    pub(crate) pending_kps: Vec<(usize, ValueId)>,
}

pub(crate) enum WorkFrame {
    LowerRegion(RegionFrame),
    Finish(FinishFrame),
}

pub(crate) enum FinishFrame {
    Lambda {
        old_node: NodeId,
        dst_region: RegionId,
        body_rid: RegionId,
        param_count: u32,
        result_count: u32,
        captures: Vec<ValueId>,
        fact: EdgeFact,
        span: Span,
    },
    Gamma {
        dst_region: RegionId,
        pred: ValueId,
        forwarded: Vec<ValueId>,
        branches: Vec<RegionId>,
        out_facts: Vec<EdgeFact>,
        span: Span,
        deliver: DeliverTarget,
    },
    Theta {
        old_node: NodeId,
        dst_region: RegionId,
        body_rid: RegionId,
        carried: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
        span: Span,
    },
    ElseHandle(Box<ElseHandleFinish>),
    ThetaLoop(Box<ThetaLoopFinish>),
    ParBool(Box<ParBoolFinish>),
    ParFork(Box<ParForkFinish>),
    DagSchedule(Box<DagScheduleFinish>),
    DeliverDirectBranch {
        dst_region: RegionId,
        vals: Vec<ValueId>,
    },
    RestoreUndo(usize),
}

pub(crate) struct ElseHandleFinish {
    pub(crate) old_node: NodeId,
    pub(crate) dst_region: RegionId,
    pub(crate) body_rid: RegionId,
    pub(crate) arms: Vec<ElseArm>,
    pub(crate) default_arm: Option<RegionId>,
    pub(crate) forwarded: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
    pub(crate) is_tail_capture: bool,
}

pub(crate) struct ThetaLoopFinish {
    pub(crate) dst_region: RegionId,
    pub(crate) theta_body: RegionId,
    pub(crate) init_carried: Vec<ValueId>,
    pub(crate) carried_facts: Vec<EdgeFact>,
    pub(crate) outer_count: usize,
    pub(crate) span: Span,
    pub(crate) deliver: DeliverTarget,
}

pub(crate) struct RegionFrame {
    pub(crate) src_region: RegionId,
    pub(crate) dst_region: RegionId,
    pub(crate) nodes: Vec<NodeId>,
    pub(crate) cursor: usize,
    pub(crate) inlined: bool,
    pub(crate) in_capture: bool,
    pub(crate) exit_id: ExitId,
    pub(crate) entered: bool,
    pub(crate) undo_mark: usize,
    pub(crate) kp_mark: usize,
    pub(crate) init_bindings: Vec<(ValueId, ValueId)>,
    pub(crate) tail_handled: bool,
    pub(crate) produced_exit: Option<Vec<ValueId>>,
    pub(crate) finish: RegionFinish,
}

pub(crate) enum RegionFinish {
    SetResults {
        dst_region: RegionId,
    },
    SetElseBodyResults {
        dst_region: RegionId,
        wrap_exit: ExitId,
        span: Span,
    },
    WrapExit {
        dst_region: RegionId,
        wrap_steps: Vec<WrapStep>,
        span: Span,
        next: Box<RegionFinish>,
    },
    RotateThetaBodyResults {
        theta_body: RegionId,
        outer_count: usize,
    },
    ReturnToParent,
    DispatchHostGroup {
        group_id: u32,
        dst_region: RegionId,
        outer_exit: ExitId,
        span: Span,
        next: Box<RegionFinish>,
    },
}

pub(crate) enum DeliverTarget {
    BindOldNode(NodeId),
    ParentTail,
    Finish(Box<RegionFinish>),
}

impl<'a> Rewriter<'a> {
    pub(crate) fn new(src: &'a ZirModule, planned: &'a PlannedContify) -> Result<Self, ZirError> {
        let mut builder = ModuleBuilder::new();
        let mut func_map = Vec::with_capacity(src.funcs.len());
        let mut region_map = vec![None; src.regions.len()];

        for (_, func) in src.funcs.iter_enumerated() {
            let body = src
                .regions
                .get(func.body)
                .ok_or(ZirError::RegionOutOfBounds {
                    region: func.body,
                    count: src.regions.len(),
                })?;
            let next_rid =
                RegionId(u32::try_from(builder.module().regions.len()).unwrap_or(u32::MAX));
            region_map[rid_idx(func.body)] = Some(next_rid);
            let specs = make_param_specs(src, &body.params, &region_map, next_rid);
            let (new_fid, new_body, _) =
                builder.begin_function(func.name, &specs, func.exported, func.span)?;
            func_map.push(new_fid);
            region_map[rid_idx(func.body)] = Some(new_body);
        }
        if let Some(entry) = src.entry {
            builder.set_entry(func_map[entry.index()]);
        }

        Ok(Self {
            src,
            planned,
            builder,
            first_err: None,
            exits: ExitTable::new(),
            func_map,
            region_map,
            val_map: vec![None; src.values.len()],
            ever_val_map: vec![None; src.values.len()],
            undo: Vec::new(),
            stack: Vec::new(),
            meta: ContifyMetaIndex::build(src),
            tail_reach: TailReachIndex::build(src, planned),
            pending_kps: Vec::new(),
        })
    }

    pub(crate) fn record<T>(&mut self, res: Result<T, ZirError>, default: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.first_err.is_none() {
                    self.first_err = Some(e);
                }
                default
            }
        }
    }

    pub(crate) fn create_region(
        &mut self,
        kind: RegionKind,
        specs: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.builder.create_region(kind, specs);
        self.record(res, (RegionId(0), Vec::new()))
    }

    pub(crate) fn set_region_results(&mut self, rid: RegionId, vals: &[ValueId]) {
        let res = self.builder.set_region_results(rid, vals);
        self.record(res, ());
    }

    pub(crate) fn emit_const(
        &mut self,
        rid: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.builder.emit_const(rid, val, fact, span);
        self.record(res, (NodeId(0), ValueId(0))).1
    }

    pub(crate) fn src_region(&self, rid: RegionId) -> Option<&'a Region> {
        self.src.regions.get(rid)
    }

    pub(crate) fn src_node(&self, nid: NodeId) -> Option<&'a Node> {
        self.src.nodes.get(nid)
    }

    pub(crate) fn dst_region_params(&self, rid: RegionId) -> &[ValueId] {
        self.builder
            .module()
            .regions
            .get(rid)
            .map_or(&[], |r| r.params.as_slice())
    }

    pub(crate) fn bind_val(&mut self, old: ValueId, new_v: ValueId) {
        let idx = vid_idx(old);
        let prev = self.val_map[idx];
        self.undo.push((old, prev));
        self.val_map[idx] = Some(new_v);
        self.ever_val_map[idx] = Some(new_v);
    }

    pub(crate) fn restore_to(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some((old, prev)) = self.undo.pop() {
                self.val_map[vid_idx(old)] = prev;
            }
        }
    }

    pub(crate) fn record_scope_err(&mut self, value: ValueId, use_region: RegionId) {
        let def_region = self.src.values.get(value).map_or(use_region, |d| d.region);
        self.record(
            Err(ZirError::ScopeViolation {
                value,
                def_region,
                use_region,
                use_node: None,
            }),
            (),
        );
    }

    pub(crate) fn map_val(&mut self, old: ValueId) -> ValueId {
        if let Some(mapped) = self.val_map.get(vid_idx(old)).copied().flatten() {
            mapped
        } else {
            self.record_scope_err(old, RegionId(0));
            ValueId(0)
        }
    }

    fn rewrite_all_functions(&mut self) {
        for (fid, func) in self.src.funcs.iter_enumerated() {
            let new_fid = self.func_map[fid.index()];
            let Some(new_body) = self.builder.module().funcs.get(new_fid).map(|f| f.body) else {
                continue;
            };
            let Some(src_reg) = self.src_region(func.body) else {
                continue;
            };
            let bindings = pair_params(&src_reg.params, self.dst_region_params(new_body));
            let direct_exit = self.direct_exit_for_region(func.body, new_body);
            self.push_region_frame(
                func.body,
                new_body,
                false,
                direct_exit,
                bindings,
                RegionFinish::SetResults {
                    dst_region: new_body,
                },
            );
            self.drain_stack();
        }
    }

    pub(crate) fn push_region_frame(
        &mut self,
        src_region: RegionId,
        dst_region: RegionId,
        inlined: bool,
        mut exit_id: ExitId,
        init_bindings: Vec<(ValueId, ValueId)>,
        mut finish: RegionFinish,
    ) {
        if let Some(&gid) = self.planned.region_host_group.get(src_region)
            && self.planned.groups[gid as usize].single_entry.is_none()
        {
            let outer_exit = exit_id;
            exit_id = self.exits.push(ExitSpec::EnterGroup {
                group_id: gid,
                outer_exit,
            });
            let span = self.planned.flow.hierarchy.tail_node[rid_idx(src_region)]
                .and_then(|n| self.src.node_span(n))
                .unwrap_or_else(Span::synthetic);
            finish = RegionFinish::DispatchHostGroup {
                group_id: gid,
                dst_region,
                outer_exit,
                span,
                next: Box::new(finish),
            };
        }
        let nodes = self
            .planned
            .flow
            .liveness
            .region(src_region)
            .map_or_else(Vec::new, |r| r.node_order.clone());
        let in_capture = inlined
            || !self.exits.is_direct(exit_id)
            || matches!(
                finish,
                RegionFinish::WrapExit { .. }
                    | RegionFinish::SetElseBodyResults { .. }
                    | RegionFinish::DispatchHostGroup { .. }
            );
        self.stack.push(WorkFrame::LowerRegion(RegionFrame {
            src_region,
            dst_region,
            nodes,
            cursor: 0,
            inlined,
            in_capture,
            exit_id,
            entered: false,
            undo_mark: 0,
            kp_mark: 0,
            init_bindings,
            tail_handled: false,
            produced_exit: None,
            finish,
        }));
    }

    fn drain_stack(&mut self) {
        while let Some(frame) = self.stack.pop() {
            match frame {
                WorkFrame::LowerRegion(rf) => self.step_region(rf),
                WorkFrame::Finish(ff) => self.finish_work_frame(ff),
            }
        }
    }

    fn step_region(&mut self, mut rf: RegionFrame) {
        if !rf.entered {
            rf.entered = true;
            rf.undo_mark = self.undo.len();
            rf.kp_mark = self.pending_kps.len();
            for (old_v, new_v) in std::mem::take(&mut rf.init_bindings) {
                self.bind_val(old_v, new_v);
                if !rf.inlined {
                    self.queue_keypath_if_present(old_v, new_v);
                }
            }
        }
        if rf.cursor >= rf.nodes.len() {
            self.flush_keypaths_since(rf.kp_mark);
            let final_vals = if rf.tail_handled {
                rf.produced_exit.take().unwrap_or_default()
            } else {
                let src = self.src;
                let raw: Vec<ValueId> = src
                    .regions
                    .get(rf.src_region)
                    .map_or(&[][..], |r| r.results.as_slice())
                    .iter()
                    .map(|&v| self.map_val(v))
                    .collect();
                let span = rf
                    .nodes
                    .last()
                    .and_then(|&n| self.src.node_span(n))
                    .unwrap_or_else(Span::synthetic);
                self.emit_exit_for_direct(rf.dst_region, raw, rf.exit_id, span)
            };
            if matches!(rf.finish, RegionFinish::DispatchHostGroup { .. }) {
                self.stack
                    .push(WorkFrame::Finish(FinishFrame::RestoreUndo(rf.undo_mark)));
            } else {
                self.restore_to(rf.undo_mark);
            }
            self.apply_region_finish(rf.finish, final_vals);
            return;
        }

        let nid = rf.nodes[rf.cursor];
        rf.cursor += 1;
        let is_tail = self.planned.flow.hierarchy.tail_node[rid_idx(rf.src_region)] == Some(nid);
        if let Some(node) = self.src_node(nid) {
            let span = self.src.node_span(nid).unwrap_or_else(Span::synthetic);
            self.dispatch_node(rf, nid, node.kind, is_tail, span);
        }
    }

    fn dispatch_node(
        &mut self,
        rf: RegionFrame,
        nid: NodeId,
        kind: NodeKind,
        is_tail: bool,
        span: Span,
    ) {
        match kind {
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } => self.step_lambda(rf, nid, body, param_count, result_count, span),
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } if is_tail => self.step_tail_indirect_apply(rf, nid, span),
            NodeKind::Gamma { branches } => self.step_gamma(rf, nid, branches, is_tail, span),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.step_else_handle(rf, nid, body, arms, default_arm, is_tail, span),
            NodeKind::Theta { body } => self.step_theta(rf, nid, body, span),
            NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
                self.step_parallel_node(rf, nid, kind, span)
            }
            NodeKind::LoadParam { index } => self.step_load_param(rf, nid, index, span),
            NodeKind::Return => self.step_return(rf, nid, span),
            _ => {
                self.emit_simple_node(nid, kind, rf.dst_region, span);
                self.stack.push(WorkFrame::LowerRegion(rf));
            }
        }
    }
}
