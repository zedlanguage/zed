//! Strictly iterative `O(V + E)` pure dead-leaf-node compaction for post-`mix`
//! residual [`ZirModule`]s (`R7-01/mix-eval`).
//!
//! Eliminates unreachable pure leaf nodes while preserving IDs, regions, effects, and traps.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, ElseArm, ModuleBuilder, NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirError,
    ZirModule, emit_test_interval_set,
};

use crate::interval_set_pe::IntervalSetRewrite;
use crate::mix::dce_live::compute_live_nodes;
use crate::mix::dce_par::ParDcePayload;
use crate::residual_topo::{ModuleTopoDeps, param_specs_for, topo_order_region_nodes_with_deps};

/// Compacts unreachable pure leaf nodes out of `module` in `O(V + E)` time.
///
/// Skips rebuild when all nodes are live or side metadata/plans require stable IDs.
pub(crate) fn compact_dead_pure_nodes(module: ZirModule) -> Result<ZirModule, ZirError> {
    if !module.keypaths.is_empty()
        || !module.remaps.is_empty()
        || !module.ddg_ranks.is_empty()
        || !module.linalg_tags.is_empty()
        || !module.ad_sites.is_empty()
        || !module.cpu_tiers.is_empty()
        || !module.tier_variants.is_empty()
        || module.has_attached_plans()
    {
        return Ok(module);
    }
    let live = compute_live_nodes(&module);
    if live.iter().all(|&b| b) {
        return Ok(module);
    }
    rebuild_live_module(&module, &live)
}

enum CompactWork {
    Region(RegionId, RegionId, Vec<NodeId>, usize),
    FinishStructured {
        dst_region: RegionId,
        kind: StructuredPayload,
        old_outs: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
        span: Span,
    },
}

enum StructuredPayload {
    Gamma {
        cond: ValueId,
        fwd: Vec<ValueId>,
        branches: Vec<RegionId>,
    },
    Theta {
        body: RegionId,
        init: Vec<ValueId>,
    },
    Lambda {
        body: RegionId,
        param_count: u32,
        result_count: u32,
        captures: Vec<ValueId>,
    },
    ElseHandle {
        body: RegionId,
        arms: Vec<ElseArm>,
        default_arm: Option<RegionId>,
        fwd: Vec<ValueId>,
    },
    ParOrDag(ParDcePayload),
}

pub(super) struct Compactor<'a> {
    pub(super) src: &'a ZirModule,
    live: &'a [bool],
    rewrites: &'a FastHashMap<NodeId, IntervalSetRewrite>,
    pub(super) builder: ModuleBuilder,
    topo_deps: ModuleTopoDeps,
    val_map: Vec<Option<ValueId>>,
    stack: Vec<CompactWork>,
    first_err: Option<ZirError>,
}

fn rebuild_live_module(src: &ZirModule, live: &[bool]) -> Result<ZirModule, ZirError> {
    rebuild_live_module_with_rewrites(src, live, &FastHashMap::default())
}

pub(crate) fn rebuild_live_module_with_rewrites(
    src: &ZirModule,
    live: &[bool],
    rewrites: &FastHashMap<NodeId, IntervalSetRewrite>,
) -> Result<ZirModule, ZirError> {
    let mut c = Compactor {
        src,
        live,
        rewrites,
        builder: ModuleBuilder::new(),
        topo_deps: ModuleTopoDeps::build(src),
        val_map: vec![None; src.values.len()],
        stack: Vec::new(),
        first_err: None,
    };
    let mut roots = Vec::with_capacity(src.funcs.len());
    for (_, fdef) in src.funcs.iter_enumerated() {
        let count = src.regions.len();
        let Some(old_reg) = src.regions.get(fdef.body) else {
            return Err(ZirError::RegionOutOfBounds {
                region: fdef.body,
                count,
            });
        };
        let specs = param_specs_for(src, &old_reg.params);
        let res = c
            .builder
            .begin_function(fdef.name, &specs, fdef.exported, fdef.span);
        let (_, new_body, new_params) = c.track(res, (zed_zir::FuncId(0), RegionId(0), Vec::new()));
        c.bind_params(&old_reg.params, &new_params);
        roots.push((fdef.body, new_body));
    }
    if let Some(entry) = src.entry {
        c.builder.set_entry(entry);
    }
    for (old_body, new_body) in roots {
        c.push_region(old_body, new_body);
        c.drain();
    }
    if let Some(err) = c.first_err {
        return Err(err);
    }
    for tag in &src.intrinsics {
        c.builder.record_intrinsic(tag.func, tag.id);
    }
    for &fid in &src.cryptosafe_funcs {
        c.builder.record_cryptosafe(fid);
    }
    for &fid in &src.memoized_funcs {
        c.builder.record_memoized(fid);
    }
    c.builder.copy_ffi_metadata_from(src, Some);
    Ok(c.builder.finish())
}

impl Compactor<'_> {
    pub(super) fn track<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                self.first_err.get_or_insert(e);
                fallback
            }
        }
    }

    fn push_region(&mut self, old_rid: RegionId, new_rid: RegionId) {
        let nodes = topo_order_region_nodes_with_deps(self.src, old_rid, &self.topo_deps);
        self.stack
            .push(CompactWork::Region(old_rid, new_rid, nodes, 0));
    }

    fn bind_params(&mut self, old_params: &[ValueId], new_params: &[ValueId]) {
        for (&o, &n) in old_params.iter().zip(new_params.iter()) {
            self.val_map[o.index()] = Some(n);
        }
    }

    fn map_vals(&mut self, old_vals: &[ValueId]) -> Vec<ValueId> {
        let mut out = Vec::with_capacity(old_vals.len());
        let count = self.src.values.len();
        for &v in old_vals {
            if let Some(m) = self.val_map.get(v.index()).copied().flatten() {
                out.push(m);
            } else {
                self.first_err
                    .get_or_insert(ZirError::ValueOutOfBounds { value: v, count });
                out.push(ValueId(0));
            }
        }
        out
    }

    fn create_child_region(&mut self, kind: RegionKind, old_rid: RegionId) -> RegionId {
        let params = self
            .src
            .regions
            .get(old_rid)
            .map(|r| r.params.as_slice())
            .unwrap_or(&[]);
        let specs = param_specs_for(self.src, params);
        let res = self.builder.create_region(kind, &specs);
        let (new_rid, new_params) = self.track(res, (RegionId(0), Vec::new()));
        self.bind_params(params, &new_params);
        new_rid
    }

    fn drain(&mut self) {
        while let Some(item) = self.stack.pop() {
            match item {
                CompactWork::Region(old_rid, new_rid, nodes, mut cursor) => {
                    while cursor < nodes.len() && !self.live[nodes[cursor].index()] {
                        cursor += 1;
                    }
                    if cursor < nodes.len() {
                        let nid = nodes[cursor];
                        self.stack
                            .push(CompactWork::Region(old_rid, new_rid, nodes, cursor + 1));
                        self.emit_live_node(new_rid, nid);
                    } else if let Some(old_reg) = self.src.regions.get(old_rid) {
                        let mapped = self.map_vals(&old_reg.results);
                        let res = self.builder.set_region_results(new_rid, &mapped);
                        self.track(res, ());
                    }
                }
                CompactWork::FinishStructured {
                    dst_region,
                    kind,
                    old_outs,
                    out_facts,
                    span,
                } => self.finish_structured(dst_region, kind, &old_outs, &out_facts, span),
            }
        }
    }

    fn emit_live_node(&mut self, dst: RegionId, nid: NodeId) {
        let Some(&node) = self.src.nodes.get(nid) else {
            return;
        };
        let span = self.src.node_span(nid).unwrap_or_else(Span::synthetic);
        let old_ins = self.src.node_inputs(nid).unwrap_or(&[]);
        let old_outs = self.src.node_outputs(nid).unwrap_or(&[]);
        if let Some(rw) = self.rewrites.get(&nid) {
            let nv = match rw {
                IntervalSetRewrite::Test { spec, scrut } => {
                    let mapped_scrut = self.val_map[scrut.index()].unwrap_or(ValueId(0));
                    let res =
                        emit_test_interval_set(&mut self.builder, dst, mapped_scrut, spec, span);
                    self.track(res, (NodeId(0), ValueId(0))).1
                }
                IntervalSetRewrite::Const(cv, fact) => {
                    let res = self
                        .builder
                        .emit_const(dst, cv.clone(), fact.as_ref().clone(), span);
                    self.track(res, (NodeId(0), ValueId(0))).1
                }
            };
            self.val_map[old_outs[0].index()] = Some(nv);
            return;
        }
        let out_facts: Vec<EdgeFact> = old_outs
            .iter()
            .map(|&v| self.src.edge_fact(v).cloned().unwrap_or_default())
            .collect();
        let ins = self.map_vals(old_ins);

        match node.kind {
            NodeKind::Const(cid) => {
                if let Some(cv) = self.src.const_val(cid).cloned() {
                    let res = self.builder.emit_const(dst, cv, out_facts[0].clone(), span);
                    let (_, nv) = self.track(res, (NodeId(0), ValueId(0)));
                    self.val_map[old_outs[0].index()] = Some(nv);
                }
            }
            NodeKind::LoadParam { index } => {
                let res = self
                    .builder
                    .emit_load_param(dst, index, out_facts[0].clone(), span);
                let (_, nv) = self.track(res, (NodeId(0), ValueId(0)));
                self.val_map[old_outs[0].index()] = Some(nv);
            }
            NodeKind::Prim(op) => {
                let res = self
                    .builder
                    .emit_prim(dst, op, &ins, out_facts[0].clone(), span);
                let (_, nv) = self.track(res, (NodeId(0), ValueId(0)));
                self.val_map[old_outs[0].index()] = Some(nv);
            }
            NodeKind::Apply { target } => {
                let res = self.builder.emit_apply(dst, target, &ins, &out_facts, span);
                let (_, outs) = self.track(res, (NodeId(0), Vec::new()));
                self.bind_params(old_outs, &outs);
            }
            NodeKind::PortCall { port, op } => {
                let res = self
                    .builder
                    .emit_port_call(dst, port, op, &ins, &out_facts, span);
                let (_, outs) = self.track(res, (NodeId(0), Vec::new()));
                self.bind_params(old_outs, &outs);
            }
            NodeKind::Return => {
                let res = self.builder.emit_return(dst, &ins, span);
                let _ = self.track(res, NodeId(0));
            }
            _ => self.enter_structured(dst, nid, node.kind, ins, old_outs, out_facts, span),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "queues structured RVSDG node child regions and finish frame"
    )]
    fn enter_structured(
        &mut self,
        dst: RegionId,
        orig_nid: NodeId,
        kind: NodeKind,
        ins: Vec<ValueId>,
        old_outs: &[ValueId],
        out_facts: Vec<EdgeFact>,
        span: Span,
    ) {
        let mut children: Vec<(RegionId, RegionId)> = Vec::new();
        let payload = match kind {
            NodeKind::Gamma { branches } => {
                let old_brs = self.src.gamma_branches(branches).unwrap_or(&[]);
                let new_brs =
                    self.map_branch_regions(RegionKind::GammaBranch, old_brs, &mut children);
                StructuredPayload::Gamma {
                    cond: ins[0],
                    fwd: ins[1..].to_vec(),
                    branches: new_brs,
                }
            }
            NodeKind::Theta { body } => {
                let nb = self.create_child_region(RegionKind::ThetaBody, body);
                children.push((body, nb));
                StructuredPayload::Theta {
                    body: nb,
                    init: ins,
                }
            }
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } => {
                let nb = self.create_child_region(RegionKind::Lambda, body);
                children.push((body, nb));
                StructuredPayload::Lambda {
                    body: nb,
                    param_count,
                    result_count,
                    captures: ins,
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.build_else_payload(body, arms, default_arm, ins, &mut children),
            NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
                let Some(p) = self.build_par_or_dag_payload(orig_nid, kind, ins, &mut children)
                else {
                    return;
                };
                StructuredPayload::ParOrDag(p)
            }
            _ => return,
        };
        self.stack.push(CompactWork::FinishStructured {
            dst_region: dst,
            kind: payload,
            old_outs: old_outs.to_vec(),
            out_facts,
            span,
        });
        for (old_r, new_r) in children.into_iter().rev() {
            self.push_region(old_r, new_r);
        }
    }

    pub(super) fn map_branch_regions(
        &mut self,
        kind: RegionKind,
        old_brs: &[RegionId],
        children: &mut Vec<(RegionId, RegionId)>,
    ) -> Vec<RegionId> {
        let mut new_brs = Vec::with_capacity(old_brs.len());
        for &obr in old_brs {
            let nbr = self.create_child_region(kind, obr);
            new_brs.push(nbr);
            children.push((obr, nbr));
        }
        new_brs
    }

    fn build_else_payload(
        &mut self,
        body: RegionId,
        arms: zed_zir::IdSpan,
        default_arm: Option<RegionId>,
        ins: Vec<ValueId>,
        children: &mut Vec<(RegionId, RegionId)>,
    ) -> StructuredPayload {
        let nb = self.create_child_region(RegionKind::ElseBody, body);
        children.push((body, nb));
        let old_arms = self.src.else_arms(arms).unwrap_or(&[]);
        let mut new_arms = Vec::with_capacity(old_arms.len());
        for arm in old_arms {
            let nh = self.create_child_region(RegionKind::ElseHandler, arm.handler);
            new_arms.push(ElseArm {
                atom: arm.atom,
                handler: nh,
            });
            children.push((arm.handler, nh));
        }
        let nd = default_arm.map(|d| {
            let nd = self.create_child_region(RegionKind::ElseHandler, d);
            children.push((d, nd));
            nd
        });
        StructuredPayload::ElseHandle {
            body: nb,
            arms: new_arms,
            default_arm: nd,
            fwd: ins,
        }
    }

    fn finish_structured(
        &mut self,
        dst: RegionId,
        kind: StructuredPayload,
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let outs = match kind {
            StructuredPayload::Gamma {
                cond,
                fwd,
                branches,
            } => {
                let res = self
                    .builder
                    .emit_gamma(dst, cond, &fwd, &branches, out_facts, span);
                self.track(res, (NodeId(0), Vec::new())).1
            }
            StructuredPayload::Theta { body, init } => {
                let res = self.builder.emit_theta(dst, body, &init, out_facts, span);
                self.track(res, (NodeId(0), Vec::new())).1
            }
            StructuredPayload::Lambda {
                body,
                param_count,
                result_count,
                captures,
            } => {
                let res = self.builder.emit_lambda(
                    dst,
                    body,
                    param_count,
                    result_count,
                    &captures,
                    out_facts[0].clone(),
                    span,
                );
                vec![self.track(res, (NodeId(0), ValueId(0))).1]
            }
            StructuredPayload::ElseHandle {
                body,
                arms,
                default_arm,
                fwd,
            } => {
                let res = self.builder.emit_else_handle(
                    dst,
                    body,
                    &arms,
                    default_arm,
                    &fwd,
                    out_facts,
                    span,
                );
                self.track(res, (NodeId(0), Vec::new())).1
            }
            StructuredPayload::ParOrDag(payload) => {
                self.finish_par_payload(dst, payload, out_facts, span)
            }
        };
        self.bind_params(old_outs, &outs);
    }
}
