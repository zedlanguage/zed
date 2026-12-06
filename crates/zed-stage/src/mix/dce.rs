//! Strictly iterative `O(V + E)` pure dead-leaf-node compaction for post-`mix`
//! residual [`ZirModule`]s (`R7-01/mix-eval`).
//!
//! Eliminates pure leaf nodes (`Const`, `LoadParam`, non-trapping pure `Prim`s)
//! rendered unreachable after constant folding, algebraic identities, CSE, or
//! branch pruning, while preserving all function IDs, control regions, effects,
//! and potential traps verbatim.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{
    EdgeFact, ElseArm, ModuleBuilder, NodeId, NodeKind, ParBoolOp, RegionId, RegionKind, ValueId,
    ZirError, ZirModule,
};

use crate::mix::dce_live::compute_live_nodes;
use crate::residual_topo::param_specs_for;

/// Compacts unreachable pure leaf nodes out of `module` in `O(V + E)` time.
///
/// Returns `module` unchanged with zero rebuild cost when all nodes are live or
/// when side metadata tables (`keypaths`, `remaps`, `ddg_ranks`, attached plans)
/// require stable pre-compaction `ValueId`/`NodeId` numbering.
pub(crate) fn compact_dead_pure_nodes(module: ZirModule) -> Result<ZirModule, ZirError> {
    if !module.keypaths.is_empty()
        || !module.remaps.is_empty()
        || !module.ddg_ranks.is_empty()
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
    Region {
        old_rid: RegionId,
        new_rid: RegionId,
        cursor: usize,
    },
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
    ParBool {
        op: ParBoolOp,
        full_scan: bool,
        fwd: Vec<ValueId>,
        branches: Vec<RegionId>,
    },
}

struct Compactor<'a> {
    src: &'a ZirModule,
    live: &'a [bool],
    builder: ModuleBuilder,
    val_map: Vec<Option<ValueId>>,
    stack: Vec<CompactWork>,
    first_err: Option<ZirError>,
}

fn rebuild_live_module(src: &ZirModule, live: &[bool]) -> Result<ZirModule, ZirError> {
    let mut c = Compactor {
        src,
        live,
        builder: ModuleBuilder::new(),
        val_map: vec![None; src.values.len()],
        stack: Vec::new(),
        first_err: None,
    };
    let mut roots = Vec::with_capacity(src.funcs.len());
    for (_, fdef) in src.funcs.iter_enumerated() {
        let Some(old_reg) = src.regions.get(fdef.body) else {
            return Err(ZirError::RegionOutOfBounds {
                region: fdef.body,
                count: src.regions.len(),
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
        c.stack.push(CompactWork::Region {
            old_rid: old_body,
            new_rid: new_body,
            cursor: 0,
        });
        c.drain();
    }
    if let Some(err) = c.first_err {
        return Err(err);
    }
    Ok(c.builder.finish())
}

impl Compactor<'_> {
    fn track<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                self.first_err.get_or_insert(e);
                fallback
            }
        }
    }

    fn bind_params(&mut self, old_params: &[ValueId], new_params: &[ValueId]) {
        for (&o, &n) in old_params.iter().zip(new_params.iter()) {
            self.val_map[o.index()] = Some(n);
        }
    }

    fn map_vals(&self, old_vals: &[ValueId]) -> Vec<ValueId> {
        old_vals
            .iter()
            .map(|&v| self.val_map[v.index()].unwrap_or(ValueId(0)))
            .collect()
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
                CompactWork::Region {
                    old_rid,
                    new_rid,
                    mut cursor,
                } => {
                    let Some(old_reg) = self.src.regions.get(old_rid) else {
                        continue;
                    };
                    while cursor < old_reg.nodes.len() && !self.live[old_reg.nodes[cursor].index()]
                    {
                        cursor += 1;
                    }
                    if cursor < old_reg.nodes.len() {
                        let nid = old_reg.nodes[cursor];
                        self.stack.push(CompactWork::Region {
                            old_rid,
                            new_rid,
                            cursor: cursor + 1,
                        });
                        self.emit_live_node(new_rid, nid);
                    } else {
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
            _ => self.enter_structured(dst, node.kind, ins, old_outs, out_facts, span),
        }
    }

    fn enter_structured(
        &mut self,
        dst: RegionId,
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
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => self.build_par_bool_payload(op, full_scan, branches, ins, &mut children),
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
            self.stack.push(CompactWork::Region {
                old_rid: old_r,
                new_rid: new_r,
                cursor: 0,
            });
        }
    }

    fn map_branch_regions(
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

    fn build_par_bool_payload(
        &mut self,
        op: ParBoolOp,
        full_scan: bool,
        branches: zed_zir::IdSpan,
        ins: Vec<ValueId>,
        children: &mut Vec<(RegionId, RegionId)>,
    ) -> StructuredPayload {
        let old_brs = self.src.par_bool_branches(branches).unwrap_or(&[]);
        let new_brs = self.map_branch_regions(RegionKind::ParBoolBranch, old_brs, children);
        StructuredPayload::ParBool {
            op,
            full_scan,
            fwd: ins,
            branches: new_brs,
        }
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
            StructuredPayload::ParBool {
                op,
                full_scan,
                fwd,
                branches,
            } => {
                let res = self.builder.emit_par_bool(
                    dst,
                    op,
                    full_scan,
                    &fwd,
                    &branches,
                    out_facts[0].clone(),
                    span,
                );
                vec![self.track(res, (NodeId(0), ValueId(0))).1]
            }
        };
        self.bind_params(old_outs, &outs);
    }
}
