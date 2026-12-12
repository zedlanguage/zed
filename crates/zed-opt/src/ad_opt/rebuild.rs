//! Strictly iterative `ModuleBuilder` reconstruction for AD ZIR modules,
//! applying region-local value aliases and dead-node filters while preserving
//! all top-level [`zed_zir::FuncId`] indices 1-to-1.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, NodeKind, ParamSpec,
    PortOp, PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirModule,
};

pub(super) struct CopyJob {
    orig_rid: RegionId,
    dst_rid: RegionId,
    dst_params: Vec<ValueId>,
}

/// Latching wrapper over [`ModuleBuilder`] that records the first [`ZirError`]
/// once and surfaces it cleanly from [`Self::finish`].
pub(crate) struct AdBuilder {
    pub(super) inner: ModuleBuilder,
    err: Option<ZirError>,
}

impl AdBuilder {
    pub(crate) fn new() -> Self {
        Self {
            inner: ModuleBuilder::new(),
            err: None,
        }
    }

    pub(super) fn latch<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.err.is_none() {
                    self.err = Some(e);
                }
                fallback
            }
        }
    }

    pub(crate) fn begin_function(
        &mut self,
        name: SymId,
        params: &[ParamSpec],
        exported: bool,
        span: Span,
    ) -> (FuncId, RegionId, Vec<ValueId>) {
        let res = self.inner.begin_function(name, params, exported, span);
        self.latch(res, (FuncId(0), RegionId(0), Vec::new()))
    }

    pub(crate) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.inner.create_region(kind, params);
        self.latch(res, (RegionId(0), Vec::new()))
    }

    pub(crate) fn set_entry(&mut self, func: FuncId) {
        self.inner.set_entry(func);
    }

    pub(crate) fn set_region_results(&mut self, region: RegionId, results: &[ValueId]) {
        let res = self.inner.set_region_results(region, results);
        self.latch(res, ());
    }

    pub(crate) fn emit_const(
        &mut self,
        r: RegionId,
        v: ConstVal,
        f: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self.inner.emit_const(r, v, f, sp).map(|(_, out)| out);
        self.latch(res, ValueId(0))
    }

    pub(crate) fn emit_prim(
        &mut self,
        r: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        f: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self.inner.emit_prim(r, op, ins, f, sp).map(|(_, out)| out);
        self.latch(res, ValueId(0))
    }

    pub(crate) fn emit_load_param(
        &mut self,
        r: RegionId,
        idx: u32,
        f: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self.inner.emit_load_param(r, idx, f, sp).map(|(_, v)| v);
        self.latch(res, ValueId(0))
    }

    pub(crate) fn emit_return(&mut self, r: RegionId, vals: &[ValueId], sp: Span) {
        let res = self.inner.emit_return(r, vals, sp).map(|_| ());
        self.latch(res, ());
    }

    pub(crate) fn emit_apply(
        &mut self,
        r: RegionId,
        t: ApplyTarget,
        ins: &[ValueId],
        fs: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self.inner.emit_apply(r, t, ins, fs, sp).map(|(_, vs)| vs);
        self.latch(res, Vec::new())
    }

    pub(crate) fn emit_port_call(
        &mut self,
        r: RegionId,
        p: SymId,
        op: PortOp,
        ins: &[ValueId],
        fs: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self
            .inner
            .emit_port_call(r, p, op, ins, fs, sp)
            .map(|(_, vs)| vs);
        self.latch(res, Vec::new())
    }

    #[expect(clippy::too_many_arguments, reason = "lambda forwarder")]
    pub(crate) fn emit_lambda(
        &mut self,
        r: RegionId,
        body: RegionId,
        pc: u32,
        rc: u32,
        caps: &[ValueId],
        f: EdgeFact,
        sp: Span,
    ) -> ValueId {
        let res = self
            .inner
            .emit_lambda(r, body, pc, rc, caps, f, sp)
            .map(|(_, v)| v);
        self.latch(res, ValueId(0))
    }

    pub(crate) fn emit_gamma(
        &mut self,
        r: RegionId,
        pred: ValueId,
        fwd: &[ValueId],
        brs: &[RegionId],
        fs: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self
            .inner
            .emit_gamma(r, pred, fwd, brs, fs, sp)
            .map(|(_, vs)| vs);
        self.latch(res, Vec::new())
    }

    pub(crate) fn emit_theta(
        &mut self,
        r: RegionId,
        body: RegionId,
        ins: &[ValueId],
        fs: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self
            .inner
            .emit_theta(r, body, ins, fs, sp)
            .map(|(_, vs)| vs);
        self.latch(res, Vec::new())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "forwards ModuleBuilder::emit_else_handle"
    )]
    pub(crate) fn emit_else_handle(
        &mut self,
        r: RegionId,
        body: RegionId,
        arms: &[ElseArm],
        def: Option<RegionId>,
        ins: &[ValueId],
        fs: &[EdgeFact],
        sp: Span,
    ) -> Vec<ValueId> {
        let res = self
            .inner
            .emit_else_handle(r, body, arms, def, ins, fs, sp)
            .map(|(_, vs)| vs);
        self.latch(res, Vec::new())
    }

    pub(crate) fn finish(self) -> Result<ZirModule, ZirError> {
        self.err.map_or_else(|| Ok(self.inner.finish()), Err)
    }
}

struct CopyFilter<'a> {
    aliases: &'a FastHashMap<ValueId, ValueId>,
    dead_nodes: &'a FastHashSet<NodeId>,
    topo_orders: &'a [Vec<NodeId>],
}

/// Copies a validated [`ZirModule`] verbatim into a fresh [`AdBuilder`].
pub(crate) fn copy_module_into_builder(src: &ZirModule) -> AdBuilder {
    let empty_aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let empty_dead: FastHashSet<NodeId> = FastHashSet::default();
    let topo = super::cleanup::compute_region_topo_orders(src);
    rebuild_module_into_builder(src, &empty_aliases, &empty_dead, &topo)
}

/// Rebuilds `src` into a fresh [`AdBuilder`] applying `aliases` and skipping `dead_nodes`.
pub(crate) fn rebuild_module_into_builder(
    src: &ZirModule,
    aliases: &FastHashMap<ValueId, ValueId>,
    dead_nodes: &FastHashSet<NodeId>,
    topo_orders: &[Vec<NodeId>],
) -> AdBuilder {
    let mut b = AdBuilder::new();
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut worklist: Vec<CopyJob> = Vec::with_capacity(src.regions.len());
    for (_, fdef) in src.funcs.iter_enumerated() {
        let specs = region_param_specs(src, fdef.body);
        let (_, dst_body, dst_params) =
            b.begin_function(fdef.name, &specs, fdef.exported, fdef.span);
        worklist.push(CopyJob {
            orig_rid: fdef.body,
            dst_rid: dst_body,
            dst_params,
        });
    }
    if let Some(entry) = src.entry {
        b.set_entry(entry);
    }
    let id_map: Vec<FuncId> = (0..src.funcs.len())
        .map(|i| FuncId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect();
    b.inner.copy_linalg_ad_metadata(src, &id_map);
    b.inner.copy_module_tags(src);
    for tag in &src.intrinsics {
        b.inner.record_intrinsic(tag.func, tag.id);
    }
    let filter = CopyFilter {
        aliases,
        dead_nodes,
        topo_orders,
    };
    while let Some(job) = worklist.pop() {
        copy_region_filtered(src, &mut b, job, &mut val_map, &filter, &mut worklist);
    }
    b
}

/// Follows region-local value aliases to their canonical representative.
pub(crate) fn resolve_alias(aliases: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    while let Some(&next) = aliases.get(&v) {
        v = next;
    }
    v
}

fn copy_region_filtered(
    src: &ZirModule,
    b: &mut AdBuilder,
    job: CopyJob,
    val_map: &mut FastHashMap<ValueId, ValueId>,
    filter: &CopyFilter<'_>,
    worklist: &mut Vec<CopyJob>,
) {
    let orig_reg = &src.regions.as_slice()[job.orig_rid.0 as usize];
    for (&op, &dp) in orig_reg.params.iter().zip(job.dst_params.iter()) {
        val_map.insert(op, dp);
    }
    let nodes = filter
        .topo_orders
        .get(job.orig_rid.0 as usize)
        .map_or(orig_reg.nodes.as_slice(), Vec::as_slice);
    for &nid in nodes {
        if filter.dead_nodes.contains(&nid) {
            continue;
        }
        let kind = src.nodes.as_slice()[nid.0 as usize].kind;
        let span = src.node_span(nid).unwrap_or(Span::synthetic());
        let orig_in = src.node_inputs(nid).unwrap_or(&[]);
        let orig_out = src.node_outputs(nid).unwrap_or(&[]);
        let mapped_in: Vec<ValueId> = orig_in
            .iter()
            .map(|&v| lookup_mapped_val(b, val_map, filter.aliases, v))
            .collect();
        let out_facts: Vec<EdgeFact> = orig_out
            .iter()
            .map(|&v| src.edge_fact(v).cloned().unwrap_or_else(EdgeFact::unknown))
            .collect();
        let dst_outs = emit_copied_node(
            src,
            b,
            job.dst_rid,
            (nid, kind),
            &mapped_in,
            &out_facts,
            span,
            worklist,
        );
        for (&ov, &dv) in orig_out.iter().zip(dst_outs.iter()) {
            val_map.insert(ov, dv);
        }
    }
    let dst_res: Vec<ValueId> = orig_reg
        .results
        .iter()
        .map(|&v| lookup_mapped_val(b, val_map, filter.aliases, v))
        .collect();
    b.set_region_results(job.dst_rid, &dst_res);
}

fn lookup_mapped_val(
    b: &mut AdBuilder,
    val_map: &FastHashMap<ValueId, ValueId>,
    aliases: &FastHashMap<ValueId, ValueId>,
    orig: ValueId,
) -> ValueId {
    let key = resolve_alias(aliases, orig);
    val_map.get(&key).copied().unwrap_or_else(|| {
        let err = ZirError::ValueOutOfBounds {
            value: key,
            count: val_map.len(),
        };
        b.latch(Err(err), ValueId(0))
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits one copied ZIR node into rebuilt AdBuilder"
)]
fn emit_copied_node(
    src: &ZirModule,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    (orig_nid, kind): (NodeId, NodeKind),
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    span: Span,
    worklist: &mut Vec<CopyJob>,
) -> Vec<ValueId> {
    let first = out_facts.first().cloned().unwrap_or_else(EdgeFact::unknown);
    match kind {
        NodeKind::Const(cid) => {
            let cv = src.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
            vec![b.emit_const(dst_rid, cv, first, span)]
        }
        NodeKind::Prim(op) => vec![b.emit_prim(dst_rid, op, mapped_in, first, span)],
        NodeKind::LoadParam { index } => vec![b.emit_load_param(dst_rid, index, first, span)],
        NodeKind::Return => {
            b.emit_return(dst_rid, mapped_in, span);
            Vec::new()
        }
        NodeKind::Apply { target } => b.emit_apply(dst_rid, target, mapped_in, out_facts, span),
        NodeKind::PortCall { port, op } => {
            b.emit_port_call(dst_rid, port, op, mapped_in, out_facts, span)
        }
        NodeKind::Lambda { .. }
        | NodeKind::Gamma { .. }
        | NodeKind::Theta { .. }
        | NodeKind::ElseHandle { .. } => emit_copied_compound(
            src, b, dst_rid, kind, mapped_in, out_facts, first, span, worklist,
        ),
        NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            super::rebuild_par::emit_copied_par_or_dag(
                src, b, dst_rid, orig_nid, kind, mapped_in, out_facts, span, worklist,
            )
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "copies compound ZIR region node and schedules child regions"
)]
fn emit_copied_compound(
    src: &ZirModule,
    b: &mut AdBuilder,
    dst_rid: RegionId,
    kind: NodeKind,
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    first: EdgeFact,
    span: Span,
    worklist: &mut Vec<CopyJob>,
) -> Vec<ValueId> {
    match kind {
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let dst_b = alloc_child_region(src, b, body, worklist);
            vec![b.emit_lambda(
                dst_rid,
                dst_b,
                param_count,
                result_count,
                mapped_in,
                first,
                span,
            )]
        }
        NodeKind::Gamma { branches } => {
            let brs = super::rebuild_par::alloc_branch_regions(
                src,
                b,
                src.gamma_branches(branches),
                worklist,
            );
            b.emit_gamma(
                dst_rid,
                mapped_in[0],
                &mapped_in[1..],
                &brs,
                out_facts,
                span,
            )
        }
        NodeKind::Theta { body } => {
            let dst_b = alloc_child_region(src, b, body, worklist);
            b.emit_theta(dst_rid, dst_b, mapped_in, out_facts, span)
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let dst_body = alloc_child_region(src, b, body, worklist);
            let dst_arms: Vec<ElseArm> = src
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|arm| ElseArm {
                    atom: arm.atom,
                    handler: alloc_child_region(src, b, arm.handler, worklist),
                })
                .collect();
            let dst_def = default_arm.map(|d| alloc_child_region(src, b, d, worklist));
            b.emit_else_handle(
                dst_rid, dst_body, &dst_arms, dst_def, mapped_in, out_facts, span,
            )
        }
        _ => Vec::new(),
    }
}

pub(super) fn alloc_child_region(
    src: &ZirModule,
    b: &mut AdBuilder,
    orig_rid: RegionId,
    worklist: &mut Vec<CopyJob>,
) -> RegionId {
    let kind = src.regions.as_slice()[orig_rid.0 as usize].kind;
    let specs = region_param_specs(src, orig_rid);
    let (dst_rid, dst_params) = b.create_region(kind, &specs);
    worklist.push(CopyJob {
        orig_rid,
        dst_rid,
        dst_params,
    });
    dst_rid
}

pub(crate) fn region_param_specs(src: &ZirModule, rid: RegionId) -> Vec<ParamSpec> {
    src.regions.as_slice()[rid.0 as usize]
        .params
        .iter()
        .map(|&pv| ParamSpec {
            name: src.values.get(pv).and_then(|d| d.name),
            fact: src.edge_fact(pv).cloned().unwrap_or_else(EdgeFact::unknown),
        })
        .collect()
}
