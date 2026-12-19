//! Independent Layer-0/1 RVSDG region-tree and undirected value-flow graph builder
//! backing [`crate::memory_plan_arena_check`].

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};
use zed_zir::memory_plan::classify::prim_links_slot0_only;
use zed_zir::{
    ModuleRcPlan, NodeKind, PrimOp, RcOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule,
    is_arena_fresh_alloc, prim_links_heap_values,
};

#[derive(Clone, Copy)]
struct CheckFrame {
    rid: RegionId,
    exiting: bool,
    depth: u32,
    crypto: bool,
    par: bool,
    theta: Option<RegionId>,
}

pub(crate) struct VerifyRegionIndex {
    pub(crate) depth: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    pub(crate) in_crypto: Vec<bool>,
    pub(crate) in_par: Vec<bool>,
    pub(crate) nearest_theta: Vec<Option<RegionId>>,
}

impl VerifyRegionIndex {
    pub(crate) fn build(module: &ZirModule) -> Self {
        let nr = module.regions.len();
        let mut crypto_funcs = BitSet::with_capacity(module.funcs.len());
        for &fid in &module.cryptosafe_funcs {
            if fid.index() < module.funcs.len() {
                crypto_funcs.insert(fid.index());
            }
        }
        let mut idx = Self {
            depth: vec![0; nr],
            tin: vec![0; nr],
            tout: vec![0; nr],
            in_crypto: vec![false; nr],
            in_par: vec![false; nr],
            nearest_theta: vec![None; nr],
        };
        let mut timer = 0u32;
        let mut stack: Vec<CheckFrame> = module
            .funcs
            .iter_enumerated()
            .map(|(fid, fdef)| CheckFrame {
                rid: fdef.body,
                exiting: false,
                depth: 0,
                crypto: crypto_funcs.contains(fid.index()),
                par: false,
                theta: None,
            })
            .collect();
        while let Some(f) = stack.pop() {
            let ri = f.rid.index();
            let Some(reg) = module.regions.get(f.rid) else {
                continue;
            };
            if f.exiting {
                idx.tout[ri] = timer;
                continue;
            }
            timer = timer.saturating_add(1);
            idx.tin[ri] = timer;
            idx.depth[ri] = f.depth;
            let par = f.par
                || matches!(
                    reg.kind,
                    RegionKind::ParBoolBranch | RegionKind::ParForkBranch | RegionKind::DagChunk
                );
            let theta = if reg.kind == RegionKind::ThetaBody {
                Some(f.rid)
            } else {
                f.theta
            };
            idx.in_crypto[ri] = f.crypto;
            idx.in_par[ri] = par;
            idx.nearest_theta[ri] = theta;
            stack.push(CheckFrame {
                exiting: true,
                par,
                theta,
                ..f
            });
            push_children(
                module,
                reg,
                CheckFrame {
                    depth: f.depth + 1,
                    par,
                    theta,
                    ..f
                },
                &mut stack,
            );
        }
        idx
    }

    #[inline]
    pub(crate) fn is_ancestor(&self, anc: RegionId, desc: RegionId) -> bool {
        let (ai, di) = (anc.index(), desc.index());
        ai < self.tin.len()
            && di < self.tin.len()
            && self.tin[ai] > 0
            && self.tin[ai] <= self.tin[di]
            && self.tout[di] <= self.tout[ai]
    }
}

fn push_children(
    module: &ZirModule,
    reg: &zed_zir::Region,
    base: CheckFrame,
    stack: &mut Vec<CheckFrame>,
) {
    for &nid in reg.nodes.iter().rev() {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        match node.kind {
            NodeKind::Lambda { body, .. } => stack.push(CheckFrame { rid: body, ..base }),
            NodeKind::Gamma { branches } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                    stack.push(CheckFrame { rid: br, ..base });
                }
            }
            NodeKind::Theta { body } => stack.push(CheckFrame { rid: body, ..base }),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if let Some(dr) = default_arm {
                    stack.push(CheckFrame { rid: dr, ..base });
                }
                for arm in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                    stack.push(CheckFrame {
                        rid: arm.handler,
                        ..base
                    });
                }
                stack.push(CheckFrame { rid: body, ..base });
            }
            NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                    stack.push(CheckFrame {
                        rid: br,
                        par: true,
                        ..base
                    });
                }
            }
            _ => {}
        }
    }
}

pub(crate) struct VerifyFlowGraph {
    pub(crate) adj: Vec<Vec<usize>>,
    pub(crate) hard_escape: Vec<bool>,
    pub(crate) val_res_regions: Vec<Vec<RegionId>>,
    pub(crate) val_use_regions: Vec<Vec<RegionId>>,
}

impl VerifyFlowGraph {
    pub(crate) fn build(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        ridx: &VerifyRegionIndex,
        is_rc: &[bool],
    ) -> Self {
        let nv = module.values.len();
        let mut g = Self {
            adj: vec![Vec::new(); nv],
            hard_escape: vec![false; nv],
            val_res_regions: vec![Vec::new(); nv],
            val_use_regions: vec![Vec::new(); nv],
        };

        mark_non_fresh_origins(module, ridx, is_rc, &mut g.hard_escape);
        for (rid, reg) in module.regions.iter_enumerated() {
            let ri = rid.index();
            let blocked = ri >= ridx.in_crypto.len() || ridx.in_crypto[ri] || ridx.in_par[ri];
            for &rv in &reg.results {
                if is_rc[rv.index()] {
                    g.val_res_regions[rv.index()].push(rid);
                    if reg.kind == RegionKind::Function {
                        g.hard_escape[rv.index()] = true;
                    }
                }
            }
            if let Some(rplan) = rc_plan.region(rid) {
                g.add_rc_op_edges(module, &rplan.entry_ops, is_rc);
                g.add_rc_op_edges(module, &rplan.exit_ops, is_rc);
            }
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                let outs = module.node_outputs(nid).unwrap_or(&[]);
                for &iv in ins {
                    if is_rc[iv.index()] {
                        g.val_use_regions[iv.index()].push(rid);
                        if blocked {
                            g.hard_escape[iv.index()] = true;
                        }
                    }
                }
                g.add_node_adj(module, rid, node.kind, ins, outs, is_rc);
                if let Some(nops) = rc_plan.node(nid) {
                    g.add_rc_op_edges(module, &nops.pre, is_rc);
                    g.add_rc_op_edges(module, &nops.post, is_rc);
                }
            }
        }
        g
    }

    fn edge_if_rc(&mut self, is_rc: &[bool], a: ValueId, b: ValueId) {
        if is_rc[a.index()] && is_rc[b.index()] && a != b {
            self.adj[a.index()].push(b.index());
            self.adj[b.index()].push(a.index());
        }
    }

    fn pair_edges(&mut self, is_rc: &[bool], a: &[ValueId], b: &[ValueId]) {
        for (&va, &vb) in a.iter().zip(b.iter()) {
            self.edge_if_rc(is_rc, va, vb);
        }
    }

    fn add_rc_op_edges(&mut self, module: &ZirModule, ops: &[RcOp], is_rc: &[bool]) {
        for &op in ops {
            match op {
                RcOp::TryReuse { from, target_node } => {
                    for &ov in [module.node_outputs(target_node).and_then(|o| o.first())]
                        .into_iter()
                        .flatten()
                    {
                        self.edge_if_rc(is_rc, from, ov);
                    }
                }
                RcOp::DismantleTake { agg, dst, .. } => self.edge_if_rc(is_rc, agg, dst),
                RcOp::Restitute { value, .. }
                    if value.index() < self.hard_escape.len() && is_rc[value.index()] =>
                {
                    self.hard_escape[value.index()] = true;
                }
                _ => {}
            }
        }
    }

    fn add_node_adj(
        &mut self,
        module: &ZirModule,
        rid: RegionId,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
        is_rc: &[bool],
    ) {
        match kind {
            NodeKind::Apply { .. }
            | NodeKind::PortCall { .. }
            | NodeKind::Return
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. } => {
                for &iv in ins {
                    if is_rc[iv.index()] {
                        self.hard_escape[iv.index()] = true;
                    }
                }
            }
            NodeKind::Prim(PrimOp::WriteHoleSlot) => {
                for &cell in [ins.first()].into_iter().flatten() {
                    for &iv in &ins[1..] {
                        self.edge_if_rc(is_rc, cell, iv);
                    }
                }
            }
            NodeKind::Prim(op) if prim_links_heap_values(op) => {
                let srcs = if prim_links_slot0_only(op) {
                    &ins[..ins.len().min(1)]
                } else {
                    ins
                };
                for &ov in outs {
                    for &iv in srcs {
                        self.edge_if_rc(is_rc, iv, ov);
                    }
                }
            }
            NodeKind::LoadParam { index } => {
                if let Some(pv) = module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize))
                    .copied()
                {
                    for &ov in outs {
                        self.edge_if_rc(is_rc, pv, ov);
                    }
                }
            }
            NodeKind::Const(_) | NodeKind::Prim(_) => {}
            _ => self.add_structured_adj(module, kind, ins, outs, is_rc),
        }
    }

    fn add_structured_adj(
        &mut self,
        module: &ZirModule,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
        is_rc: &[bool],
    ) {
        match kind {
            NodeKind::Lambda { body, .. } => {
                if let Some(&lo) = outs.first() {
                    for &iv in ins {
                        self.edge_if_rc(is_rc, iv, lo);
                    }
                    for reg in [module.regions.get(body)].into_iter().flatten() {
                        for &rv in &reg.results {
                            self.edge_if_rc(is_rc, rv, lo);
                        }
                    }
                }
            }
            NodeKind::Gamma { branches } => {
                let fwd = if ins.len() > 1 { &ins[1..] } else { &[] };
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    for reg in [module.regions.get(br)].into_iter().flatten() {
                        self.pair_edges(is_rc, fwd, &reg.params);
                        self.pair_edges(is_rc, &reg.results, outs);
                    }
                }
            }
            NodeKind::Theta { body } => {
                for reg in [module.regions.get(body)].into_iter().flatten() {
                    let tail = if reg.results.len() > 1 {
                        &reg.results[1..]
                    } else {
                        &[]
                    };
                    self.pair_edges(is_rc, ins, &reg.params);
                    self.pair_edges(is_rc, tail, &reg.params);
                    self.pair_edges(is_rc, tail, outs);
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                for reg in [module.regions.get(body)].into_iter().flatten() {
                    self.pair_edges(is_rc, ins, &reg.params);
                    self.pair_edges(is_rc, &reg.results, outs);
                }
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    for hreg in [module.regions.get(arm.handler)].into_iter().flatten() {
                        self.pair_edges(is_rc, &hreg.results, outs);
                    }
                }
                if let Some(dr) = default_arm
                    && let Some(dreg) = module.regions.get(dr)
                {
                    self.pair_edges(is_rc, &dreg.results, outs);
                }
            }
            _ => {}
        }
    }
}

fn mark_non_fresh_origins(
    module: &ZirModule,
    ridx: &VerifyRegionIndex,
    is_rc: &[bool],
    hard_escape: &mut [bool],
) {
    for (vid, vdef) in module.values.iter_enumerated() {
        let idx = vid.index();
        if !is_rc[idx] {
            continue;
        }
        let ri = vdef.region.index();
        if ri >= ridx.in_crypto.len() || ridx.in_crypto[ri] || ridx.in_par[ri] {
            hard_escape[idx] = true;
        } else if !is_arena_fresh_alloc(module, vid) {
            hard_escape[idx] = match vdef.origin {
                ValueOrigin::RegionParam { region, .. } => module
                    .regions
                    .get(region)
                    .is_none_or(|r| r.kind == RegionKind::Function),
                ValueOrigin::NodeOutput { node, .. } => matches!(
                    module.nodes.get(node).map(|n| n.kind),
                    None | Some(
                        NodeKind::Const(_)
                            | NodeKind::Apply { .. }
                            | NodeKind::PortCall { .. }
                            | NodeKind::ParBool { .. }
                            | NodeKind::ParFork { .. }
                            | NodeKind::DagSchedule { .. }
                            | NodeKind::Return
                    )
                ),
            };
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp, RcOp, RegionKind,
        RegionRcPlan, StaticPlacement, ZirType, plan_module_rc, plan_static_memory,
    };

    use crate::memory_plan_arena_check::verify_stack_local_placements;

    fn ok<V, E>(r: Result<V, E>) -> V {
        match r {
            Ok(v) => v,
            Err(_) => unreachable!(),
        }
    }

    #[test]
    fn stack_verifier_rejects_return_dup_unconsumed_and_array_branch_drop() {
        let (sp, mut it, ef) = (Span::synthetic(), Interner::new(), EdgeFact::typed);
        let (int_f, bool_f, bytes_f) = (ef(ZirType::Int), ef(ZirType::Bool), ef(ZirType::Bytes));
        let arr_f = ef(ZirType::Array(Box::new(ZirType::Int)));
        let tup_f = ef(ZirType::Tuple(vec![ZirType::Bytes, ZirType::Bytes]));

        let mut mb = ModuleBuilder::new();
        let (fid, r0, ps) =
            ok(mb.begin_function(it.intern("sv_t"), &[ParamSpec::new(bool_f)], true, sp));
        mb.set_entry(fid);
        let (_, c0) = ok(mb.emit_const(r0, ConstVal::Int(Int::from(0)), int_f.clone(), sp));
        let (_, b_ret) = ok(mb.emit_prim(r0, PrimOp::BytesMake, &[c0], bytes_f.clone(), sp));
        let (_, b_dup) = ok(mb.emit_prim(r0, PrimOp::BytesMake, &[c0], bytes_f, sp));
        let (_, dup_t) = ok(mb.emit_prim(r0, PrimOp::TupleMake, &[b_dup, b_dup], tup_f, sp));
        let (_, arr) = ok(mb.emit_prim(r0, PrimOp::ArrayMake, &[c0], arr_f, sp));
        let (g0, _) = ok(mb.create_region(RegionKind::GammaBranch, &[]));
        let (_, a0) = ok(mb.emit_prim(g0, PrimOp::ArrayLen, &[arr], int_f.clone(), sp));
        ok(mb.set_region_results(g0, &[a0]));
        let (g1, _) = ok(mb.create_region(RegionKind::GammaBranch, &[]));
        ok(mb.set_region_results(g1, &[c0]));
        let _ = ok(mb.emit_gamma(r0, ps[0], &[], &[g0, g1], std::slice::from_ref(&int_f), sp));
        ok(mb.set_region_results(r0, &[b_ret, dup_t]));

        let m = mb.finish();
        let rc = ok(plan_module_rc(&m));
        let base = ok(plan_static_memory(&m, &rc));
        let sl = StaticPlacement::StackLocal {
            enclosing_region: r0,
        };
        for v in [b_ret, b_dup] {
            let mut bad = base.clone();
            bad.value_placement.insert(v, sl);
            assert!(verify_stack_local_placements(&m, &rc, &bad).is_err());
        }
        let mut rc_branch = ModuleRcPlan::default();
        rc_branch.regions.insert(
            g0,
            RegionRcPlan {
                region: g0,
                node_order: vec![],
                param_modes: vec![],
                entry_ops: vec![],
                exit_ops: vec![RcOp::Drop(arr)],
            },
        );
        let mut bad_arr = base.clone();
        bad_arr.value_placement.insert(arr, sl);
        assert!(verify_stack_local_placements(&m, &rc_branch, &bad_arr).is_err());
        assert!(verify_stack_local_placements(&m, &ModuleRcPlan::default(), &bad_arr).is_err());
    }
}
