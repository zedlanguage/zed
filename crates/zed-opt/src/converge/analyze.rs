//! `O(V + E)` structural, name-agnostic RVSDG pattern analysis unifying
//! unbounded fixpoint walks (`tail_rec`, `loop { until }`, `loop { if ... break }`)
//! and bounded `par.len`-step parent-chain walks (`counted_loop`, `indexed_anc`)
//! into two semantically distinct, sound canonical RVSDG forms.

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_intern::{Interner, SymId};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use super::analyze_indexed::match_bounded_ancestor_indexed;
use super::analyze_loop::{match_bounded_ancestor_loop, match_loop_until_fixpoint};
use super::analyze_loop_break::match_loop_break_fixpoint;
use super::analyze_parent::{
    GUARD_NOT_FOUND, GUARD_OOB, else_handle_guard_mask, verify_parent_lookup_func,
};
use super::analyze_safety::{
    is_already_canonical, region_is_converge_safe_for_kind, verify_match_types,
};
use super::analyze_tail::match_tail_rec_fixpoint;
use super::cert::ConvergeKind;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArgSlot {
    OuterParam(usize),
    CurState,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConvergeTarget {
    /// Unbounded fixpoint (`Theta(cur=v) { next = step(...); cont = next != cur }`).
    Unbounded,
    /// `par.len`-bounded walk (`if 0 < len(par) { Theta(t=0, cur=v) { ... } } else { v }`).
    BoundedLen {
        bound_par_idx: usize,
        len_op: PrimOp,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FixpointMatch {
    pub(crate) fid: FuncId,
    pub(crate) step_callee: FuncId,
    pub(crate) cur_param_idx: usize,
    pub(crate) call_arg_map: Vec<ArgSlot>,
    pub(crate) cur_ty: ZirType,
    pub(crate) kind: ConvergeKind,
    pub(crate) target: ConvergeTarget,
    pub(crate) allowed_map_get: Option<NodeId>,
    pub(crate) matched_theta: Option<NodeId>,
    pub(crate) matched_rec_apply: Option<NodeId>,
}

pub(crate) struct ModuleSummary {
    pub(crate) def_node: Vec<Option<NodeId>>,
    pub(crate) pure_nonrec: Vec<bool>,
    pub(crate) parent_lookup_args: Vec<Option<(usize, usize)>>,
    pub(crate) oob_sym: Option<SymId>,
    pub(crate) not_found_sym: Option<SymId>,
}

impl ModuleSummary {
    pub(crate) fn build(module: &ZirModule, interner: &Interner) -> Self {
        let oob_sym = interner.get("outOfBounds");
        let not_found_sym = interner.get("notFound");
        let mut def_node = vec![None; module.values.len()];
        for (vid, vd) in module.values.iter_enumerated() {
            if let ValueOrigin::NodeOutput { node, .. } = vd.origin {
                def_node[vid.index()] = Some(node);
            }
        }
        let n = module.funcs.len();
        let mut local_ok = vec![true; n];
        let mut gb = DiGraphBuilder::with_nodes(n);
        let mut rstack = Vec::new();
        for (fid, fdef) in module.funcs.iter_enumerated() {
            let fidx = fid.index();
            rstack.clear();
            rstack.push((fdef.body, 0u8));
            while let Some((rid, gmask)) = rstack.pop() {
                for kind in region_nodes(module, rid)
                    .iter()
                    .filter_map(|&nid| node_kind(module, nid))
                {
                    classify_summary_node(
                        module,
                        (fid, fidx, n, gmask, oob_sym, not_found_sym),
                        kind,
                        &mut local_ok,
                        &mut gb,
                        &mut rstack,
                    );
                }
            }
        }
        let graph = gb.build();
        let sccs = tarjan_scc(&graph);
        let mut pure_nonrec = vec![false; n];
        for comp in &sccs.components {
            let is_rec = comp.len() > 1
                || comp
                    .first()
                    .is_some_and(|&u| graph.successors(u).contains(&u));
            if !is_rec {
                let u = comp[0];
                let uidx = u.0 as usize;
                if local_ok[uidx]
                    && graph
                        .successors(u)
                        .iter()
                        .all(|&c| pure_nonrec[c.0 as usize])
                {
                    pure_nonrec[uidx] = true;
                }
            }
        }
        let mut parent_lookup_args = vec![None; n];
        for (fid, _) in module.funcs.iter_enumerated() {
            if pure_nonrec[fid.index()] {
                parent_lookup_args[fid.index()] =
                    verify_parent_lookup_func(module, &def_node, fid, oob_sym, not_found_sym);
            }
        }
        Self {
            def_node,
            pure_nonrec,
            parent_lookup_args,
            oob_sym,
            not_found_sym,
        }
    }

    pub(crate) fn is_pure_nonrec(&self, fid: FuncId) -> bool {
        self.pure_nonrec.get(fid.index()).copied().unwrap_or(false)
    }
}

fn classify_summary_node(
    module: &ZirModule,
    ctx: (FuncId, usize, usize, u8, Option<SymId>, Option<SymId>),
    kind: NodeKind,
    local_ok: &mut [bool],
    gb: &mut DiGraphBuilder,
    rstack: &mut Vec<(RegionId, u8)>,
) {
    let (fid, fidx, n, gmask, oob_sym, not_found_sym) = ctx;
    match kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } if callee.index() < n => gb.add_edge(DsNodeId(fid.0), DsNodeId(callee.0)),
        NodeKind::Gamma { branches } => {
            for &br in gamma_brs(module, branches) {
                rstack.push((br, gmask));
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let added = else_handle_guard_mask(module, arms, default_arm, oob_sym, not_found_sym);
            rstack.push((body, gmask | added));
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                rstack.push((arm.handler, gmask));
            }
            if let Some(dr) = default_arm {
                rstack.push((dr, gmask));
            }
        }
        NodeKind::Return | NodeKind::LoadParam { .. } => {}
        NodeKind::Const(cid)
            if matches!(
                module.const_val(cid),
                Some(ConstVal::Int(_) | ConstVal::Bool(_) | ConstVal::Unit | ConstVal::Str(_))
            ) => {}
        NodeKind::Prim(op) if is_pure_total_prim(op, gmask) => {}
        _ => local_ok[fidx] = false,
    }
}

fn is_pure_total_prim(op: PrimOp, gmask: u8) -> bool {
    match op {
        PrimOp::Eq
        | PrimOp::Ne
        | PrimOp::Lt
        | PrimOp::Le
        | PrimOp::Gt
        | PrimOp::Ge
        | PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Not
        | PrimOp::And
        | PrimOp::Or
        | PrimOp::ArrayLen
        | PrimOp::MapLen => true,
        PrimOp::ArrayGet => (gmask & GUARD_OOB) != 0,
        PrimOp::MapGet => (gmask & GUARD_NOT_FOUND) != 0,
        _ => false,
    }
}

pub(crate) fn find_convergence_matches(
    module: &ZirModule,
    interner: &Interner,
) -> Vec<FixpointMatch> {
    let summary = ModuleSummary::build(module, interner);
    let mut matches = Vec::new();
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(fid) || is_already_canonical(module, &summary, fdef.body) {
            continue;
        }
        if let Some(m) = match_tail_rec_fixpoint(module, &summary, fid, fdef.body)
            .or_else(|| match_loop_until_fixpoint(module, &summary, fid, fdef.body))
            .or_else(|| match_loop_break_fixpoint(module, &summary, fid, fdef.body))
            .or_else(|| match_bounded_ancestor_loop(module, &summary, fid, fdef.body))
            .or_else(|| match_bounded_ancestor_indexed(module, &summary, fid, fdef.body))
            && verify_match_types(module, fdef.body, &m)
            && region_is_converge_safe_for_kind(module, &summary, fdef.body, &m)
        {
            matches.push(m);
        }
    }
    matches
}

pub(crate) fn def_of(def_node: &[Option<NodeId>], vid: ValueId) -> Option<NodeId> {
    def_node.get(vid.index()).copied().flatten()
}

pub(crate) fn region_nodes(module: &ZirModule, rid: RegionId) -> &[NodeId] {
    module.regions.get(rid).map_or(&[][..], |r| &r.nodes)
}

pub(crate) fn single_result(module: &ZirModule, rid: RegionId) -> Option<ValueId> {
    module
        .regions
        .get(rid)
        .filter(|r| r.results.len() == 1)
        .map(|r| r.results[0])
}

pub(crate) fn node_kind(module: &ZirModule, nid: NodeId) -> Option<NodeKind> {
    module.nodes.get(nid).map(|n| n.kind)
}

pub(crate) fn node_ins(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_inputs(nid).unwrap_or(&[])
}

pub(crate) fn node_outs(module: &ZirModule, nid: NodeId) -> &[ValueId] {
    module.node_outputs(nid).unwrap_or(&[])
}

pub(crate) fn gamma_brs(module: &ZirModule, branches: zed_zir::IdSpan) -> &[RegionId] {
    module.gamma_branches(branches).unwrap_or(&[])
}

pub(crate) fn map_call_args_to_slots(
    args: &[ValueId],
    fn_params: &[ValueId],
    cur_val: ValueId,
) -> Option<Vec<ArgSlot>> {
    let mut saw_cur = false;
    let mut out = Vec::with_capacity(args.len());
    for &arg in args {
        if arg == cur_val {
            saw_cur = true;
            out.push(ArgSlot::CurState);
        } else {
            let idx = fn_params.iter().position(|&p| p == arg)?;
            out.push(ArgSlot::OuterParam(idx));
        }
    }
    saw_cur.then_some(out)
}

pub(crate) fn match_container_len(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    val: ValueId,
) -> Option<(ValueId, PrimOp)> {
    let v = peel_load_param(module, def_node, val);
    def_of(def_node, v).and_then(|nid| {
        let ins = node_ins(module, nid);
        match node_kind(module, nid) {
            Some(NodeKind::Prim(op @ (PrimOp::ArrayLen | PrimOp::MapLen))) if ins.len() == 1 => {
                Some((peel_load_param(module, def_node, ins[0]), op))
            }
            _ => None,
        }
    })
}

pub(crate) fn match_int_const(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    val: ValueId,
) -> Option<i64> {
    def_of(def_node, val).and_then(|nid| match node_kind(module, nid) {
        Some(NodeKind::Const(cid)) => match module.const_val(cid) {
            Some(ConstVal::Int(n)) => n.to_i64(),
            _ => None,
        },
        _ => None,
    })
}

pub(crate) fn match_bool_const(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    val: ValueId,
) -> Option<bool> {
    def_of(def_node, val).and_then(|nid| match node_kind(module, nid) {
        Some(NodeKind::Const(cid)) => match module.const_val(cid) {
            Some(ConstVal::Bool(b)) => Some(*b),
            _ => None,
        },
        _ => None,
    })
}

pub(crate) fn peel_load_param(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    vid: ValueId,
) -> ValueId {
    def_of(def_node, vid)
        .and_then(|nid| module.nodes.get(nid))
        .and_then(|node| match node.kind {
            NodeKind::LoadParam { index } => module
                .regions
                .get(node.region)
                .and_then(|r| r.params.get(index as usize))
                .copied(),
            _ => None,
        })
        .unwrap_or(vid)
}

pub(crate) fn resolve_in_region(
    module: &ZirModule,
    def_node: &[Option<NodeId>],
    rid: RegionId,
    vid: ValueId,
    fwd: &[ValueId],
) -> ValueId {
    let v = peel_load_param(module, def_node, vid);
    if let Some(vd) = module.values.get(v)
        && let ValueOrigin::RegionParam { region, index } = vd.origin
        && region == rid
        && let Some(&mapped) = fwd.get(index as usize)
    {
        return peel_load_param(module, def_node, mapped);
    }
    v
}

pub(crate) fn push_all_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches } => out.extend_from_slice(gamma_brs(module, branches)),
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            out.extend(default_arm);
        }
        _ => {}
    }
}
