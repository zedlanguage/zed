//! UMP Algebraic Map/Set Query Fusion & Intermediate Materialization Elision
//! (`map_query_fuse`), strictly iterative `O(|V| + |E|)` and `#![forbid(unsafe_code)]`.
//!
//! Laws: (a) non-escaping `SetUnion`/`SetInter`/`SetDiff` + `SetContains` fusion;
//! (b) exact-SSA-key `MapSet`/`MapRemove` query folding (non-float keys, `#notFound`-safe);
//! (c) `ArrayLen(MapKeys/MapValues(m))` -> `MapLen(m)` with dead-producer elision.
//! `@cryptosafe` and `full_scan` `ParBool` regions are never rewritten.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId,
    ValueOrigin, ZirError, ZirModule, ZirType, validate_module,
};

use crate::wave_o8_util::{
    alloc_value, compute_region_preorder_and_crypto, push_value_pool,
    rewrite_uses_map_in_region_tree,
};

const MAX_REGION_FIXPOINT_PASSES: usize = 4;

/// Summary metrics returned by [`fuse_map_queries`] and [`fuse_map_queries_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapQueryFuseReport {
    /// Law (a): non-escaping `SetUnion`/`SetInter`/`SetDiff` + `SetContains` fusions.
    pub set_algebra_fused: usize,
    /// Law (b): exact-SSA-key `MapSet`/`MapRemove` query folds.
    pub map_update_folded: usize,
    /// Law (c): `ArrayLen(MapKeys/MapValues(m))` -> `MapLen(m)` rewrites.
    pub map_proj_len_fused: usize,
    /// Dead intermediate collection producers neutralized after fusion.
    pub dead_intermediates_eliminated: usize,
    /// Number of `@cryptosafe` or `full_scan` regions skipped.
    pub cryptosafe_skipped: usize,
}

impl MapQueryFuseReport {
    /// Returns `true` iff at least one query fusion or dead-intermediate cleanup ran.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.total_rewrites() > 0 || self.dead_intermediates_eliminated > 0
    }

    /// Total algebraic query rewrites applied across Laws (a), (b), and (c).
    #[must_use]
    pub const fn total_rewrites(self) -> usize {
        self.set_algebra_fused + self.map_update_folded + self.map_proj_len_fused
    }
}

struct UseTracker {
    total: Vec<u32>,
    set_c: Vec<u32>,
}

impl UseTracker {
    fn build(module: &ZirModule, preorder: &[RegionId]) -> Self {
        let n = module.values.len();
        let mut total = vec![0u32; n];
        let mut set_c = vec![0u32; n];
        for &rid in preorder {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &rv in &reg.results {
                if let Some(slot) = total.get_mut(rv.index()) {
                    *slot = slot.saturating_add(1);
                }
            }
            for &nid in &reg.nodes {
                let inputs = module.node_inputs(nid).unwrap_or(&[]);
                for &iv in inputs {
                    if let Some(slot) = total.get_mut(iv.index()) {
                        *slot = slot.saturating_add(1);
                    }
                }
                if module.nodes.get(nid).map(|node| node.kind)
                    == Some(NodeKind::Prim(PrimOp::SetContains))
                    && let &[s, _] = inputs
                    && module.values.get(s).is_some_and(|d| d.region == rid)
                    && let Some(slot) = set_c.get_mut(s.index())
                {
                    *slot = slot.saturating_add(1);
                }
            }
        }
        Self { total, set_c }
    }

    fn ensure_len(&mut self, len: usize) {
        if self.total.len() < len {
            self.total.resize(len, 0);
            self.set_c.resize(len, 0);
        }
    }

    fn inc(&mut self, vid: ValueId, by: u32) {
        self.ensure_len(vid.index() + 1);
        self.total[vid.index()] = self.total[vid.index()].saturating_add(by);
    }
    fn dec(&mut self, vid: ValueId, by: u32) {
        if let Some(s) = self.total.get_mut(vid.index()) {
            *s = s.saturating_sub(by);
        }
    }
    fn inc_contains(&mut self, module: &ZirModule, rid: RegionId, vid: ValueId) {
        if module.values.get(vid).is_some_and(|d| d.region == rid) {
            self.ensure_len(vid.index() + 1);
            let s = &mut self.set_c[vid.index()];
            *s = s.saturating_add(1);
        }
    }
    fn dec_contains(&mut self, vid: ValueId) {
        if let Some(s) = self.set_c.get_mut(vid.index()) {
            *s = s.saturating_sub(1);
        }
    }
    fn is_non_escaping_set(&self, vid: ValueId) -> bool {
        let t = self.total.get(vid.index()).copied().unwrap_or(0);
        t > 0 && t == self.set_c.get(vid.index()).copied().unwrap_or(0)
    }
}

struct RegionFuseState<'a> {
    rid: RegionId,
    uses: &'a mut UseTracker,
    new_nodes: Vec<NodeId>,
    repl: FastHashMap<ValueId, ValueId>,
    candidate_dead: Vec<NodeId>,
    unit_cid: &'a mut Option<ConstId>,
}

/// Validates `module`, runs algebraic Map/Set query fusion and intermediate
/// materialization elision, and re-validates when any rewrite occurred.
///
/// # Errors
/// Returns [`ZirError`] if the input or rewritten module fails structural validation.
pub fn fuse_map_queries(module: &mut ZirModule) -> Result<MapQueryFuseReport, ZirError> {
    validate_module(module)?;
    let report = fuse_map_queries_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs algebraic Map/Set query fusion on an already-validated [`ZirModule`].
pub fn fuse_map_queries_validated(module: &mut ZirModule) -> MapQueryFuseReport {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut uses = UseTracker::build(module, &preorder);
    let mut report = MapQueryFuseReport::default();

    for &rid in preorder.iter().rev() {
        if in_crypto[rid.index()] {
            report.cryptosafe_skipped += 1;
            continue;
        }
        fuse_region(module, rid, &mut uses, &mut report);
    }

    if report.changed() {
        module.ddg_ranks.clear();
    }
    report
}

fn is_pure_val(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| f.purity == Purity::Pure && !matches!(f.ty, ZirType::State(_)))
}

fn same_region_prim_producer(
    module: &ZirModule,
    rid: RegionId,
    vid: ValueId,
) -> Option<(NodeId, PrimOp)> {
    let def = module.values.get(vid)?;
    let ValueOrigin::NodeOutput { node, index: 0 } = def.origin else {
        return None;
    };
    let NodeKind::Prim(op) = module.nodes.get(node)?.kind else {
        return None;
    };
    (def.region == rid && is_pure_val(module, vid)).then_some((node, op))
}

fn is_pure_query_out(module: &ZirModule, nid: NodeId) -> Option<ValueId> {
    let &[out] = module.node_outputs(nid)? else {
        return None;
    };
    is_pure_val(module, out).then_some(out)
}

fn emit_bool_prim(
    module: &mut ZirModule,
    rid: RegionId,
    op: PrimOp,
    inputs: &[ValueId],
    span: Span,
) -> (NodeId, ValueId) {
    let in_span = push_value_pool(module, inputs);
    let nid = module.nodes.push(Node {
        region: rid,
        kind: NodeKind::Prim(op),
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    let origin = ValueOrigin::NodeOutput {
        node: nid,
        index: 0,
    };
    let out = alloc_value(module, rid, origin, EdgeFact::typed(ZirType::Bool));
    let out_span = push_value_pool(module, &[out]);
    if let Some(node) = module.nodes.get_mut(nid) {
        node.outputs = out_span;
    }
    (nid, out)
}

fn neutralize_node_unit(
    module: &mut ZirModule,
    nid: NodeId,
    unit_cid: &mut Option<ConstId>,
    uses: &mut UseTracker,
) {
    let old_inputs: Vec<ValueId> = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    for iv in old_inputs {
        uses.dec(iv, 1);
    }
    let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
    let out = module.node_outputs(nid).and_then(|o| o.first().copied());
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Const(cid);
        node.inputs = IdSpan::EMPTY;
    }
    if let Some(ov) = out
        && let Some(fact) = module.edge_facts.get_mut(ov.index())
    {
        *fact = EdgeFact::typed(ZirType::Unit);
    }
}

fn try_fuse_set_algebra_contains(
    module: &mut ZirModule,
    st: &mut RegionFuseState<'_>,
    nid: NodeId,
    s_vid: ValueId,
    x_vid: ValueId,
) -> bool {
    if is_pure_query_out(module, nid).is_none() || !st.uses.is_non_escaping_set(s_vid) {
        return false;
    }
    let Some((prod_nid, prod_op)) = same_region_prim_producer(module, st.rid, s_vid) else {
        return false;
    };
    if !matches!(
        prod_op,
        PrimOp::SetUnion | PrimOp::SetInter | PrimOp::SetDiff
    ) {
        return false;
    }
    let Some(&[a_vid, b_vid]) = module.node_inputs(prod_nid) else {
        return false;
    };
    let span = module.node_span(nid).unwrap_or_else(Span::synthetic);
    let (ca_nid, ca_out) =
        emit_bool_prim(module, st.rid, PrimOp::SetContains, &[a_vid, x_vid], span);
    let (cb_nid, cb_out) =
        emit_bool_prim(module, st.rid, PrimOp::SetContains, &[b_vid, x_vid], span);
    st.new_nodes.push(ca_nid);
    st.new_nodes.push(cb_nid);

    let (comb_op, rhs_val) = match prod_op {
        PrimOp::SetUnion => (PrimOp::Or, cb_out),
        PrimOp::SetInter => (PrimOp::And, cb_out),
        PrimOp::SetDiff => {
            let (not_nid, not_out) = emit_bool_prim(module, st.rid, PrimOp::Not, &[cb_out], span);
            st.new_nodes.push(not_nid);
            st.uses.inc(cb_out, 1);
            (PrimOp::And, not_out)
        }
        _ => return false,
    };

    let comb_inputs = push_value_pool(module, &[ca_out, rhs_val]);
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Prim(comb_op);
        node.inputs = comb_inputs;
    }
    st.uses.dec(s_vid, 1);
    st.uses.dec_contains(s_vid);
    st.uses.inc(a_vid, 1);
    st.uses.inc_contains(module, st.rid, a_vid);
    st.uses.inc(b_vid, 1);
    st.uses.inc_contains(module, st.rid, b_vid);
    st.uses.inc(x_vid, 1);
    st.uses.inc(ca_out, 1);
    st.uses.inc(rhs_val, 1);
    st.candidate_dead.push(prod_nid);
    true
}

fn try_fuse_map_update_query(
    module: &mut ZirModule,
    st: &mut RegionFuseState<'_>,
    nid: NodeId,
    op: PrimOp,
    m_vid: ValueId,
    k_vid: ValueId,
) -> bool {
    if module
        .edge_fact(k_vid)
        .is_some_and(|f| matches!(f.ty, ZirType::F32 | ZirType::F64))
    {
        return false;
    }
    let Some(out_vid) = is_pure_query_out(module, nid) else {
        return false;
    };
    let Some((prod_nid, prod_op)) = same_region_prim_producer(module, st.rid, m_vid) else {
        return false;
    };
    match (op, prod_op) {
        (PrimOp::MapGet, PrimOp::MapSet) => {
            let Some(&[_m, k1, v_val]) = module.node_inputs(prod_nid) else {
                return false;
            };
            if k1 != k_vid {
                return false;
            }
            let mut target = v_val;
            while let Some(&next) = st.repl.get(&target) {
                target = next;
            }
            let out_uses = st.uses.total.get(out_vid.index()).copied().unwrap_or(0);
            st.uses.inc(target, out_uses);
            st.uses.dec(out_vid, out_uses);
            st.repl.insert(out_vid, target);
            neutralize_node_unit(module, nid, st.unit_cid, st.uses);
            st.candidate_dead.push(prod_nid);
            true
        }
        (PrimOp::MapContains, PrimOp::MapSet | PrimOp::MapRemove) => {
            let key_matches = match (prod_op, module.node_inputs(prod_nid)) {
                (PrimOp::MapSet, Some(&[_, k1, _])) | (PrimOp::MapRemove, Some(&[_, k1])) => {
                    k1 == k_vid
                }
                _ => false,
            };
            if !key_matches {
                return false;
            }
            let cid = module
                .consts
                .push(ConstVal::Bool(prod_op == PrimOp::MapSet));
            if let Some(node) = module.nodes.get_mut(nid) {
                node.kind = NodeKind::Const(cid);
                node.inputs = IdSpan::EMPTY;
            }
            st.uses.dec(m_vid, 1);
            st.uses.dec(k_vid, 1);
            st.candidate_dead.push(prod_nid);
            true
        }
        _ => false,
    }
}

fn try_fuse_map_proj_len(
    module: &mut ZirModule,
    st: &mut RegionFuseState<'_>,
    nid: NodeId,
    arr_vid: ValueId,
) -> bool {
    if is_pure_query_out(module, nid).is_none() {
        return false;
    }
    let Some((prod_nid, prod_op)) = same_region_prim_producer(module, st.rid, arr_vid) else {
        return false;
    };
    if !matches!(prod_op, PrimOp::MapKeys | PrimOp::MapValues) {
        return false;
    }
    let Some(&[m_vid]) = module.node_inputs(prod_nid) else {
        return false;
    };
    let in_span = push_value_pool(module, &[m_vid]);
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Prim(PrimOp::MapLen);
        node.inputs = in_span;
    }
    st.uses.dec(arr_vid, 1);
    st.uses.inc(m_vid, 1);
    st.candidate_dead.push(prod_nid);
    true
}

fn eliminate_dead_candidates(
    module: &mut ZirModule,
    candidates: &[NodeId],
    unit_cid: &mut Option<ConstId>,
    uses: &mut UseTracker,
    report: &mut MapQueryFuseReport,
) {
    for &prod_nid in candidates {
        if matches!(
            module.nodes.get(prod_nid).map(|n| n.kind),
            Some(NodeKind::Const(_))
        ) {
            continue;
        }
        let dead = module
            .node_outputs(prod_nid)
            .and_then(|o| o.first().copied())
            .is_some_and(|v| uses.total.get(v.index()).copied().unwrap_or(1) == 0);
        if dead {
            neutralize_node_unit(module, prod_nid, unit_cid, uses);
            report.dead_intermediates_eliminated += 1;
        }
    }
}

fn fuse_region(
    module: &mut ZirModule,
    rid: RegionId,
    uses: &mut UseTracker,
    report: &mut MapQueryFuseReport,
) {
    let mut unit_cid: Option<ConstId> = None;
    for _ in 0..MAX_REGION_FIXPOINT_PASSES {
        let orig_nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        let mut st = RegionFuseState {
            rid,
            uses,
            new_nodes: Vec::with_capacity(orig_nodes.len()),
            repl: FastHashMap::default(),
            candidate_dead: Vec::new(),
            unit_cid: &mut unit_cid,
        };
        let mut pass_changed = false;

        for nid in orig_nodes {
            let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
                st.new_nodes.push(nid);
                continue;
            };
            let ins_vec: Vec<ValueId> = module.node_inputs(nid).unwrap_or(&[]).to_vec();
            let fused = match (op, ins_vec.as_slice()) {
                (PrimOp::SetContains, &[s, x])
                    if try_fuse_set_algebra_contains(module, &mut st, nid, s, x) =>
                {
                    report.set_algebra_fused += 1;
                    true
                }
                (PrimOp::MapGet | PrimOp::MapContains, &[m, k])
                    if try_fuse_map_update_query(module, &mut st, nid, op, m, k) =>
                {
                    report.map_update_folded += 1;
                    true
                }
                (PrimOp::ArrayLen, &[arr]) if try_fuse_map_proj_len(module, &mut st, nid, arr) => {
                    report.map_proj_len_fused += 1;
                    true
                }
                _ => false,
            };
            pass_changed |= fused;
            st.new_nodes.push(nid);
        }

        if !pass_changed {
            break;
        }
        if let Some(reg) = module.regions.get_mut(rid) {
            reg.nodes = st.new_nodes;
        }
        if !st.repl.is_empty() {
            rewrite_uses_map_in_region_tree(module, rid, &st.repl);
        }
        eliminate_dead_candidates(module, &st.candidate_dead, st.unit_cid, st.uses, report);
    }
}

#[cfg(test)]
mod tests;
