//! §9.2 Core Minimization Phase 2 — Derived Collection/Numeric/String `PrimOp`
//! Desugaring and Canonical Comparison CSE pass (`O(|V| + |E|)`, `#![forbid(unsafe_code)]`).
//!
//! Canonicalizes redundant derived scalar, comparison, boolean/bitwise, and
//! collection/string `PrimOp`s into minimal core primitives and branchless /
//! CSE-friendly forms:
//! - Scalar/numeric: `Abs(x)` elision/negation from proven `IntDomain`, `Abs(Abs)`,
//!   `Abs(Neg)`, `Neg(Neg)`, `Pow(x, 1|2)` on `Int`, identity casts.
//! - Comparisons: `Gt -> Lt`, `Ge -> Le`, `Not(Eq/Ne/Lt/Le)` folding (with strict
//!   IEEE-754 `NaN` guards on floats), commutative `Eq`/`Ne` operand normalization,
//!   and single-pass intra-region canonical comparison CSE.
//! - Boolean/bitwise: `Xor(Bool) -> Ne`, `Not(Not)`, `BitNot(BitNot)`, boolean
//!   identity/complement folding, `BitAnd/BitOr/BitXor(x, x)`.
//! - Collection/string: `BytesLen(StrBytes(s)) -> StrByteLen(s)` (zero-alloc
//!   materialization elision), literal `ArrayLen`/`BytesLen`/`StrLen`/`StrByteLen`,
//!   `StrJoin` 0/1-element desugaring, empty `ArrayConcat`/`BytesConcat` identity,
//!   and constant `RangeLen(RangeMake)` folding.
//!
//! Strict soundness guards:
//! - Never transforms inside `@cryptosafe` functions or `full_scan` `ParBool` regions.
//! - Preserves exact RVSDG region scope, `EdgeFact` types, and IEEE-754 `NaN`/`-0.0` semantics.

#![forbid(unsafe_code)]

mod rules;

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_hash::FastHashMap;
use zed_zir::{
    ConstId, ConstVal, IdSpan, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin,
    ZirError, ZirModule, ZirType, validate_module,
};

use crate::loop_record_sroa::neutralize_dead_node;
use crate::wave_o8_util::{
    compute_region_preorder_and_crypto, push_value_pool, rewrite_uses_map_in_region_tree,
};
use rules::{DesugarAction, DesugarCategory, classify_node};

/// Summary metrics returned by [`primop_desugar_p2`] and [`primop_desugar_p2_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PrimopDesugarP2Report {
    /// Derived scalar/numeric `PrimOp`s desugared (`Abs`, `Neg`, `Pow`, identity casts).
    pub scalar_desugared: usize,
    /// Derived comparisons canonicalized (`Gt -> Lt`, `Ge -> Le`, `Not(cmp)`, commutative `Eq/Ne`).
    pub cmp_canonicalized: usize,
    /// Derived boolean/bitwise `PrimOp`s desugared (`Xor -> Ne`, identities, involutions).
    pub bool_bit_desugared: usize,
    /// Derived collection/string `PrimOp`s desugared (`BytesLen(StrBytes)`, literal lengths, joins).
    pub coll_str_desugared: usize,
    /// Duplicate canonical comparisons eliminated by intra-region CSE after normalization.
    pub cmp_cse_eliminated: usize,
    /// Number of `@cryptosafe` or `full_scan` regions skipped.
    pub cryptosafe_skipped: usize,
}

impl PrimopDesugarP2Report {
    /// Returns `true` iff any node was rewritten or eliminated.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.total_rewrites() > 0
    }

    /// Total number of desugaring and comparison-CSE rewrites applied.
    #[must_use]
    pub const fn total_rewrites(self) -> usize {
        self.scalar_desugared
            + self.cmp_canonicalized
            + self.bool_bit_desugared
            + self.coll_str_desugared
            + self.cmp_cse_eliminated
    }

    fn record_cat(&mut self, cat: DesugarCategory) {
        match cat {
            DesugarCategory::Scalar => self.scalar_desugared += 1,
            DesugarCategory::Cmp => self.cmp_canonicalized += 1,
            DesugarCategory::BoolBit => self.bool_bit_desugared += 1,
            DesugarCategory::CollStr => self.coll_str_desugared += 1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct CmpKey {
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
}

/// Runs §9.2 Phase 2 derived `PrimOp` desugaring and canonical comparison CSE on
/// `module`, validating ZIR structure before and after.
///
/// # Errors
/// Returns [`ZirError`] if the input or rewritten module fails validation.
pub fn primop_desugar_p2(module: &mut ZirModule) -> Result<PrimopDesugarP2Report, ZirError> {
    validate_module(module)?;
    let report = primop_desugar_p2_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs §9.2 Phase 2 derived `PrimOp` desugaring and canonical comparison CSE on
/// an already-validated [`ZirModule`].
pub fn primop_desugar_p2_validated(module: &mut ZirModule) -> PrimopDesugarP2Report {
    let mut report = PrimopDesugarP2Report::default();
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut unit_cid: Option<ConstId> = None;

    for rid in preorder {
        if in_crypto.get(rid.index()).copied().unwrap_or(false) {
            report.cryptosafe_skipped += 1;
            continue;
        }
        process_region(module, rid, &mut unit_cid, &mut report);
    }

    if report.changed() {
        module.ddg_ranks.clear();
    }
    report
}

fn region_topo_order(module: &ZirModule, rid: RegionId) -> Vec<NodeId> {
    let Some(reg) = module.regions.get(rid) else {
        return Vec::new();
    };
    let mut pos: FastHashMap<NodeId, u32> =
        FastHashMap::with_capacity_and_hasher(reg.nodes.len(), Default::default());
    for (i, &nid) in reg.nodes.iter().enumerate() {
        pos.insert(nid, u32::try_from(i).unwrap_or(u32::MAX));
    }
    let mut gb = DiGraphBuilder::with_nodes(reg.nodes.len());
    for (u_pos, &nid) in reg.nodes.iter().enumerate() {
        let u_ds = DsNodeId(u32::try_from(u_pos).unwrap_or(u32::MAX));
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(def) = module.values.get(inp)
                && def.region == rid
                && let ValueOrigin::NodeOutput { node: src, .. } = def.origin
                && let Some(&sp) = pos.get(&src)
            {
                gb.add_edge(DsNodeId(sp), u_ds);
            }
        }
    }
    let sorted = topo_sort(&gb.build()).unwrap_or_default();
    if sorted.len() == reg.nodes.len() {
        sorted.into_iter().map(|d| reg.nodes[d.index()]).collect()
    } else {
        reg.nodes.clone()
    }
}

fn process_region(
    module: &mut ZirModule,
    rid: RegionId,
    unit_cid: &mut Option<ConstId>,
    report: &mut PrimopDesugarP2Report,
) {
    let order = region_topo_order(module, rid);
    let mut repl: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut dead: Vec<NodeId> = Vec::new();
    let mut seen_cmp: FastHashMap<CmpKey, ValueId> = FastHashMap::default();

    for nid in order {
        let Some((prim, ins, out)) = extract_prim_node(module, nid) else {
            continue;
        };
        let resolved_ins: Vec<ValueId> = ins.iter().map(|&v| resolve_val(&repl, v)).collect();
        if resolved_ins != ins {
            let new_span = push_value_pool(module, &resolved_ins);
            with_node_mut(module, nid, |node| node.inputs = new_span);
        }
        if let Some((cat, act)) = classify_node(module, rid, prim, &resolved_ins, out) {
            report.record_cat(cat);
            apply_action(module, nid, out, act, &mut repl, &mut dead);
        }
        try_cse_canonical_cmp(module, nid, &mut seen_cmp, &mut repl, &mut dead, report);
    }

    if !repl.is_empty() {
        let flat: FastHashMap<ValueId, ValueId> =
            repl.keys().map(|&k| (k, resolve_val(&repl, k))).collect();
        rewrite_uses_map_in_region_tree(module, rid, &flat);
    }
    if !dead.is_empty() {
        let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
        for nid in dead {
            neutralize_dead_node(module, nid, cid);
        }
    }
}

fn extract_prim_node(module: &ZirModule, nid: NodeId) -> Option<(PrimOp, Vec<ValueId>, ValueId)> {
    let NodeKind::Prim(prim) = module.nodes.get(nid)?.kind else {
        return None;
    };
    let ins = module.node_inputs(nid)?.to_vec();
    let &[out] = module.node_outputs(nid)? else {
        return None;
    };
    Some((prim, ins, out))
}

fn apply_action(
    module: &mut ZirModule,
    nid: NodeId,
    out: ValueId,
    act: DesugarAction,
    repl: &mut FastHashMap<ValueId, ValueId>,
    dead: &mut Vec<NodeId>,
) {
    match act {
        DesugarAction::Forward(target) => {
            let canon = resolve_val(repl, target);
            repl.insert(out, canon);
            dead.push(nid);
        }
        DesugarAction::RewritePrim(new_op, new_ins) => {
            let resolved: Vec<ValueId> =
                new_ins.into_iter().map(|v| resolve_val(repl, v)).collect();
            let span = push_value_pool(module, &resolved);
            with_node_mut(module, nid, |node| {
                node.kind = NodeKind::Prim(new_op);
                node.inputs = span;
            });
        }
        DesugarAction::ReplaceConst(val) => {
            let cid = module.consts.push(val);
            with_node_mut(module, nid, |node| {
                node.kind = NodeKind::Const(cid);
                node.inputs = IdSpan::EMPTY;
            });
        }
    }
}

fn try_cse_canonical_cmp(
    module: &ZirModule,
    nid: NodeId,
    seen_cmp: &mut FastHashMap<CmpKey, ValueId>,
    repl: &mut FastHashMap<ValueId, ValueId>,
    dead: &mut Vec<NodeId>,
    report: &mut PrimopDesugarP2Report,
) {
    let Some((prim, ins, out)) = extract_prim_node(module, nid) else {
        return;
    };
    let (&[lhs, rhs], true) = (
        ins.as_slice(),
        matches!(prim, PrimOp::Lt | PrimOp::Le | PrimOp::Eq | PrimOp::Ne)
            && !repl.contains_key(&out),
    ) else {
        return;
    };
    let pure_bool = module
        .edge_fact(out)
        .is_some_and(|f| f.purity == Purity::Pure && matches!(f.ty, ZirType::Bool));
    if !pure_bool {
        return;
    }
    let key = CmpKey {
        op: prim,
        lhs: resolve_val(repl, lhs),
        rhs: resolve_val(repl, rhs),
    };
    if let Some(&prev) = seen_cmp.get(&key) {
        repl.insert(out, resolve_val(repl, prev));
        dead.push(nid);
        report.cmp_cse_eliminated += 1;
    } else {
        seen_cmp.insert(key, out);
    }
}

fn with_node_mut(module: &mut ZirModule, nid: NodeId, f: impl FnOnce(&mut zed_zir::Node)) {
    if let Some(node) = module.nodes.get_mut(nid) {
        f(node);
    }
}

fn resolve_val(repl: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    let mut hops = 0usize;
    while let Some(&next) = repl.get(&v) {
        if next == v || hops > repl.len() {
            break;
        }
        v = next;
        hops += 1;
    }
    v
}

#[cfg(test)]
mod tests;
