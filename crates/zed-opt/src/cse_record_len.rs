//! Dominator-scoped redundant-load CSE and `Theta` loop-invariant hoisting for
//! pure immutable projections (`RecordGet`, `ArrayLen`, `StrLen`, `BytesLen`,
//! `TupleGet`), strictly `O(|V| + |E|)` and `#![forbid(unsafe_code)]` (§6.1).
//!
//! Because Zed records, arrays, strings, bytes, and tuples are purely
//! functional SSA values, two identical projections on the same SSA value
//! within a region (or a strictly dominated inner `Gamma`/`Theta` region) are
//! guaranteed to produce the exact same value.
//!
//! Strict soundness guards:
//! - Never transforms inside `@cryptosafe` functions or `full_scan` `ParBool` regions.
//! - Never hoists out of `Theta` unless the base operand is loop-invariant,
//!   guaranteed non-atom (`!value_may_be_atom`), and statically proves the
//!   projection type/field/index.
//! - Never shares CSE scopes across `Lambda` closure boundaries or sibling
//!   `Gamma`/`ElseHandle` branches.

#![forbid(unsafe_code)]

mod hoist;

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, topo_sort};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_zir::{
    ConstId, ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirError,
    ZirModule, ZirType, validate_module,
};

use crate::loop_record_sroa::neutralize_dead_node;
use crate::wave_o8_util::rewrite_uses_map_in_region_tree;

/// Summary metrics returned by [`cse_record_len`] and [`cse_record_len_validated`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CseRecordLenReport {
    /// Duplicate immutable projection nodes eliminated by dominator-scoped CSE.
    pub loads_eliminated: usize,
    /// Loop-invariant non-atom projections hoisted out of `Theta` bodies.
    pub loads_hoisted: usize,
    /// Number of `Theta` loops from which at least one projection was hoisted.
    pub thetas_hoisted: usize,
    /// Number of `@cryptosafe` functions or `Theta` regions skipped.
    pub cryptosafe_skipped: usize,
}

impl CseRecordLenReport {
    /// Returns `true` iff any projection was eliminated or hoisted.
    #[must_use]
    pub const fn changed(self) -> bool {
        self.loads_eliminated > 0 || self.loads_hoisted > 0
    }

    /// Total number of projections eliminated or hoisted.
    #[must_use]
    pub const fn total_rewrites(self) -> usize {
        self.loads_eliminated + self.loads_hoisted
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ProjOp {
    RecordGet(SymId),
    ArrayLen,
    StrLen,
    BytesLen,
    TupleGet(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ProjKey {
    op: ProjOp,
    base: ValueId,
}

/// Runs dominator-scoped projection CSE and non-atom `Theta` projection
/// hoisting on `module`, validating ZIR structure before and after.
///
/// # Errors
/// Returns [`ZirError`] if the input or rewritten module fails validation.
pub fn cse_record_len(module: &mut ZirModule) -> Result<CseRecordLenReport, ZirError> {
    validate_module(module)?;
    let report = cse_record_len_validated(module);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs dominator-scoped projection CSE and non-atom `Theta` projection
/// hoisting on an already-validated [`ZirModule`].
pub fn cse_record_len_validated(module: &mut ZirModule) -> CseRecordLenReport {
    let mut report = CseRecordLenReport::default();
    hoist::hoist_invariant_projections(module, &mut report);
    run_dominator_cse(module, &mut report);
    if report.changed() {
        module.ddg_ranks.clear();
    }
    report
}

pub(super) fn classify_proj(module: &ZirModule, nid: NodeId) -> Option<(ProjOp, ValueId, ValueId)> {
    let NodeKind::Prim(prim) = module.nodes.get(nid)?.kind else {
        return None;
    };
    let op = match prim {
        PrimOp::RecordGet(sym) => ProjOp::RecordGet(sym),
        PrimOp::ArrayLen => ProjOp::ArrayLen,
        PrimOp::StrLen => ProjOp::StrLen,
        PrimOp::BytesLen => ProjOp::BytesLen,
        PrimOp::TupleGet(idx) => ProjOp::TupleGet(idx),
        _ => return None,
    };
    let &[base] = module.node_inputs(nid)? else {
        return None;
    };
    let &[out] = module.node_outputs(nid)? else {
        return None;
    };
    let pure = module
        .edge_fact(out)
        .is_some_and(|f| f.purity == Purity::Pure && !matches!(f.ty, ZirType::State(_)));
    pure.then_some((op, base, out))
}

pub(super) fn compute_region_topo(module: &ZirModule, rid: RegionId) -> Vec<NodeId> {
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

pub(super) fn build_invariant_param_map(
    module: &ZirModule,
    theta_nid: NodeId,
    body_rid: RegionId,
) -> FastHashMap<ValueId, ValueId> {
    let mut map = FastHashMap::default();
    let inputs = module.node_inputs(theta_nid).unwrap_or(&[]);
    if let Some(breg) = module.regions.get(body_rid) {
        for (slot, &pvid) in breg.params.iter().enumerate() {
            if breg.results.get(slot + 1).copied() == Some(pvid)
                && let Some(&outer_v) = inputs.get(slot)
            {
                map.insert(pvid, outer_v);
            }
        }
    }
    map
}

enum CseFrame {
    RegionNodes {
        nodes: Vec<NodeId>,
        idx: usize,
        crypto: bool,
    },
    EnterChild {
        rid: RegionId,
        crypto: bool,
        aliases: Vec<(ValueId, ValueId)>,
    },
    PopScope(usize, usize),
    RestoreIsolated {
        scope: FastHashMap<ProjKey, ValueId>,
        aliases: FastHashMap<ValueId, ValueId>,
        marks: (usize, usize),
    },
}

#[derive(Default)]
struct CseState {
    scope: FastHashMap<ProjKey, ValueId>,
    undo: Vec<(ProjKey, Option<ValueId>)>,
    aliases: FastHashMap<ValueId, ValueId>,
    alias_undo: Vec<(ValueId, Option<ValueId>)>,
    repl: FastHashMap<ValueId, ValueId>,
    dead: Vec<NodeId>,
}

fn resolve_canonical(
    repl: &FastHashMap<ValueId, ValueId>,
    aliases: &FastHashMap<ValueId, ValueId>,
    mut v: ValueId,
) -> ValueId {
    for _ in 0..32 {
        if let Some(&next) = repl.get(&v).or_else(|| aliases.get(&v)) {
            v = next;
        } else {
            break;
        }
    }
    v
}

fn run_dominator_cse(module: &mut ZirModule, report: &mut CseRecordLenReport) {
    let mut unit_cid: Option<ConstId> = None;
    let funcs: Vec<(RegionId, bool)> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, f)| (f.body, module.is_cryptosafe_func(fid)))
        .collect();
    let empty_aliases = FastHashMap::default();
    for (body_rid, is_crypto) in funcs {
        if is_crypto {
            report.cryptosafe_skipped += 1;
            continue;
        }
        let st = collect_func_cse_plan(module, body_rid);
        if st.dead.is_empty() {
            continue;
        }
        let flat: FastHashMap<ValueId, ValueId> = st
            .repl
            .keys()
            .map(|&k| (k, resolve_canonical(&st.repl, &empty_aliases, k)))
            .collect();
        rewrite_uses_map_in_region_tree(module, body_rid, &flat);
        let cid = *unit_cid.get_or_insert_with(|| module.consts.push(ConstVal::Unit));
        for nid in &st.dead {
            neutralize_dead_node(module, *nid, cid);
        }
        report.loads_eliminated += st.dead.len();
    }
}

fn collect_func_cse_plan(module: &ZirModule, body_rid: RegionId) -> CseState {
    let mut st = CseState::default();
    let mut stack = vec![CseFrame::RegionNodes {
        nodes: compute_region_topo(module, body_rid),
        idx: 0,
        crypto: false,
    }];
    while let Some(frame) = stack.pop() {
        match frame {
            CseFrame::PopScope(um, am) => {
                rollback_map(&mut st.scope, &mut st.undo, um);
                rollback_map(&mut st.aliases, &mut st.alias_undo, am);
            }
            CseFrame::RestoreIsolated {
                scope,
                aliases,
                marks,
            } => {
                st.scope = scope;
                st.aliases = aliases;
                st.undo.truncate(marks.0);
                st.alias_undo.truncate(marks.1);
            }
            CseFrame::EnterChild {
                rid,
                crypto,
                aliases,
            } => {
                stack.push(CseFrame::PopScope(st.undo.len(), st.alias_undo.len()));
                for (pv, ov) in aliases {
                    let prev = st.aliases.insert(pv, ov);
                    st.alias_undo.push((pv, prev));
                }
                stack.push(CseFrame::RegionNodes {
                    nodes: compute_region_topo(module, rid),
                    idx: 0,
                    crypto,
                });
            }
            CseFrame::RegionNodes { nodes, idx, crypto } if idx < nodes.len() => {
                let nid = nodes[idx];
                if idx + 1 < nodes.len() {
                    stack.push(CseFrame::RegionNodes {
                        nodes,
                        idx: idx + 1,
                        crypto,
                    });
                }
                visit_region_node(module, nid, crypto, &mut st, &mut stack);
            }
            CseFrame::RegionNodes { .. } => {}
        }
    }
    st
}

fn visit_region_node(
    module: &ZirModule,
    nid: NodeId,
    crypto: bool,
    st: &mut CseState,
    stack: &mut Vec<CseFrame>,
) {
    if !crypto && let Some((op, base, out)) = classify_proj(module, nid) {
        let key = ProjKey {
            op,
            base: resolve_canonical(&st.repl, &st.aliases, base),
        };
        if let Some(&dom_v) = st.scope.get(&key) {
            st.repl.insert(out, dom_v);
            st.dead.push(nid);
        } else {
            let prev = st.scope.insert(key, out);
            st.undo.push((key, prev));
        }
        return;
    }
    push_structured_children(module, nid, crypto, st, stack);
}

fn rollback_map<K: Eq + std::hash::Hash, V>(
    map: &mut FastHashMap<K, V>,
    log: &mut Vec<(K, Option<V>)>,
    mark: usize,
) {
    while log.len() > mark {
        if let Some((k, prev)) = log.pop() {
            match prev {
                Some(v) => {
                    map.insert(k, v);
                }
                None => {
                    map.remove(&k);
                }
            }
        }
    }
}

fn push_child(
    stack: &mut Vec<CseFrame>,
    rid: RegionId,
    crypto: bool,
    aliases: Vec<(ValueId, ValueId)>,
) {
    stack.push(CseFrame::EnterChild {
        rid,
        crypto,
        aliases,
    });
}

fn gamma_param_aliases(
    module: &ZirModule,
    ins: &[ValueId],
    br: RegionId,
) -> Vec<(ValueId, ValueId)> {
    module
        .regions
        .get(br)
        .map(|r| {
            r.params
                .iter()
                .enumerate()
                .filter_map(|(i, &pv)| ins.get(i + 1).map(|&ov| (pv, ov)))
                .collect()
        })
        .unwrap_or_default()
}

fn push_structured_children(
    module: &ZirModule,
    nid: NodeId,
    crypto: bool,
    st: &mut CseState,
    stack: &mut Vec<CseFrame>,
) {
    let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
        return;
    };
    match kind {
        NodeKind::Gamma { branches } => {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                push_child(stack, br, crypto, gamma_param_aliases(module, ins, br));
            }
        }
        NodeKind::Theta { body } => {
            let pairs = build_invariant_param_map(module, nid, body)
                .into_iter()
                .collect();
            push_child(stack, body, crypto, pairs);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(def) = default_arm {
                push_child(stack, def, crypto, Vec::new());
            }
            for arm in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                push_child(stack, arm.handler, crypto, Vec::new());
            }
            push_child(stack, body, crypto, Vec::new());
        }
        NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                push_child(stack, br, crypto, Vec::new());
            }
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                push_child(stack, br, crypto || full_scan, Vec::new());
            }
        }
        NodeKind::Lambda { body, .. } => {
            stack.push(CseFrame::RestoreIsolated {
                scope: std::mem::take(&mut st.scope),
                aliases: std::mem::take(&mut st.aliases),
                marks: (st.undo.len(), st.alias_undo.len()),
            });
            stack.push(CseFrame::RegionNodes {
                nodes: compute_region_topo(module, body),
                idx: 0,
                crypto,
            });
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}
