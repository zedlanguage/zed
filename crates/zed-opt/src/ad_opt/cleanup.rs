//! Strictly iterative `O(V + E)` AD ZIR cleanup pass (`optimize_ad_module`):
//! algebraic zero/unit cotangent identities, `TupleGet(TupleMake)` projection
//! folding, and backward liveness dead-node elimination preserving `FuncId`s 1-to-1.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{Int, Rat};
use zed_zir::{
    ConstVal, JvpMode, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule,
    ZirType, validate_module,
};

use super::rebuild::{rebuild_module_into_builder, resolve_alias};
use super::{AdOptConfig, AdOptError, AdOptResult, AdOptStats};

/// Simplifies AD-generated RVSDG ZIR in strictly iterative `O(V + E)` time,
/// preserving all top-level [`zed_zir::FuncId`]s 1-to-1 and returning a validated module.
pub fn optimize_ad_module(
    module: &ZirModule,
    config: &AdOptConfig,
) -> Result<AdOptResult, AdOptError> {
    validate_module(module)?;
    let mut stats = AdOptStats {
        nodes_before: module.nodes.len(),
        ..AdOptStats::default()
    };
    let topo_orders = compute_region_topo_orders(module);
    let (aliases, dead_nodes) = analyze_module(module, &topo_orders, config, &mut stats);
    let out = rebuild_module_into_builder(module, &aliases, &dead_nodes, &topo_orders).finish()?;
    validate_module(&out)?;
    stats.nodes_after = out.nodes.len();
    Ok(AdOptResult { module: out, stats })
}

pub(super) fn compute_region_topo_orders(src: &ZirModule) -> Vec<Vec<NodeId>> {
    let mut local_pos = vec![u32::MAX; src.nodes.len()];
    for (_, reg) in src.regions.iter_enumerated() {
        for (i, &nid) in reg.nodes.iter().enumerate() {
            local_pos[nid.index()] = i as u32;
        }
    }
    let mut orders = Vec::with_capacity(src.regions.len());
    for (rid, reg) in src.regions.iter_enumerated() {
        let mut gb = DiGraphBuilder::with_nodes(reg.nodes.len());
        for (u_pos, &nid) in reg.nodes.iter().enumerate() {
            for &inp in src.node_inputs(nid).unwrap_or(&[]) {
                if let Some(def) = src.values.get(inp)
                    && def.region == rid
                    && let ValueOrigin::NodeOutput { node: sn, .. } = def.origin
                {
                    let sp = local_pos[sn.index()];
                    if sp != u32::MAX {
                        gb.add_edge(DsNodeId(sp), DsNodeId(u_pos as u32));
                    }
                }
            }
        }
        let sorted = topo_sort(&gb.build()).unwrap_or_default();
        if sorted.len() == reg.nodes.len() {
            orders.push(sorted.into_iter().map(|d| reg.nodes[d.index()]).collect());
        } else {
            orders.push(reg.nodes.clone());
        }
    }
    orders
}

fn analyze_module(
    src: &ZirModule,
    topo_orders: &[Vec<NodeId>],
    config: &AdOptConfig,
    stats: &mut AdOptStats,
) -> (FastHashMap<ValueId, ValueId>, FastHashSet<NodeId>) {
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut dead_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for (rid, reg) in src.regions.iter_enumerated() {
        let mut reg_vals: FastHashSet<ValueId> = FastHashSet::default();
        reg_vals.extend(reg.params.iter().copied());
        let mut consts: FastHashMap<ValueId, ConstVal> = FastHashMap::default();
        let mut tuples: FastHashMap<ValueId, Vec<ValueId>> = FastHashMap::default();
        let mut negs: FastHashMap<ValueId, ValueId> = FastHashMap::default();

        for &nid in &topo_orders[rid.index()] {
            for &ov in src.node_outputs(nid).unwrap_or(&[]) {
                reg_vals.insert(ov);
            }
            try_alias_node(
                src,
                nid,
                config,
                &reg_vals,
                &mut aliases,
                &mut consts,
                &mut tuples,
                &mut negs,
                stats,
            );
        }
    }
    if config.eliminate_dead_nodes {
        let postorder = regions_postorder(src);
        let mut live: FastHashSet<ValueId> = FastHashSet::default();
        for rid in postorder {
            mark_dead_nodes_in_region(
                src,
                rid,
                &topo_orders[rid.index()],
                &aliases,
                &mut live,
                &mut dead_nodes,
                stats,
            );
        }
    }
    (aliases, dead_nodes)
}

fn regions_postorder(src: &ZirModule) -> Vec<RegionId> {
    let mut visited: FastHashSet<RegionId> = FastHashSet::default();
    let mut order: Vec<RegionId> = Vec::with_capacity(src.regions.len());
    let mut stack: Vec<(RegionId, bool)> = src
        .funcs
        .iter_enumerated()
        .map(|(_, f)| (f.body, false))
        .collect();
    while let Some((rid, expanded)) = stack.pop() {
        if expanded {
            order.push(rid);
            continue;
        }
        if !visited.insert(rid) {
            continue;
        }
        stack.push((rid, true));
        let Some(reg) = src.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    for &br in src.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push((br, false));
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                    stack.push((body, false));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push((body, false));
                    for arm in src.else_arms(arms).unwrap_or(&[]) {
                        stack.push((arm.handler, false));
                    }
                    if let Some(def) = default_arm {
                        stack.push((def, false));
                    }
                }
                _ => {}
            }
        }
    }
    order
}

#[expect(
    clippy::too_many_arguments,
    reason = "forward per-node simplification analyzer"
)]
fn try_alias_node(
    src: &ZirModule,
    nid: NodeId,
    config: &AdOptConfig,
    reg_vals: &FastHashSet<ValueId>,
    aliases: &mut FastHashMap<ValueId, ValueId>,
    consts: &mut FastHashMap<ValueId, ConstVal>,
    tuples: &mut FastHashMap<ValueId, Vec<ValueId>>,
    negs: &mut FastHashMap<ValueId, ValueId>,
    stats: &mut AdOptStats,
) {
    let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
        return;
    };
    let ins = src.node_inputs(nid).unwrap_or(&[]);
    let outs = src.node_outputs(nid).unwrap_or(&[]);
    let Some(&out) = outs.first() else {
        return;
    };
    match kind {
        NodeKind::Const(cid) => {
            if let Some(cv) = src.const_val(cid) {
                consts.insert(out, cv.clone());
            }
        }
        NodeKind::Prim(PrimOp::TupleMake) => {
            let resolved: Vec<ValueId> = ins.iter().map(|&v| resolve_alias(aliases, v)).collect();
            tuples.insert(out, resolved);
        }
        NodeKind::Prim(PrimOp::TupleGet(idx)) if config.fold_tuple_projections => {
            if let Some(&tup) = ins.first()
                && let Some(elems) = tuples.get(&resolve_alias(aliases, tup))
                && let Some(&target) = elems.get(idx as usize)
                && reg_vals.contains(&target)
                && same_edge_type(src, target, out)
            {
                aliases.insert(out, target);
                stats.tuple_projections_folded += 1;
            }
        }
        NodeKind::Prim(op) => {
            if let Some(target) = simplify_scalar_prim(
                src,
                op,
                ins,
                out,
                config.mode,
                reg_vals,
                aliases,
                consts,
                negs,
            ) {
                aliases.insert(out, target);
                stats.identities_folded += 1;
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "algebraic identity matcher over resolved operands"
)]
fn simplify_scalar_prim(
    src: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    mode: JvpMode,
    reg_vals: &FastHashSet<ValueId>,
    aliases: &FastHashMap<ValueId, ValueId>,
    consts: &FastHashMap<ValueId, ConstVal>,
    negs: &mut FastHashMap<ValueId, ValueId>,
) -> Option<ValueId> {
    let out_ty = src.edge_fact(out).map(|f| &f.ty)?;
    let allow_zero = mode == JvpMode::Reals || matches!(out_ty, ZirType::Rat | ZirType::Int);
    let ok = |cand: ValueId| reg_vals.contains(&cand) && same_edge_type(src, cand, out);
    match (op, ins) {
        (PrimOp::Neg, &[x]) => {
            let rx = resolve_alias(aliases, x);
            negs.insert(out, rx);
            if let Some(&orig_x) = negs.get(&rx)
                && ok(orig_x)
            {
                return Some(orig_x);
            }
            (allow_zero && is_const_zero(consts, rx) && !has_atom_union(out_ty) && ok(rx))
                .then_some(rx)
        }
        (PrimOp::Mul, &[a, b]) => {
            let (ra, rb) = (resolve_alias(aliases, a), resolve_alias(aliases, b));
            if is_const_one(consts, rb) && ok(ra) {
                return Some(ra);
            }
            if is_const_one(consts, ra) && ok(rb) {
                return Some(rb);
            }
            if allow_zero && !any_atom_union(src, &[ra, rb, out]) {
                if is_const_zero(consts, ra) && ok(ra) {
                    return Some(ra);
                }
                if is_const_zero(consts, rb) && ok(rb) {
                    return Some(rb);
                }
            }
            None
        }
        (PrimOp::Div, &[a, b]) => {
            let (ra, rb) = (resolve_alias(aliases, a), resolve_alias(aliases, b));
            (is_const_one(consts, rb) && ok(ra)).then_some(ra)
        }
        (PrimOp::Add, &[a, b]) if allow_zero => {
            let (ra, rb) = (resolve_alias(aliases, a), resolve_alias(aliases, b));
            if is_const_zero(consts, rb) && ok(ra) {
                return Some(ra);
            }
            (is_const_zero(consts, ra) && ok(rb)).then_some(rb)
        }
        (PrimOp::Sub, &[a, b]) if allow_zero => {
            let (ra, rb) = (resolve_alias(aliases, a), resolve_alias(aliases, b));
            (is_const_zero(consts, rb) && ok(ra)).then_some(ra)
        }
        _ => None,
    }
}

fn mark_dead_nodes_in_region(
    src: &ZirModule,
    rid: RegionId,
    topo_nodes: &[NodeId],
    aliases: &FastHashMap<ValueId, ValueId>,
    live: &mut FastHashSet<ValueId>,
    dead_nodes: &mut FastHashSet<NodeId>,
    stats: &mut AdOptStats,
) {
    let Some(reg) = src.regions.get(rid) else {
        return;
    };
    for &rv in &reg.results {
        live.insert(resolve_alias(aliases, rv));
    }
    for &nid in topo_nodes.iter().rev() {
        let outs = src.node_outputs(nid).unwrap_or(&[]);
        if outs.len() == 1 && aliases.contains_key(&outs[0]) {
            dead_nodes.insert(nid);
            continue;
        }
        let must_keep = !is_dce_safe_node(src, nid) || outs.iter().any(|v| live.contains(v));
        if must_keep {
            for &iv in src.node_inputs(nid).unwrap_or(&[]) {
                live.insert(resolve_alias(aliases, iv));
            }
        } else {
            dead_nodes.insert(nid);
            stats.dead_nodes_eliminated += 1;
        }
    }
}

fn is_dce_safe_node(src: &ZirModule, nid: NodeId) -> bool {
    let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    let all_pure = src
        .node_outputs(nid)
        .unwrap_or(&[])
        .iter()
        .all(|&v| src.edge_fact(v).is_some_and(|f| f.purity == Purity::Pure));
    if !all_pure {
        return false;
    }
    match kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Lambda { .. } => true,
        NodeKind::Prim(op) => matches!(
            op,
            PrimOp::Add
                | PrimOp::Sub
                | PrimOp::Mul
                | PrimOp::Neg
                | PrimOp::Abs
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::Lt
                | PrimOp::Le
                | PrimOp::Gt
                | PrimOp::Ge
                | PrimOp::And
                | PrimOp::Or
                | PrimOp::Not
                | PrimOp::Xor
                | PrimOp::BitAnd
                | PrimOp::BitOr
                | PrimOp::BitXor
                | PrimOp::BitNot
                | PrimOp::TupleMake
                | PrimOp::TupleGet(_)
                | PrimOp::RecordMake
                | PrimOp::RecordGet(_)
                | PrimOp::RecordWith(_)
                | PrimOp::ArrayMake
                | PrimOp::ArrayLen
                | PrimOp::ArrayPush
                | PrimOp::ArrayConcat
                | PrimOp::AtomWrap(_)
                | PrimOp::AtomTag
                | PrimOp::AtomPayload
                | PrimOp::AtomIs(_)
                | PrimOp::IsAnyAtom
        ),
        _ => false,
    }
}

fn same_edge_type(src: &ZirModule, a: ValueId, b: ValueId) -> bool {
    match (src.edge_fact(a), src.edge_fact(b)) {
        (Some(fa), Some(fb)) => fa.ty == fb.ty,
        _ => false,
    }
}

fn is_const_zero(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(f)) => f.get() == 0.0,
        Some(ConstVal::F32(f)) => f.get() == 0.0,
        Some(ConstVal::Rat(r)) => *r == Rat::zero(),
        Some(ConstVal::Int(i)) => i.is_zero(),
        _ => false,
    }
}

fn is_const_one(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(f)) => f.get() == 1.0,
        Some(ConstVal::F32(f)) => f.get() == 1.0,
        Some(ConstVal::Rat(r)) => *r == Rat::one(),
        Some(ConstVal::Int(i)) => *i == Int::one(),
        _ => false,
    }
}

fn any_atom_union(src: &ZirModule, vals: &[ValueId]) -> bool {
    vals.iter()
        .any(|&v| src.edge_fact(v).is_some_and(|f| has_atom_union(&f.ty)))
}

fn has_atom_union(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(_) | ZirType::Unknown => return true,
            ZirType::Union(ms) | ZirType::Tuple(ms) => stack.extend(ms.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(e) | ZirType::Set(e) | ZirType::Range(e) => stack.push(e),
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            _ => {}
        }
    }
    false
}
