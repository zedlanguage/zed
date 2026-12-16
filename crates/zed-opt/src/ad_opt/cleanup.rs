//! Strictly iterative `O(V + E)` AD ZIR cleanup pass (`optimize_ad_module`):
//! algebraic zero/unit cotangent identities, `TupleGet(TupleMake)` projection
//! folding, and backward liveness dead-node elimination preserving `FuncId`s 1-to-1.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, ConstVal, JvpMode, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType, validate_module,
};

use super::cleanup_pred::{
    any_atom_union, has_atom_union, is_const_one, is_const_zero, is_dce_safe_node, same_edge_type,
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

const AD_HELPER_SYM_LO: u32 = 0x7800_0000;
const AD_HELPER_SYM_HI: u32 = 0x7FFF_FFFF;

fn analyze_module(
    src: &ZirModule,
    topo_orders: &[Vec<NodeId>],
    config: &AdOptConfig,
    stats: &mut AdOptStats,
) -> (FastHashMap<ValueId, ValueId>, FastHashSet<NodeId>) {
    let crypto_regs = crate::laws::cryptosafe::build_cryptosafe_regions(src);
    let reg_modes = compute_region_modes(src, config.mode, &crypto_regs);
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut dead_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for (rid, reg) in src.regions.iter_enumerated() {
        if crypto_regs.get(rid.index()).copied().unwrap_or(false) {
            continue;
        }
        let reg_cfg = AdOptConfig {
            mode: reg_modes[rid.index()],
            ..*config
        };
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
                &reg_cfg,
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
            let is_crypto = crypto_regs.get(rid.index()).copied().unwrap_or(false);
            mark_dead_nodes_in_region(
                src,
                rid,
                &topo_orders[rid.index()],
                is_crypto,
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
            if let Some(kind) = src.nodes.get(nid).map(|n| n.kind) {
                for_each_child_region(src, kind, |child| stack.push((child, false)));
            }
        }
    }
    order
}

fn for_each_child_region(src: &ZirModule, kind: NodeKind, mut visit: impl FnMut(RegionId)) {
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in src.gamma_branches(branches).unwrap_or(&[]) {
                visit(br);
            }
        }
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => visit(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            visit(body);
            for arm in src.else_arms(arms).unwrap_or(&[]) {
                visit(arm.handler);
            }
            if let Some(def) = default_arm {
                visit(def);
            }
        }
        _ => {}
    }
}

/// Scopes [`JvpMode::Reals`] strictly to `use_reals` AD target functions (and
/// private spliced AD helpers exclusively reachable from them) whenever
/// `src.ad_sites` is populated; standalone AD subgraphs (`ad_sites.is_empty()`)
/// honor `mode` directly.
fn compute_region_modes(src: &ZirModule, mode: JvpMode, crypto_regs: &[bool]) -> Vec<JvpMode> {
    if mode == JvpMode::StrictIeee {
        return vec![JvpMode::StrictIeee; src.regions.len()];
    }
    if src.ad_sites.is_empty() {
        return (0..src.regions.len())
            .map(|i| {
                if crypto_regs.get(i).copied().unwrap_or(false) {
                    JvpMode::StrictIeee
                } else {
                    mode
                }
            })
            .collect();
    }
    let n_funcs = src.funcs.len();
    let mut strict_site = vec![false; n_funcs];
    let mut reals_func = vec![false; n_funcs];
    for s in &src.ad_sites {
        if !s.use_reals
            && let Some(slot) = strict_site.get_mut(s.func.index())
        {
            *slot = true;
        }
    }
    let mut fstack = Vec::new();
    for s in &src.ad_sites {
        let idx = s.func.index();
        if s.use_reals && idx < n_funcs && !strict_site[idx] && !reals_func[idx] {
            reals_func[idx] = true;
            fstack.push(s.func);
        }
    }
    let mut modes = vec![JvpMode::StrictIeee; src.regions.len()];
    let mut rstack = Vec::new();
    while let Some(fid) = fstack.pop() {
        if let Some(fdef) = src.funcs.get(fid) {
            rstack.push(fdef.body);
        }
        while let Some(rid) = rstack.pop() {
            if crypto_regs.get(rid.index()).copied().unwrap_or(false)
                || modes.get(rid.index()) != Some(&JvpMode::StrictIeee)
            {
                continue;
            }
            modes[rid.index()] = JvpMode::Reals;
            let Some(reg) = src.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                    continue;
                };
                for_each_child_region(src, kind, |child| rstack.push(child));
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = kind
                {
                    let cidx = callee.index();
                    let is_helper = src
                        .funcs
                        .get(callee)
                        .is_some_and(|f| (AD_HELPER_SYM_LO..AD_HELPER_SYM_HI).contains(&f.name.0));
                    if is_helper && !strict_site[cidx] && !reals_func[cidx] {
                        reals_func[cidx] = true;
                        fstack.push(callee);
                    }
                }
            }
        }
    }
    modes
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

#[expect(
    clippy::too_many_arguments,
    reason = "backward region liveness sweep with @cryptosafe barrier"
)]
fn mark_dead_nodes_in_region(
    src: &ZirModule,
    rid: RegionId,
    topo_nodes: &[NodeId],
    is_crypto: bool,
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
        if !is_crypto && outs.len() == 1 && aliases.contains_key(&outs[0]) {
            dead_nodes.insert(nid);
            continue;
        }
        let must_keep =
            is_crypto || !is_dce_safe_node(src, nid) || outs.iter().any(|v| live.contains(v));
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
