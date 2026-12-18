//! Strictly iterative `O(V + E)` AD ZIR cleanup pass (`optimize_ad_module`):
//! strict-IEEE & `#reals` algebraic zero/unit/signed/doubling cotangent laws,
//! bit-exact constant folding & pure CSE, pure AD callee & pullback lambda
//! inlining, `TupleGet(TupleMake)` & `RecordGet(RecordMake/RecordWith)`
//! projection folding, tuple/record eta-reduction, fixed-point `Theta`/`Gamma`
//! tuple scalarization, and backward liveness DCE preserving `FuncId`s 1-to-1.

#![forbid(unsafe_code)]

#[path = "cleanup_cse.rs"]
mod cleanup_cse;
#[path = "cleanup_fold.rs"]
mod cleanup_fold;
#[path = "inline_ad.rs"]
mod inline_ad;
#[cfg(test)]
#[path = "inline_ad_tests.rs"]
mod inline_ad_tests;
#[cfg(test)]
#[path = "rosenbrock_opt_tests.rs"]
mod rosenbrock_opt_tests;
#[path = "scalarize.rs"]
mod scalarize;

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, ConstVal, JvpMode, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule,
    validate_module,
};

pub(super) use self::cleanup_fold::PrimRewrite;
use self::cleanup_fold::{RegionFoldState, try_alias_node};
use super::cleanup_pred::is_dce_safe_node;
use super::rebuild::{rebuild_module_into_builder, resolve_alias};
use super::{AdOptConfig, AdOptError, AdOptResult, AdOptStats};

const MAX_INLINE_ROUNDS: usize = 3;
const MAX_SCALARIZE_ROUNDS: usize = 4;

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
    let mut cur = run_cleanup_pass(module, config, &mut stats)?;
    for _ in 0..MAX_INLINE_ROUNDS {
        let topo = compute_region_topo_orders(&cur);
        let crypto_regs = crate::laws::cryptosafe::build_cryptosafe_regions(&cur);
        let Some(inlined) = inline_ad::inline_ad_callees(&cur, &topo, &crypto_regs)? else {
            break;
        };
        cur = run_cleanup_pass(&inlined, config, &mut stats)?;
    }
    if config.fold_tuple_projections {
        for _ in 0..MAX_SCALARIZE_ROUNDS {
            let topo = compute_region_topo_orders(&cur);
            let crypto_regs = crate::laws::cryptosafe::build_cryptosafe_regions(&cur);
            let Some(scalarized) =
                scalarize::scalarize_module_tuples(&cur, &topo, &crypto_regs, &mut stats)
            else {
                break;
            };
            cur = run_cleanup_pass(&scalarized, config, &mut stats)?;
        }
    }
    validate_module(&cur)?;
    stats.nodes_after = cur.nodes.len();
    Ok(AdOptResult { module: cur, stats })
}

fn run_cleanup_pass(
    src: &ZirModule,
    config: &AdOptConfig,
    stats: &mut AdOptStats,
) -> Result<ZirModule, AdOptError> {
    let topo_orders = compute_region_topo_orders(src);
    let crypto_regs = crate::laws::cryptosafe::build_cryptosafe_regions(src);
    let (aliases, dead_nodes, const_overrides, prim_rewrites) =
        analyze_module(src, &topo_orders, &crypto_regs, config, stats);
    let out = rebuild_module_into_builder(
        src,
        &aliases,
        &dead_nodes,
        &const_overrides,
        &prim_rewrites,
        &topo_orders,
        &crypto_regs,
    )
    .finish()?;
    Ok(out)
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

type AnalyzeOut = (
    FastHashMap<ValueId, ValueId>,
    FastHashSet<NodeId>,
    FastHashMap<NodeId, ConstVal>,
    FastHashMap<NodeId, PrimRewrite>,
);

fn analyze_module(
    src: &ZirModule,
    topo_orders: &[Vec<NodeId>],
    crypto_regs: &[bool],
    config: &AdOptConfig,
    stats: &mut AdOptStats,
) -> AnalyzeOut {
    let reg_modes = compute_region_modes(src, config.mode, crypto_regs);
    let mut aliases: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut dead_nodes: FastHashSet<NodeId> = FastHashSet::default();
    let mut const_overrides: FastHashMap<NodeId, ConstVal> = FastHashMap::default();
    let mut prim_rewrites: FastHashMap<NodeId, PrimRewrite> = FastHashMap::default();
    for (rid, reg) in src.regions.iter_enumerated() {
        if crypto_regs.get(rid.index()).copied().unwrap_or(false) {
            continue;
        }
        let reg_cfg = AdOptConfig {
            mode: reg_modes[rid.index()],
            ..*config
        };
        let mut st = RegionFoldState::new(&reg.params);
        for &nid in &topo_orders[rid.index()] {
            for &ov in src.node_outputs(nid).unwrap_or(&[]) {
                st.reg_vals.insert(ov);
            }
            try_alias_node(
                src,
                nid,
                &reg_cfg,
                &mut aliases,
                &mut const_overrides,
                &mut prim_rewrites,
                &mut st,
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
                &const_overrides,
                &prim_rewrites,
                &mut live,
                &mut dead_nodes,
                stats,
            );
        }
    }
    (aliases, dead_nodes, const_overrides, prim_rewrites)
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
        let reg = &src.regions.as_slice()[rid.index()];
        for &nid in &reg.nodes {
            let kind = src.nodes.as_slice()[nid.index()].kind;
            for_each_child_region(src, kind, |child| stack.push((child, false)));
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
            let reg = &src.regions.as_slice()[rid.index()];
            for &nid in &reg.nodes {
                let kind = src.nodes.as_slice()[nid.index()].kind;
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
    reason = "backward region liveness sweep with @cryptosafe barrier"
)]
fn mark_dead_nodes_in_region(
    src: &ZirModule,
    rid: RegionId,
    topo_nodes: &[NodeId],
    is_crypto: bool,
    aliases: &FastHashMap<ValueId, ValueId>,
    const_overrides: &FastHashMap<NodeId, ConstVal>,
    prim_rewrites: &FastHashMap<NodeId, PrimRewrite>,
    live: &mut FastHashSet<ValueId>,
    dead_nodes: &mut FastHashSet<NodeId>,
    stats: &mut AdOptStats,
) {
    let reg = &src.regions.as_slice()[rid.index()];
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
            if let Some(rw) = prim_rewrites.get(&nid) {
                live.insert(resolve_alias(aliases, rw.lhs));
                if let Some(r) = rw.rhs {
                    live.insert(resolve_alias(aliases, r));
                }
            } else if !const_overrides.contains_key(&nid) {
                for &iv in src.node_inputs(nid).unwrap_or(&[]) {
                    live.insert(resolve_alias(aliases, iv));
                }
            }
        } else {
            dead_nodes.insert(nid);
            stats.dead_nodes_eliminated += 1;
        }
    }
}
