//! Region nesting metadata, per-region topological orders, reverse-topological
//! downstream cost DP, and static value/code/domain/narrow-waist estimators.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_num::Int;
use zed_zir::{
    CostHint, DomainSummary, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueOrigin,
    ZirModule, ZirType,
};

use super::model::WaveRootSpec;

pub(super) const MAX_FINITE_LUT_CARD: u64 = 65_536;

pub(super) struct RegionMeta {
    pub(super) loop_depth: Vec<u16>,
    pub(super) in_cond: Vec<bool>,
    pub(super) in_crypto: Vec<bool>,
    pub(super) enclosing_theta: Vec<Option<NodeId>>,
    pub(super) parent_region: Vec<Option<RegionId>>,
}

struct MetaFrame {
    rid: RegionId,
    depth: u16,
    crypto: bool,
    theta: Option<NodeId>,
    parent: Option<RegionId>,
}

/// Extracts iterative region loop depth, region-local conditional kind, `@cryptosafe`
/// propagation, enclosing `Theta` owner, and parent region per region.
pub(super) fn compute_region_meta(module: &ZirModule) -> RegionMeta {
    let r_len = module.regions.len();
    let mut loop_depth = vec![0u16; r_len];
    let mut in_cond = vec![false; r_len];
    let mut in_crypto = vec![false; r_len];
    let mut enclosing_theta = vec![None; r_len];
    let mut parent_region = vec![None; r_len];

    let mut stack: Vec<MetaFrame> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.push(MetaFrame {
            rid: func.body,
            depth: 0,
            crypto: module.cryptosafe_funcs.contains(&fid),
            theta: None,
            parent: None,
        });
    }
    while let Some(fr) = stack.pop() {
        let Some(reg) = module.regions.get(fr.rid) else {
            continue;
        };
        let my_depth = if reg.kind == RegionKind::ThetaBody {
            fr.depth.saturating_add(1)
        } else {
            fr.depth
        };
        let my_cond = matches!(
            reg.kind,
            RegionKind::GammaBranch
                | RegionKind::Lambda
                | RegionKind::ElseHandler
                | RegionKind::ParBoolBranch
                | RegionKind::ParForkBranch
        );
        loop_depth[fr.rid.index()] = my_depth;
        in_cond[fr.rid.index()] = my_cond;
        in_crypto[fr.rid.index()] = fr.crypto;
        enclosing_theta[fr.rid.index()] = fr.theta;
        parent_region[fr.rid.index()] = fr.parent;

        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                push_child_meta(
                    module, nid, node.kind, fr.rid, my_depth, fr.crypto, fr.theta, &mut stack,
                );
            }
        }
    }
    RegionMeta {
        loop_depth,
        in_cond,
        in_crypto,
        enclosing_theta,
        parent_region,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "propagates inherited region nesting depth, cryptosafe, theta owner, and parent metadata"
)]
fn push_child_meta(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    parent_rid: RegionId,
    depth: u16,
    crypto: bool,
    theta: Option<NodeId>,
    stack: &mut Vec<MetaFrame>,
) {
    let mut push = |rid, c_depth, c_crypto, c_theta| {
        stack.push(MetaFrame {
            rid,
            depth: c_depth,
            crypto: c_crypto,
            theta: c_theta,
            parent: Some(parent_rid),
        });
    };
    match kind {
        NodeKind::Theta { body } => push(body, depth, crypto, Some(nid)),
        NodeKind::Lambda { body, .. } => push(body, 0, crypto, None),
        NodeKind::Gamma { branches }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, depth, crypto, theta);
            }
        }
        NodeKind::ParFork { branches, .. } => {
            let child_crypto =
                crypto || module.par_fork_plan_for(nid).is_some_and(|p| p.cryptosafe);
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, depth, child_crypto, theta);
            }
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => {
            let child_crypto = crypto || full_scan;
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, depth, child_crypto, theta);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push(body, depth, crypto, theta);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                push(arm.handler, depth, crypto, theta);
            }
            if let Some(def) = default_arm {
                push(def, depth, crypto, theta);
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

/// Computes intra-region topological node orders in linear `O(V + E)` time.
pub(super) fn compute_region_topo_orders(module: &ZirModule) -> Vec<Vec<NodeId>> {
    let mut local_pos = vec![u32::MAX; module.nodes.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for (idx, &nid) in reg.nodes.iter().enumerate() {
            local_pos[nid.index()] = idx as u32;
        }
    }
    let mut orders = Vec::with_capacity(module.regions.len());
    for (rid, reg) in module.regions.iter_enumerated() {
        let mut gb = DiGraphBuilder::with_nodes(reg.nodes.len());
        for (u_idx, &nid) in reg.nodes.iter().enumerate() {
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(def) = module.values.get(inp)
                    && def.region == rid
                    && let ValueOrigin::NodeOutput { node: src, .. } = def.origin
                {
                    let s_pos = local_pos[src.index()];
                    if s_pos != u32::MAX {
                        gb.add_edge(DsNodeId(s_pos), DsNodeId(u_idx as u32));
                    }
                }
            }
        }
        let sorted = topo_sort(&gb.build()).unwrap_or_default();
        orders.push(sorted.into_iter().map(|d| reg.nodes[d.index()]).collect());
    }
    orders
}

/// Reverse-topological DP accumulating bounded downstream evaluation cost per node.
pub(super) fn compute_downstream_costs(
    module: &ZirModule,
    region_topo_orders: &[Vec<NodeId>],
    node_costs: &[u64],
) -> Vec<u64> {
    let mut downstream = vec![0u64; module.nodes.len()];
    let mut srcs: Vec<NodeId> = Vec::new();
    for (rid, order) in region_topo_orders.iter().enumerate() {
        let rid = RegionId(rid as u32);
        let region_total = order
            .iter()
            .fold(0u64, |acc, &n| acc.saturating_add(node_costs[n.index()]));
        for &nid in order.iter().rev() {
            let my_total = node_costs[nid.index()].saturating_add(downstream[nid.index()]);
            srcs.clear();
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(def) = module.values.get(inp)
                    && def.region == rid
                    && let ValueOrigin::NodeOutput { node: src, .. } = def.origin
                {
                    srcs.push(src);
                }
            }
            srcs.sort_unstable();
            srcs.dedup();
            for &src in &srcs {
                downstream[src.index()] = downstream[src.index()]
                    .saturating_add(my_total)
                    .min(region_total);
            }
        }
    }
    downstream
}

/// Estimates static abstract evaluation cycles $C_{\text{eval}}(G)$ from explicit
/// overrides, [`CostHint`], or [`NodeKind`]/[`PrimOp`].
pub(super) fn estimate_node_eval_cost(module: &ZirModule, nid: NodeId, spec: &WaveRootSpec) -> u64 {
    if let Some(&explicit) = spec.explicit_node_costs.get(&nid) {
        return explicit;
    }
    if let Some(out0) = module.node_outputs(nid).and_then(|o| o.first()).copied()
        && let Some(fact) = module.edge_fact(out0)
        && let Some(hint_cost) = cost_from_hint(fact)
    {
        return hint_cost;
    }
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return) | None => 1,
        Some(NodeKind::Prim(op)) => prim_default_cost(op),
        Some(NodeKind::Apply { .. }) => 128,
        Some(NodeKind::Theta { .. }) => 256,
        Some(
            NodeKind::Gamma { .. }
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. }
            | NodeKind::ElseHandle { .. }
            | NodeKind::Lambda { .. },
        ) => 16,
        Some(NodeKind::PortCall { .. }) => 512,
    }
}

fn cost_from_hint(fact: &EdgeFact) -> Option<u64> {
    match fact.cost {
        CostHint::Unknown => None,
        CostHint::Constant(c) => Some(c),
        CostHint::Linear => Some(256),
        CostHint::LinearLog => Some(1_024),
        CostHint::Bounded { work, .. } => Some(work),
        CostHint::WorkSpan { work_ub, .. } => Some(work_ub),
    }
}

const fn prim_default_cost(op: PrimOp) -> u64 {
    match op {
        PrimOp::Add
        | PrimOp::Sub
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
        | PrimOp::Shl
        | PrimOp::Shr
        | PrimOp::TupleGet(_)
        | PrimOp::ArrayLen
        | PrimOp::MapLen
        | PrimOp::SetLen
        | PrimOp::BytesLen
        | PrimOp::StrLen
        | PrimOp::StrByteLen
        | PrimOp::CastToF64
        | PrimOp::CastToF32
        | PrimOp::CastFloatFormat
        | PrimOp::RangeLen
        | PrimOp::AtomTag
        | PrimOp::AtomPayload
        | PrimOp::AtomIs(_)
        | PrimOp::IsAnyAtom
        | PrimOp::RecordGet(_) => 2,
        PrimOp::Mul => 4,
        PrimOp::Div | PrimOp::Mod | PrimOp::Pow => 24,
        PrimOp::Reindex
        | PrimOp::Group
        | PrimOp::Discard
        | PrimOp::MapInverse
        | PrimOp::MapImage
        | PrimOp::Classes
        | PrimOp::SeqSort
        | PrimOp::SeqChunkBy
        | PrimOp::PrefixScan
        | PrimOp::Join3
        | PrimOp::JoinDiff
        | PrimOp::JoinNWay
        | PrimOp::CollPartWin => 256,
        _ => 16,
    }
}

/// Estimates serialized or resident value footprint $S_{\text{val}}(G)$ in bytes.
pub(super) fn estimate_value_bytes(module: &ZirModule, nid: NodeId) -> u64 {
    let Some(fact) = module
        .node_outputs(nid)
        .and_then(|o| o.first())
        .and_then(|&v| module.edge_fact(v))
    else {
        return 16;
    };
    match &fact.ty {
        ZirType::Unit
        | ZirType::Bool
        | ZirType::F32
        | ZirType::Atom(Some(_))
        | ZirType::State(_) => 8,
        ZirType::Int | ZirType::F64 | ZirType::Rat => 16,
        ZirType::Tuple(xs) => 24u64.saturating_add((xs.len() as u64).saturating_mul(16)),
        ZirType::Record(fs) => 32u64.saturating_add((fs.len() as u64).saturating_mul(16)),
        ZirType::Str | ZirType::Bytes => 64,
        ZirType::Array(_) | ZirType::Map(_, _) | ZirType::Set(_) | ZirType::Range(_) => 256,
        ZirType::Function { .. } => 48,
        ZirType::Unknown | ZirType::Atom(None) | ZirType::Union(_) => 32,
    }
}

/// Estimates unspecialized machine-code footprint $S_{\text{code}}(G)$ in bytes.
pub(super) const fn estimate_code_bytes(kind: NodeKind) -> u64 {
    match kind {
        NodeKind::Const(_) => 16,
        NodeKind::Prim(_) => 24,
        _ => 40,
    }
}

/// Estimates finite input domain cardinality $K(G)$ for Rule-2B Jones's trick LUTs.
pub(super) fn estimate_domain_card(
    module: &ZirModule,
    nid: NodeId,
    spec: &WaveRootSpec,
) -> Option<u64> {
    if let Some(&card) = spec.finite_domain_cards.get(&nid) {
        return Some(card);
    }
    let inputs = module.node_inputs(nid)?;
    if inputs.is_empty() {
        return None;
    }
    let mut prod = 1u64;
    for &inp in inputs {
        let fact = module.edge_fact(inp)?;
        let c = value_domain_card(&fact.ty, fact.domain.as_ref())?;
        prod = prod.checked_mul(c)?;
        if prod > MAX_FINITE_LUT_CARD {
            return None;
        }
    }
    Some(prod)
}

fn value_domain_card(ty: &ZirType, dom: Option<&DomainSummary>) -> Option<u64> {
    if let Some(d) = dom {
        if let Some(fs) = &d.finite_set
            && !fs.is_empty()
        {
            return Some(fs.len() as u64);
        }
        if let Some(iv) = &d.interval
            && let (Some(lo), Some(hi)) = (&iv.lo, &iv.hi)
            && hi >= lo
        {
            let span = hi.sub(lo).add(&Int::from(1));
            if let Some(s) = span.as_small()
                && s > 0
                && (s as u64) <= MAX_FINITE_LUT_CARD
            {
                return Some(s as u64);
            }
        }
    }
    match ty {
        ZirType::Bool => Some(2),
        ZirType::Unit => Some(1),
        _ => None,
    }
}

/// Returns `true` when `nid` is an explicit or structural narrow-waist early-cutoff boundary.
pub(super) fn is_narrow_waist(module: &ZirModule, nid: NodeId, spec: &WaveRootSpec) -> bool {
    if spec.narrow_waist_nodes.contains(&nid) {
        return true;
    }
    let out_small = module
        .node_outputs(nid)
        .and_then(|o| o.first())
        .and_then(|&v| module.edge_fact(v))
        .is_some_and(|f| matches!(f.ty, ZirType::Bool | ZirType::Int | ZirType::Atom(_)));
    if !out_small {
        return false;
    }
    module.node_inputs(nid).unwrap_or(&[]).iter().any(|&v| {
        module.edge_fact(v).is_some_and(|f| {
            matches!(
                f.ty,
                ZirType::Str
                    | ZirType::Bytes
                    | ZirType::Array(_)
                    | ZirType::Map(_, _)
                    | ZirType::Set(_)
                    | ZirType::Record(_)
                    | ZirType::Tuple(_)
            )
        })
    })
}

/// Returns `true` when `kind` can produce a failure atom (e.g., `#divByZero`/`#outOfBounds`).
pub(super) const fn is_fallible_node(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Prim(op) => matches!(
            op,
            PrimOp::Div
                | PrimOp::Mod
                | PrimOp::ArrayGet
                | PrimOp::ArrayPop
                | PrimOp::ArraySet
                | PrimOp::MapGet
                | PrimOp::BytesGet
                | PrimOp::StrFromCodepoint
                | PrimOp::StrCharAt
                | PrimOp::StrByteAt
                | PrimOp::CodecApply
                | PrimOp::RtCompile
                | PrimOp::GrammarParse
                | PrimOp::GrammarSerialize
                | PrimOp::GrammarParseRecover
                | PrimOp::StoreOp
                | PrimOp::StrFromBytes
                | PrimOp::CastToInt
                | PrimOp::RangeGet
                | PrimOp::MapInverse
                | PrimOp::WriteHoleSlot
        ),
        NodeKind::Apply { .. } => true,
        _ => false,
    }
}
