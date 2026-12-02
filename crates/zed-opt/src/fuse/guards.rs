//! Soundness, purity, IEEE-754, associativity, `--debug` location-preservation,
//! escape, and Entry-10 `is_affine` guards for Weld builder loop fusion
//! (`design/05-03` §1, §4.3, §8).

use zed_ds::Id;
use zed_hash::FxHashSet;
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, NodeRemapInfo, PrimOp, Purity, RegionId, ValueId,
    ZirModule, ZirType, ZirWitnessDetail,
};

use crate::fold_plan::{Determinism, classify_monoid};
use crate::fold_plan_zir::{carrier_of, monoid_op_of};
use crate::laws::OptLevel;
use crate::laws::guards::{
    is_float_type, is_pure_total_node, lambda_body_of, proved_nonzero_int, region_cannot_fail,
    static_failure_atom, type_admits_atom,
};
use crate::laws::index::ModuleIndex;

use super::FuseConfig;
use super::analyze_loop::{node_ins, node_outs, resolve_param_alias};
use super::prune::collect_child_regions;

/// Layout bijection & Entry-10 `is_affine` classification across a fused pipeline.
#[derive(Clone, Copy)]
pub(crate) struct LayoutFlags {
    pub(crate) has_bijection: bool,
    pub(crate) is_affine: bool,
    pub(crate) linear_stride_eligible: bool,
}

impl LayoutFlags {
    pub(crate) const fn none() -> Self {
        Self {
            has_bijection: false,
            is_affine: true,
            linear_stride_eligible: true,
        }
    }

    pub(crate) fn merge(&mut self, other: Self) {
        self.has_bijection |= other.has_bijection;
        self.is_affine &= other.is_affine;
        self.linear_stride_eligible &= other.linear_stride_eligible;
    }
}

/// Returns `true` iff Weld fusion is allowed under `--debug` (`design/05-03 §8`).
pub(crate) const fn debug_fusion_allowed(config: &FuseConfig) -> bool {
    !matches!(config.opt_level, OptLevel::Fast)
}

/// Evaluates §4.3 `is_affine` layout flags for one `Reindex` node.
///
/// Explicitly calls [`zed_zir::NodeRemapInfo::is_affine_layout_bijection`] so
/// non-affine Entry-10 GF(2) XOR bit-swizzles ALWAYS set `is_affine = false`
/// and `linear_stride_eligible = false`.
pub(crate) fn remap_layout_flags(info: &NodeRemapInfo) -> LayoutFlags {
    let has_bij = info.is_layout_bijection();
    let affine_bij = info.is_affine_layout_bijection();
    if has_bij {
        LayoutFlags {
            has_bijection: true,
            is_affine: affine_bij,
            linear_stride_eligible: affine_bij,
        }
    } else {
        let cert_affine = info
            .cert
            .as_ref()
            .is_none_or(zed_zir::ZirInjectivityCert::is_affine);
        LayoutFlags {
            has_bijection: false,
            is_affine: cert_affine,
            linear_stride_eligible: cert_affine,
        }
    }
}

/// Returns `true` iff `info` proves a strictly increasing integer key map
/// preserving canonical ascending key order (`Identity` or `MonotoneIntAffine`
/// with `slope > 0`). Non-monotone or reordering remaps (Entry-10 XOR swizzle,
/// negative slope, `TuplePermute`) return `false`.
pub(crate) fn reindex_is_strictly_order_preserving(
    module: &ZirModule,
    src: ValueId,
    info: &NodeRemapInfo,
) -> bool {
    let src_has_int_keys = matches!(
        module.edge_fact(src).map(|f| &f.ty),
        Some(ZirType::Array(_) | ZirType::Range(_))
    );
    if !src_has_int_keys {
        return false;
    }
    match info.cert.as_ref().map(|c| &c.detail) {
        Some(ZirWitnessDetail::Identity) => true,
        Some(ZirWitnessDetail::MonotoneIntAffine { slope, .. }) => slope.is_positive(),
        _ => false,
    }
}

/// Returns `true` iff `scan_nid` (`PrimOp::PrefixScan`) may be lowered into a
/// sequential left-to-right `Theta` loop without violating strict IEEE-754
/// rounding or non-associative `#canonicalTree`/`#parallel` scan semantics.
pub(crate) fn prefix_scan_sound_to_sequentialize(
    module: &ZirModule,
    idx: &ModuleIndex,
    scan_nid: NodeId,
    config: &FuseConfig,
) -> bool {
    let inputs = node_ins(module, scan_nid);
    let outputs = node_outs(module, scan_nid);
    let Some(flags) = inputs.get(1).and_then(|&v| const_i64_val(module, idx, v)) else {
        return false;
    };
    let dir = flags & 3;
    let strategy = (flags >> 2) & 3;
    let has_init = (flags & 16) != 0;
    let fast_op = (flags >> 5) & 0x1F;
    let allow_atom_acc = (flags & 1024) != 0;
    if dir > 1 || strategy > 2 || !has_init || fast_op != 0 || allow_atom_acc {
        return false;
    }
    if strategy == 0 {
        return true;
    }
    if config.determinism != Determinism::Nondeterministic {
        let out_float = outputs
            .first()
            .and_then(|&v| module.edge_fact(v))
            .is_some_and(|f| is_float_type(&f.ty));
        let src_float = inputs
            .first()
            .and_then(|&v| module.edge_fact(v))
            .is_some_and(|f| is_float_type(&f.ty));
        let init_float = inputs
            .get(3)
            .and_then(|&v| module.edge_fact(v))
            .is_some_and(|f| is_float_type(&f.ty));
        if out_float || src_float || init_float {
            return false;
        }
    }
    inputs
        .get(2)
        .zip(inputs.get(3))
        .is_some_and(|(&step_fn, &init)| {
            step_lambda_is_proved_associative(module, idx, step_fn, init, config)
        })
}

fn step_lambda_is_proved_associative(
    module: &ZirModule,
    idx: &ModuleIndex,
    step_fn: ValueId,
    init: ValueId,
    config: &FuseConfig,
) -> bool {
    step_lambda_monoid_ok(module, idx, step_fn, init, config).unwrap_or(false)
}

fn step_lambda_monoid_ok(
    module: &ZirModule,
    idx: &ModuleIndex,
    step_fn: ValueId,
    init: ValueId,
    config: &FuseConfig,
) -> Option<bool> {
    let body = lambda_body_of(module, idx, step_fn)?;
    let reg = module.regions.get(body)?;
    if reg.params.len() != 2 || reg.results.len() != 1 {
        return Some(false);
    }
    let op_nid = idx.producer(reg.results[0])?;
    let NodeKind::Prim(prim) = module.nodes.get(op_nid)?.kind else {
        return Some(false);
    };
    let ins = node_ins(module, op_nid);
    if ins.len() != 2 {
        return Some(false);
    }
    let a = resolve_param_alias(module, idx, reg, ins[0]);
    let b = resolve_param_alias(module, idx, reg, ins[1]);
    let uses_both =
        (a == reg.params[0] && b == reg.params[1]) || (a == reg.params[1] && b == reg.params[0]);
    if !uses_both {
        return Some(false);
    }
    let carrier = carrier_of(&module.edge_fact(init)?.ty)?;
    if module
        .edge_fact(reg.results[0])
        .and_then(|f| carrier_of(&f.ty))
        != Some(carrier)
    {
        return Some(false);
    }
    let op = monoid_op_of(prim)?;
    Some(classify_monoid(op, carrier).is_ok_and(|spec| {
        (spec.props.associative && spec.props.exact)
            || config.determinism == Determinism::Nondeterministic
    }))
}

/// Returns the constant `i64` payload of `vid`, if any.
pub(crate) fn const_i64_val(module: &ZirModule, idx: &ModuleIndex, vid: ValueId) -> Option<i64> {
    match idx.const_of(module, vid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

/// Returns `true` iff `vid` is statically proved `>= 1` (interval lower bound
/// `>= 1`, or `ArrayLen` of a non-empty `ArrayMake`).
pub(crate) fn proved_positive_int(module: &ZirModule, idx: &ModuleIndex, vid: ValueId) -> bool {
    if module
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref())
        .and_then(|iv| iv.lo.as_ref())
        .is_some_and(|lo| *lo >= Int::one())
    {
        return true;
    }
    if let Some(len_nid) = idx.producer(vid)
        && matches!(
            module.nodes.get(len_nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayLen))
        )
        && let Some(&arr_v) = node_ins(module, len_nid).first()
        && let Some(arr_nid) = idx.producer(arr_v)
        && matches!(
            module.nodes.get(arr_nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayMake))
        )
    {
        return !node_ins(module, arr_nid).is_empty();
    }
    false
}

/// Returns `true` iff `vid` has exactly `internal_uses` total uses across all
/// nodes, region results, and `module.keypaths` (strictly `O(1)` via `idx.use_counts`).
pub(crate) fn value_exclusively_consumed(
    idx: &ModuleIndex,
    vid: ValueId,
    internal_uses: u32,
) -> bool {
    idx.use_counts.get(vid.index()).copied().unwrap_or(0) == internal_uses
}

/// Returns `true` iff `region` (and all nested child regions) is pure,
/// port-free, and failure-safe for Weld fusion, permitting ONLY explicitly
/// whitelisted structural loop prims in `allowed_special_prims` and verified
/// `#notFound`-catching `ElseHandle` nodes in `allowed_else_handles`.
pub(crate) fn region_is_fuse_safe(
    module: &ZirModule,
    idx: &ModuleIndex,
    root: RegionId,
    allowed_special_prims: &[NodeId],
    allowed_else_handles: &[NodeId],
    allow_inner_theta: Option<RegionId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        for &nid in &reg.nodes {
            if !node_is_fuse_safe(
                module,
                idx,
                nid,
                allowed_special_prims,
                allowed_else_handles,
                allow_inner_theta,
                &mut stack,
            ) {
                return false;
            }
        }
    }
    true
}

fn node_is_fuse_safe(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    allowed_special_prims: &[NodeId],
    allowed_else_handles: &[NodeId],
    allow_inner_theta: Option<RegionId>,
    child_stack: &mut Vec<RegionId>,
) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    let is_special_prim = allowed_special_prims.contains(&nid);
    let is_allowed_else = allowed_else_handles.contains(&nid);
    for &out_v in node_outs(module, nid) {
        let Some(fact) = module.edge_fact(out_v) else {
            return false;
        };
        if fact.purity != Purity::Pure {
            return false;
        }
        // Only whitelisted structural prims (e.g. guarded MapGet inside ElseHandle) may emit
        // atom-admitting values; ElseHandle's OWN outputs must NEVER admit unhandled failure atoms.
        if !is_special_prim
            && (static_failure_atom(module, idx, out_v).is_some() || type_admits_atom(&fact.ty))
        {
            return false;
        }
    }
    match node.kind {
        NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::PortCall { .. } => false,
        NodeKind::Lambda { body, .. } => {
            child_stack.push(body);
            true
        }
        NodeKind::Theta { body } => {
            if allow_inner_theta == Some(body) {
                child_stack.push(body);
                true
            } else {
                false
            }
        }
        NodeKind::Gamma { branches } => {
            child_stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
            true
        }
        NodeKind::ElseHandle { .. } => {
            if !is_allowed_else {
                return false;
            }
            collect_child_regions(module, nid, child_stack);
            true
        }
        NodeKind::Apply { target } => apply_is_fuse_safe(module, idx, nid, target),
        NodeKind::Prim(op) => is_special_prim || prim_is_fuse_safe(module, idx, nid, op),
    }
}

fn apply_is_fuse_safe(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    target: ApplyTarget,
) -> bool {
    match target {
        ApplyTarget::Direct(fid) => module
            .funcs
            .get(fid)
            .is_some_and(|f| fuse_region_cannot_fail(module, idx, f.body)),
        ApplyTarget::Indirect => node_ins(module, nid)
            .first()
            .copied()
            .and_then(|callee| lambda_body_of(module, idx, callee))
            .is_some_and(|body| fuse_region_cannot_fail(module, idx, body)),
    }
}

fn prim_is_fuse_safe(module: &ZirModule, idx: &ModuleIndex, nid: NodeId, op: PrimOp) -> bool {
    if matches!(
        op,
        PrimOp::Reindex | PrimOp::Group | PrimOp::Discard | PrimOp::Classes
    ) {
        return idx
            .remap_of(module, nid)
            .is_some_and(|info| !info.may_collide)
            && node_ins(module, nid)
                .iter()
                .skip(1)
                .all(|&f| fuse_lambda_cannot_fail(module, idx, f));
    }
    if op == PrimOp::SeqSort {
        return node_ins(module, nid)
            .get(2)
            .is_none_or(|&kf| fuse_lambda_cannot_fail(module, idx, kf));
    }
    if is_pure_total_node(module, idx, nid) {
        return true;
    }
    if matches!(op, PrimOp::Div | PrimOp::Mod)
        && let Some(&rhs) = node_ins(module, nid).get(1)
    {
        return proved_nonzero_int(module, idx, rhs).is_some();
    }
    false
}

/// Iteratively checks that `root` (and any outer lambdas referenced by nested
/// `Reindex`/`Group`/`Discard`/`Classes`/`SeqSort` ops) satisfies
/// `region_cannot_fail`, matching `zed-verify::fuse_check::guards`.
pub(crate) fn fuse_region_cannot_fail(
    module: &ZirModule,
    idx: &ModuleIndex,
    root: RegionId,
) -> bool {
    let mut seen = FxHashSet::default();
    seen.insert(root);
    let mut pending = vec![root];
    let mut regions = Vec::new();
    while let Some(body) = pending.pop() {
        if !region_cannot_fail(module, idx, body) {
            return false;
        }
        regions.clear();
        regions.push(body);
        while let Some(rid) = regions.pop() {
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    queue_outer_lambda_args(module, idx, nid, &mut seen, &mut pending);
                    collect_child_regions(module, nid, &mut regions);
                }
            }
        }
    }
    true
}

fn fuse_lambda_cannot_fail(module: &ZirModule, idx: &ModuleIndex, val: ValueId) -> bool {
    lambda_body_of(module, idx, val).is_some_and(|root| fuse_region_cannot_fail(module, idx, root))
}

fn queue_outer_lambda_args(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
    seen: &mut FxHashSet<RegionId>,
    pending: &mut Vec<RegionId>,
) {
    let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
        return;
    };
    let args: &[ValueId] = match op {
        PrimOp::Reindex | PrimOp::Group | PrimOp::Discard | PrimOp::Classes => {
            node_ins(module, nid).get(1..).unwrap_or(&[])
        }
        PrimOp::SeqSort => node_ins(module, nid).get(2..3).unwrap_or(&[]),
        _ => return,
    };
    for &arg in args {
        if let Some(body) = lambda_body_of(module, idx, arg)
            && seen.insert(body)
        {
            pending.push(body);
        }
    }
}

/// Iteratively checks whether `root_nid` (or any nested child region) contains
/// a `PortCall` or any non-`Purity::Pure` edge.
pub(crate) fn node_contains_impure(module: &ZirModule, root_nid: NodeId) -> bool {
    let mut regions = Vec::new();
    if check_single_impure(module, root_nid, &mut regions) {
        return true;
    }
    while let Some(rid) = regions.pop() {
        let Some(reg) = module.regions.get(rid) else {
            return true;
        };
        for &nid in &reg.nodes {
            if check_single_impure(module, nid, &mut regions) {
                return true;
            }
        }
    }
    false
}

fn check_single_impure(module: &ZirModule, nid: NodeId, child_regions: &mut Vec<RegionId>) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return true;
    };
    if matches!(node.kind, NodeKind::PortCall { .. }) {
        return true;
    }
    if node_outs(module, nid).iter().any(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity != Purity::Pure)
    }) {
        return true;
    }
    collect_child_regions(module, nid, child_regions);
    false
}
