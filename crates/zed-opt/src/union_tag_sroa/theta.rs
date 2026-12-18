//! `Theta` loop-carried 2-variant scalar+atom union SROA analysis (`O(|V| + |E|)`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_zir::{
    EdgeFact, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::wave_o8_util::{push_child_regions, value_used_in_region_tree};

use super::UnionTagSroaReport;
use super::analyze::{
    ScalarAtomUnion, ScalarKind, TagTestKind, UnionUsePlan, classify_scalar_atom_union,
    collect_union_uses, const_or_typed_atom, is_known_scalar, join_scalar_fact, subtree_blocked,
};
use super::theta_emit::apply_theta_union_plans;

#[derive(Clone, Copy)]
pub(crate) enum ArmSource {
    KnownAtom,
    KnownScalar(ValueId),
    SelfParam,
}

pub(crate) enum NextUnionPlan {
    SelfParam,
    KnownAtom,
    KnownScalar(ValueId),
    GammaJoin {
        gamma_nid: NodeId,
        arms: Vec<(RegionId, ArmSource)>,
    },
}

pub(crate) struct ThetaSlotPlan {
    pub(crate) slot: usize,
    pub(crate) union: ScalarAtomUnion,
    pub(crate) scalar_fact: EdgeFact,
    pub(crate) refined_scalars: Vec<ValueId>,
    pub(crate) next: NextUnionPlan,
    pub(crate) body_uses: UnionUsePlan,
    pub(crate) exit_uses: Option<UnionUsePlan>,
    pub(crate) exit_used: bool,
}

/// Attempts to split all qualifying 2-variant scalar+atom union slots carried by
/// `theta_nid` into unboxed `(has_val: bool, payload: scalar)` register pairs.
pub(crate) fn split_theta_unions(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    in_crypto: &[bool],
    report: &mut UnionTagSroaReport,
) {
    if subtree_blocked(module, body_rid, in_crypto) {
        return;
    }
    let plans = detect_theta_union_plans(module, parent_rid, theta_nid, body_rid, in_crypto);
    if !plans.is_empty() {
        apply_theta_union_plans(module, parent_rid, theta_nid, body_rid, plans, report);
    }
}

fn detect_theta_union_plans(
    module: &ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    in_crypto: &[bool],
) -> Vec<ThetaSlotPlan> {
    let (Some(ins), Some(outs), Some(body)) = (
        module.node_inputs(theta_nid),
        module.node_outputs(theta_nid),
        module.regions.get(body_rid),
    ) else {
        return Vec::new();
    };
    let k = ins.len();
    if k == 0 || outs.len() != k || body.params.len() != k || body.results.len() != k + 1 {
        return Vec::new();
    }
    (0..k)
        .filter_map(|slot| {
            analyze_slot(
                module,
                parent_rid,
                body_rid,
                slot,
                (
                    ins[slot],
                    body.params[slot],
                    body.results[slot + 1],
                    outs[slot],
                ),
                in_crypto,
            )
        })
        .collect()
}

fn analyze_slot(
    module: &ZirModule,
    parent_rid: RegionId,
    body_rid: RegionId,
    slot: usize,
    (init_v, param_v, next_v, exit_v): (ValueId, ValueId, ValueId, ValueId),
    in_crypto: &[bool],
) -> Option<ThetaSlotPlan> {
    let union = classify_scalar_atom_union(module.edge_fact(param_v)?)?;
    if module.edge_fact(exit_v)?.purity != Purity::Pure {
        return None;
    }
    let (next, exempt_brs, mut samples, refined_scalars) =
        classify_next_union(module, body_rid, param_v, next_v, union, in_crypto)?;
    let body_uses = collect_union_uses(
        module,
        body_rid,
        param_v,
        union,
        in_crypto,
        true,
        &exempt_brs,
    )?;
    if is_known_scalar(module, init_v, union.scalar) {
        samples.push(init_v);
    }
    let scalar_fact = join_scalar_fact(module, union.scalar, &samples);
    let exit_used = value_used_in_region_tree(module, parent_rid, exit_v);
    let exit_uses = exit_used
        .then(|| collect_union_uses(module, parent_rid, exit_v, union, in_crypto, false, &[]))
        .flatten();
    Some(ThetaSlotPlan {
        slot,
        union,
        scalar_fact,
        refined_scalars,
        next,
        body_uses,
        exit_uses,
        exit_used,
    })
}

type NextUnionAnalysis = (NextUnionPlan, Vec<RegionId>, Vec<ValueId>, Vec<ValueId>);

fn classify_next_union(
    module: &ZirModule,
    body_rid: RegionId,
    param_v: ValueId,
    next_v: ValueId,
    union: ScalarAtomUnion,
    in_crypto: &[bool],
) -> Option<NextUnionAnalysis> {
    if next_v == param_v {
        return Some((NextUnionPlan::SelfParam, Vec::new(), Vec::new(), Vec::new()));
    }
    if const_or_typed_atom(module, next_v) == Some(union.atom) {
        return Some((NextUnionPlan::KnownAtom, Vec::new(), Vec::new(), Vec::new()));
    }
    if is_known_scalar(module, next_v, union.scalar) {
        return Some((
            NextUnionPlan::KnownScalar(next_v),
            Vec::new(),
            vec![next_v],
            Vec::new(),
        ));
    }
    let def = module.values.get(next_v)?;
    let ValueOrigin::NodeOutput {
        node: g_nid,
        index: 0,
    } = def.origin
    else {
        return None;
    };
    let NodeKind::Gamma { branches } = module.nodes.get(g_nid)?.kind else {
        return None;
    };
    if def.region != body_rid
        || module.node_outputs(g_nid)?.len() != 1
        || count_uses_in_region(module, body_rid, next_v) != 1
    {
        return None;
    }
    let brs = module.gamma_branches(branches)?;
    let g_ins = module.node_inputs(g_nid)?;
    let (arms, samples, refined) =
        classify_gamma_next_arms(module, brs, g_ins, param_v, union, in_crypto)?;
    (!arms.is_empty()).then_some((
        NextUnionPlan::GammaJoin {
            gamma_nid: g_nid,
            arms,
        },
        brs.to_vec(),
        samples,
        refined,
    ))
}

type GammaArmResult = (Vec<(RegionId, ArmSource)>, Vec<ValueId>, Vec<ValueId>);

fn classify_gamma_next_arms(
    module: &ZirModule,
    brs: &[RegionId],
    g_ins: &[ValueId],
    param_v: ValueId,
    union: ScalarAtomUnion,
    in_crypto: &[bool],
) -> Option<GammaArmResult> {
    let mut root_aliases = FastHashSet::default();
    root_aliases.insert(param_v);
    let pred_kind = g_ins
        .first()
        .and_then(|&pv| classify_pred_tag_test(module, pv, &root_aliases, union.atom, 0));
    let (mut arms, mut samples, mut refined) =
        (Vec::with_capacity(brs.len()), Vec::new(), Vec::new());
    for (bidx, &br) in brs.iter().enumerate() {
        if in_crypto.get(br.index()).copied().unwrap_or(false) {
            return None;
        }
        let breg = module.regions.get(br)?;
        if breg.results.len() != 1 {
            return None;
        }
        let rv = breg.results[0];
        let br_aliases = extend_gamma_aliases(&root_aliases, g_ins, &breg.params);
        let br_scalar_guarded = is_scalar_guarded_branch(brs.len(), pred_kind, bidx);
        let src = if const_or_typed_atom(module, rv) == Some(union.atom) {
            ArmSource::KnownAtom
        } else if is_known_scalar(module, rv, union.scalar) {
            samples.push(rv);
            ArmSource::KnownScalar(rv)
        } else if br_aliases.contains(&rv) && !br_scalar_guarded {
            ArmSource::SelfParam
        } else if is_proven_scalar_expr(
            module,
            rv,
            union,
            &br_aliases,
            br_scalar_guarded,
            &mut refined,
            0,
        ) {
            samples.push(rv);
            ArmSource::KnownScalar(rv)
        } else {
            return None;
        };
        arms.push((br, src));
    }
    Some((arms, samples, refined))
}

fn extend_gamma_aliases(
    aliases: &FastHashSet<ValueId>,
    g_ins: &[ValueId],
    bparams: &[ValueId],
) -> FastHashSet<ValueId> {
    let mut out = aliases.clone();
    for (j, &iv) in g_ins.iter().skip(1).enumerate() {
        if aliases.contains(&iv)
            && let Some(&bp) = bparams.get(j)
        {
            out.insert(bp);
        }
    }
    out
}

const fn is_scalar_guarded_branch(
    branch_count: usize,
    pred_kind: Option<TagTestKind>,
    bidx: usize,
) -> bool {
    branch_count == 2
        && matches!(
            (pred_kind, bidx),
            (Some(TagTestKind::IsAtom), 0) | (Some(TagTestKind::IsScalar), 1)
        )
}

fn classify_pred_tag_test(
    module: &ZirModule,
    pred_v: ValueId,
    aliases: &FastHashSet<ValueId>,
    atom: SymId,
    depth: u8,
) -> Option<TagTestKind> {
    if depth >= 4 {
        return None;
    }
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(pred_v)?.origin else {
        return None;
    };
    let kind = module.nodes.get(node)?.kind;
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match (kind, ins) {
        (NodeKind::Prim(PrimOp::AtomIs(sym)), &[v]) if sym == atom && aliases.contains(&v) => {
            Some(TagTestKind::IsAtom)
        }
        (NodeKind::Prim(PrimOp::IsAnyAtom), &[v]) if aliases.contains(&v) => {
            Some(TagTestKind::IsAtom)
        }
        (NodeKind::Prim(PrimOp::Eq), &[a, b])
            if (aliases.contains(&a) && const_or_typed_atom(module, b) == Some(atom))
                || (aliases.contains(&b) && const_or_typed_atom(module, a) == Some(atom)) =>
        {
            Some(TagTestKind::IsAtom)
        }
        (NodeKind::Prim(PrimOp::Ne), &[a, b])
            if (aliases.contains(&a) && const_or_typed_atom(module, b) == Some(atom))
                || (aliases.contains(&b) && const_or_typed_atom(module, a) == Some(atom)) =>
        {
            Some(TagTestKind::IsScalar)
        }
        (NodeKind::Prim(PrimOp::Not), &[arg]) => {
            match classify_pred_tag_test(module, arg, aliases, atom, depth + 1)? {
                TagTestKind::IsAtom => Some(TagTestKind::IsScalar),
                TagTestKind::IsScalar => Some(TagTestKind::IsAtom),
            }
        }
        _ => None,
    }
}

const fn prim_preserves_scalar(op: PrimOp, scalar: ScalarKind) -> bool {
    match scalar {
        ScalarKind::Int => matches!(
            op,
            PrimOp::Add
                | PrimOp::Sub
                | PrimOp::Mul
                | PrimOp::Div
                | PrimOp::Mod
                | PrimOp::Neg
                | PrimOp::Abs
                | PrimOp::BitAnd
                | PrimOp::BitOr
                | PrimOp::BitXor
                | PrimOp::Shl
                | PrimOp::Shr
        ),
        ScalarKind::F64 | ScalarKind::F32 => matches!(
            op,
            PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div | PrimOp::Neg | PrimOp::Abs
        ),
        ScalarKind::Bool => matches!(op, PrimOp::And | PrimOp::Or | PrimOp::Not),
    }
}

fn is_proven_scalar_expr(
    module: &ZirModule,
    val: ValueId,
    union: ScalarAtomUnion,
    aliases: &FastHashSet<ValueId>,
    scalar_guarded: bool,
    refined: &mut Vec<ValueId>,
    depth: u8,
) -> bool {
    if is_known_scalar(module, val, union.scalar) || (scalar_guarded && aliases.contains(&val)) {
        return true;
    }
    if depth >= 6 {
        return false;
    }
    let Some(fact) = module.edge_fact(val) else {
        return false;
    };
    if fact.purity != Purity::Pure {
        return false;
    }
    let Some(ValueOrigin::NodeOutput { node, index }) = module.values.get(val).map(|v| v.origin)
    else {
        return false;
    };
    let Some(kind) = module.nodes.get(node).map(|n| n.kind) else {
        return false;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let ok = match kind {
        NodeKind::Prim(op) if prim_preserves_scalar(op, union.scalar) && !ins.is_empty() => {
            ins.iter().all(|&iv| {
                is_proven_scalar_expr(
                    module,
                    iv,
                    union,
                    aliases,
                    scalar_guarded,
                    refined,
                    depth + 1,
                )
            })
        }
        NodeKind::Gamma { branches } => is_proven_scalar_gamma(
            module,
            branches,
            ins,
            index as usize,
            union,
            aliases,
            scalar_guarded,
            refined,
            depth,
        ),
        _ => false,
    };
    if ok && matches!(fact.ty, ZirType::Unknown | ZirType::Union(_)) {
        refined.push(val);
    }
    ok
}

#[expect(
    clippy::too_many_arguments,
    reason = "Gamma branch scalar proof recursion"
)]
fn is_proven_scalar_gamma(
    module: &ZirModule,
    branches: zed_zir::IdSpan,
    ins: &[ValueId],
    out_idx: usize,
    union: ScalarAtomUnion,
    aliases: &FastHashSet<ValueId>,
    scalar_guarded: bool,
    refined: &mut Vec<ValueId>,
    depth: u8,
) -> bool {
    let Some(brs) = module.gamma_branches(branches) else {
        return false;
    };
    let pred_kind = ins
        .first()
        .and_then(|&pv| classify_pred_tag_test(module, pv, aliases, union.atom, 0));
    !brs.is_empty()
        && brs.iter().enumerate().all(|(bidx, &br)| {
            let Some(breg) = module.regions.get(br) else {
                return false;
            };
            let Some(&rv) = breg.results.get(out_idx) else {
                return false;
            };
            let local_aliases = extend_gamma_aliases(aliases, ins, &breg.params);
            let br_guarded = scalar_guarded || is_scalar_guarded_branch(brs.len(), pred_kind, bidx);
            is_proven_scalar_expr(
                module,
                rv,
                union,
                &local_aliases,
                br_guarded,
                refined,
                depth + 1,
            )
        })
}

fn count_uses_in_region(module: &ZirModule, root: RegionId, needle: ValueId) -> usize {
    let (mut count, mut stack) = (0usize, vec![(root, false)]);
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            count += reg.results.iter().filter(|&&v| v == needle).count();
            for &nid in &reg.nodes {
                count += module
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .filter(|&&v| v == needle)
                    .count();
                if let Some(n) = module.nodes.get(nid) {
                    push_child_regions(module, n.kind, false, &mut stack);
                }
            }
        }
    }
    count
}
