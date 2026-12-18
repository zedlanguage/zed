//! Analysis and safety classification for 2-variant scalar+atom union SROA (`O(|V| + |E|)`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, NodeId, NodeKind, PrimOp, Purity, RegionId,
    ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::int_interval_prop::zir_int_closed_i128;
use crate::wave_o8_util::push_child_regions;

/// Unboxed scalar carrier supported by 2-variant scalar+atom union SROA.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ScalarKind {
    Int,
    F64,
    F32,
    Bool,
}

impl ScalarKind {
    /// Converts this scalar kind to its canonical [`ZirType`].
    #[must_use]
    pub(crate) const fn to_zir_type(self) -> ZirType {
        match self {
            Self::Int => ZirType::Int,
            Self::F64 => ZirType::F64,
            Self::F32 => ZirType::F32,
            Self::Bool => ZirType::Bool,
        }
    }

    /// Returns a zero/false dummy constant and its exact [`EdgeFact`] for the
    /// inactive (`has_val == false`) lane.
    #[must_use]
    pub(crate) fn dummy_const(self) -> (ConstVal, EdgeFact) {
        match self {
            Self::Int => (
                ConstVal::Int(Int::from(0)),
                EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
                    IntInterval::closed(Int::from(0), Int::from(0)),
                )),
            ),
            Self::F64 => (
                ConstVal::F64(CanonF64::new(0.0)),
                EdgeFact::typed(ZirType::F64),
            ),
            Self::F32 => (
                ConstVal::F32(CanonF32::new(0.0)),
                EdgeFact::typed(ZirType::F32),
            ),
            Self::Bool => (ConstVal::Bool(false), EdgeFact::typed(ZirType::Bool)),
        }
    }
}

/// Verified 2-variant pure union `{ scalar, #atom }` eligible for `(bool, scalar)` SROA.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ScalarAtomUnion {
    pub(crate) scalar: ScalarKind,
    pub(crate) atom: SymId,
}

/// Classifies `fact` as a pure 2-variant `{ scalar, #atom }` union, rejecting
/// heap types, >2 variants, untyped `#_` atoms, and impure values.
pub(crate) fn classify_scalar_atom_union(fact: &EdgeFact) -> Option<ScalarAtomUnion> {
    if fact.purity != Purity::Pure {
        return None;
    }
    let ZirType::Union(alts) = &fact.ty else {
        return None;
    };
    let mut stack: Vec<&ZirType> = alts.iter().collect();
    let mut scalar: Option<ScalarKind> = None;
    let mut atom: Option<SymId> = None;
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Union(nested) => stack.extend(nested.iter()),
            ZirType::Int => merge_scalar(&mut scalar, ScalarKind::Int)?,
            ZirType::F64 => merge_scalar(&mut scalar, ScalarKind::F64)?,
            ZirType::F32 => merge_scalar(&mut scalar, ScalarKind::F32)?,
            ZirType::Bool => merge_scalar(&mut scalar, ScalarKind::Bool)?,
            ZirType::Atom(Some(sym)) => {
                if atom.is_some_and(|prev| prev != *sym) {
                    return None;
                }
                atom = Some(*sym);
            }
            _ => return None,
        }
    }
    Some(ScalarAtomUnion {
        scalar: scalar?,
        atom: atom?,
    })
}

fn merge_scalar(slot: &mut Option<ScalarKind>, next: ScalarKind) -> Option<()> {
    if slot.is_some_and(|prev| prev != next) {
        return None;
    }
    *slot = Some(next);
    Some(())
}

/// Builds a sound scalar [`EdgeFact`] joining closed integer intervals when
/// every scalar sample in `samples` carries a closed bound.
pub(crate) fn join_scalar_fact(
    module: &ZirModule,
    scalar: ScalarKind,
    samples: &[ValueId],
) -> EdgeFact {
    let base = EdgeFact::typed(scalar.to_zir_type());
    if scalar != ScalarKind::Int || samples.is_empty() {
        return base;
    }
    let (mut lo, mut hi) = (0i128, 0i128);
    for &v in samples {
        let Some((vlo, vhi)) = zir_int_closed_i128(module, v) else {
            return base;
        };
        lo = lo.min(vlo);
        hi = hi.max(vhi);
    }
    base.with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

/// Returns `Some(sym)` when `vid` is a compile-time `ConstVal::Atom(sym)` or
/// has exact type `ZirType::Atom(Some(sym))`.
pub(crate) fn const_or_typed_atom(module: &ZirModule, vid: ValueId) -> Option<SymId> {
    if let Some(ZirType::Atom(Some(sym))) = module.edge_fact(vid).map(|f| &f.ty) {
        return Some(*sym);
    }
    let ValueOrigin::NodeOutput { node: nid, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(nid)?.kind else {
        return None;
    };
    match module.consts.get(cid)? {
        ConstVal::Atom(sym) => Some(*sym),
        _ => None,
    }
}

/// Returns `true` when `vid` is guaranteed to have exact scalar type `scalar`.
pub(crate) fn is_known_scalar(module: &ZirModule, vid: ValueId, scalar: ScalarKind) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| f.purity == Purity::Pure && f.ty == scalar.to_zir_type())
}

/// Returns `true` when `root`'s region subtree contains any `LoadParam` node or
/// any `@cryptosafe` region.
pub(crate) fn subtree_blocked(module: &ZirModule, root: RegionId, in_crypto: &[bool]) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        if in_crypto.get(rid.index()).copied().unwrap_or(false) {
            return true;
        }
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    if matches!(node.kind, NodeKind::LoadParam { .. }) {
                        return true;
                    }
                    push_child_regions(module, node.kind, false, &mut stack);
                }
            }
        }
    }
    false
}

/// Polarity of a boolean tag test on a tracked union value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TagTestKind {
    /// Evaluates to `true` when the union holds `#atom` (i.e. `!has_val`).
    IsAtom,
    /// Evaluates to `true` when the union holds the scalar payload (i.e. `has_val`).
    IsScalar,
}

/// Guard state of a tracked union value inside a region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GuardState {
    /// Both variants are still possible.
    Unguarded,
    /// Dominated by a proven `has_val == true` branch (holds scalar payload).
    Scalar,
    /// Dominated by a proven `has_val == false` branch (holds `#atom`).
    Atom,
}

/// Verified use summary for a tracked `ScalarAtomUnion` value within `scope_rid`.
#[derive(Default)]
pub(crate) struct UnionUsePlan {
    /// Tag-test nodes to fold directly onto `has_val` / `Not(has_val)`.
    pub(crate) tag_tests: Vec<(NodeId, ValueId, TagTestKind)>,
    /// Regions where tracked aliases are proven to hold the scalar payload.
    pub(crate) scalar_regions: Vec<RegionId>,
    /// Regions where tracked aliases are proven to hold `#atom`.
    pub(crate) atom_regions: Vec<RegionId>,
    /// `Gamma` forwarded input indices `(gamma_nid, input_slot, branch_params)` carrying the union.
    pub(crate) gamma_forwards: Vec<(NodeId, usize, Vec<ValueId>)>,
    /// All SSA aliases of the tracked union (root value + forwarded branch params).
    pub(crate) aliases: FastHashSet<ValueId>,
}

fn classify_tag_test(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    aliases: &FastHashSet<ValueId>,
    atom: SymId,
) -> Option<TagTestKind> {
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
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "gamma visitor threads module, id, branches, and analysis state"
)]
fn visit_gamma_node(
    module: &ZirModule,
    nid: NodeId,
    brs: &[RegionId],
    ins: &[ValueId],
    guard: GuardState,
    test_polarity: &FastHashMap<ValueId, TagTestKind>,
    plan: &mut UnionUsePlan,
    stack: &mut Vec<(RegionId, GuardState)>,
) -> Option<()> {
    if ins.is_empty() || plan.aliases.contains(&ins[0]) {
        return None;
    }
    let (mut f_guard, mut t_guard) = (guard, guard);
    if brs.len() == 2 {
        match test_polarity.get(&ins[0]).copied() {
            Some(TagTestKind::IsAtom) => {
                f_guard = GuardState::Scalar;
                t_guard = GuardState::Atom;
            }
            Some(TagTestKind::IsScalar) => {
                f_guard = GuardState::Atom;
                t_guard = GuardState::Scalar;
            }
            None => {}
        }
    }
    for (j, &iv) in ins[1..].iter().enumerate() {
        if plan.aliases.contains(&iv) {
            let mut bparams = Vec::with_capacity(brs.len());
            for &br in brs {
                let bp = *module.regions.get(br)?.params.get(j)?;
                plan.aliases.insert(bp);
                bparams.push(bp);
            }
            plan.gamma_forwards.push((nid, j + 1, bparams));
        }
    }
    if brs.len() == 2 {
        stack.push((brs[1], t_guard));
        stack.push((brs[0], f_guard));
    } else {
        for &br in brs.iter().rev() {
            stack.push((br, guard));
        }
    }
    Some(())
}

/// Analyzes every use of `root_val` inside `scope_rid`'s region subtree.
/// Returns `None` (fail closed) on any unguarded escape or `@cryptosafe` region.
pub(crate) fn collect_union_uses(
    module: &ZirModule,
    scope_rid: RegionId,
    root_val: ValueId,
    union: ScalarAtomUnion,
    in_crypto: &[bool],
    allow_root_result: bool,
    exempt_branches: &[RegionId],
) -> Option<UnionUsePlan> {
    let mut plan = UnionUsePlan::default();
    plan.aliases.insert(root_val);
    let mut test_pol: FastHashMap<ValueId, TagTestKind> = FastHashMap::default();
    let mut stack: Vec<(RegionId, GuardState)> = vec![(scope_rid, GuardState::Unguarded)];
    while let Some((rid, guard)) = stack.pop() {
        if in_crypto.get(rid.index()).copied().unwrap_or(false) {
            return None;
        }
        match guard {
            GuardState::Scalar => plan.scalar_regions.push(rid),
            GuardState::Atom => plan.atom_regions.push(rid),
            GuardState::Unguarded => {}
        }
        let reg = module.regions.get(rid)?;
        let res_exempt = (allow_root_result && rid == scope_rid) || exempt_branches.contains(&rid);
        if reg.results.iter().any(|v| plan.aliases.contains(v))
            && guard == GuardState::Unguarded
            && !res_exempt
        {
            return None;
        }
        for &nid in &reg.nodes {
            let node = module.nodes.get(nid)?;
            if matches!(node.kind, NodeKind::LoadParam { .. }) {
                return None;
            }
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if let Some(kind) = classify_tag_test(module, node.kind, ins, &plan.aliases, union.atom)
            {
                let out_v = *module.node_outputs(nid)?.first()?;
                plan.tag_tests.push((nid, out_v, kind));
                test_pol.insert(out_v, kind);
                continue;
            }
            if let (NodeKind::Prim(PrimOp::Not), &[arg]) = (node.kind, ins)
                && let Some(&pol) = test_pol.get(&arg)
            {
                let out_v = *module.node_outputs(nid)?.first()?;
                let inv = match pol {
                    TagTestKind::IsAtom => TagTestKind::IsScalar,
                    TagTestKind::IsScalar => TagTestKind::IsAtom,
                };
                test_pol.insert(out_v, inv);
            }
            if let NodeKind::Gamma { branches } = node.kind {
                let brs = module.gamma_branches(branches)?;
                visit_gamma_node(
                    module, nid, brs, ins, guard, &test_pol, &mut plan, &mut stack,
                )?;
                continue;
            }
            if ins.iter().any(|v| plan.aliases.contains(v)) && guard == GuardState::Unguarded {
                return None;
            }
            let mut kids = Vec::new();
            push_child_regions(module, node.kind, false, &mut kids);
            for (krid, _) in kids {
                stack.push((krid, guard));
            }
        }
    }
    Some(plan)
}
