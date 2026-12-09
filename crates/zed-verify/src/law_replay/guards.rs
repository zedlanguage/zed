//! Independent side-condition analyzers: purity/totality (exhaustive `PrimOp`
//! classification), iterative IEEE-754 and failure-atom guards, all 10 hard
//! failure-bubbling boundaries (`design/03-02 §2.6`), injectivity-certificate
//! composition, and `Join3` packed flag decoding.

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirType, ZirWitnessDetail, alpha_hash_cert,
};

use super::index::ReplayIndex;
use super::purity_cache::{node_pure_total_with_table, region_cannot_fail_cached};

/// Decoded `Join3` packed flags matching `zed-check` / `zed-codegen`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Join3Flags {
    pub(crate) lp: u8,
    pub(crate) bp: u8,
    pub(crate) rp: u8,
    pub(crate) la: u8,
    pub(crate) ra: u8,
    pub(crate) has_handlers: bool,
    pub(crate) left_semi: bool,
}

pub(crate) const POLICY_DROP: u8 = 0;
pub(crate) const POLICY_KEEP: u8 = 1;
pub(crate) const POLICY_ASSERT_EMPTY: u8 = 2;

/// Decodes `Join3` packed flags from a constant `Int`.
pub(crate) const fn decode_join3_flags(raw: i64) -> Join3Flags {
    Join3Flags {
        lp: (raw & 3) as u8,
        bp: ((raw >> 2) & 3) as u8,
        rp: ((raw >> 4) & 3) as u8,
        la: ((raw >> 6) & 3) as u8,
        ra: ((raw >> 8) & 3) as u8,
        has_handlers: (raw & 1024) != 0,
        left_semi: (raw & 2048) != 0,
    }
}

/// Composes two verified [`ZirInjectivityCert`] witnesses for `r2 ∘ r1`.
pub(crate) fn compose_certs(
    c1: Option<&ZirInjectivityCert>,
    c2: Option<&ZirInjectivityCert>,
    interner: &Interner,
) -> Option<ZirInjectivityCert> {
    let (a, b) = (c1?, c2?);
    let invertibility = match (a.invertibility, b.invertibility) {
        (ZirEdgeInvertibility::Bijective, ZirEdgeInvertibility::Bijective) => {
            ZirEdgeInvertibility::Bijective
        }
        (
            ZirEdgeInvertibility::Bijective | ZirEdgeInvertibility::Injective,
            ZirEdgeInvertibility::Bijective | ZirEdgeInvertibility::Injective,
        ) => ZirEdgeInvertibility::Injective,
        _ => ZirEdgeInvertibility::Backlinked,
    };
    let (entry, detail, subs) = match (&a.detail, &b.detail) {
        (
            ZirWitnessDetail::MonotoneIntAffine {
                slope: s1,
                offset: o1,
            },
            ZirWitnessDetail::MonotoneIntAffine {
                slope: s2,
                offset: o2,
            },
        ) => (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: s2.mul(s1),
                offset: s2.mul(o1).add(o2),
            },
            Vec::new(),
        ),
        _ => (b.entry, b.detail.clone(), vec![a.clone(), b.clone()]),
    };
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility,
        requires_collision_atom: a.requires_collision_atom || b.requires_collision_atom,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: subs,
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    Some(cert)
}

/// Iteratively returns `true` iff `ty` contains or is an IEEE float (`f64`/`f32`).
pub(crate) fn is_float_type(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::F64 | ZirType::F32 => return true,
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}

/// Iteratively returns `true` iff `ty` may hold a bare or payloaded failure atom.
pub(crate) fn type_admits_atom(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown | ZirType::Atom(_) => return true,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

/// Returns the static atom symbol if `vid` is produced by `Const(Atom)` or `AtomWrap`.
pub(crate) fn static_failure_atom(
    module: &ZirModule,
    idx: &ReplayIndex,
    vid: ValueId,
) -> Option<SymId> {
    let prod = idx.producer(vid)?;
    match module.nodes.get(prod)?.kind {
        NodeKind::Const(cid) => match module.const_val(cid)? {
            ConstVal::Atom(sym) => Some(*sym),
            _ => None,
        },
        NodeKind::Prim(PrimOp::AtomWrap(sym)) => Some(sym),
        _ => None,
    }
}

/// Returns a nonzero integer witness if `vid` is a nonzero constant,
/// non-empty literal collection length, or sound interval excluding `0`.
pub(crate) fn proved_nonzero_int(
    module: &ZirModule,
    _idx: &ReplayIndex,
    vid: ValueId,
) -> Option<Int> {
    crate::domain_fact::proved_nonzero_int_value(module, vid)
}

/// Returns `true` iff `v` is pure, total, and provably cannot carry a failure atom.
pub(crate) fn value_non_atom_pure(module: &ZirModule, idx: &ReplayIndex, v: ValueId) -> bool {
    static_failure_atom(module, idx, v).is_none()
        && module
            .edge_fact(v)
            .is_some_and(|f| !type_admits_atom(&f.ty))
        && value_pure_total(module, idx, v)
}

/// Returns `true` iff `v` is a region param or produced by a pure total node.
pub(crate) fn value_pure_total(module: &ZirModule, idx: &ReplayIndex, v: ValueId) -> bool {
    idx.producer(v)
        .is_none_or(|p| is_pure_total_node(module, idx, p))
}

/// Returns the body region of `val` when `val` is produced by a `Lambda` node.
pub(crate) fn lambda_body_of(
    module: &ZirModule,
    idx: &ReplayIndex,
    val: ValueId,
) -> Option<RegionId> {
    match module.nodes.get(idx.producer(val)?)?.kind {
        NodeKind::Lambda { body, .. } => Some(body),
        _ => None,
    }
}

/// Returns `(param_count, result_count)` when `val` is produced by a `Lambda` node.
pub(crate) fn lambda_arity(
    module: &ZirModule,
    idx: &ReplayIndex,
    val: ValueId,
) -> Option<(usize, usize)> {
    match module.nodes.get(idx.producer(val)?)?.kind {
        NodeKind::Lambda {
            param_count,
            result_count,
            ..
        } => Some((param_count as usize, result_count as usize)),
        _ => None,
    }
}

/// Returns `true` iff `val` is a pure unary identity lambda `λx. x`.
pub(crate) fn is_identity_lambda(module: &ZirModule, idx: &ReplayIndex, val: ValueId) -> bool {
    idx.producer(val)
        .and_then(|p| module.nodes.get(p))
        .is_some_and(|n| {
            matches!(
                n.kind,
                NodeKind::Lambda {
                    body,
                    param_count: 1,
                    result_count: 1,
                } if module.regions.get(body).is_some_and(|reg| {
                    !reg.params.is_empty()
                        && reg.results.len() == 1
                        && reg.results[0] == reg.params[0]
                        && is_pure_total_region(module, idx, body)
                })
            )
        })
}

/// Returns `true` iff `nid` is pure and guaranteed not to fail or touch ports (`O(deg)`).
pub(crate) fn is_pure_total_node(module: &ZirModule, idx: &ReplayIndex, nid: NodeId) -> bool {
    node_pure_total_with_table(module, idx, nid, &idx.purity.region_pure_total)
}

/// Returns `true` iff every node in `root` (and nested regions) is pure and total (`O(1)`).
pub(crate) fn is_pure_total_region(_module: &ZirModule, idx: &ReplayIndex, root: RegionId) -> bool {
    idx.purity
        .region_pure_total
        .get(root.index())
        .copied()
        .unwrap_or(false)
}

/// Returns `true` iff `val` is a `Lambda` whose body is strictly pure and total (`O(1)`).
pub(crate) fn is_pure_total_lambda_val(
    module: &ZirModule,
    idx: &ReplayIndex,
    val: ValueId,
) -> bool {
    lambda_body_of(module, idx, val).is_some_and(|body| is_pure_total_region(module, idx, body))
}

/// Returns `true` iff `root` is pure total and none of its result types admit atoms (`O(|results|)`).
pub(crate) fn region_cannot_fail(module: &ZirModule, idx: &ReplayIndex, root: RegionId) -> bool {
    region_cannot_fail_cached(module, idx, root)
}

/// Returns `true` iff `val` is a pure, total, atom-free `Lambda` whose single
/// body result edge fact is strictly `ZirType::Bool` (rejecting `#boundary` and
/// arbitrary atom-returning discard selectors).
pub(crate) fn is_bool_selector_lambda(module: &ZirModule, idx: &ReplayIndex, val: ValueId) -> bool {
    let Some(body) = lambda_body_of(module, idx, val) else {
        return false;
    };
    if !region_cannot_fail(module, idx, body) {
        return false;
    }
    let Some(reg) = module.regions.get(body) else {
        return false;
    };
    reg.results.len() == 1
        && static_failure_atom(module, idx, reg.results[0]).is_none()
        && module
            .edge_fact(reg.results[0])
            .is_some_and(|f| matches!(f.ty, ZirType::Bool))
}

/// Mirrors `zed-opt` Law 1: `PrimOp::Reindex` always produces a `Map` (`PMap`)
/// runtime value, so eliding `reindex(src, k -> k)` requires `src` and `out`
/// to agree on identical `ZirType::Map(K, V)` representation.
pub(crate) fn reindex_identity_preserves_repr(
    module: &ZirModule,
    idx: &ReplayIndex,
    src: ValueId,
    out: ValueId,
) -> bool {
    let prod_kind = idx
        .producer(src)
        .and_then(|p| module.nodes.get(p))
        .map(|n| n.kind);
    match (
        module.edge_fact(src).map(|f| &f.ty),
        module.edge_fact(out).map(|f| &f.ty),
    ) {
        (Some(ZirType::Map(k1, v1)), Some(ZirType::Map(k2, v2))) if k1 == k2 && v1 == v2 => {
            !matches!(
                prod_kind,
                Some(NodeKind::Prim(
                    PrimOp::ArrayMake
                        | PrimOp::ArrayPush
                        | PrimOp::ArraySet
                        | PrimOp::ArrayConcat
                        | PrimOp::ArraySlice
                        | PrimOp::SeqMake
                        | PrimOp::SeqConcat
                        | PrimOp::SeqSlice
                        | PrimOp::SeqSliceByKey
                        | PrimOp::SeqSort
                        | PrimOp::SeqChunkBy
                        | PrimOp::SeqOrderedValues
                        | PrimOp::SetMake
                        | PrimOp::SetInsert
                        | PrimOp::SetRemove
                        | PrimOp::SetUnion
                        | PrimOp::SetInter
                        | PrimOp::SetDiff
                        | PrimOp::RangeMake { .. }
                        | PrimOp::RangeMakeOpen
                        | PrimOp::RangeSlice
                ))
            )
        }
        _ => false,
    }
}

/// Enforces the hard failure-bubbling boundaries of `design/03-02 §2.6` (Law 16).
///
/// A failure atom bubbles only through an `Apply` whose parameter rejects
/// atoms or through a scalar primitive the kernel evaluates strictly in every
/// operand ([`prim_strict_in_atoms`]); every other node is a boundary, since
/// collection primitives accept atoms as keys and elements.
pub(crate) fn is_hard_bubbling_boundary(
    module: &ZirModule,
    idx: &ReplayIndex,
    nid: NodeId,
    input_idx: usize,
) -> bool {
    module.nodes.get(nid).is_none_or(|node| match node.kind {
        NodeKind::Apply { target } => apply_param_admits_atom(module, idx, nid, target, input_idx),
        NodeKind::Prim(op) => !prim_strict_in_atoms(op),
        _ => true,
    })
}

/// Scalar primitives that return an atom operand unchanged in every operand
/// position (the kernel's unary and binary scalar evaluators).
const fn prim_strict_in_atoms(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::Pow
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Not
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::TupleGet(_)
            | PrimOp::StrLen
    )
}

fn apply_param_admits_atom(
    module: &ZirModule,
    idx: &ReplayIndex,
    nid: NodeId,
    target: ApplyTarget,
    input_idx: usize,
) -> bool {
    match target {
        ApplyTarget::Direct(fid) => module
            .funcs
            .get(fid)
            .and_then(|f| module.regions.get(f.body))
            .and_then(|r| r.params.get(input_idx))
            .and_then(|&p| module.edge_fact(p))
            .is_none_or(|f| type_admits_atom(&f.ty)),
        ApplyTarget::Indirect => {
            if input_idx == 0 {
                return false;
            }
            let arg_idx = input_idx - 1;
            module
                .node_inputs(nid)
                .and_then(|ins| ins.first().copied())
                .is_none_or(|callee| {
                    if let Some(body) = lambda_body_of(module, idx, callee) {
                        return module
                            .regions
                            .get(body)
                            .and_then(|r| r.params.get(arg_idx))
                            .and_then(|&p| module.edge_fact(p))
                            .is_none_or(|f| type_admits_atom(&f.ty));
                    }
                    module
                        .edge_fact(callee)
                        .and_then(|f| match &f.ty {
                            ZirType::Function { params, .. } => params.get(arg_idx),
                            _ => None,
                        })
                        .is_none_or(type_admits_atom)
                })
        }
    }
}
