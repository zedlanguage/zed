//! Exact Farkas [`LinearWitness`] proof builders, injectivity-cert composition,
//! and `Join3` packed flag decoder.

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_verify::{
    AlgebraLawId, Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm,
    LinearWitness, VarDomain,
};
use zed_zir::{
    ConstVal, KeyStep, LineageTransform, NodeId, NodeKind, PrimOp, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirWitnessDetail,
    alpha_hash_cert,
};

use super::index::{ModuleIndex, op_mask as m};
use super::{LawConfig, PortCommutativity};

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

/// Decoded `Join3` flag bits matching `zed-check` / `zed-codegen`.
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
pub(crate) fn decode_join3_flags(raw: i64) -> Join3Flags {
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

/// Builds an exact Farkas [`LinearWitness`] proving `val != 0`.
pub(crate) fn prove_nonzero_int(val: &Int) -> Option<LinearWitness> {
    if val.is_zero() {
        return None;
    }
    let (coeff, prem_bound) = if val.is_positive() {
        (Int::from(-1), val.neg())
    } else {
        (Int::one(), val.clone())
    };
    let premise = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: coeff.clone(),
        }],
        bound: prem_bound,
    };
    let goal = LinearIneq {
        terms: vec![LinearTerm { var: 0, coeff }],
        bound: Int::from(-1),
    };
    Some(single_combine_witness(
        vec![VarDomain::Int],
        vec![premise],
        goal,
    ))
}

/// Builds an exact Farkas [`LinearWitness`] proving `k1 != k2` over two integer variables.
pub(crate) fn prove_distinct_ints(k1: &Int, k2: &Int) -> Option<LinearWitness> {
    if k1 == k2 {
        return None;
    }
    let diff = k1.sub(k2);
    let (c0, c1, prem_bound) = if diff.is_positive() {
        (Int::from(-1), Int::one(), diff.neg())
    } else {
        (Int::one(), Int::from(-1), diff)
    };
    let terms = vec![
        LinearTerm { var: 0, coeff: c0 },
        LinearTerm { var: 1, coeff: c1 },
    ];
    let premise = LinearIneq {
        terms: terms.clone(),
        bound: prem_bound,
    };
    let goal = LinearIneq {
        terms,
        bound: Int::from(-1),
    };
    Some(single_combine_witness(
        vec![VarDomain::Int, VarDomain::Int],
        vec![premise],
        goal,
    ))
}

/// Builds an exact Farkas [`LinearWitness`] proving `lo <= k < hi`.
pub(crate) fn prove_in_half_open_range(k: &Int, lo: &Int, hi: &Int) -> Option<LinearWitness> {
    if k < lo || k >= hi {
        return None;
    }
    let premises = vec![
        LinearIneq {
            terms: vec![LinearTerm {
                var: 0,
                coeff: Int::one(),
            }],
            bound: k.clone(),
        },
        LinearIneq {
            terms: vec![LinearTerm {
                var: 0,
                coeff: Int::from(-1),
            }],
            bound: lo.neg(),
        },
    ];
    let goal = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::one(),
        }],
        bound: hi.sub(&Int::one()),
    };
    Some(single_combine_witness(vec![VarDomain::Int], premises, goal))
}

fn single_combine_witness(
    domains: Vec<VarDomain>,
    premises: Vec<LinearIneq>,
    goal: LinearIneq,
) -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains,
            premises,
            goal: Some(goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

/// `O(1)` op-presence fast-skip determining whether `law` has any candidate ops.
pub(crate) const fn law_may_apply(law: AlgebraLawId, idx: &ModuleIndex) -> bool {
    let mask = idx.op_mask;
    match law {
        AlgebraLawId::IdentityReindex
        | AlgebraLawId::ReindexFusion
        | AlgebraLawId::FamReindexFusion
        | AlgebraLawId::GenKeyOnlySplit => (mask & m::REINDEX) != 0,
        AlgebraLawId::DiscardIdentityFusion
        | AlgebraLawId::DiscardFamFusion
        | AlgebraLawId::DiscardReindexCommutation
        | AlgebraLawId::PredicatePushdown => (mask & m::DISCARD) != 0,
        AlgebraLawId::DisjointUnionDistribution => (mask & (m::REINDEX | m::DISCARD)) != 0,
        AlgebraLawId::EmptyFold
        | AlgebraLawId::MapReduceFusion
        | AlgebraLawId::GenUnfoldingPeel
        | AlgebraLawId::OrderReversalDualFold => (mask & m::PREFIX_SCAN) != 0,
        AlgebraLawId::FoldDisjointUnion => {
            (mask & m::GAMMA) != 0 && (mask & m::THETA) != 0 && (mask & m::UNION) != 0
        }
        AlgebraLawId::SingletonFold => (mask & (m::PREFIX_SCAN | m::THETA)) != 0,
        AlgebraLawId::FixUnfolding | AlgebraLawId::FixFusion => (mask & m::THETA) != 0,
        AlgebraLawId::ElseRecovery => (mask & m::ELSE_HANDLE) != 0,
        AlgebraLawId::ConditionalCommuting => (mask & m::GAMMA) != 0,
        AlgebraLawId::EmptySingletonFam => (mask & (m::LOOKUP | m::COLL_LEN | m::UNION)) != 0,
        AlgebraLawId::JoinEquivalence => (mask & m::JOIN) != 0,
        AlgebraLawId::PortCommutationBarrier => (mask & m::PORT_CALL) != 0,
        AlgebraLawId::LookupThroughFam => (mask & m::LOOKUP) != 0,
        AlgebraLawId::LookupThroughGroup => (mask & m::LOOKUP) != 0 && (mask & m::GROUP) != 0,
        AlgebraLawId::OrderPreservingReindex => (mask & m::SEQ_SORT) != 0,
        AlgebraLawId::RankPassBijection => (mask & (m::SEQ_SORT | m::REINDEX)) != 0,
        AlgebraLawId::FailureBubbling => (mask & m::ATOM) != 0,
        AlgebraLawId::DeadPruning => true,
    }
}

/// Checks whether two `PortCall` nodes may commute under Law 23.
pub(crate) fn check_port_commutation(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    first: (NodeId, SymId),
    second: (NodeId, SymId),
    in_theta: bool,
) -> Option<(PortCommutativity, Option<LinearWitness>)> {
    let ((n1, p1), (n2, p2)) = (first, second);
    let (pol1, pol2) = (config.port_policy(p1), config.port_policy(p2));
    if p1 != p2 {
        return match (pol1, pol2) {
            (PortCommutativity::All, PortCommutativity::All) => {
                Some((PortCommutativity::All, None))
            }
            (
                PortCommutativity::All | PortCommutativity::Interchangeable,
                PortCommutativity::All | PortCommutativity::Interchangeable,
            ) => (!in_theta).then_some((PortCommutativity::Interchangeable, None)),
            _ => None,
        };
    }
    match pol1 {
        PortCommutativity::None => None,
        PortCommutativity::All => Some((PortCommutativity::All, None)),
        PortCommutativity::Interchangeable => {
            (!in_theta).then_some((PortCommutativity::Interchangeable, None))
        }
        PortCommutativity::DistinctKeys => {
            let k1 = port_const_int_key(module, idx, n1)?;
            let k2 = port_const_int_key(module, idx, n2)?;
            Some((
                PortCommutativity::DistinctKeys,
                Some(prove_distinct_ints(&k1, &k2)?),
            ))
        }
        PortCommutativity::Keypath => port_keypaths_disjoint(module, idx, n1, n2)
            .then_some((PortCommutativity::Keypath, None)),
    }
}

pub(crate) fn port_const_int_key(
    module: &ZirModule,
    idx: &ModuleIndex,
    nid: NodeId,
) -> Option<Int> {
    let payload = *module.node_inputs(nid)?.get(1)?;
    if let Some(ConstVal::Int(n)) = idx.const_of(module, payload) {
        return Some(n.clone());
    }
    let prod = idx.producer(payload)?;
    if matches!(
        module.nodes.get(prod)?.kind,
        NodeKind::Prim(PrimOp::TupleMake)
    ) {
        let first = *module.node_inputs(prod)?.first()?;
        if let Some(ConstVal::Int(n)) = idx.const_of(module, first) {
            return Some(n.clone());
        }
    }
    None
}

fn port_keypaths_disjoint(module: &ZirModule, idx: &ModuleIndex, n1: NodeId, n2: NodeId) -> bool {
    let kp_of = |nid: NodeId| {
        let payload = *module.node_inputs(nid)?.get(1)?;
        idx.keypath_of(module, payload)
    };
    let (Some(k1), Some(k2)) = (kp_of(n1), kp_of(n2)) else {
        return false;
    };
    let same_root = match (k1.source, k2.source) {
        (None, None) => k1.origin == k2.origin,
        (Some(s1), Some(s2)) => {
            s1 == s2
                && k1.transform == LineageTransform::Preserve
                && k2.transform == LineageTransform::Preserve
        }
        _ => false,
    };
    if !same_root {
        return false;
    }
    for (s1, s2) in k1.keypath.as_slice().iter().zip(k2.keypath.as_slice()) {
        match (s1, s2) {
            (KeyStep::Field(a), KeyStep::Field(b)) if a != b => return true,
            (KeyStep::Field(_), KeyStep::Field(_)) => continue,
            (KeyStep::ConstKey(a), KeyStep::ConstKey(b)) if a != b => return true,
            (KeyStep::ConstKey(_), KeyStep::ConstKey(_)) => continue,
            (KeyStep::Rank(a), KeyStep::Rank(b)) if a != b => return true,
            (KeyStep::Rank(_), KeyStep::Rank(_)) => continue,
            (KeyStep::DynamicKey(v1), KeyStep::DynamicKey(v2)) => {
                if v1 == v2 {
                    continue;
                }
                match (idx.const_of(module, *v1), idx.const_of(module, *v2)) {
                    (Some(a), Some(b)) if a == b => continue,
                    (Some(_), Some(_)) => return true,
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn farkas_witness_builders_cover_positive_negative_and_refusal_paths() {
        assert!(prove_nonzero_int(&Int::zero()).is_none());
        assert!(prove_nonzero_int(&Int::from(3)).is_some());
        assert!(prove_nonzero_int(&Int::from(-3)).is_some());

        assert!(prove_distinct_ints(&Int::from(4), &Int::from(4)).is_none());
        assert!(prove_distinct_ints(&Int::from(5), &Int::from(2)).is_some());
        assert!(prove_distinct_ints(&Int::from(2), &Int::from(5)).is_some());

        assert!(prove_in_half_open_range(&Int::from(-1), &Int::zero(), &Int::from(5)).is_none());
        assert!(prove_in_half_open_range(&Int::from(5), &Int::zero(), &Int::from(5)).is_none());
        assert!(prove_in_half_open_range(&Int::from(2), &Int::zero(), &Int::from(5)).is_some());
    }

    #[test]
    fn compose_certs_handles_missing_and_injective_invertibility() {
        let interner = Interner::new();
        let make = |inv| ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: inv,
            requires_collision_atom: false,
            digest: zed_hash::Digest::ZERO,
            detail: ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(2),
                offset: Int::one(),
            },
            sub_witnesses: Vec::new(),
        };
        let inj = make(ZirEdgeInvertibility::Injective);
        let bij = make(ZirEdgeInvertibility::Bijective);
        assert!(compose_certs(None, Some(&bij), &interner).is_none());
        assert!(compose_certs(Some(&bij), None, &interner).is_none());
        let composed = compose_certs(Some(&inj), Some(&bij), &interner);
        assert_eq!(
            composed.map(|c| c.invertibility),
            Some(ZirEdgeInvertibility::Injective)
        );
    }
}
