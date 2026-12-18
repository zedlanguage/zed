//! One-level nested idempotent AC flattening (`bitAnd`/`bitOr`) for
//! [`super::apply_nary_ac_reductions`].
//!
//! When a multi-use inner `bitAnd(x, M)` or `bitOr(x, M)` could not be
//! flattened during ZIR lowering, an outer `bitAnd(bitAnd(x, M), M)` remains
//! 2-ary in the e-graph. Flattening strictly when a duplicate canonical leaf
//! is exposed enables `AcCanonicalize` idempotent deduplication
//! (`bitAnd(x, M, M) -> bitAnd(x, M)`) inside `@cryptosafe` secret e-classes
//! without expanding non-redundant trees or crossing `Wipe` barriers.

#![forbid(unsafe_code)]

use super::super::analysis::MergeReason;
use super::super::core::EGraph;
use super::super::node::{EAcOp, EClassId, ENode};
use super::super::rules::{ProofLawFlag, ProofLawSet};

/// Attempts a single-level multiset-preserving flatten of a nested `BitAnd` or
/// `BitOr` `AcMulti` node strictly when flattening exposes at least one
/// duplicate canonical leaf for immediate idempotent deduplication.
pub(super) fn try_flatten_nested_idempotent_ac(
    eg: &EGraph,
    op: EAcOp,
    args: &[EClassId],
    has_wipe: bool,
    active_flags: ProofLawSet,
) -> Option<(ENode, MergeReason)> {
    if has_wipe
        || !matches!(op, EAcOp::BitAnd | EAcOp::BitOr)
        || !active_flags.contains(ProofLawFlag::ExactBooleanBitwise)
    {
        return None;
    }
    let uf = eg.uf_ref();
    let max_arity = eg.limits().max_ac_arity;
    let classes = eg.classes_ref();
    let raw_nodes = &eg.raw_nodes;
    let canon_args: Vec<EClassId> = args
        .iter()
        .map(|&c| EClassId(uf.find_immutable(c.0)))
        .collect();
    for (idx, &child_root) in canon_args.iter().enumerate() {
        for &nid in &classes[child_root.0 as usize].nodes {
            let ENode::AcMulti(inner_op, inner_args) = &raw_nodes[nid.0 as usize] else {
                continue;
            };
            if *inner_op != op || inner_args.len() < 2 {
                continue;
            }
            let flat_len = canon_args
                .len()
                .saturating_sub(1)
                .saturating_add(inner_args.len());
            if flat_len > max_arity {
                continue;
            }
            let mut flat = Vec::with_capacity(flat_len);
            for (j, &c) in canon_args.iter().enumerate() {
                if j != idx {
                    flat.push(c);
                }
            }
            for &ic in inner_args {
                flat.push(EClassId(uf.find_immutable(ic.0)));
            }
            flat.sort_unstable();
            if flat.windows(2).any(|w| w[0] == w[1]) {
                return Some((ENode::AcMulti(op, flat), MergeReason::AcCanonicalize));
            }
        }
    }
    None
}

pub(super) enum AcReduceTarget {
    Existing(EClassId),
    NewNode(ENode),
}

pub(super) fn filter_ac_identity(
    op: EAcOp,
    args: &[EClassId],
    is_identity: impl Fn(EClassId) -> bool,
) -> Option<(AcReduceTarget, MergeReason)> {
    let kept: Vec<EClassId> = args.iter().copied().filter(|&c| !is_identity(c)).collect();
    if kept.is_empty() && !args.is_empty() {
        return Some((
            AcReduceTarget::Existing(args[0]),
            MergeReason::AcCanonicalize,
        ));
    }
    if kept.len() < args.len() {
        let target = if kept.len() == 1 {
            AcReduceTarget::Existing(kept[0])
        } else {
            AcReduceTarget::NewNode(ENode::AcMulti(op, kept))
        };
        return Some((target, MergeReason::AcCanonicalize));
    }
    None
}

pub(super) fn dedup_idempotent_ac(
    op: EAcOp,
    args: &[EClassId],
) -> Option<(AcReduceTarget, MergeReason)> {
    let mut deduped = args.to_vec();
    deduped.dedup();
    if deduped.len() < args.len() {
        let target = if deduped.len() == 1 {
            AcReduceTarget::Existing(deduped[0])
        } else {
            AcReduceTarget::NewNode(ENode::AcMulti(op, deduped))
        };
        return Some((target, MergeReason::AcCanonicalize));
    }
    None
}

#[cfg(test)]
mod tests {
    use zed_num::Int;
    use zed_verify::egraph_verify::{CertSort, VerifyPolicy, verify_egraph_cert};

    use super::*;
    use crate::egraph::cert::{CertEmitConfig, emit_egraph_cert_for_extracted};
    use crate::egraph::extract::{DefaultCostModel, ExtractConfig, extract_acyclic};
    use crate::egraph::node::{EGraphLimits, EUnaryOp};
    use crate::egraph::rules::standard_algebraic_rules;
    use crate::egraph::scheduler::{BackoffScheduler, SchedulerConfig};

    #[test]
    fn nested_bitand_and_bitor_dedup_inside_cryptosafe_secret_class_verifies_proved() {
        let mut eg = EGraph::new();
        let x = eg.add_secret(ENode::Var(0)).unwrap();
        let mask = eg.add(ENode::ConstInt(Int::from(0xFFFF_FFFF_i64))).unwrap();
        let inner = eg
            .add(ENode::AcMulti(EAcOp::BitAnd, vec![x, mask]))
            .unwrap();
        let outer = eg
            .add(ENode::AcMulti(EAcOp::BitAnd, vec![inner, mask]))
            .unwrap();
        let _ = eg.rebuild().unwrap();

        let rules = standard_algebraic_rules();
        let sched = BackoffScheduler::new(SchedulerConfig::default()).unwrap();
        let rep = sched.saturate(&mut eg, &rules).unwrap();
        assert!(rep.total_merges >= 2);
        assert!(eg.equiv(outer, inner).unwrap());
        assert!(eg.is_secret(outer).unwrap());

        let extracted = extract_acyclic(
            &eg,
            outer,
            &DefaultCostModel::default(),
            ExtractConfig::default(),
        )
        .unwrap();
        let cert_cfg = CertEmitConfig {
            extra_secret_vars: vec![0],
            var_sorts: vec![(0, CertSort::Int)],
            ..CertEmitConfig::default()
        };
        let cert = emit_egraph_cert_for_extracted(&eg, outer, &extracted, &rules, &cert_cfg)
            .expect("emit cert");
        let vrep = verify_egraph_cert(&cert, &VerifyPolicy::strict_default()).expect("verify");
        assert_eq!(vrep.grade, zed_verify::Grade::Proved);
    }

    #[test]
    fn nested_idempotent_flatten_guards_wipe_flags_non_dup_and_arity_cap() {
        let limits = EGraphLimits {
            max_ac_arity: 2,
            ..EGraphLimits::default()
        };
        let mut eg = EGraph::with_capacity(16, limits).unwrap();
        let x = eg.add(ENode::Var(0)).unwrap();
        let y = eg.add(ENode::Var(1)).unwrap();

        let inner = eg.add(ENode::AcMulti(EAcOp::BitOr, vec![x, y])).unwrap();
        // Guard: has_wipe / wrong op / missing flag / arity cap / no duplicate leaf.
        assert!(
            try_flatten_nested_idempotent_ac(
                &eg,
                EAcOp::BitOr,
                &[inner, y],
                true,
                ProofLawSet::EXACT_DEFAULT
            )
            .is_none()
        );
        assert!(
            try_flatten_nested_idempotent_ac(
                &eg,
                EAcOp::Add,
                &[inner, y],
                false,
                ProofLawSet::EXACT_DEFAULT
            )
            .is_none()
        );
        assert!(
            try_flatten_nested_idempotent_ac(
                &eg,
                EAcOp::BitOr,
                &[inner, y],
                false,
                ProofLawSet::EMPTY
            )
            .is_none()
        );
        assert!(
            try_flatten_nested_idempotent_ac(
                &eg,
                EAcOp::BitOr,
                &[inner, y],
                false,
                ProofLawSet::EXACT_DEFAULT
            )
            .is_none()
        );

        let mut eg2 = EGraph::new();
        let x2 = eg2.add(ENode::Var(0)).unwrap();
        let y2 = eg2.add(ENode::Var(1)).unwrap();
        let z2 = eg2.add(ENode::Var(2)).unwrap();
        let inner2 = eg2.add(ENode::AcMulti(EAcOp::BitOr, vec![x2, y2])).unwrap();
        let _wipe = eg2.add(ENode::Unary(EUnaryOp::Wipe, x2)).unwrap();
        // No duplicate leaf (`x2 | y2 | z2`): must not expand.
        assert!(
            try_flatten_nested_idempotent_ac(
                &eg2,
                EAcOp::BitOr,
                &[inner2, z2],
                false,
                ProofLawSet::EXACT_DEFAULT
            )
            .is_none()
        );
        // Mismatched inner op (`BitAnd` inside `BitOr`): skipped cleanly.
        let inner_and = eg2
            .add(ENode::AcMulti(EAcOp::BitAnd, vec![x2, y2]))
            .unwrap();
        assert!(
            try_flatten_nested_idempotent_ac(
                &eg2,
                EAcOp::BitOr,
                &[inner_and, y2],
                false,
                ProofLawSet::EXACT_DEFAULT
            )
            .is_none()
        );
        // Duplicate leaf (`(x2 | y2) | y2`): flattens to `[x2, y2, y2]`.
        let hit = try_flatten_nested_idempotent_ac(
            &eg2,
            EAcOp::BitOr,
            &[inner2, y2],
            false,
            ProofLawSet::EXACT_DEFAULT,
        );
        assert!(hit.is_some());
    }
}
