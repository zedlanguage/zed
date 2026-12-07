//! Self-contained versioned certificate IR for ZIR rewrite chains, Weld
//! builder fusion, the 28-law algebraic catalog, and linear domain facts.
//!
//! The IR is strictly decoupled from `zed-opt` and `zed-domains`: producers
//! translate their internal witnesses into these plain value types, which
//! `zed-verify` decodes, validates, and replays independently.

use zed_hash::ContentAddress;

use crate::linear::{FarkasCert, LinearProblem};

/// Current binary certificate format version.
pub const CERT_FORMAT_VERSION: u16 = 1;

/// The normative 28-law algebraic rewrite catalog (numbered `1..=28`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AlgebraLawId {
    /// Law 1: identity reindex.
    IdentityReindex = 1,
    /// Law 2: reindex fusion.
    ReindexFusion = 2,
    /// Law 3: fam-reindex fusion.
    FamReindexFusion = 3,
    /// Law 4: discard identity and fusion.
    DiscardIdentityFusion = 4,
    /// Law 5: discard-reindex commutation.
    DiscardReindexCommutation = 5,
    /// Law 6: disjoint union distribution.
    DisjointUnionDistribution = 6,
    /// Law 7: empty fold.
    EmptyFold = 7,
    /// Law 8: singleton fold.
    SingletonFold = 8,
    /// Law 9: fold over disjoint union.
    FoldDisjointUnion = 9,
    /// Law 10: map-reduce fusion.
    MapReduceFusion = 10,
    /// Law 11: demand-honest dead pruning.
    DeadPruning = 11,
    /// Law 12: fix unfolding.
    FixUnfolding = 12,
    /// Law 13: fix fusion (rolling).
    FixFusion = 13,
    /// Law 14: gen unfolding and boundary peeling.
    GenUnfoldingPeel = 14,
    /// Law 15: gen key-only split.
    GenKeyOnlySplit = 15,
    /// Law 16: failure strictness and bubbling.
    FailureBubbling = 16,
    /// Law 17: explicit `else` recovery.
    ElseRecovery = 17,
    /// Law 18: conditional commuting conversion.
    ConditionalCommuting = 18,
    /// Law 19: empty / singleton fam.
    EmptySingletonFam = 19,
    /// Law 20: discard-fam fusion.
    DiscardFamFusion = 20,
    /// Law 21: join algebraic equivalence.
    JoinEquivalence = 21,
    /// Law 22: predicate pushdown.
    PredicatePushdown = 22,
    /// Law 23: port commutation barrier.
    PortCommutationBarrier = 23,
    /// Law 24: lookup through fam / reindex / discard.
    LookupThroughFam = 24,
    /// Law 25: lookup through reduce-by-key.
    LookupThroughGroup = 25,
    /// Law 26: order-preserving reindex.
    OrderPreservingReindex = 26,
    /// Law 27: rank-pass bijection and sort stability.
    RankPassBijection = 27,
    /// Law 28: order reversal and dual fold.
    OrderReversalDualFold = 28,
}

impl AlgebraLawId {
    /// Every catalog law in ascending law-number order.
    pub const ALL: [Self; 28] = [
        Self::IdentityReindex,
        Self::ReindexFusion,
        Self::FamReindexFusion,
        Self::DiscardIdentityFusion,
        Self::DiscardReindexCommutation,
        Self::DisjointUnionDistribution,
        Self::EmptyFold,
        Self::SingletonFold,
        Self::FoldDisjointUnion,
        Self::MapReduceFusion,
        Self::DeadPruning,
        Self::FixUnfolding,
        Self::FixFusion,
        Self::GenUnfoldingPeel,
        Self::GenKeyOnlySplit,
        Self::FailureBubbling,
        Self::ElseRecovery,
        Self::ConditionalCommuting,
        Self::EmptySingletonFam,
        Self::DiscardFamFusion,
        Self::JoinEquivalence,
        Self::PredicatePushdown,
        Self::PortCommutationBarrier,
        Self::LookupThroughFam,
        Self::LookupThroughGroup,
        Self::OrderPreservingReindex,
        Self::RankPassBijection,
        Self::OrderReversalDualFold,
    ];

    /// Returns the normative law number (`1..=28`).
    #[must_use]
    pub const fn number(self) -> u8 {
        self as u8
    }

    /// Looks up a law by its normative number.
    #[must_use]
    pub fn from_number(number: u8) -> Option<Self> {
        Self::ALL.get(usize::from(number).checked_sub(1)?).copied()
    }
}

/// Domain-fact rewrite justified by a linear contradiction certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DomainFactKind {
    /// Bounds-check elision (`#outOfBounds` unreachable).
    BoundsCheck,
    /// Fixed-width overflow-check elision.
    OverflowCheck,
    /// Division-by-zero check elision (`#divByZero` unreachable).
    DivByZeroCheck,
    /// Congruence-based (alignment / parity) elision.
    CongruenceElision,
}

/// Weld fused builder kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuilderKind {
    /// Segmented `Appender(T)` for `map` / `filter` / `flatMap`.
    Appender,
    /// `Merger(T, op)` accumulator for folds.
    Merger,
    /// `DictMerger(K, V, op)` for reduce-by-key.
    DictMerger,
    /// `GroupMerger(K, V)` for grouping.
    GroupMerger,
    /// `VecMerger(T, op)` for indexed scatter / histograms.
    VecMerger,
}

/// Compact rewrite rule identifier of one certificate step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RewriteRule {
    /// Instance of an algebraic catalog law.
    Law(AlgebraLawId),
    /// Domain-fact elision backed by a linear certificate.
    DomainFact(DomainFactKind),
    /// Weld loop / builder fusion.
    Fusion(BuilderKind),
}

/// Self-contained linear witness: the cited constraint store plus its
/// 3-opcode contradiction certificate.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct LinearWitness {
    /// Cited constraint store (variable domains, premises, optional goal).
    pub problem: LinearProblem,
    /// 3-opcode contradiction certificate replayed against `problem`.
    pub cert: FarkasCert,
}

/// Weld builder fusion witness: producer and consumer node sets of the
/// pre-fusion graph collapsed into one fused builder loop.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FusionCert {
    /// Fused builder kind.
    pub builder: BuilderKind,
    /// Strictly ascending producer node ids of the `before` graph.
    pub producers: Vec<u32>,
    /// Strictly ascending consumer node ids of the `before` graph.
    pub consumers: Vec<u32>,
    /// Fused builder loop node id of the `after` graph.
    pub fused: u32,
}

/// Justification of one rewrite step (rule and witness kinds always agree).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum StepJustification {
    /// Catalog law instance, optionally discharging a single linear side condition.
    Law {
        /// Applied law.
        law: AlgebraLawId,
        /// Optional linear side-condition witness.
        side: Option<LinearWitness>,
    },
    /// Catalog law instance discharging two or more distinct linear side
    /// conditions (canonical form: `sides.len() >= 2`, strictly ascending by
    /// [`crate::linear_witness_digest`]).
    LawMulti {
        /// Applied law.
        law: AlgebraLawId,
        /// Canonical strictly ascending distinct linear witnesses.
        sides: Vec<LinearWitness>,
    },
    /// Domain-fact elision with its mandatory linear witness.
    DomainFact {
        /// Elided check kind.
        kind: DomainFactKind,
        /// Linear contradiction witness.
        witness: LinearWitness,
    },
    /// Weld builder fusion with its fusion witness.
    Fusion(FusionCert),
}

impl StepJustification {
    /// Constructs a canonical law justification from zero, one, or multiple
    /// linear side-condition witnesses (sorted and deduplicated by digest).
    #[must_use]
    pub fn law_with_sides(law: AlgebraLawId, sides: Vec<LinearWitness>) -> Self {
        let mut keyed: Vec<(zed_hash::Digest, LinearWitness)> = sides
            .into_iter()
            .map(|w| (crate::cert_codec::linear_witness_digest(&w), w))
            .collect();
        keyed.sort_unstable_by_key(|(d, _)| *d);
        keyed.dedup_by_key(|(d, _)| *d);
        let mut deduped: Vec<LinearWitness> = keyed.into_iter().map(|(_, w)| w).collect();
        match deduped.len() {
            0 => Self::Law { law, side: None },
            1 => Self::Law {
                law,
                side: deduped.pop(),
            },
            _ => Self::LawMulti {
                law,
                sides: deduped,
            },
        }
    }

    /// Returns the compact rule identifier of this justification.
    #[must_use]
    pub fn rule(&self) -> RewriteRule {
        match self {
            Self::Law { law, .. } | Self::LawMulti { law, .. } => RewriteRule::Law(*law),
            Self::DomainFact { kind, .. } => RewriteRule::DomainFact(*kind),
            Self::Fusion(f) => RewriteRule::Fusion(f.builder),
        }
    }

    /// Returns the law identifier and slice of linear side witnesses for `Law`
    /// or `LawMulti` justifications, or `None` for non-law steps.
    #[must_use]
    pub fn law_parts(&self) -> Option<(AlgebraLawId, &[LinearWitness])> {
        match self {
            Self::Law { law, side } => Some((*law, side.as_slice())),
            Self::LawMulti { law, sides } => Some((*law, sides.as_slice())),
            Self::DomainFact { .. } | Self::Fusion(_) => None,
        }
    }

    /// Returns all embedded linear witnesses carried by this justification.
    #[must_use]
    pub fn linear_witnesses(&self) -> &[LinearWitness] {
        match self {
            Self::Law { side, .. } => side.as_slice(),
            Self::LawMulti { sides, .. } => sides.as_slice(),
            Self::DomainFact { witness, .. } => std::slice::from_ref(witness),
            Self::Fusion(_) => &[],
        }
    }

    /// Returns the first embedded linear witness, if any.
    #[must_use]
    pub fn linear_witness(&self) -> Option<&LinearWitness> {
        self.linear_witnesses().first()
    }
}

/// One atomic `(rule, witness, before, after)` rewrite transition.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RewriteStep {
    /// Content address of the graph before this step.
    pub before: ContentAddress,
    /// Content address of the graph after this step.
    pub after: ContentAddress,
    /// Strictly ascending matched node ids of the `before` graph.
    pub matched: Vec<u32>,
    /// Rule and witness justification.
    pub justification: StepJustification,
}

/// Complete rewrite certificate chaining `initial` to `final_addr`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VerifyCert {
    /// Content address of the input module.
    pub initial: ContentAddress,
    /// Content address of the optimized module.
    pub final_addr: ContentAddress,
    /// Contiguous ordered rewrite steps.
    pub steps: Vec<RewriteStep>,
}
