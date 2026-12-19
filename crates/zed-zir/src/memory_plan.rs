//! Unified Memory Plan (UMP) static ownership cardinality, placement, and
//! Perceus RC-elision data model (`design/05-compilation-and-runtime/10-unified-memory-plan.md`).
//!
//! Computes a fail-closed, `O(V + E)` static memory plan over a validated
//! `(ZirModule, ModuleRcPlan)` pair so `zed-codegen` can elide `FLAT_RC_OFF`
//! loads, `rc == 1` branches, CoW slow paths, `TryReuse`/`DismantleTake`
//! runtime checks, and `Drop` `rc == 0` branches once independently certified
//! by `zed-verify::memory_plan_check`.

#![forbid(unsafe_code)]

/// Precision fresh-allocation, non-retaining borrow, and small-tuple arity classifiers.
#[path = "memory_plan_classify.rs"]
pub mod classify;

pub use classify::MAX_STACK_LOCAL_TUPLE_ARITY;
use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, Hasher};

use crate::ir::{FuncId, NodeId, RegionId, ValueId, ZirModule};
use crate::memory_plan_eval::{analyze_and_verify_seeds, analyze_static_memory};
use crate::rc_model::{ModuleRcPlan, RcPlanError};
use crate::rc_verify::verify_rc_balance;

/// Domain-separation version tag for [`StaticMemoryPlan::digest`] BLAKE3 commitments.
pub const MEMORY_PLAN_HASH_TAG: &str = "zed.zir.memory_plan.v1";

/// Static reference-count cardinality assigned to a ZIR [`ValueId`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StaticCard {
    /// Unboxed scalar, niche value, or unreachable value (zero heap RC ops).
    #[default]
    Scalar,
    /// Borrowed heap reference whose owner strictly outlives the borrow (`0` Dup, `0` Drop).
    Borrowed,
    /// Statically proven single-owner (`rc == 1`) with zero external aliases.
    Unique,
    /// Statically proven shared (`rc >= 2`): `Drop` lowers to bare `rc -= 1` (never frees).
    KnownShared,
    /// Runtime refcount unknown (`rc >= 1`): standard dynamic Perceus check.
    Dynamic,
}

impl StaticCard {
    /// Monotone lattice join (`Unique ⊔ Unique = Unique`, `KnownShared ⊔ KnownShared = KnownShared`,
    /// mixed heap cards join to `Dynamic`).
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Scalar, x) | (x, Self::Scalar) => x,
            (Self::Unique, Self::Unique) => Self::Unique,
            (Self::Borrowed, Self::Borrowed) => Self::Borrowed,
            (Self::KnownShared, Self::KnownShared) => Self::KnownShared,
            _ => Self::Dynamic,
        }
    }

    /// Returns `true` iff this value is statically proven single-owner (`rc == 1`).
    #[must_use]
    pub const fn is_unique(self) -> bool {
        matches!(self, Self::Unique)
    }

    /// Returns `true` iff this value is statically proven shared (`rc >= 2`).
    #[must_use]
    pub const fn is_known_shared(self) -> bool {
        matches!(self, Self::KnownShared)
    }

    /// Returns `true` iff this value is borrowed (`0` Dup/Drop).
    #[must_use]
    pub const fn is_borrowed(self) -> bool {
        matches!(self, Self::Borrowed)
    }

    /// Canonical wire tag for framed BLAKE3 hashing.
    #[must_use]
    pub const fn tag_u8(self) -> u8 {
        match self {
            Self::Scalar => 0,
            Self::Borrowed => 1,
            Self::Unique => 2,
            Self::KnownShared => 3,
            Self::Dynamic => 4,
        }
    }
}

/// Static allocation placement tier assigned to a ZIR [`ValueId`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StaticPlacement {
    /// Unboxed scalar or niche register value (`0 B` heap, `0 B` stack).
    #[default]
    Register,
    /// Non-escaping single-owner allocation strictly bounded by `enclosing_region`
    /// (`0 B` heap, zero RC header word, zero `malloc`/`free`).
    StackLocal {
        /// Enclosing region whose exit bounds this allocation's lifetime.
        enclosing_region: RegionId,
    },
    /// Region-scoped allocation eligible for `O(1)` bulk release at `enclosing_region` exit.
    RegionArena {
        /// Enclosing region owning the bump arena.
        enclosing_region: RegionId,
    },
    /// General Perceus-managed heap placement governed by [`StaticCard`].
    Heap,
}

impl StaticPlacement {
    /// Returns `true` iff this value is placed in a non-escaping stack frame slot.
    #[must_use]
    pub const fn is_stack_local(self) -> bool {
        matches!(self, Self::StackLocal { .. })
    }

    /// Returns `true` iff this value is placed in a scoped bump `RegionArena`.
    #[must_use]
    pub const fn is_region_arena(self) -> bool {
        matches!(self, Self::RegionArena { .. })
    }
}

/// Per-node certified Perceus runtime-check elision flags.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct NodeElisionPlan {
    /// Container input slot 0 is statically `Unique` (`rc == 1`): elide `FLAT_RC_OFF` load,
    /// `cmp rc, 1` branch, and CoW clone slow path.
    pub elide_cow_check: bool,
    /// `RcOp::TryReuse` source is statically `Unique`: unconditional in-place overwrite.
    pub unconditional_reuse: bool,
    /// `RcOp::DismantleTake` aggregate is statically `Unique`: bare field word load.
    pub unconditional_dismantle: bool,
    /// Bitmask of `pre[k]` `RcOp::Drop` ops where target is statically `Unique` (`rc == 1`).
    pub unique_pre_drop_mask: u64,
    /// Bitmask of `post[k]` `RcOp::Drop` ops where target is statically `Unique` (`rc == 1`).
    pub unique_post_drop_mask: u64,
    /// Bitmask of `pre[k]` `RcOp::Drop` ops where target is statically `KnownShared` (`rc >= 2`).
    pub shared_pre_drop_mask: u64,
    /// Bitmask of `post[k]` `RcOp::Drop` ops where target is statically `KnownShared` (`rc >= 2`).
    pub shared_post_drop_mask: u64,
}

impl NodeElisionPlan {
    /// Returns `true` when any elision bit is enabled on this node.
    #[must_use]
    pub const fn has_any(self) -> bool {
        self.elide_cow_check
            || self.unconditional_reuse
            || self.unconditional_dismantle
            || self.unique_pre_drop_mask != 0
            || self.unique_post_drop_mask != 0
            || self.shared_pre_drop_mask != 0
            || self.shared_post_drop_mask != 0
    }

    /// Returns `true` iff `pre[idx]` is certified as an unconditional `rc == 1` drop.
    #[must_use]
    pub const fn is_unique_pre_drop(self, idx: usize) -> bool {
        idx < 64 && (self.unique_pre_drop_mask & (1u64 << idx)) != 0
    }

    /// Returns `true` iff `post[idx]` is certified as an unconditional `rc == 1` drop.
    #[must_use]
    pub const fn is_unique_post_drop(self, idx: usize) -> bool {
        idx < 64 && (self.unique_post_drop_mask & (1u64 << idx)) != 0
    }

    /// Returns `true` iff `pre[idx]` is certified as a non-freeing `rc >= 2` decrement.
    #[must_use]
    pub const fn is_shared_pre_drop(self, idx: usize) -> bool {
        idx < 64 && (self.shared_pre_drop_mask & (1u64 << idx)) != 0
    }

    /// Returns `true` iff `post[idx]` is certified as a non-freeing `rc >= 2` decrement.
    #[must_use]
    pub const fn is_shared_post_drop(self, idx: usize) -> bool {
        idx < 64 && (self.shared_post_drop_mask & (1u64 << idx)) != 0
    }
}

/// Per-region entry/exit `RcOp::Drop` elision masks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RegionElisionPlan {
    /// Bitmask of `entry_ops[k]` `Drop` ops certified `Unique` (`rc == 1`).
    pub unique_entry_drop_mask: u64,
    /// Bitmask of `entry_ops[k]` `Drop` ops certified `KnownShared` (`rc >= 2`).
    pub shared_entry_drop_mask: u64,
    /// Bitmask of `exit_ops[k]` `Drop` ops certified `Unique` (`rc == 1`).
    pub unique_exit_drop_mask: u64,
    /// Bitmask of `exit_ops[k]` `Drop` ops certified `KnownShared` (`rc >= 2`).
    pub shared_exit_drop_mask: u64,
}

/// Summary counters for telemetry (`--remarks=opt`) and verification audits.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StaticMemoryPlanStats {
    /// Heap values classified as statically `Unique` (`rc == 1`).
    pub unique_values: usize,
    /// Heap values classified as statically `KnownShared` (`rc >= 2`).
    pub known_shared_values: usize,
    /// Heap values classified as `Borrowed`.
    pub borrowed_values: usize,
    /// Non-escaping allocations classified as `StackLocal`.
    pub stack_local_values: usize,
    /// Non-escaping component allocations classified as `RegionArena`.
    pub region_arena_values: usize,
    /// Mutating container nodes with `rc == 1` + CoW check elided.
    pub elided_cow_checks: usize,
    /// `RcOp::TryReuse` sites lowered to unconditional in-place reuse.
    pub unconditional_reuses: usize,
    /// `RcOp::DismantleTake` sites lowered to bare field loads.
    pub unconditional_dismantles: usize,
    /// `RcOp::Drop` ops lowered to unconditional static `drop_unique`.
    pub unique_drops: usize,
    /// `RcOp::Drop` ops lowered to non-branching `rc -= 1`.
    pub shared_drops: usize,
}

/// Fail-closed violation reported when a claimed [`FuncId`] parameter seed fails
/// inductive call-site or external-root soundness verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemoryPlanSeedViolation {
    /// Function whose parameter seed failed verification.
    pub func: FuncId,
    /// Zero-based parameter slot.
    pub param_index: usize,
    /// Unsound claimed cardinality.
    pub claimed: StaticCard,
    /// Human-readable reason for rejection.
    pub reason: &'static str,
}

/// Complete certified-ready static memory plan for a [`ZirModule`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StaticMemoryPlan {
    /// Static ownership cardinality per [`ValueId`].
    pub value_card: DenseMap<ValueId, StaticCard>,
    /// Static placement tier per [`ValueId`].
    pub value_placement: DenseMap<ValueId, StaticPlacement>,
    /// Per-node Perceus runtime-check elision flags.
    pub node_elisions: DenseMap<NodeId, NodeElisionPlan>,
    /// Per-region entry/exit drop elision flags.
    pub region_elisions: DenseMap<RegionId, RegionElisionPlan>,
    /// Inter-procedural static return cardinalities per top-level [`FuncId`].
    pub func_return_cards: DenseMap<FuncId, Vec<StaticCard>>,
    /// Entry parameter cardinality seeds used to produce this plan (for polyvariant UMP-2).
    pub func_param_seeds: DenseMap<FuncId, Vec<StaticCard>>,
    /// Summary counts across the module.
    pub stats: StaticMemoryPlanStats,
}

impl StaticMemoryPlan {
    /// Returns the static cardinality assigned to `value`.
    #[must_use]
    pub fn card(&self, value: ValueId) -> StaticCard {
        self.value_card
            .get(value)
            .copied()
            .unwrap_or(StaticCard::Dynamic)
    }

    /// Returns the static placement assigned to `value`.
    #[must_use]
    pub fn placement(&self, value: ValueId) -> StaticPlacement {
        self.value_placement
            .get(value)
            .copied()
            .unwrap_or(StaticPlacement::Heap)
    }

    /// Returns the certified elision flags for `node`.
    #[must_use]
    pub fn node_elision(&self, node: NodeId) -> NodeElisionPlan {
        self.node_elisions.get(node).copied().unwrap_or_default()
    }

    /// Returns the certified entry/exit drop elision flags for `region`.
    #[must_use]
    pub fn region_elision(&self, region: RegionId) -> RegionElisionPlan {
        self.region_elisions
            .get(region)
            .copied()
            .unwrap_or_default()
    }

    /// Computes a deterministic domain-separated BLAKE3-256 digest of the full plan.
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_str(MEMORY_PLAN_HASH_TAG);
        h.write_u64(self.value_card.len() as u64);
        for (vid, &card) in self.value_card.iter() {
            h.write_u32(vid.index() as u32);
            h.write_u8(card.tag_u8());
        }
        h.write_u64(self.value_placement.len() as u64);
        for (vid, &pl) in self.value_placement.iter() {
            h.write_u32(vid.index() as u32);
            match pl {
                StaticPlacement::Register => h.write_u8(0),
                StaticPlacement::StackLocal { enclosing_region } => {
                    h.write_u8(1);
                    h.write_u32(enclosing_region.index() as u32);
                }
                StaticPlacement::RegionArena { enclosing_region } => {
                    h.write_u8(2);
                    h.write_u32(enclosing_region.index() as u32);
                }
                StaticPlacement::Heap => h.write_u8(3),
            }
        }
        h.write_u64(self.node_elisions.len() as u64);
        for (nid, &el) in self.node_elisions.iter() {
            h.write_u32(nid.index() as u32);
            let flags = u8::from(el.elide_cow_check)
                | (u8::from(el.unconditional_reuse) << 1)
                | (u8::from(el.unconditional_dismantle) << 2);
            h.write_u8(flags);
            h.write_u64(el.unique_pre_drop_mask);
            h.write_u64(el.unique_post_drop_mask);
            h.write_u64(el.shared_pre_drop_mask);
            h.write_u64(el.shared_post_drop_mask);
        }
        h.write_u64(self.region_elisions.len() as u64);
        for (rid, &re) in self.region_elisions.iter() {
            h.write_u32(rid.index() as u32);
            h.write_u64(re.unique_entry_drop_mask);
            h.write_u64(re.shared_entry_drop_mask);
            h.write_u64(re.unique_exit_drop_mask);
            h.write_u64(re.shared_exit_drop_mask);
        }
        h.write_u64(self.func_param_seeds.len() as u64);
        for (fid, seeds) in self.func_param_seeds.iter() {
            h.write_u32(fid.index() as u32);
            h.write_u64(seeds.len() as u64);
            for &c in seeds {
                h.write_u8(c.tag_u8());
            }
        }
        h.write_u64(self.func_return_cards.len() as u64);
        for (fid, rets) in self.func_return_cards.iter() {
            h.write_u32(fid.index() as u32);
            h.write_u64(rets.len() as u64);
            for &c in rets {
                h.write_u8(c.tag_u8());
            }
        }
        h.finish()
    }
}

/// Independently verifies that every claimed non-default entry seed in `param_seeds` is
/// inductively sound across all direct call sites and external entry boundaries, returning
/// the authoritative [`StaticMemoryPlan`] derived from those verified seeds.
///
/// # Errors
/// Returns [`MemoryPlanSeedViolation`] if any external root claims `Unique`/`KnownShared`,
/// or if any direct call site passes an argument weaker than the claimed parameter seed.
pub fn verify_param_seeds_inductive(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    param_seeds: &DenseMap<FuncId, Vec<StaticCard>>,
) -> Result<StaticMemoryPlan, MemoryPlanSeedViolation> {
    analyze_and_verify_seeds(module, rc_plan, param_seeds)
}

/// Computes the `O(V + E)` static ownership, placement, and Perceus-elision plan for `module`.
///
/// Validates `rc_plan` via [`verify_rc_balance`] first so downstream consumers can never
/// observe elisions derived from an unbalanced RC plan.
///
/// # Errors
/// Returns [`RcPlanError`] if `module` or `rc_plan` fails structural or RC-balance verification.
pub fn plan_static_memory(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
) -> Result<StaticMemoryPlan, RcPlanError> {
    plan_static_memory_with_seeds(module, rc_plan, &DenseMap::default())
}

/// Computes the `O(V + E)` static memory plan with optional per-function entry parameter seeds
/// (used by polyvariant ownership specialization in UMP-2).
///
/// Any seed requesting `Unique` on a `Borrowed` or scalar parameter is silently clamped to its
/// true mode (`Borrowed`/`Scalar`), and `@memoized` / `@cryptosafe` isolation invariants are
/// strictly enforced.
///
/// # Errors
/// Returns [`RcPlanError`] if `module` or `rc_plan` fails structural or RC-balance verification.
pub fn plan_static_memory_with_seeds(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    param_seeds: &DenseMap<FuncId, Vec<StaticCard>>,
) -> Result<StaticMemoryPlan, RcPlanError> {
    verify_rc_balance(module, rc_plan)?;
    Ok(analyze_static_memory(module, rc_plan, param_seeds))
}
