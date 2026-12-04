//! Canonical RVSDG `patch` & `splice` plans, domain-pruned atom metadata,
//! validation, α-invariant BLAKE3 content addressing, iterative anti-OOM binary
//! codec, structured RVSDG lowering, and deterministic parity evaluation
//! (`design/03-04 §4.5`, `design/04-01:198-199`, `design/06-04:83-84`).

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::facts::ZirType;

pub use crate::patch_codec::{
    PATCH_CODEC_MAGIC, PATCH_CODEC_VERSION, decode_patch_plan, decode_splice_plan,
    encode_patch_plan, encode_splice_plan,
};
pub use crate::patch_dynamic::{DynamicDeltaEntry, DynamicPatchSpec};
pub use crate::patch_dynamic_eval::eval_dynamic_patch_plan;
pub use crate::patch_eval::{
    EvalFunctionOverlay, EvalFunctionSlot, PATCH_EVAL_ATOM_EXISTS, PATCH_EVAL_ATOM_MISSING,
    PATCH_EVAL_ATOM_OOB, PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal,
    eval_patch_plan, eval_splice_plan,
};
pub use crate::patch_hash::{
    PATCH_LOWER_HASH_TAG, PATCH_PLAN_HASH_TAG, compute_patch_lowered_digest,
    compute_patch_plan_digest, compute_splice_plan_digest,
};
pub use crate::patch_interp::{eval_lowered_dynamic_patch_zir, eval_lowered_patch_zir};
pub use crate::patch_lower::{PatchLoweredIr, lower_patch_plan_to_zir, lower_splice_plan_to_zir};
pub use crate::patch_validate::{PatchPlanError, validate_patch_plan, validate_splice_plan};

/// Operation mode: keyed `patch` vs positional/origin atomic-wave `splice`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PatchOpKind {
    /// Keyed bulk update (`m.patch(delta)`).
    Patch,
    /// Positional (`RankArray`) or origin-keyed (`Seq`) atomic-wave edit (`xs.splice(delta)`).
    Splice,
}

impl PatchOpKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Patch => 1,
            Self::Splice => 2,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Patch),
            2 => Some(Self::Splice),
            _ => None,
        }
    }
}

/// Target collection or function family for a [`PatchPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PatchTargetKind {
    /// Persistent keyed map (`K ->? V`).
    Map,
    /// Dense rank-indexed array (`int[0..<n] -> V`).
    RankArray,
    /// Persistent origin-keyed sequence (`Seq`).
    Seq,
    /// Function value updated via persistent override map (`K -> V`).
    FunctionOverride,
}

impl PatchTargetKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Map => 1,
            Self::RankArray => 2,
            Self::Seq => 3,
            Self::FunctionOverride => 4,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Map),
            2 => Some(Self::RankArray),
            3 => Some(Self::Seq),
            4 => Some(Self::FunctionOverride),
            _ => None,
        }
    }
}

/// Domain-pruning metadata tracking which loose failure atoms remain possible
/// after static `(L, U)` domain analysis (`design/04-01:198-199`, `design/06-04:83-84`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PatchDomainPrune {
    /// `true` iff `#exists` is NOT statically discharged.
    pub may_emit_exists: bool,
    /// `true` iff `#missing` is NOT statically discharged.
    pub may_emit_missing: bool,
    /// `true` iff `#outOfBounds` is NOT statically discharged.
    pub may_emit_oob: bool,
}

impl PatchDomainPrune {
    /// All failure atoms statically discharged (clean non-failing result type `V`).
    #[must_use]
    pub const fn pruned_all() -> Self {
        Self {
            may_emit_exists: false,
            may_emit_missing: false,
            may_emit_oob: false,
        }
    }

    /// Returns `true` iff at least one loose failure atom remains possible.
    #[must_use]
    pub const fn has_any_failure_atom(self) -> bool {
        self.may_emit_exists || self.may_emit_missing || self.may_emit_oob
    }
}

/// Shared edit operator kind (`Edit(V) = #set(V) | #insert(V) | #delete | #update(V -> V)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PatchEditKind {
    /// `#set(v)` — unconditionally lands `v`, repairing any prior failure.
    Set,
    /// `#insert(v)` — requires absence (or inserts into gap in `splice`), else `#exists`.
    Insert,
    /// `#delete` — requires presence, else `#missing`.
    Delete,
    /// `#update(f)` — requires presence and applies `f`, else `#missing`.
    Update,
}

impl PatchEditKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Set => 1,
            Self::Insert => 2,
            Self::Delete => 3,
            Self::Update => 4,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Set),
            2 => Some(Self::Insert),
            3 => Some(Self::Delete),
            4 => Some(Self::Update),
            _ => None,
        }
    }
}

/// Static key-presence knowledge supplied by `(L, U)` domain bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PatchKeyPresence {
    /// Key is statically proved present (`k <: L`).
    GuaranteedPresent,
    /// Key is statically proved absent (`k & U == never`).
    GuaranteedAbsent,
    /// Key membership is determined at runtime.
    Dynamic,
}

impl PatchKeyPresence {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::GuaranteedPresent => 1,
            Self::GuaranteedAbsent => 2,
            Self::Dynamic => 3,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::GuaranteedPresent),
            2 => Some(Self::GuaranteedAbsent),
            3 => Some(Self::Dynamic),
            _ => None,
        }
    }
}

/// Pure deterministic update kernel embedded in a [`PatchEditSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PatchUpdateOp {
    /// Identity (`v -> v`).
    Identity,
    /// Checked addition (`v -> v + delta`).
    AddConst(i64),
    /// Checked multiplication (`v -> v * factor`).
    MulConst(i64),
    /// Emits a specific loose failure atom (`v -> #atom_id`).
    EmitFailureAtom(u32),
}

impl PatchUpdateOp {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Identity => 1,
            Self::AddConst(_) => 2,
            Self::MulConst(_) => 3,
            Self::EmitFailureAtom(_) => 4,
        }
    }
}

/// Canonical single edit entry inside a [`PatchPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchEditSpec {
    /// Zero-based dense slot index (`0..edits.len()`).
    pub slot: u32,
    /// Target key (integer key, rank index, or `Seq` origin key ID; `0` when `is_seq_end`).
    pub key: i64,
    /// `true` iff this edit targets `Seq` `#end` tail gap (legal only for `Seq` `Splice`).
    pub is_seq_end: bool,
    /// Rank ordering multiple edits at the same key (`EditRank`).
    pub rank: i64,
    /// Edit operator (`Set`, `Insert`, `Delete`, `Update`).
    pub kind: PatchEditKind,
    /// Literal value payload for `Set` / `Insert` (`None` for `Delete` / `Update`).
    pub value: Option<i64>,
    /// Update kernel for `Update` (`None` for `Set` / `Insert` / `Delete`).
    pub update_op: Option<PatchUpdateOp>,
    /// Origin key assigned to inserted entries in `Seq` `Splice`.
    pub insert_origin_key: Option<i64>,
    /// Static `(L, U)` key presence fact.
    pub presence: PatchKeyPresence,
    /// Optional debug label (ignored by α-invariant BLAKE3 hashing).
    pub debug_name: Option<SymId>,
}

impl PatchEditSpec {
    /// Constructs a canonical `#set(val)` edit spec.
    #[must_use]
    pub const fn set(slot: u32, key: i64, rank: i64, val: i64, presence: PatchKeyPresence) -> Self {
        Self {
            slot,
            key,
            is_seq_end: false,
            rank,
            kind: PatchEditKind::Set,
            value: Some(val),
            update_op: None,
            insert_origin_key: None,
            presence,
            debug_name: None,
        }
    }

    /// Constructs a canonical `#insert(val)` edit spec (for `Map`, `FunctionOverride`, or `RankArray` `Splice`).
    #[must_use]
    pub const fn insert(
        slot: u32,
        key: i64,
        rank: i64,
        val: i64,
        presence: PatchKeyPresence,
    ) -> Self {
        Self {
            slot,
            key,
            is_seq_end: false,
            rank,
            kind: PatchEditKind::Insert,
            value: Some(val),
            update_op: None,
            insert_origin_key: None,
            presence,
            debug_name: None,
        }
    }

    /// Constructs a canonical `#delete` edit spec.
    #[must_use]
    pub const fn delete(slot: u32, key: i64, rank: i64, presence: PatchKeyPresence) -> Self {
        Self {
            slot,
            key,
            is_seq_end: false,
            rank,
            kind: PatchEditKind::Delete,
            value: None,
            update_op: None,
            insert_origin_key: None,
            presence,
            debug_name: None,
        }
    }

    /// Constructs a canonical `#update(op)` edit spec.
    #[must_use]
    pub const fn update(
        slot: u32,
        key: i64,
        rank: i64,
        op: PatchUpdateOp,
        presence: PatchKeyPresence,
    ) -> Self {
        Self {
            slot,
            key,
            is_seq_end: false,
            rank,
            kind: PatchEditKind::Update,
            value: None,
            update_op: Some(op),
            insert_origin_key: None,
            presence,
            debug_name: None,
        }
    }

    /// Constructs a `Seq` `Splice` `#insert(val)` targeting existing `origin_key` with new `insert_origin_key`.
    #[must_use]
    pub const fn seq_insert(
        slot: u32,
        origin_key: i64,
        rank: i64,
        val: i64,
        insert_origin_key: i64,
        presence: PatchKeyPresence,
    ) -> Self {
        Self {
            slot,
            key: origin_key,
            is_seq_end: false,
            rank,
            kind: PatchEditKind::Insert,
            value: Some(val),
            update_op: None,
            insert_origin_key: Some(insert_origin_key),
            presence,
            debug_name: None,
        }
    }

    /// Constructs a `Seq` `Splice` `#insert(val)` targeting `#end` tail gap with new `insert_origin_key`.
    #[must_use]
    pub const fn seq_end_insert(slot: u32, rank: i64, val: i64, insert_origin_key: i64) -> Self {
        Self {
            slot,
            key: 0,
            is_seq_end: true,
            rank,
            kind: PatchEditKind::Insert,
            value: Some(val),
            update_op: None,
            insert_origin_key: Some(insert_origin_key),
            presence: PatchKeyPresence::GuaranteedPresent,
            debug_name: None,
        }
    }
}

/// Complete canonical RVSDG `patch`/`splice` plan descriptor with α-invariant digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchPlan {
    /// Operation kind (`Patch` vs `Splice`).
    pub op_kind: PatchOpKind,
    /// Target collection/function kind.
    pub target_kind: PatchTargetKind,
    /// Canonical key type `K`.
    pub key_ty: ZirType,
    /// Canonical base value type `V`.
    pub val_ty: ZirType,
    /// Optional statically proven target length `n` (`RankArray` `int[0..<n] -> V`).
    pub static_target_len: Option<u64>,
    /// Static domain-pruned failure atom metadata.
    pub domain_prune: PatchDomainPrune,
    /// Strictly ascending canonical edit list ordered by `(is_seq_end, key, rank)`.
    pub edits: Vec<PatchEditSpec>,
    /// Optional dynamic RVSDG-keyed batch specification (`F-15`; `None` for static literal plans).
    pub dynamic_delta: Option<DynamicPatchSpec>,
    /// Optional debug plan name (ignored by α-invariant BLAKE3 hashing).
    pub debug_name: Option<SymId>,
    /// Source span (ignored by α-invariant BLAKE3 hashing).
    pub span: Span,
    /// α-invariant framed BLAKE3-256 digest (`Domain::Zir`).
    pub digest: Digest,
}

impl PatchPlan {
    /// Constructs a [`PatchPlan`] and computes its canonical α-invariant BLAKE3 digest.
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "canonical PatchPlan constructor mirrors all normative plan fields"
    )]
    pub fn new(
        op_kind: PatchOpKind,
        target_kind: PatchTargetKind,
        key_ty: ZirType,
        val_ty: ZirType,
        static_target_len: Option<u64>,
        domain_prune: PatchDomainPrune,
        edits: Vec<PatchEditSpec>,
        debug_name: Option<SymId>,
        span: Span,
        interner: &Interner,
    ) -> Self {
        let mut plan = Self {
            op_kind,
            target_kind,
            key_ty,
            val_ty,
            static_target_len,
            domain_prune,
            edits,
            dynamic_delta: None,
            debug_name,
            span,
            digest: Digest::from_bytes([0; 32]),
        };
        plan.digest = plan.compute_digest(interner);
        plan
    }

    /// Recomputes the α-invariant framed BLAKE3 digest (ignoring debug names and spans).
    #[must_use]
    pub fn compute_digest(&self, interner: &Interner) -> Digest {
        compute_patch_plan_digest(self, interner)
    }

    /// Returns `true` iff [`Self::digest`] matches [`Self::compute_digest`].
    #[must_use]
    pub fn verify_digest(&self, interner: &Interner) -> bool {
        self.digest == self.compute_digest(interner)
    }

    /// Returns the number of edits in `O(1)`.
    #[must_use]
    pub const fn edit_count(&self) -> usize {
        self.edits.len()
    }
}

/// Typed positional/origin splice plan wrapper enforcing [`PatchOpKind::Splice`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SplicePlan {
    /// Underlying canonical [`PatchPlan`] (`op_kind == PatchOpKind::Splice`).
    pub inner: PatchPlan,
}

impl SplicePlan {
    /// Constructs a [`SplicePlan`] and computes its canonical α-invariant BLAKE3 digest.
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "canonical SplicePlan constructor mirrors all normative splice-plan fields"
    )]
    pub fn new(
        target_kind: PatchTargetKind,
        key_ty: ZirType,
        val_ty: ZirType,
        static_target_len: Option<u64>,
        domain_prune: PatchDomainPrune,
        edits: Vec<PatchEditSpec>,
        debug_name: Option<SymId>,
        span: Span,
        interner: &Interner,
    ) -> Self {
        Self {
            inner: PatchPlan::new(
                PatchOpKind::Splice,
                target_kind,
                key_ty,
                val_ty,
                static_target_len,
                domain_prune,
                edits,
                debug_name,
                span,
                interner,
            ),
        }
    }

    /// Borrows the underlying [`PatchPlan`].
    #[must_use]
    pub const fn as_patch_plan(&self) -> &PatchPlan {
        &self.inner
    }

    /// Recomputes the α-invariant BLAKE3 digest.
    #[must_use]
    pub fn compute_digest(&self, interner: &Interner) -> Digest {
        self.inner.compute_digest(interner)
    }

    /// Returns `true` iff the stored digest matches recomputed α-invariant hash.
    #[must_use]
    pub fn verify_digest(&self, interner: &Interner) -> bool {
        self.inner.verify_digest(interner)
    }
}
