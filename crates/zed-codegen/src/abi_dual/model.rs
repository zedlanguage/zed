//! Data model, errors, and framed BLAKE3 digests for Dual-Strategy Lowering
//! and compiler-derived safe niche unboxing.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{FastHashMap, FastHashSet, Hasher};
use zed_zir::{FuncId, ValueId, ZirError};

/// Canonical BLAKE3 domain tag for [`LayoutWitnessTable::layout_digest`].
pub const LAYOUT_WITNESS_DOMAIN: &str = "zed.codegen.layout_witness.v1";

/// Canonical BLAKE3 domain tag for [`DualLoweringPlan::plan_digest`].
pub const ABI_DUAL_PLAN_DOMAIN: &str = "zed.codegen.abi_dual_plan.v1";

/// Maximum bare atoms packable into null + low 3 alignment bits of a single
/// 8-byte-aligned `RtHeap` pointer (`0` and `0b001..=0b111`).
pub const MAX_NICHED_PTR_ATOMS: u8 = 7;

/// Inline zero-allocation bare-atom table capacity stored inside [`DualNichePlan`].
pub const MAX_INLINE_NICHE_ATOMS: usize = 32;

/// Build profile governing Dual-Strategy Lowering selection (`design/05-04 §1.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuildProfile {
    /// Release / benchmark speed build (`OptLevel::Speed`).
    Speed,
    /// Fast developer edit-compile-run build (`OptLevel::Fast`).
    Fast,
    /// Code-size-constrained build (`OptLevel::Size`).
    Size,
    /// Interactive `zedc check` loop.
    Check,
    /// Unit / integration `zedc test` loop.
    Test,
    /// Language Server Protocol incremental compilation.
    Lsp,
}

impl BuildProfile {
    /// Deterministically selects the Dual-Strategy lowering mode for this profile.
    #[inline]
    #[must_use]
    pub const fn lowering_strategy(self) -> LoweringStrategy {
        match self {
            Self::Speed => LoweringStrategy::MonomorphizedSpeed,
            Self::Fast | Self::Size | Self::Check | Self::Test | Self::Lsp => {
                LoweringStrategy::LayoutPolymorphicWitness
            }
        }
    }

    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Speed => 1,
            Self::Fast => 2,
            Self::Size => 3,
            Self::Check => 4,
            Self::Test => 5,
            Self::Lsp => 6,
        }
    }
}

/// Dual-Strategy lowering path (`design/05-04 §1.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoweringStrategy {
    /// Monomorphized speed path (`OptLevel::Speed`): specialized registers & SIMD/fusion.
    MonomorphizedSpeed,
    /// Layout-polymorphic witness-table path (`Fast`/`Size`/`Check`/`Test`/`Lsp`):
    /// one shared machine-code body parameterized by pointer-sized [`LayoutWitnessTable`].
    LayoutPolymorphicWitness,
}

impl LoweringStrategy {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::MonomorphizedSpeed => 1,
            Self::LayoutPolymorphicWitness => 2,
        }
    }
}

/// Pointer-sized runtime layout witness descriptor passed to layout-polymorphic
/// callees (`design/05-04 §1.5(1)-(2)`).
///
/// Obeys **One Representation Per Type**: concrete `size`, `align`, and
/// `ownership_slots` are identical under both [`LoweringStrategy`] variants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LayoutWitnessTable {
    /// Exact unboxed value size in bytes.
    pub size: u32,
    /// Exact required power-of-two alignment in bytes (`>= 1`).
    pub align: u32,
    /// Flattened bitmask of refcounted ownership slots (`0` for pure unboxed scalars).
    pub ownership_slots: u32,
    /// Whether dropping this value requires a `drop_fn` dispatch.
    pub needs_drop: bool,
    /// Whether duplicating this value requires a `dup_fn` dispatch.
    pub needs_dup: bool,
    /// Whether structural equality (`eq_fn`) is defined for this type.
    pub has_eq: bool,
    /// Whether canonical total ordering (`cmp_fn`) is defined for this type.
    pub has_cmp: bool,
    /// `true` when layout-polymorphic callees accept a caller-owned `desc.size`
    /// buffer by address (zero boxing/unboxing thunks across boundaries).
    pub pass_by_address: bool,
    /// Framed BLAKE3 digest uniquely identifying this layout descriptor.
    pub layout_digest: [u8; 32],
}

/// ABI boundary classification governing niche unboxing vs. `Word` materialization.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum AbiBoundaryKind {
    /// Internal SSA register or intra-module calling convention (niche unboxing permitted).
    #[default]
    InternalSsa,
    /// External `@export("c")` boundary (MUST materialize standard `Word` / C11 layout).
    ExternalCAbi,
    /// External `@foreign` import boundary (MUST materialize standard `Word` / C11 layout).
    ForeignCall,
    /// Generic 16-byte `Word` runtime entrypoint (`zed_rt_*` / closure trampoline).
    GenericWordAbi,
}

impl AbiBoundaryKind {
    /// Returns `true` when internal single-register niche encoding is permitted.
    #[inline]
    #[must_use]
    pub const fn allows_internal_niche(self) -> bool {
        matches!(self, Self::InternalSsa)
    }

    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::InternalSsa => 1,
            Self::ExternalCAbi => 2,
            Self::ForeignCall => 3,
            Self::GenericWordAbi => 4,
        }
    }
}

/// Compiler-derived internal Low-ZIR / register niche representation (`design/05-01 §3.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DualNicheKind {
    /// `int[0..=i64::MAX] | #a_1 | ... | #a_k`: single `I64` register (`-1..-k` bare atoms).
    NichedI64 {
        /// Number of distinct bare atoms encoded via negative sentinels (`>= 1`).
        bare_atom_count: u32,
    },
    /// `HeapRc | #a_1 | ... | #a_k` (`1..=7`): single `I64` pointer register
    /// (`0` and `0b001..=0b111` encode bare atoms; RC skipped on sentinels).
    NichedPtr {
        /// Number of distinct bare atoms encoded in pointer low-bit/null niches (`1..=7`).
        bare_atom_count: u8,
    },
    /// `f64[nonNaN] | #atom`: single `F64` register (`CANON_NAN_BITS` encodes `#atom`).
    NichedF64,
    /// Sole-constructor single-payload atom wrapper `#tag(T)` erased to bare `T`.
    UnboxedSingleton,
    /// Direct unboxed scalar or finite bare-atom enum needing zero RC.
    UnboxedScalar,
    /// Fail-closed 16-byte `(tag, payload)` runtime `Word`.
    StandardWord,
}

impl DualNicheKind {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::NichedI64 { .. } => 1,
            Self::NichedPtr { .. } => 2,
            Self::NichedF64 => 3,
            Self::UnboxedSingleton => 4,
            Self::UnboxedScalar => 5,
            Self::StandardWord => 6,
        }
    }
}

/// Static proof side-channel flags for [`super::classify_dual_niche`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct DualNicheContext {
    /// `true` iff `zed-domains` statically proved NaN is excluded (`f64[nonNaN]`).
    pub non_nan_proved: bool,
    /// `true` iff the type is a sole-constructor single-payload atom wrapper `#tag(T)`.
    pub sole_singleton_wrapper: bool,
    /// Optional explicit wrapper atom tag for [`DualNicheKind::UnboxedSingleton`] ABI materialization.
    pub singleton_wrapper_tag: u32,
    /// ABI boundary site classification.
    pub boundary: AbiBoundaryKind,
}

/// Strictly zero-allocation (`Copy`) safe niche lowering plan emitted by
/// [`super::classify_dual_niche`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DualNichePlan {
    /// Selected internal representation kind.
    pub kind: DualNicheKind,
    /// Internal SSA register width in bytes (`8` niched/scalar, `16` `StandardWord`).
    pub register_bytes: u8,
    /// `true` when external tag bits or heap wrapper bytes are eliminated internally.
    pub tag_bits_eliminated: bool,
    /// `true` when bare-atom sentinels (or scalars) skip all Perceus RC traffic.
    pub skips_rc_on_sentinels: bool,
    /// Normative ABI invariant (`design/05-01 §3.1(2)`): ALWAYS `true`.
    pub abi_boundary_materializes_word: bool,
    /// Sorted inline bare-atom IDs mapped 1-to-1 to niche sentinel slots.
    pub inline_atoms: [u32; MAX_INLINE_NICHE_ATOMS],
    /// Number of valid entries in `inline_atoms` (`0..=32`).
    pub inline_atom_len: u8,
    /// Wrapper atom ID for [`DualNicheKind::UnboxedSingleton`] (when applicable).
    pub singleton_wrapper_tag: u32,
    /// Expected payload `zed_rt::tag` for [`DualNicheKind::UnboxedSingleton`] / [`DualNicheKind::UnboxedScalar`].
    pub scalar_word_tag: u64,
    /// `true` iff the unboxed scalar register carries IEEE `f32` and requires
    /// `fpromote(types::F64, val)` before boxing into a `tag::F64` runtime `Word`.
    pub scalar_is_f32: bool,
}

impl DualNichePlan {
    /// Returns the active sorted slice of bare-atom IDs mapped to sentinel slots.
    #[inline]
    #[must_use]
    pub fn atoms(&self) -> &[u32] {
        &self.inline_atoms[..self.inline_atom_len as usize]
    }
}

/// Sealed positive-position failure-atom return row (`design/05-04 §1.5(3)`).
///
/// Open failure-atom return unions in positive position are sealed at each concrete
/// call site so they stay monomorphic with `requires_witness_table == false`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SealedResultRow {
    /// Safe niche representation selected for this sealed result row.
    pub niche_plan: DualNichePlan,
    /// `true` iff positive-position return atoms were sealed into a finite closed row.
    pub is_sealed_monomorphic: bool,
    /// Normative invariant: sealed result rows NEVER incur layout witness-table overhead.
    pub requires_witness_table: bool,
}

/// Per-value lowering entry in [`DualLoweringPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ValueLoweringEntry {
    /// Target ZIR SSA value.
    pub value: ValueId,
    /// One-Representation-Per-Type layout descriptor (identical across both strategies).
    pub witness: LayoutWitnessTable,
    /// Safe niche representation plan (with `abi_boundary_materializes_word == true`).
    pub niche: DualNichePlan,
}

/// Per-function Dual-Strategy lowering decision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualFuncPlan {
    /// Target ZIR function handle.
    pub func: FuncId,
    /// Whether this function is type/layout polymorphic.
    pub is_polymorphic: bool,
    /// Selected lowering strategy for this function under the active [`BuildProfile`].
    pub strategy: LoweringStrategy,
    /// Whether this function takes explicit pointer-sized witness-table parameters.
    pub uses_witness_table_params: bool,
    /// Parameter layout witnesses in positional order.
    pub param_witnesses: Vec<LayoutWitnessTable>,
    /// Sealed positive-position result rows (one per function return value).
    pub sealed_results: Vec<SealedResultRow>,
}

/// Configuration for [`super::plan_module_dual_lowering`].
#[derive(Clone, Debug)]
pub struct DualLoweringConfig {
    /// Active build profile selecting MonomorphizedSpeed vs. LayoutPolymorphicWitness.
    pub profile: BuildProfile,
    /// Per-value static niche proof contexts (e.g. `non_nan_proved`, `sole_singleton_wrapper`).
    pub value_contexts: FastHashMap<ValueId, DualNicheContext>,
    /// Set of top-level functions declared layout-polymorphic.
    pub polymorphic_funcs: FastHashSet<FuncId>,
    /// Set of functions exported across `@export("c")` / external ABI boundaries.
    pub abi_export_funcs: FastHashSet<FuncId>,
}

impl DualLoweringConfig {
    /// Creates a default config for `profile` with empty annotation maps.
    #[must_use]
    pub fn new(profile: BuildProfile) -> Self {
        Self {
            profile,
            value_contexts: FastHashMap::default(),
            polymorphic_funcs: FastHashSet::default(),
            abi_export_funcs: FastHashSet::default(),
        }
    }
}

/// Complete certified Dual-Strategy & Safe Niche lowering plan for a [`zed_zir::ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualLoweringPlan {
    /// Active build profile.
    pub profile: BuildProfile,
    /// Primary lowering strategy for polymorphic functions.
    pub strategy: LoweringStrategy,
    /// Per-function Dual-Strategy decisions in deterministic [`FuncId`] order.
    pub func_plans: Vec<DualFuncPlan>,
    /// Per-value layout witness + safe niche decisions in deterministic [`ValueId`] order.
    pub value_entries: Vec<ValueLoweringEntry>,
    /// Count of values lowered via `NichedI64`.
    pub niched_i64_count: usize,
    /// Count of values lowered via `NichedPtr`.
    pub niched_ptr_count: usize,
    /// Count of values lowered via `NichedF64`.
    pub niched_f64_count: usize,
    /// Count of values lowered via `UnboxedSingleton`.
    pub unboxed_singleton_count: usize,
    /// Count of polymorphic functions sharing one witness-table body.
    pub witness_table_func_count: usize,
    /// Count of functions monomorphized on the speed path.
    pub monomorphized_func_count: usize,
    /// Canonical framed BLAKE3 digest over the complete lowering plan.
    pub plan_digest: [u8; 32],
}

/// Fail-closed errors returned by Dual-Strategy planning, niche codecs, and CLIF emission.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum AbiDualError {
    /// Underlying ZIR module failed validation.
    #[error("invalid ZIR module for dual-strategy lowering: {0}")]
    InvalidZir(#[from] ZirError),
    /// Supplied runtime `Word` violates the static domain/niche encoding preconditions.
    #[error("value violates niche encoding domain: {0}")]
    InvalidNicheValue(&'static str),
    /// Supplied raw register word is invalid for decoding under this [`DualNichePlan`].
    #[error("raw register value invalid for niche decoding: {0}")]
    InvalidNicheRaw(&'static str),
    /// One-Representation-Per-Type or Dual-Strategy plan invariant failed verification.
    #[error("dual-strategy lowering invariant violated: {0}")]
    InvariantViolation(&'static str),
    /// Cranelift ISA construction or CLIF IR verification failed.
    #[error("Cranelift CLIF dual-lowering verification failed: {0}")]
    ClifVerification(String),
}

/// Computes the canonical framed BLAKE3 digest for a [`LayoutWitnessTable`].
#[must_use]
pub fn hash_layout_witness(w: &LayoutWitnessTable) -> [u8; 32] {
    let mut h = Hasher::with_domain(LAYOUT_WITNESS_DOMAIN);
    h.write_u32(w.size);
    h.write_u32(w.align);
    h.write_u32(w.ownership_slots);
    h.write_bool(w.needs_drop);
    h.write_bool(w.needs_dup);
    h.write_bool(w.has_eq);
    h.write_bool(w.has_cmp);
    h.write_bool(w.pass_by_address);
    *h.finish().as_bytes()
}

/// Computes the canonical framed BLAKE3 digest for a [`DualLoweringPlan`].
#[must_use]
pub fn hash_dual_plan(plan: &DualLoweringPlan) -> [u8; 32] {
    let mut h = Hasher::with_domain(ABI_DUAL_PLAN_DOMAIN);
    h.write_tag(plan.profile.tag());
    h.write_tag(plan.strategy.tag());
    h.write_u64(plan.func_plans.len() as u64);
    for f in &plan.func_plans {
        h.write_u32(f.func.0);
        h.write_bool(f.is_polymorphic);
        h.write_tag(f.strategy.tag());
        h.write_bool(f.uses_witness_table_params);
        h.write_u64(f.param_witnesses.len() as u64);
        for pw in &f.param_witnesses {
            h.write_bytes(&pw.layout_digest);
        }
        h.write_u64(f.sealed_results.len() as u64);
        for sr in &f.sealed_results {
            h.write_tag(sr.niche_plan.kind.tag());
            h.write_u8(sr.niche_plan.register_bytes);
            h.write_bool(sr.niche_plan.abi_boundary_materializes_word);
            h.write_u32(sr.niche_plan.singleton_wrapper_tag);
            h.write_u64(sr.niche_plan.scalar_word_tag);
            h.write_bool(sr.niche_plan.scalar_is_f32);
            h.write_u8(sr.niche_plan.inline_atom_len);
            for &a in sr.niche_plan.atoms() {
                h.write_u32(a);
            }
            h.write_bool(sr.is_sealed_monomorphic);
            h.write_bool(sr.requires_witness_table);
        }
    }
    h.write_u64(plan.value_entries.len() as u64);
    for v in &plan.value_entries {
        h.write_u32(v.value.0);
        h.write_bytes(&v.witness.layout_digest);
        h.write_tag(v.niche.kind.tag());
        h.write_u8(v.niche.register_bytes);
        h.write_bool(v.niche.abi_boundary_materializes_word);
        h.write_u32(v.niche.singleton_wrapper_tag);
        h.write_u64(v.niche.scalar_word_tag);
        h.write_bool(v.niche.scalar_is_f32);
        h.write_u8(v.niche.inline_atom_len);
        for &a in v.niche.atoms() {
            h.write_u32(a);
        }
    }
    h.write_u64(plan.niched_i64_count as u64);
    h.write_u64(plan.niched_ptr_count as u64);
    h.write_u64(plan.niched_f64_count as u64);
    h.write_u64(plan.unboxed_singleton_count as u64);
    h.write_u64(plan.witness_table_func_count as u64);
    h.write_u64(plan.monomorphized_func_count as u64);
    *h.finish().as_bytes()
}
