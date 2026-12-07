//! Fail-closed safe domain & pointer niche unboxing classifier
//! (`R7-00/zed-trivial-proofs`, `design/05-01 §3.1`).
//!
//! Delegates directly to [`zed_zir::niche::classify_canonical_niche`] so
//! `zed-opt` proof unlocking and `zed-codegen` ABI lowering share one
//! authoritative classifier (`RUST_STANDARDS.md §2`).

#![forbid(unsafe_code)]

use zed_zir::{
    CanonicalNicheContext, CanonicalNicheKind, DomainSummary, ZirType, classify_canonical_niche,
};

/// Maximum bare-atom count packable into low alignment tags + null of a
/// single 8-byte-aligned `RtHeap` pointer (`0` and `0b001..=0b111`).
pub const MAX_NICHED_PTR_ATOMS: u8 = zed_zir::MAX_NICHED_PTR_ATOMS;

/// Canonical quiet NaN bit pattern used to encode `#atom` in [`NicheKind::NichedF64`].
pub const CANON_F64_NAN_BITS: u64 = zed_zir::CANON_F64_NAN_BITS;

/// Compiler-derived internal Low-ZIR / register representation for a ZIR value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NicheKind {
    /// `int[0..=i64::MAX] | #a_1 | ... | #a_k` packed into one `I64` register
    /// (`0..=i64::MAX` integer payload; negative sentinels `-1..-k` bare atoms).
    NichedI64 {
        /// Number of distinct bare atoms encoded in negative sentinels (`>= 1`).
        bare_atom_count: u32,
    },
    /// `HeapRc | #a_1 | ... | #a_k` (`1 <= k <= 7`) packed into one 64-bit
    /// pointer register (`0` and low bits `0b001..=0b111` encode bare atoms).
    NichedPtr {
        /// Number of distinct bare atoms encoded in pointer niches (`1..=7`).
        bare_atom_count: u8,
    },
    /// `f64[nonNaN] | #atom` packed into one `F64` register via [`CANON_F64_NAN_BITS`].
    NichedF64,
    /// Sole-constructor single-payload atom wrapper `#tag(T)` erased to bare `T`
    /// (`0` tag bits, `0` heap wrapper bytes, `A6`).
    UnboxedSingleton,
    /// Direct unboxed immediate scalar (or pure bare-atom enum) needing zero RC.
    UnboxedScalar,
    /// Fail-closed 16-byte `(tag, payload)` runtime `Word` fallback.
    StandardWord,
}

impl NicheKind {
    /// Stable canonical byte tag for hashing and diagnostics.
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

/// Side-channel static proof flags accompanying `(ZirType, Option<&DomainSummary>)`
/// when classifying safe niche representations.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct NicheContext {
    /// `true` iff `zed-domains` statically proved NaN is excluded (`f64[nonNaN]`).
    pub non_nan_proved: bool,
    /// `true` iff the type is a sole-constructor single-payload nominal wrapper `#tag(T)`.
    pub sole_singleton_wrapper: bool,
}

/// Deterministic niche lowering plan produced by [`classify_niche_unboxing`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NichePlan {
    /// Selected internal representation kind.
    pub kind: NicheKind,
    /// Internal SSA register width in bytes (`8` for niched/scalar, `16` for standard `Word`).
    pub register_bytes: u8,
    /// `true` when external tag bits or heap wrapper bytes are eliminated internally.
    pub tag_bits_eliminated: bool,
    /// `true` when bare-atom sentinels (or unboxed scalars) require zero RC ops.
    pub skips_rc_on_sentinels: bool,
    /// Normative ABI invariant (`design/05-01 §3.1(2)`): external `@export("c")`,
    /// `@foreign`, and generic `Word` boundaries ALWAYS materialize standard `Word`/C11 layouts.
    pub abi_boundary_materializes_word: bool,
}

const fn from_canonical_kind(kind: CanonicalNicheKind) -> NicheKind {
    match kind {
        CanonicalNicheKind::NichedI64 { bare_atom_count } => {
            NicheKind::NichedI64 { bare_atom_count }
        }
        CanonicalNicheKind::NichedPtr { bare_atom_count } => {
            NicheKind::NichedPtr { bare_atom_count }
        }
        CanonicalNicheKind::NichedF64 => NicheKind::NichedF64,
        CanonicalNicheKind::UnboxedSingleton => NicheKind::UnboxedSingleton,
        CanonicalNicheKind::UnboxedScalar => NicheKind::UnboxedScalar,
        CanonicalNicheKind::StandardWord => NicheKind::StandardWord,
    }
}

/// Strictly deterministic, fail-closed safe niche classifier over `(ty, domain, ctx)`
/// (`design/05-01 §3.1`), delegating to [`zed_zir::classify_canonical_niche`].
///
/// Zero-allocation for all non-union types and unions with `<= 32` arms/atoms;
/// payloadless bare-atom unions `#a_1 | ... | #a_k` for any `1 <= k <= u32::MAX`
/// classify as 8-byte [`NicheKind::UnboxedScalar`].
#[must_use]
pub fn classify_niche_unboxing(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: NicheContext,
) -> NichePlan {
    let canonical = classify_canonical_niche(
        ty,
        domain,
        CanonicalNicheContext {
            non_nan_proved: ctx.non_nan_proved,
            sole_singleton_wrapper: ctx.sole_singleton_wrapper,
            singleton_wrapper_tag: 0,
        },
    );
    NichePlan {
        kind: from_canonical_kind(canonical.kind),
        register_bytes: canonical.register_bytes,
        tag_bits_eliminated: canonical.tag_bits_eliminated,
        skips_rc_on_sentinels: canonical.skips_rc_on_sentinels,
        abi_boundary_materializes_word: canonical.abi_boundary_materializes_word,
    }
}
