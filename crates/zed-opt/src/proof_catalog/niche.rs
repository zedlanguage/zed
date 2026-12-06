//! Fail-closed, strictly zero-allocation safe domain & pointer niche unboxing
//! classifier (`R7-00/zed-trivial-proofs`, `design/05-01 §3.1`).
//!
//! Operates read-only over `zed-zir::facts::{ZirType, DomainSummary}` without
//! mutating or extending `zed-zir`. Every emitted [`NichePlan`] guarantees
//! `abi_boundary_materializes_word == true` (`design/05-01 §3.1(2)`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_zir::{DomainSummary, ZirType};

/// Maximum bare-atom count packable into low alignment tags + null of a
/// single 8-byte-aligned `RtHeap` pointer (`0` and `0b001..=0b111`).
pub const MAX_NICHED_PTR_ATOMS: u8 = 7;

/// Canonical quiet NaN bit pattern used to encode `#atom` in [`NicheKind::NichedF64`].
pub const CANON_F64_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Maximum inline union-flattening capacity for zero-allocation niche inspection.
const MAX_INLINE_UNION_ARMS: usize = 32;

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

/// Deterministic zero-allocation niche lowering plan produced by
/// [`classify_niche_unboxing`].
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

const fn plan(
    kind: NicheKind,
    register_bytes: u8,
    tag_bits_eliminated: bool,
    skips_rc_on_sentinels: bool,
) -> NichePlan {
    NichePlan {
        kind,
        register_bytes,
        tag_bits_eliminated,
        skips_rc_on_sentinels,
        abi_boundary_materializes_word: true,
    }
}

const STANDARD_WORD_PLAN: NichePlan = plan(NicheKind::StandardWord, 16, false, false);
const UNBOXED_SCALAR_PLAN: NichePlan = plan(NicheKind::UnboxedScalar, 8, false, true);

const fn is_guaranteed_heap_rc(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Rat
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Tuple(_)
            | ZirType::Record(_)
            | ZirType::Array(_)
            | ZirType::Map(_, _)
            | ZirType::Set(_)
            | ZirType::Range(_)
            | ZirType::Function { .. }
    )
}

fn int_domain_fits_bounds(dom: &DomainSummary, min_bound: i64, max_bound: i64) -> bool {
    if dom.is_bottom {
        return false;
    }
    if let Some(interval) = &dom.interval
        && interval.is_inverted()
    {
        return false;
    }
    if let Some(cong) = &dom.congruence
        && !cong.is_valid()
    {
        return false;
    }
    if let Some(vals) = &dom.finite_set
        && vals.is_empty()
    {
        return false;
    }
    let bound_lo = Int::from(min_bound);
    let bound_hi = Int::from(max_bound);
    if let Some(interval) = &dom.interval
        && let (Some(lo), Some(hi)) = (&interval.lo, &interval.hi)
        && *lo >= bound_lo
        && *hi <= bound_hi
    {
        return true;
    }
    if let Some(cong) = &dom.congruence
        && cong.modulus.is_zero()
        && cong.rem >= bound_lo
        && cong.rem <= bound_hi
    {
        return true;
    }
    if let Some(vals) = &dom.finite_set
        && !vals.is_empty()
        && vals.iter().all(|v| *v >= bound_lo && *v <= bound_hi)
    {
        return true;
    }
    false
}

fn classify_non_union(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: NicheContext,
) -> NichePlan {
    if ctx.sole_singleton_wrapper && !matches!(ty, ZirType::Unknown | ZirType::Atom(None)) {
        let int_is_mixed = matches!(ty, ZirType::Int)
            && !domain.is_some_and(|d| int_domain_fits_bounds(d, i64::MIN, i64::MAX));
        let register_bytes = if int_is_mixed { 16 } else { 8 };
        let skips_rc = !is_guaranteed_heap_rc(ty) && !int_is_mixed;
        return plan(NicheKind::UnboxedSingleton, register_bytes, true, skips_rc);
    }
    match ty {
        ZirType::Unit
        | ZirType::Bool
        | ZirType::F64
        | ZirType::F32
        | ZirType::State(_)
        | ZirType::Atom(Some(_)) => UNBOXED_SCALAR_PLAN,
        ZirType::Int => {
            if domain.is_some_and(|d| int_domain_fits_bounds(d, i64::MIN, i64::MAX)) {
                UNBOXED_SCALAR_PLAN
            } else {
                STANDARD_WORD_PLAN
            }
        }
        ZirType::Unknown
        | ZirType::Atom(None)
        | ZirType::Rat
        | ZirType::Str
        | ZirType::Bytes
        | ZirType::Tuple(_)
        | ZirType::Record(_)
        | ZirType::Array(_)
        | ZirType::Map(_, _)
        | ZirType::Set(_)
        | ZirType::Range(_)
        | ZirType::Function { .. }
        | ZirType::Union(_) => STANDARD_WORD_PLAN,
    }
}

fn flatten_union_arms<'a>(
    ty: &'a ZirType,
    root_arms: &'a [ZirType],
) -> Option<(Option<&'a ZirType>, usize)> {
    let mut stack: [&'a ZirType; MAX_INLINE_UNION_ARMS] = [ty; MAX_INLINE_UNION_ARMS];
    let mut sp = 0usize;
    for arm in root_arms {
        if sp >= MAX_INLINE_UNION_ARMS {
            return None;
        }
        stack[sp] = arm;
        sp += 1;
    }

    let mut bare_atoms = [SymId(0); MAX_INLINE_UNION_ARMS];
    let mut atom_count = 0usize;
    let mut payload: Option<&'a ZirType> = None;

    while sp > 0 {
        sp -= 1;
        match stack[sp] {
            ZirType::Union(nested) => {
                for sub in nested {
                    if sp >= MAX_INLINE_UNION_ARMS {
                        return None;
                    }
                    stack[sp] = sub;
                    sp += 1;
                }
            }
            ZirType::Atom(Some(sym)) => {
                if !bare_atoms[..atom_count].contains(sym) {
                    if atom_count >= MAX_INLINE_UNION_ARMS {
                        return None;
                    }
                    bare_atoms[atom_count] = *sym;
                    atom_count += 1;
                }
            }
            ZirType::Atom(None) | ZirType::Unknown => return None,
            other => {
                if payload.is_some() {
                    return None;
                }
                payload = Some(other);
            }
        }
    }
    Some((payload, atom_count))
}

/// Strictly deterministic, zero-allocation, fail-closed safe niche classifier
/// over `(ty, domain, ctx)` (`design/05-01 §3.1`).
///
/// Fails closed to [`NicheKind::StandardWord`] whenever exact domain bounds,
/// pointer tag capacity (`<= 7`), non-NaN proof, or bare-atom finiteness cannot
/// be proved.
#[must_use]
pub fn classify_niche_unboxing(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: NicheContext,
) -> NichePlan {
    let ZirType::Union(root_arms) = ty else {
        return classify_non_union(ty, domain, ctx);
    };
    if root_arms.is_empty() {
        return STANDARD_WORD_PLAN;
    }
    let Some((payload, atom_count)) = flatten_union_arms(ty, root_arms) else {
        return STANDARD_WORD_PLAN;
    };

    match (payload, atom_count) {
        (None, k) if k >= 1 => UNBOXED_SCALAR_PLAN,
        (Some(p), 0) => classify_non_union(p, domain, ctx),
        (Some(ZirType::Int), k) if k >= 1 => {
            if domain.is_some_and(|d| int_domain_fits_bounds(d, 0, i64::MAX)) {
                plan(
                    NicheKind::NichedI64 {
                        bare_atom_count: k as u32,
                    },
                    8,
                    true,
                    true,
                )
            } else {
                STANDARD_WORD_PLAN
            }
        }
        (Some(p), k)
            if is_guaranteed_heap_rc(p) && k >= 1 && k <= MAX_NICHED_PTR_ATOMS as usize =>
        {
            plan(
                NicheKind::NichedPtr {
                    bare_atom_count: k as u8,
                },
                8,
                true,
                true,
            )
        }
        (Some(ZirType::F64), 1) if ctx.non_nan_proved => plan(NicheKind::NichedF64, 8, true, true),
        _ => STANDARD_WORD_PLAN,
    }
}
