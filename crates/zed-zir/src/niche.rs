//! Authoritative fail-closed safe domain and pointer niche unboxing
//! classifier (`design/05-01 §3.1`).
//!
//! Consumed by both `zed-opt::proof_catalog::niche` and
//! `zed-codegen::abi_dual::niche` so optimizer proof unlocking and codegen ABI
//! lowering never diverge.
//!
//! Fast path (`<= 32` union arms / `<= 32` distinct bare atoms) is strictly
//! zero-allocation. Larger payloadless bare-atom unions (`#a_1 | ... | #a_k`
//! for any `1 <= k <= u32::MAX`) spill iteratively without recursion and still
//! classify as 8-byte [`CanonicalNicheKind::UnboxedScalar`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_num::Int;

use crate::facts::{DomainSummary, ZirType};

/// Maximum bare-atom count packable into null + low 3 alignment bits of an
/// 8-byte-aligned `RtHeap` pointer (`0` and `0b001..=0b111`).
pub const MAX_NICHED_PTR_ATOMS: u8 = 7;

/// Inline zero-allocation bare-atom table capacity stored inside [`CanonicalNichePlan`].
pub const MAX_INLINE_NICHE_ATOMS: usize = 32;

/// Canonical quiet NaN bit pattern used to encode `#atom` in [`CanonicalNicheKind::NichedF64`].
pub const CANON_F64_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

const EMPTY_ATOMS: [u32; MAX_INLINE_NICHE_ATOMS] = [0; MAX_INLINE_NICHE_ATOMS];

/// Compiler-derived internal Low-ZIR / register representation for a ZIR value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CanonicalNicheKind {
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
    /// Sole-constructor single-payload atom wrapper `#tag(T)` (or bare singleton `#tag`).
    UnboxedSingleton,
    /// Direct unboxed immediate scalar or finite payloadless bare-atom union (`1 <= k <= u32::MAX`).
    UnboxedScalar,
    /// Fail-closed 16-byte `(tag, payload)` runtime `Word` fallback.
    StandardWord,
}

/// Exact scalar payload representation carried inside an unboxed register before
/// external `Word` boundary materialization.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CanonicalScalarKind {
    /// Unit / zero-sized `State` payload (`tag::UNIT`, raw `0`).
    Unit,
    /// Boolean payload (`tag::BOOL`, raw `0` or `1`).
    Bool,
    /// Signed 64-bit integer payload (`tag::INT`).
    Int,
    /// IEEE 754 `f64` payload (`tag::F64`, 64-bit IEEE bits).
    F64,
    /// IEEE 754 `f32` payload (promoted via `fpromote` to `f64` at `Word` ABI boundaries).
    F32,
    /// Bare `u32` atom discriminant payload (`tag::ATOM`).
    Atom,
    /// 8-byte-aligned heap object pointer (`tag::HEAP_PTR`).
    HeapPtr,
}

/// Static proof side-channel flags accompanying `(ZirType, Option<&DomainSummary>)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CanonicalNicheContext {
    /// `true` iff `zed-domains` statically proved NaN is excluded (`f64[nonNaN]`).
    pub non_nan_proved: bool,
    /// `true` iff the type is a sole-constructor single-payload nominal wrapper `#tag(T)` or `#tag`.
    pub sole_singleton_wrapper: bool,
    /// Optional explicit wrapper atom ID for [`CanonicalNicheKind::UnboxedSingleton`].
    pub singleton_wrapper_tag: u32,
}

/// Canonical `Copy` niche lowering plan produced by [`classify_canonical_niche`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CanonicalNichePlan {
    /// Selected internal representation kind.
    pub kind: CanonicalNicheKind,
    /// Internal SSA register width in bytes (`8` niched/scalar, `16` `StandardWord` / mixed `Int`).
    pub register_bytes: u8,
    /// `true` when external tag bits or heap wrapper bytes are eliminated internally.
    pub tag_bits_eliminated: bool,
    /// `true` when bare-atom sentinels (or unboxed scalars) require zero RC ops.
    pub skips_rc_on_sentinels: bool,
    /// Normative ABI invariant (`design/05-01 §3.1(2)`): ALWAYS `true`.
    pub abi_boundary_materializes_word: bool,
    /// Sorted inline bare-atom IDs mapped 1-to-1 to sentinel slots when `inline_atom_len > 0`.
    pub inline_atoms: [u32; MAX_INLINE_NICHE_ATOMS],
    /// Number of valid entries in `inline_atoms` (`0..=32`; `0` when spilled for `k > 32` bare-atom unions).
    pub inline_atom_len: u8,
    /// Exact total number of distinct bare atoms in the classified union or singleton (`0..=u32::MAX`).
    pub total_bare_atom_count: u32,
    /// Wrapper or bare singleton atom ID for [`CanonicalNicheKind::UnboxedSingleton`].
    pub singleton_wrapper_tag: u32,
    /// Exact scalar representation kind for unboxed/singleton ABI boundary materialization.
    pub scalar_kind: CanonicalScalarKind,
}

const fn make_plan(
    kind: CanonicalNicheKind,
    register_bytes: u8,
    tag_bits_eliminated: bool,
    skips_rc_on_sentinels: bool,
    atoms: ([u32; MAX_INLINE_NICHE_ATOMS], u8, u32),
    singleton_wrapper_tag: u32,
    scalar_kind: CanonicalScalarKind,
) -> CanonicalNichePlan {
    CanonicalNichePlan {
        kind,
        register_bytes,
        tag_bits_eliminated,
        skips_rc_on_sentinels,
        abi_boundary_materializes_word: true,
        inline_atoms: atoms.0,
        inline_atom_len: atoms.1,
        total_bare_atom_count: atoms.2,
        singleton_wrapper_tag,
        scalar_kind,
    }
}

const fn scalar_plan(
    scalar_kind: CanonicalScalarKind,
    atoms: ([u32; MAX_INLINE_NICHE_ATOMS], u8, u32),
) -> CanonicalNichePlan {
    make_plan(
        CanonicalNicheKind::UnboxedScalar,
        8,
        false,
        true,
        atoms,
        0,
        scalar_kind,
    )
}

const fn niched_plan(
    kind: CanonicalNicheKind,
    atoms: ([u32; MAX_INLINE_NICHE_ATOMS], u8, u32),
    scalar_kind: CanonicalScalarKind,
) -> CanonicalNichePlan {
    make_plan(kind, 8, true, true, atoms, 0, scalar_kind)
}

const STANDARD_WORD_PLAN: CanonicalNichePlan = make_plan(
    CanonicalNicheKind::StandardWord,
    16,
    false,
    false,
    (EMPTY_ATOMS, 0, 0),
    0,
    CanonicalScalarKind::Unit,
);

/// Returns `true` iff `ty` is a non-null 8-byte-aligned refcounted `RtHeap` pointer.
#[must_use]
pub const fn is_guaranteed_heap_rc(ty: &ZirType) -> bool {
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

const fn scalar_kind_for_type(ty: &ZirType) -> CanonicalScalarKind {
    match ty {
        ZirType::Unit | ZirType::State(_) => CanonicalScalarKind::Unit,
        ZirType::Bool => CanonicalScalarKind::Bool,
        ZirType::Int => CanonicalScalarKind::Int,
        ZirType::F64 => CanonicalScalarKind::F64,
        ZirType::F32 => CanonicalScalarKind::F32,
        ZirType::Atom(_) => CanonicalScalarKind::Atom,
        _ => CanonicalScalarKind::HeapPtr,
    }
}

/// Returns `true` iff `dom` statically proves every inhabitant fits inside `[min_bound, max_bound]`.
#[must_use]
pub fn int_domain_fits_bounds(dom: &DomainSummary, min_bound: i64, max_bound: i64) -> bool {
    if dom.is_bottom
        || dom.interval.as_ref().is_some_and(|i| i.is_inverted())
        || dom.congruence.as_ref().is_some_and(|c| !c.is_valid())
        || dom.finite_set.as_ref().is_some_and(Vec::is_empty)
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
    dom.finite_set
        .as_ref()
        .is_some_and(|vals| vals.iter().all(|v| *v >= bound_lo && *v <= bound_hi))
}

const fn single_atom_plan(
    kind: CanonicalNicheKind,
    tag_elided: bool,
    atom_id: u32,
    wrapper_tag: u32,
) -> CanonicalNichePlan {
    let mut atoms = EMPTY_ATOMS;
    atoms[0] = atom_id;
    make_plan(
        kind,
        8,
        tag_elided,
        true,
        (atoms, 1, 1),
        wrapper_tag,
        CanonicalScalarKind::Atom,
    )
}

fn classify_singleton_wrapper(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: CanonicalNicheContext,
) -> CanonicalNichePlan {
    if matches!(ty, ZirType::Unit) && ctx.singleton_wrapper_tag != 0 {
        return single_atom_plan(
            CanonicalNicheKind::UnboxedSingleton,
            true,
            ctx.singleton_wrapper_tag,
            ctx.singleton_wrapper_tag,
        );
    }
    if let ZirType::Atom(Some(sym)) = ty {
        let id = if ctx.singleton_wrapper_tag != 0 {
            ctx.singleton_wrapper_tag
        } else {
            sym.0
        };
        return single_atom_plan(CanonicalNicheKind::UnboxedSingleton, true, id, id);
    }
    let int_is_mixed = matches!(ty, ZirType::Int)
        && !domain.is_some_and(|d| int_domain_fits_bounds(d, i64::MIN, i64::MAX));
    let register_bytes = if int_is_mixed { 16 } else { 8 };
    let skips_rc = !is_guaranteed_heap_rc(ty) && !int_is_mixed;
    make_plan(
        CanonicalNicheKind::UnboxedSingleton,
        register_bytes,
        true,
        skips_rc,
        (EMPTY_ATOMS, 0, 0),
        ctx.singleton_wrapper_tag,
        scalar_kind_for_type(ty),
    )
}

fn classify_non_union(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: CanonicalNicheContext,
) -> CanonicalNichePlan {
    if ctx.sole_singleton_wrapper && !matches!(ty, ZirType::Unknown | ZirType::Atom(None)) {
        return classify_singleton_wrapper(ty, domain, ctx);
    }
    match ty {
        ZirType::Unit | ZirType::Bool | ZirType::F64 | ZirType::F32 | ZirType::State(_) => {
            scalar_plan(scalar_kind_for_type(ty), (EMPTY_ATOMS, 0, 0))
        }
        ZirType::Atom(Some(sym)) => {
            single_atom_plan(CanonicalNicheKind::UnboxedScalar, false, sym.0, 0)
        }
        ZirType::Int if domain.is_some_and(|d| int_domain_fits_bounds(d, i64::MIN, i64::MAX)) => {
            scalar_plan(CanonicalScalarKind::Int, (EMPTY_ATOMS, 0, 0))
        }
        _ => STANDARD_WORD_PLAN,
    }
}

enum FlattenedUnion<'a> {
    Inline {
        payload: Option<&'a ZirType>,
        atoms: [u32; MAX_INLINE_NICHE_ATOMS],
        atom_count: u8,
    },
    Spilled {
        payload: Option<&'a ZirType>,
        atom_count: u32,
    },
}

fn flatten_union_spilled<'a>(root_arms: &'a [ZirType]) -> Option<FlattenedUnion<'a>> {
    let mut stack: Vec<&'a ZirType> = Vec::with_capacity(root_arms.len());
    stack.extend(root_arms.iter());
    let mut atoms: FastHashSet<u32> = FastHashSet::default();
    let mut payload: Option<&'a ZirType> = None;

    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Union(nested) => stack.extend(nested.iter()),
            ZirType::Atom(Some(sym)) => {
                atoms.insert(sym.0);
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
    let atom_count = u32::try_from(atoms.len()).ok()?;
    if atoms.len() <= MAX_INLINE_NICHE_ATOMS {
        let mut inline = EMPTY_ATOMS;
        for (idx, &id) in atoms.iter().enumerate() {
            inline[idx] = id;
        }
        inline[..atoms.len()].sort_unstable();
        return Some(FlattenedUnion::Inline {
            payload,
            atoms: inline,
            atom_count: atoms.len() as u8,
        });
    }
    Some(FlattenedUnion::Spilled {
        payload,
        atom_count,
    })
}

fn flatten_union_arms<'a>(ty: &'a ZirType, root_arms: &'a [ZirType]) -> Option<FlattenedUnion<'a>> {
    if root_arms.len() > MAX_INLINE_NICHE_ATOMS {
        return flatten_union_spilled(root_arms);
    }
    let mut stack: [&'a ZirType; MAX_INLINE_NICHE_ATOMS] = [ty; MAX_INLINE_NICHE_ATOMS];
    let mut sp = 0usize;
    for arm in root_arms {
        stack[sp] = arm;
        sp += 1;
    }
    let mut atoms = EMPTY_ATOMS;
    let mut atom_count = 0usize;
    let mut payload: Option<&'a ZirType> = None;

    while sp > 0 {
        sp -= 1;
        match stack[sp] {
            ZirType::Union(nested) => {
                if sp.saturating_add(nested.len()) > MAX_INLINE_NICHE_ATOMS {
                    return flatten_union_spilled(root_arms);
                }
                for sub in nested {
                    stack[sp] = sub;
                    sp += 1;
                }
            }
            ZirType::Atom(Some(sym)) => {
                let id = sym.0;
                if !atoms[..atom_count].contains(&id) {
                    if atom_count >= MAX_INLINE_NICHE_ATOMS {
                        return flatten_union_spilled(root_arms);
                    }
                    atoms[atom_count] = id;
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
    atoms[..atom_count].sort_unstable();
    Some(FlattenedUnion::Inline {
        payload,
        atoms,
        atom_count: atom_count as u8,
    })
}

/// Returns `true` iff `ty` is a closed finite union or concrete non-`Unknown`
/// type eligible for sealed monomorphic result-row lowering (`design/05-04 §1.5(3)`).
#[must_use]
pub fn is_sealed_monomorphic_niche_type(ty: &ZirType) -> bool {
    match ty {
        ZirType::Union(arms) => !arms.is_empty() && flatten_union_arms(ty, arms).is_some(),
        _ => !matches!(ty, ZirType::Unknown | ZirType::Atom(None)),
    }
}

/// Strictly deterministic, fail-closed safe niche classifier over `(ty, domain, ctx)`
/// (`design/05-01 §3.1`).
///
/// Zero-allocation for all non-union types and unions with `<= 32` arms/atoms.
/// Payloadless bare-atom unions `#a_1 | ... | #a_k` for any `1 <= k <= u32::MAX`
/// classify as 8-byte [`CanonicalNicheKind::UnboxedScalar`].
#[must_use]
pub fn classify_canonical_niche(
    ty: &ZirType,
    domain: Option<&DomainSummary>,
    ctx: CanonicalNicheContext,
) -> CanonicalNichePlan {
    let ZirType::Union(root_arms) = ty else {
        return classify_non_union(ty, domain, ctx);
    };
    if root_arms.is_empty() {
        return STANDARD_WORD_PLAN;
    }
    match flatten_union_arms(ty, root_arms) {
        None => STANDARD_WORD_PLAN,
        Some(FlattenedUnion::Spilled {
            payload: None,
            atom_count,
        }) if atom_count >= 1 => {
            scalar_plan(CanonicalScalarKind::Atom, (EMPTY_ATOMS, 0, atom_count))
        }
        Some(FlattenedUnion::Spilled {
            payload: Some(p),
            atom_count: 0,
        }) => classify_non_union(p, domain, ctx),
        Some(FlattenedUnion::Spilled { .. }) => STANDARD_WORD_PLAN,
        Some(FlattenedUnion::Inline {
            payload,
            atoms,
            atom_count,
        }) => classify_inline_union(payload, atoms, atom_count, domain, ctx),
    }
}

fn classify_inline_union(
    payload: Option<&ZirType>,
    atoms: [u32; MAX_INLINE_NICHE_ATOMS],
    atom_count: u8,
    domain: Option<&DomainSummary>,
    ctx: CanonicalNicheContext,
) -> CanonicalNichePlan {
    let at = (atoms, atom_count, u32::from(atom_count));
    match (payload, atom_count) {
        (None, k) if k >= 1 => scalar_plan(CanonicalScalarKind::Atom, at),
        (Some(p), 0) => classify_non_union(p, domain, ctx),
        (Some(ZirType::Int), k)
            if k >= 1 && domain.is_some_and(|d| int_domain_fits_bounds(d, 0, i64::MAX)) =>
        {
            niched_plan(
                CanonicalNicheKind::NichedI64 {
                    bare_atom_count: u32::from(k),
                },
                at,
                CanonicalScalarKind::Int,
            )
        }
        (Some(p), k) if is_guaranteed_heap_rc(p) && (1..=MAX_NICHED_PTR_ATOMS).contains(&k) => {
            niched_plan(
                CanonicalNicheKind::NichedPtr { bare_atom_count: k },
                at,
                CanonicalScalarKind::HeapPtr,
            )
        }
        (Some(ZirType::F64), 1) if ctx.non_nan_proved => niched_plan(
            CanonicalNicheKind::NichedF64,
            (atoms, 1, 1),
            CanonicalScalarKind::F64,
        ),
        _ => STANDARD_WORD_PLAN,
    }
}
