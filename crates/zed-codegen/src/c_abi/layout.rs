//! Strictly iterative `O(V + E)` C11/C++11 ABI layout solver and `O(1)`
//! zero-allocation [`LayoutCache`] (`design/05-06 §2`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;

use super::layout_struct::compute_struct_layout;
use super::layout_union::{compute_tagged_union_layout, compute_union_layout};
use super::target::{
    AbiStandard, CAbiTarget, FieldEndian, TargetAbiSpec, check_pointer_alignment, target_abi_spec,
};
use super::types::{CEnumDef, CLayoutError, CPrim, CType, CTypeArena, CTypeId};

/// Contiguous padding gap inserted between fields or before an explicit `at(N)` offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PaddingGap {
    /// Start byte offset of the padding run.
    pub offset: u64,
    /// Padding length in bytes (always `>= 1`).
    pub size: u64,
}

/// Bit-level placement metadata for a bit-field member (`with bits(k)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BitFieldPlacement {
    /// Starting bit offset within the backing storage unit (`0..storage_bits`).
    pub bit_offset: u8,
    /// Bit width of this field (`1..=storage_bits`).
    pub bit_width: u8,
    /// Backing storage unit size in bytes.
    pub storage_unit_bytes: u64,
}

/// Solved byte/bit placement for one struct or union field.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FieldLayout {
    /// Field name.
    pub name: String,
    /// Field C type handle.
    pub ty: CTypeId,
    /// Byte offset of this field (or backing bit-field storage unit).
    pub offset: u64,
    /// Byte size of this field's type.
    pub size: u64,
    /// Effective alignment applied when placing this field.
    pub align: u64,
    /// Bit-field placement details when `with bits(k)` is set.
    pub bit_field: Option<BitFieldPlacement>,
    /// Explicit byte order annotation.
    pub endian: FieldEndian,
}

/// Base floating-point element type for an AAPCS64 Homogeneous Floating-point Aggregate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HfaBase {
    /// 32-bit IEEE float (`float`).
    F32,
    /// 64-bit IEEE float (`double`).
    F64,
    /// 128-bit IEEE quad-precision float (`long double` on Linux/BSD AAPCS64).
    F128,
}

impl HfaBase {
    /// Stable discriminant tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::F32 => 1,
            Self::F64 => 2,
            Self::F128 => 3,
        }
    }
}

/// Homogeneous Floating-point Aggregate summary (`1..=4` contiguous identical floats).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HfaSummary {
    /// Homogeneous element type.
    pub base: HfaBase,
    /// Total homogeneous element count (`1..=4`).
    pub count: u8,
}

/// Solved target-specific layout for a single [`CTypeId`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeLayout {
    /// Total byte size (`sizeof(T)`), rounded to `align`.
    pub size: u64,
    /// Required alignment in bytes (`alignof(T)`), non-zero power of two.
    pub align: u64,
    /// Trailing padding bytes appended at the end of a struct/union/tagged-union.
    pub trailing_padding: u64,
    /// Internal padding gaps inserted before fields.
    pub padding_gaps: Vec<PaddingGap>,
    /// Ordered field layouts (populated for structs, unions, and tagged unions).
    pub fields: Vec<FieldLayout>,
    /// Discriminant byte size for `TaggedUnion`.
    pub tag_size: Option<u64>,
    /// Payload union start byte offset for `TaggedUnion`.
    pub payload_offset: Option<u64>,
    /// `true` iff `size == 0` (e.g., C11 empty struct).
    pub is_zero_sized: bool,
    /// `true` iff any member offset violates its natural alignment (`@packed`).
    pub has_unaligned_field: bool,
    /// AAPCS64 HFA eligibility summary when all leaves are `1..=4` identical `f32`/`f64`.
    pub hfa: Option<HfaSummary>,
}

/// Memoized `O(V + E)` layout cache providing `O(1)` zero-allocation lookups.
#[derive(Clone, Debug)]
pub struct LayoutCache {
    spec: TargetAbiSpec,
    standard: AbiStandard,
    layouts: Vec<Option<TypeLayout>>,
}

impl LayoutCache {
    /// Creates an empty layout cache for `(target, standard)`.
    #[must_use]
    pub fn new(target: CAbiTarget, standard: AbiStandard) -> Self {
        Self {
            spec: target_abi_spec(target),
            standard,
            layouts: Vec::new(),
        }
    }

    /// Returns the target psABI specification of this cache.
    #[inline]
    #[must_use]
    pub const fn spec(&self) -> TargetAbiSpec {
        self.spec
    }

    /// Returns the ABI standard (`C11` vs `Cpp11`) of this cache.
    #[inline]
    #[must_use]
    pub const fn standard(&self) -> AbiStandard {
        self.standard
    }

    /// Returns the cached [`TypeLayout`] for `id` in `O(1)` with zero allocation.
    #[inline]
    #[must_use]
    pub fn get(&self, id: CTypeId) -> Option<&TypeLayout> {
        self.layouts.get(id.index()).and_then(Option::as_ref)
    }

    /// Looks up field `field_idx`'s byte offset in `O(1)` with zero allocation.
    #[must_use]
    pub fn field_offset(&self, id: CTypeId, field_idx: usize) -> Option<u64> {
        self.get(id)?.fields.get(field_idx).map(|f| f.offset)
    }

    /// Checks whether runtime address `addr` satisfies `alignof(id)` in `O(1)`
    /// with zero allocation (`design/05-06 §2.2(2)`).
    #[must_use]
    pub fn check_addr_aligned(&self, id: CTypeId, addr: u64) -> Option<bool> {
        Some(check_pointer_alignment(addr, self.get(id)?.align))
    }

    /// Solves and caches the exact layout of `root` and all value dependencies
    /// iteratively in `O(V + E)`.
    pub fn solve_type(
        &mut self,
        arena: &CTypeArena,
        root: CTypeId,
    ) -> Result<&TypeLayout, CLayoutError> {
        if self.layouts.len() < arena.len() {
            self.layouts.resize(arena.len(), None);
        }
        if self.get(root).is_some() {
            return self.get(root).ok_or(CLayoutError::UnknownTypeId(root));
        }

        let mut work: Vec<(CTypeId, bool)> = vec![(root, false)];
        let mut in_stack: FastHashSet<CTypeId> = FastHashSet::default();

        while let Some((tid, expanded)) = work.pop() {
            if self.get(tid).is_some() {
                if expanded {
                    in_stack.remove(&tid);
                }
                continue;
            }
            let Some(ty) = arena.get(tid) else {
                return Err(CLayoutError::UnknownTypeId(tid));
            };
            if !expanded {
                if !in_stack.insert(tid) {
                    return Err(CLayoutError::CycleDetected {
                        type_id: tid,
                        name: ctype_label(ty),
                    });
                }
                work.push((tid, true));
                push_value_deps(ty, &mut work);
                continue;
            }
            let layout = compute_single_layout(self.spec, self.standard, arena, &self.layouts, ty)?;
            self.layouts[tid.index()] = Some(layout);
            in_stack.remove(&tid);
        }

        self.get(root).ok_or(CLayoutError::UnknownTypeId(root))
    }

    /// Solves every non-opaque, non-void type in `arena` iteratively in `O(V + E)`.
    pub fn solve_all(&mut self, arena: &CTypeArena) -> Result<(), CLayoutError> {
        if self.layouts.len() < arena.len() {
            self.layouts.resize(arena.len(), None);
        }
        for idx in 0..arena.len() {
            let tid = CTypeId(u32::try_from(idx).unwrap_or(u32::MAX));
            if let Some(CType::Opaque { .. } | CType::Prim(CPrim::Void)) = arena.get(tid) {
                continue;
            }
            let _ = self.solve_type(arena, tid)?;
        }
        Ok(())
    }
}

/// One-shot convenience wrapper solving `root`'s layout for `(target, standard)`.
pub fn solve_type_layout(
    arena: &CTypeArena,
    root: CTypeId,
    target: CAbiTarget,
    standard: AbiStandard,
) -> Result<TypeLayout, CLayoutError> {
    let mut cache = LayoutCache::new(target, standard);
    Ok(cache.solve_type(arena, root)?.clone())
}

/// One-shot convenience wrapper solving all concrete types in `arena`.
pub fn solve_all_layouts(
    arena: &CTypeArena,
    target: CAbiTarget,
    standard: AbiStandard,
) -> Result<LayoutCache, CLayoutError> {
    let mut cache = LayoutCache::new(target, standard);
    cache.solve_all(arena)?;
    Ok(cache)
}

fn ctype_label(ty: &CType) -> String {
    match ty {
        CType::Struct(s) => s.name.clone(),
        CType::Union(u) => u.name.clone(),
        CType::TaggedUnion(t) => t.name.clone(),
        _ => "type".to_owned(),
    }
}

fn push_value_deps(ty: &CType, work: &mut Vec<(CTypeId, bool)>) {
    match ty {
        CType::Array { elem, .. } => work.push((*elem, false)),
        CType::Struct(s) => {
            for f in s.fields.iter().rev() {
                work.push((f.ty, false));
            }
        }
        CType::Union(u) => {
            for f in u.fields.iter().rev() {
                work.push((f.ty, false));
            }
        }
        CType::TaggedUnion(t) => {
            for v in t.variants.iter().rev() {
                if let Some(p) = v.payload {
                    work.push((p, false));
                }
            }
        }
        CType::Prim(_)
        | CType::Pointer { .. }
        | CType::FnPtr(_)
        | CType::Enum(_)
        | CType::Opaque { .. } => {}
    }
}

fn scalar_layout(size: u64, align: u64, hfa: Option<HfaSummary>) -> TypeLayout {
    TypeLayout {
        size,
        align,
        trailing_padding: 0,
        padding_gaps: Vec::new(),
        fields: Vec::new(),
        tag_size: None,
        payload_offset: None,
        is_zero_sized: size == 0,
        has_unaligned_field: false,
        hfa,
    }
}

fn compute_single_layout(
    spec: TargetAbiSpec,
    standard: AbiStandard,
    arena: &CTypeArena,
    solved: &[Option<TypeLayout>],
    ty: &CType,
) -> Result<TypeLayout, CLayoutError> {
    match ty {
        CType::Prim(prim) => compute_prim_layout(spec, *prim),
        CType::Pointer { pointee, .. } => {
            if arena.get(*pointee).is_none() {
                return Err(CLayoutError::UnknownTypeId(*pointee));
            }
            Ok(scalar_layout(spec.pointer_size, spec.pointer_align, None))
        }
        CType::FnPtr(sig) => {
            match arena.get(sig.ret) {
                None => return Err(CLayoutError::UnknownTypeId(sig.ret)),
                Some(CType::Opaque { name }) => {
                    return Err(CLayoutError::OpaqueByValue { name: name.clone() });
                }
                Some(_) => {}
            }
            for &p in &sig.params {
                match arena.get(p) {
                    None => return Err(CLayoutError::UnknownTypeId(p)),
                    Some(CType::Prim(CPrim::Void)) => {
                        return Err(CLayoutError::VoidValue {
                            context: "function pointer parameter".to_owned(),
                        });
                    }
                    Some(CType::Opaque { name }) => {
                        return Err(CLayoutError::OpaqueByValue { name: name.clone() });
                    }
                    Some(_) => {}
                }
            }
            Ok(scalar_layout(spec.pointer_size, spec.pointer_align, None))
        }
        CType::Opaque { name } => Err(CLayoutError::OpaqueByValue { name: name.clone() }),
        CType::Array { elem, len } => compute_array_layout(solved, *elem, *len),
        CType::Enum(def) => compute_enum_layout(spec, def),
        CType::Struct(def) => compute_struct_layout(spec, standard, arena, solved, def),
        CType::Union(def) => compute_union_layout(solved, def),
        CType::TaggedUnion(def) => compute_tagged_union_layout(spec, solved, def),
    }
}

fn compute_prim_layout(spec: TargetAbiSpec, prim: CPrim) -> Result<TypeLayout, CLayoutError> {
    if prim == CPrim::Void {
        return Err(CLayoutError::VoidValue {
            context: "primitive value".to_owned(),
        });
    }
    let Some((size, align)) = spec.prim_layout(prim) else {
        return Err(CLayoutError::UnsupportedPrimitive {
            target: spec.target,
            prim,
        });
    };
    let hfa = match prim {
        CPrim::F32 => Some(HfaSummary {
            base: HfaBase::F32,
            count: 1,
        }),
        CPrim::F64 => Some(HfaSummary {
            base: HfaBase::F64,
            count: 1,
        }),
        CPrim::LongDouble if spec.target == CAbiTarget::Aarch64Aapcs64 && size == 16 => {
            Some(HfaSummary {
                base: HfaBase::F128,
                count: 1,
            })
        }
        CPrim::LongDouble
            if matches!(
                spec.target,
                CAbiTarget::Aarch64Apple | CAbiTarget::Aarch64Windows
            ) && size == 8 =>
        {
            Some(HfaSummary {
                base: HfaBase::F64,
                count: 1,
            })
        }
        _ => None,
    };
    Ok(scalar_layout(size, align, hfa))
}

fn compute_array_layout(
    solved: &[Option<TypeLayout>],
    elem: CTypeId,
    len: u64,
) -> Result<TypeLayout, CLayoutError> {
    if len == 0 {
        return Err(CLayoutError::ZeroLengthArray {
            context: format!("array of {elem}"),
        });
    }
    let elem_layout = solved
        .get(elem.index())
        .and_then(Option::as_ref)
        .ok_or(CLayoutError::UnknownTypeId(elem))?;
    let total_size =
        elem_layout
            .size
            .checked_mul(len)
            .ok_or_else(|| CLayoutError::SizeOverflow {
                context: format!("array [{elem}; {len}]"),
            })?;
    let hfa = elem_layout.hfa.and_then(|h| {
        let total = u64::from(h.count).checked_mul(len)?;
        if (1..=4).contains(&total) {
            Some(HfaSummary {
                base: h.base,
                count: total as u8,
            })
        } else {
            None
        }
    });
    Ok(TypeLayout {
        size: total_size,
        align: elem_layout.align,
        trailing_padding: 0,
        padding_gaps: Vec::new(),
        fields: Vec::new(),
        tag_size: None,
        payload_offset: None,
        is_zero_sized: total_size == 0,
        has_unaligned_field: elem_layout.has_unaligned_field,
        hfa,
    })
}

pub(super) fn check_int_fits_bits(value: i128, bits: u32, signed: bool) -> bool {
    if bits == 0 {
        return value == 0;
    }
    if bits >= 128 {
        return signed || value >= 0;
    }
    if signed {
        let min = -(1i128 << (bits - 1));
        let max = (1i128 << (bits - 1)) - 1;
        value >= min && value <= max
    } else if bits == 127 {
        value >= 0
    } else {
        let max = (1i128 << bits) - 1;
        value >= 0 && value <= max
    }
}

fn compute_enum_layout(spec: TargetAbiSpec, def: &CEnumDef) -> Result<TypeLayout, CLayoutError> {
    let (Some(bits), Some((size, align))) =
        (spec.int_prim_bits(def.repr), spec.prim_layout(def.repr))
    else {
        return Err(CLayoutError::InvalidEnumRepr {
            name: def.name.clone(),
            prim: def.repr,
        });
    };
    let mut seen_names: FastHashSet<&str> = FastHashSet::default();
    let signed = def.repr.is_signed_int();
    for v in &def.variants {
        if !seen_names.insert(v.name.as_str()) {
            return Err(CLayoutError::DuplicateMember {
                owner: def.name.clone(),
                member: v.name.clone(),
            });
        }
        if !check_int_fits_bits(v.value, bits, signed) {
            return Err(CLayoutError::EnumValueOutOfRange {
                enum_name: def.name.clone(),
                variant: v.name.clone(),
                value: v.value,
            });
        }
    }
    Ok(scalar_layout(size, align, None))
}
