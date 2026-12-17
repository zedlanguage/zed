//! Post-erasure `@foreign struct` C ABI layout verification, stripping
//! `@erased` ghost fields to `0` runtime bytes before C representability and
//! alignment checks (`design/05-06 §2`, `design/04-06 §5`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_types::TypeArena;

use crate::erased::{ErasedLayoutPlan, build_erased_layout_plan};

use super::FFI_STRUCT_HASH_DOMAIN;
use super::model::{FfiExportMode, FfiFieldSpec, FfiStructSpec, FfiTargetAbi, FfiViolation};
use super::represent::{CReprKind, align_up_checked, check_type_c_representable};

/// One non-erased runtime field inside a verified [`FfiStructLayoutReport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiRuntimeField {
    /// Field name.
    pub name: SymId,
    /// Byte offset inside the C struct.
    pub offset: u64,
    /// Field byte size.
    pub size: u64,
    /// Applied field alignment.
    pub align: u64,
    /// C ABI representation category.
    pub kind: CReprKind,
    /// Optional bit-field width (`with bits(k)`).
    pub bit_width: Option<u8>,
}

/// Post-erasure verified C ABI layout report for an [`FfiStructSpec`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiStructLayoutReport {
    /// Struct name.
    pub struct_name: SymId,
    /// Total C struct byte size (`0` for opaque handles).
    pub size: u64,
    /// Required C struct alignment in bytes.
    pub align: u64,
    /// Trailing padding bytes.
    pub trailing_padding: u64,
    /// Verified runtime-only fields (all `@erased` ghost fields stripped).
    pub runtime_fields: Vec<FfiRuntimeField>,
    /// `@erased` ghost fields stripped to `0` runtime bytes.
    pub erased_fields: Vec<SymId>,
    /// Integrated `zed_check::erased` post-erasure layout plan.
    pub erased_plan: ErasedLayoutPlan,
    /// Canonical BLAKE3 digest over runtime-only C ABI layout — strictly
    /// invariant under adding, removing, or editing `@erased` ghost fields.
    pub ffi_layout_digest: Digest,
}

#[derive(Clone, Copy)]
struct ActiveBitUnit {
    offset: u64,
    unit_bytes: u64,
    used_bits: u8,
}

/// Shared bit-accurate C11/C++11 struct layout cursor (`SysV/AAPCS64` bit-cursor + `Win64` MSVC
/// storage-unit rules), reused by both [`verify_ffi_struct`] and AST unit field auditing.
#[derive(Clone, Copy)]
pub(super) struct StructLayoutCursor {
    target: FfiTargetAbi,
    pack: Option<u32>,
    pub(super) cur_offset: u64,
    pub(super) cur_bit: u64,
    pub(super) max_align: u64,
    active_bf: Option<ActiveBitUnit>,
}

impl StructLayoutCursor {
    pub(super) const fn new(target: FfiTargetAbi, pack: Option<u32>) -> Self {
        Self {
            target,
            pack,
            cur_offset: 0,
            cur_bit: 0,
            max_align: 1,
            active_bf: None,
        }
    }

    pub(super) fn advance_normal(&mut self, end_offset: u64) {
        self.active_bf = None;
        self.cur_offset = end_offset;
        self.cur_bit = end_offset.saturating_mul(8);
    }

    pub(super) fn place_bit_field(
        &mut self,
        bit_w: u8,
        unit_bytes: u64,
        eff_align: u64,
        ctx: &str,
        span: zed_span::Span,
    ) -> Result<u64, FfiViolation> {
        if self.target.msvc_bitfield_rules() {
            self.place_msvc_bit_field(bit_w, unit_bytes, eff_align, ctx, span)
        } else {
            self.place_sysv_bit_field(bit_w, unit_bytes, eff_align, ctx, span)
        }
    }

    fn place_sysv_bit_field(
        &mut self,
        bit_w: u8,
        unit_bytes: u64,
        eff_align: u64,
        ctx: &str,
        span: zed_span::Span,
    ) -> Result<u64, FfiViolation> {
        let ovf = || FfiViolation::SizeOverflow {
            span,
            detail: format!("bit-field offset overflow on {ctx}"),
        };
        let unit_bits = unit_bytes.checked_mul(8).ok_or_else(ovf)?;
        let align_bits = eff_align.max(1).checked_mul(8).ok_or_else(ovf)?;
        let w = u64::from(bit_w);
        let start_bit = if self.pack.is_some() {
            self.cur_bit
        } else if (self.cur_bit % align_bits).checked_add(w).ok_or_else(ovf)? > unit_bits {
            align_up_checked(self.cur_bit, align_bits).ok_or_else(ovf)?
        } else {
            self.cur_bit
        };
        let end_bit = start_bit.checked_add(w).ok_or_else(ovf)?;
        self.cur_bit = end_bit;
        self.cur_offset = end_bit.div_ceil(8);
        Ok(start_bit / 8)
    }

    fn place_msvc_bit_field(
        &mut self,
        bit_w: u8,
        unit_bytes: u64,
        eff_align: u64,
        ctx: &str,
        span: zed_span::Span,
    ) -> Result<u64, FfiViolation> {
        let can_pack = self.active_bf.is_some_and(|u| {
            let cap_bits = u16::try_from(u.unit_bytes.saturating_mul(8)).unwrap_or(u16::MAX);
            u.unit_bytes == unit_bytes && u16::from(u.used_bits) + u16::from(bit_w) <= cap_bits
        });
        if can_pack && let Some(unit) = self.active_bf.as_mut() {
            unit.used_bits = unit.used_bits.saturating_add(bit_w);
            return Ok(unit.offset);
        }
        let Some(off) = align_up_checked(self.cur_offset, eff_align) else {
            return Err(FfiViolation::SizeOverflow {
                span,
                detail: format!("offset overflow before {ctx}"),
            });
        };
        let Some(end) = off.checked_add(unit_bytes) else {
            return Err(FfiViolation::SizeOverflow {
                span,
                detail: format!("size overflow after {ctx}"),
            });
        };
        self.cur_offset = end;
        self.cur_bit = end.saturating_mul(8);
        self.active_bf = Some(ActiveBitUnit {
            offset: off,
            unit_bytes,
            used_bits: bit_w,
        });
        Ok(off)
    }
}

/// Verifies an [`FfiStructSpec`], stripping all `@erased` ghost fields to `0`
/// runtime bytes before checking C-ABI representability, `@packed`/`@align`,
/// explicit `with at(offset)` non-overlap/alignment, and checked `u64` layout.
pub fn verify_ffi_struct(
    spec: &FfiStructSpec,
    arena: &TypeArena,
    target: FfiTargetAbi,
    interner: &Interner,
) -> Result<FfiStructLayoutReport, Vec<FfiViolation>> {
    let sname = interner.resolve(spec.name).unwrap_or("struct");
    let mut violations = validate_struct_header(spec, sname);
    if !violations.is_empty() {
        return Err(violations);
    }

    let mut cursor = StructLayoutCursor::new(target, spec.pack);
    let (runtime_fields, erased_fields, plan_inputs) = collect_ffi_struct_fields(
        spec,
        sname,
        arena,
        target,
        interner,
        &mut cursor,
        &mut violations,
    );
    if !violations.is_empty() {
        return Err(violations);
    }

    let final_align = cursor.max_align.max(u64::from(spec.min_align.unwrap_or(1)));
    let total_size = if spec.is_opaque {
        0
    } else if let Some(sz) = align_up_checked(cursor.cur_offset, final_align) {
        sz
    } else {
        return Err(vec![FfiViolation::SizeOverflow {
            span: spec.span,
            detail: format!("total C size overflow on `@foreign struct {sname}`"),
        }]);
    };
    let trailing_padding = total_size.saturating_sub(cursor.cur_offset);
    let erased_plan = build_erased_layout_plan(spec.name, &plan_inputs, interner);
    let ffi_layout_digest = compute_ffi_struct_digest(
        spec.name,
        target,
        total_size,
        final_align,
        &runtime_fields,
        interner,
    );

    Ok(FfiStructLayoutReport {
        struct_name: spec.name,
        size: total_size,
        align: final_align,
        trailing_padding,
        runtime_fields,
        erased_fields,
        erased_plan,
        ffi_layout_digest,
    })
}

type FieldLayoutRows = (
    Vec<FfiRuntimeField>,
    Vec<SymId>,
    Vec<(SymId, bool, bool, u64)>,
);

fn collect_ffi_struct_fields(
    spec: &FfiStructSpec,
    sname: &str,
    arena: &TypeArena,
    target: FfiTargetAbi,
    interner: &Interner,
    cursor: &mut StructLayoutCursor,
    violations: &mut Vec<FfiViolation>,
) -> FieldLayoutRows {
    let mut runtime_fields = Vec::new();
    let mut erased_fields = Vec::new();
    let mut seen_fields: FastHashSet<SymId> = FastHashSet::default();
    let mut plan_inputs = Vec::with_capacity(spec.fields.len());

    for field in &spec.fields {
        if !seen_fields.insert(field.name) {
            let fname = interner.resolve(field.name).unwrap_or("field");
            violations.push(FfiViolation::InvalidAttr {
                span: field.span,
                detail: format!("duplicate field `{fname}` in `@foreign struct {sname}`"),
            });
            continue;
        }
        if field.is_erased {
            erased_fields.push(field.name);
            plan_inputs.push((field.name, true, field.is_local, 0u64));
            continue;
        }
        if field.is_secret {
            let fname = interner.resolve(field.name).unwrap_or("field");
            violations.push(FfiViolation::SecretLeak {
                span: field.span,
                detail: format!(
                    "`#secret` field `{sname}.{fname}` cannot appear in non-erased `@foreign struct` layout without `@declassify`"
                ),
                repair_snippet: Some(format!("@erased({fname})")),
            });
            continue;
        }
        match place_ffi_runtime_field(spec, field, arena, target, interner, cursor) {
            Ok(rf) => {
                plan_inputs.push((field.name, false, field.is_local, rf.size));
                runtime_fields.push(rf);
            }
            Err(v) => violations.push(v),
        }
    }
    (runtime_fields, erased_fields, plan_inputs)
}

fn validate_struct_header(spec: &FfiStructSpec, sname: &str) -> Vec<FfiViolation> {
    let mut violations = Vec::new();
    if spec.has_layout_hint_without_wire {
        violations.push(FfiViolation::InvalidAttr {
            span: spec.span,
            detail: format!(
                "`@foreign struct {sname}` carries `#hint layout(...)` without an explicit FFI wire layout (`design/04-05 §8.4`)"
            ),
        });
    }
    if let Some(p) = spec.pack
        && (p == 0 || !p.is_power_of_two())
    {
        violations.push(FfiViolation::AlignmentMismatch {
            span: spec.span,
            detail: format!("`@packed({p})` on `{sname}` must be a non-zero power of two"),
        });
    }
    if let Some(a) = spec.min_align
        && (a == 0 || !a.is_power_of_two())
    {
        violations.push(FfiViolation::AlignmentMismatch {
            span: spec.span,
            detail: format!("`@align({a})` on `{sname}` must be a non-zero power of two"),
        });
    }
    if spec.is_opaque && spec.fields.iter().any(|f| !f.is_erased) {
        violations.push(FfiViolation::InvalidAttr {
            span: spec.span,
            detail: format!(
                "opaque `@foreign struct {sname}` cannot declare non-erased runtime fields"
            ),
        });
    }
    violations
}

fn place_ffi_runtime_field(
    spec: &FfiStructSpec,
    field: &FfiFieldSpec,
    arena: &TypeArena,
    target: FfiTargetAbi,
    interner: &Interner,
    cursor: &mut StructLayoutCursor,
) -> Result<FfiRuntimeField, FfiViolation> {
    let sname = interner.resolve(spec.name).unwrap_or("struct");
    let fname = interner.resolve(field.name).unwrap_or("field");
    let ctx = format!("field `{sname}.{fname}`");
    if let Some(ea) = field.explicit_align
        && (ea == 0 || !ea.is_power_of_two())
    {
        return Err(FfiViolation::AlignmentMismatch {
            span: field.span,
            detail: format!("`@align({ea})` on {ctx} must be a non-zero power of two"),
        });
    }
    let summary = check_type_c_representable(
        arena,
        field.ty,
        target,
        FfiExportMode::RawCAbi,
        false,
        &ctx,
        field.span,
    )?;
    validate_field_bit_width(field, summary.kind, &ctx)?;
    let nat_align = summary
        .align
        .max(u64::from(field.explicit_align.unwrap_or(1)));
    let eff_align = match spec.pack {
        Some(p) => nat_align.min(u64::from(p)),
        None => nat_align,
    };
    cursor.max_align = cursor.max_align.max(eff_align);

    let offset = if let Some(bit_w) = field.bit_width {
        cursor.place_bit_field(bit_w, summary.size, eff_align, &ctx, field.span)?
    } else {
        let off = compute_field_offset(field, cursor.cur_offset, eff_align, &ctx)?;
        let Some(end) = off.checked_add(summary.size) else {
            return Err(FfiViolation::SizeOverflow {
                span: field.span,
                detail: format!("size overflow after {ctx}"),
            });
        };
        cursor.advance_normal(end);
        off
    };
    Ok(FfiRuntimeField {
        name: field.name,
        offset,
        size: summary.size,
        align: eff_align,
        kind: summary.kind,
        bit_width: field.bit_width,
    })
}

fn validate_field_bit_width(
    field: &FfiFieldSpec,
    kind: CReprKind,
    ctx: &str,
) -> Result<(), FfiViolation> {
    let Some(bits) = field.bit_width else {
        return Ok(());
    };
    if field.explicit_offset.is_some() {
        return Err(FfiViolation::InvalidAttr {
            span: field.span,
            detail: format!("`with bits({bits})` on {ctx} cannot combine with `with at(...)`"),
        });
    }
    let max_bits = match kind {
        CReprKind::Bool => 1u8,
        CReprKind::Int { bytes, .. } => bytes.saturating_mul(8),
        _ => {
            return Err(FfiViolation::InvalidAttr {
                span: field.span,
                detail: format!(
                    "`with bits({bits})` on {ctx} requires `bool` or a fixed-width integer field"
                ),
            });
        }
    };
    if bits == 0 || bits > max_bits {
        return Err(FfiViolation::InvalidAttr {
            span: field.span,
            detail: format!("`with bits({bits})` on {ctx} must be in `1..={max_bits}`"),
        });
    }
    Ok(())
}

fn compute_field_offset(
    field: &FfiFieldSpec,
    cur_offset: u64,
    eff_align: u64,
    ctx: &str,
) -> Result<u64, FfiViolation> {
    match field.explicit_offset {
        Some(req) => {
            if req < cur_offset {
                return Err(FfiViolation::AlignmentMismatch {
                    span: field.span,
                    detail: format!(
                        "`with at({req})` on {ctx} overlaps previous fields ending at offset `{cur_offset}`"
                    ),
                });
            }
            if eff_align > 1 && req % eff_align != 0 {
                return Err(FfiViolation::AlignmentMismatch {
                    span: field.span,
                    detail: format!(
                        "`with at({req})` on {ctx} is not aligned to `{eff_align}` bytes"
                    ),
                });
            }
            Ok(req)
        }
        None => {
            if let Some(aligned) = align_up_checked(cur_offset, eff_align) {
                Ok(aligned)
            } else {
                Err(FfiViolation::SizeOverflow {
                    span: field.span,
                    detail: format!("offset overflow before {ctx}"),
                })
            }
        }
    }
}

fn compute_ffi_struct_digest(
    struct_name: SymId,
    target: FfiTargetAbi,
    size: u64,
    align: u64,
    runtime_fields: &[FfiRuntimeField],
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(FFI_STRUCT_HASH_DOMAIN);
    h.write_u8(target.tag());
    h.write_str(interner.resolve(struct_name).unwrap_or("_"));
    h.write_u64(size);
    h.write_u64(align);
    h.write_u64(runtime_fields.len() as u64);
    for f in runtime_fields {
        h.write_str(interner.resolve(f.name).unwrap_or("_"));
        h.write_u64(f.offset);
        h.write_u64(f.size);
        h.write_u64(f.align);
        f.kind.hash_into(&mut h);
        h.write_option(f.bit_width.as_ref(), |h, &b| h.write_u8(b));
    }
    h.finish()
}
