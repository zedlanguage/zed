//! Untagged C `union` and foreign tagged-union layout helpers for
//! [`super::layout`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;

use super::layout::{FieldLayout, HfaSummary, PaddingGap, TypeLayout, check_int_fits_bits};
use super::layout_struct::validate_attr;
use super::target::{FieldEndian, TargetAbiSpec, align_up_checked, is_valid_alignment};
use super::types::{CLayoutError, CTaggedUnionDef, CUnionDef};

struct UnionAcc {
    max_size: u64,
    max_align: u64,
    fields_out: Vec<FieldLayout>,
    has_unaligned: bool,
    union_hfa: Option<HfaSummary>,
    hfa_ok: bool,
}

pub(super) fn compute_union_layout(
    solved: &[Option<TypeLayout>],
    def: &CUnionDef,
) -> Result<TypeLayout, CLayoutError> {
    validate_attr(def.attr, &def.name)?;
    if def.fields.is_empty() {
        return Err(CLayoutError::EmptyUnion {
            name: def.name.clone(),
        });
    }
    let mut acc = UnionAcc {
        max_size: 0,
        max_align: 1,
        fields_out: Vec::with_capacity(def.fields.len()),
        has_unaligned: false,
        union_hfa: None,
        hfa_ok: true,
    };
    let mut seen_names: FastHashSet<&str> = FastHashSet::default();
    for field in &def.fields {
        if !seen_names.insert(field.name.as_str()) {
            return Err(CLayoutError::DuplicateMember {
                owner: def.name.clone(),
                member: field.name.clone(),
            });
        }
        place_union_field(solved, def, field, &mut acc)?;
    }

    let final_align = acc
        .max_align
        .max(u64::from(def.attr.min_align.unwrap_or(1)));
    let Some(total_size) = align_up_checked(acc.max_size, final_align) else {
        return Err(CLayoutError::SizeOverflow {
            context: def.name.clone(),
        });
    };
    let trailing_padding = total_size - acc.max_size;

    Ok(TypeLayout {
        size: total_size,
        align: final_align,
        trailing_padding,
        padding_gaps: Vec::new(),
        fields: acc.fields_out,
        tag_size: None,
        payload_offset: None,
        is_zero_sized: total_size == 0,
        has_unaligned_field: acc.has_unaligned,
        hfa: if acc.hfa_ok && trailing_padding == 0 && !acc.has_unaligned {
            acc.union_hfa
        } else {
            None
        },
    })
}

fn place_union_field(
    solved: &[Option<TypeLayout>],
    def: &CUnionDef,
    field: &super::types::CFieldDef,
    acc: &mut UnionAcc,
) -> Result<(), CLayoutError> {
    if field.bit_width.is_some() {
        return Err(CLayoutError::InvalidBitField {
            field: field.name.clone(),
            reason: "bit-fields are not supported inside untagged unions".to_owned(),
        });
    }
    if let Some(req) = field.explicit_offset
        && req != 0
    {
        return Err(CLayoutError::ExplicitOffsetOverlap {
            field: field.name.clone(),
            requested: req,
            min_offset: 0,
        });
    }
    if let Some(ea) = field.explicit_align
        && !is_valid_alignment(ea)
    {
        return Err(CLayoutError::InvalidAlignment {
            context: format!("{}.{}", def.name, field.name),
            align: ea,
        });
    }
    let f_layout = solved
        .get(field.ty.index())
        .and_then(Option::as_ref)
        .ok_or(CLayoutError::UnknownTypeId(field.ty))?;
    let natural_align = f_layout
        .align
        .max(u64::from(field.explicit_align.unwrap_or(1)));
    let eff_align = match def.attr.pack {
        Some(p) => natural_align.min(u64::from(p)),
        None => natural_align,
    };
    acc.max_align = acc.max_align.max(eff_align);
    acc.max_size = acc.max_size.max(f_layout.size);
    if f_layout.has_unaligned_field || eff_align < natural_align {
        acc.has_unaligned = true;
    }
    acc.hfa_ok = merge_union_hfa(&mut acc.union_hfa, f_layout.hfa, acc.hfa_ok);
    acc.fields_out.push(FieldLayout {
        name: field.name.clone(),
        ty: field.ty,
        offset: 0,
        size: f_layout.size,
        align: eff_align,
        bit_field: None,
        endian: field.endian,
    });
    Ok(())
}

fn merge_union_hfa(acc: &mut Option<HfaSummary>, next: Option<HfaSummary>, ok: bool) -> bool {
    if !ok {
        return false;
    }
    let Some(h) = next else {
        return false;
    };
    match *acc {
        None => {
            *acc = Some(h);
            true
        }
        Some(cur) if cur.base == h.base => {
            *acc = Some(HfaSummary {
                base: cur.base,
                count: cur.count.max(h.count),
            });
            true
        }
        Some(_) => false,
    }
}

struct TaggedSummary {
    tag_size: u64,
    tag_align: u64,
    payload_size: u64,
    payload_align: u64,
    has_payload: bool,
    has_unaligned: bool,
}

pub(super) fn compute_tagged_union_layout(
    spec: TargetAbiSpec,
    solved: &[Option<TypeLayout>],
    def: &CTaggedUnionDef,
) -> Result<TypeLayout, CLayoutError> {
    validate_attr(def.attr, &def.name)?;
    if def.variants.is_empty() {
        return Err(CLayoutError::EmptyUnion {
            name: def.name.clone(),
        });
    }
    let (Some(bits), Some((tag_size, tag_nat_align))) = (
        spec.int_prim_bits(def.tag_repr),
        spec.prim_layout(def.tag_repr),
    ) else {
        return Err(CLayoutError::InvalidEnumRepr {
            name: def.name.clone(),
            prim: def.tag_repr,
        });
    };
    let tag_align = match def.attr.pack {
        Some(p) => tag_nat_align.min(u64::from(p)),
        None => tag_nat_align,
    };

    let mut summary = TaggedSummary {
        tag_size,
        tag_align,
        payload_size: 0,
        payload_align: 1,
        has_payload: false,
        has_unaligned: tag_align < tag_nat_align,
    };
    collect_tagged_variants(def, solved, bits, &mut summary)?;
    finalize_tagged_union(def, solved, summary)
}

fn collect_tagged_variants(
    def: &CTaggedUnionDef,
    solved: &[Option<TypeLayout>],
    bits: u32,
    summary: &mut TaggedSummary,
) -> Result<(), CLayoutError> {
    let mut seen_names: FastHashSet<&str> = FastHashSet::default();
    let mut seen_tags: FastHashSet<i128> = FastHashSet::default();
    let signed = def.tag_repr.is_signed_int();

    for v in &def.variants {
        if !seen_names.insert(v.name.as_str()) {
            return Err(CLayoutError::DuplicateMember {
                owner: def.name.clone(),
                member: v.name.clone(),
            });
        }
        if !seen_tags.insert(v.tag) {
            return Err(CLayoutError::DuplicateDiscriminant {
                owner: def.name.clone(),
                tag: v.tag,
            });
        }
        if !check_int_fits_bits(v.tag, bits, signed) {
            return Err(CLayoutError::EnumValueOutOfRange {
                enum_name: def.name.clone(),
                variant: v.name.clone(),
                value: v.tag,
            });
        }
        if let Some(pid) = v.payload {
            let p_layout = solved
                .get(pid.index())
                .and_then(Option::as_ref)
                .ok_or(CLayoutError::UnknownTypeId(pid))?;
            let eff_align = match def.attr.pack {
                Some(p) => p_layout.align.min(u64::from(p)),
                None => p_layout.align,
            };
            if p_layout.has_unaligned_field || eff_align < p_layout.align {
                summary.has_unaligned = true;
            }
            summary.payload_size = summary.payload_size.max(p_layout.size);
            summary.payload_align = summary.payload_align.max(eff_align);
            summary.has_payload = true;
        }
    }
    Ok(())
}

fn finalize_tagged_union(
    def: &CTaggedUnionDef,
    solved: &[Option<TypeLayout>],
    summary: TaggedSummary,
) -> Result<TypeLayout, CLayoutError> {
    let mut padding_gaps = Vec::new();
    let mut fields_out = Vec::new();
    let (payload_offset, raw_end) = if summary.has_payload {
        let Some(p_off) = align_up_checked(summary.tag_size, summary.payload_align) else {
            return Err(CLayoutError::SizeOverflow {
                context: def.name.clone(),
            });
        };
        if p_off > summary.tag_size {
            padding_gaps.push(PaddingGap {
                offset: summary.tag_size,
                size: p_off - summary.tag_size,
            });
        }
        for v in &def.variants {
            if let Some(pid) = v.payload {
                let p_layout = solved
                    .get(pid.index())
                    .and_then(Option::as_ref)
                    .ok_or(CLayoutError::UnknownTypeId(pid))?;
                fields_out.push(FieldLayout {
                    name: v.name.clone(),
                    ty: pid,
                    offset: p_off,
                    size: p_layout.size,
                    align: summary.payload_align,
                    bit_field: None,
                    endian: FieldEndian::Native,
                });
            }
        }
        let Some(end) = p_off.checked_add(summary.payload_size) else {
            return Err(CLayoutError::SizeOverflow {
                context: def.name.clone(),
            });
        };
        (Some(p_off), end)
    } else {
        (None, summary.tag_size)
    };

    let final_align = summary
        .tag_align
        .max(summary.payload_align)
        .max(u64::from(def.attr.min_align.unwrap_or(1)));
    let Some(total_size) = align_up_checked(raw_end, final_align) else {
        return Err(CLayoutError::SizeOverflow {
            context: def.name.clone(),
        });
    };

    Ok(TypeLayout {
        size: total_size,
        align: final_align,
        trailing_padding: total_size - raw_end,
        padding_gaps,
        fields: fields_out,
        tag_size: Some(summary.tag_size),
        payload_offset,
        is_zero_sized: false,
        has_unaligned_field: summary.has_unaligned,
        hfa: None,
    })
}
