//! C `struct` and bit-field layout computation for [`super::layout`].

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;

use super::layout::{BitFieldPlacement, FieldLayout, HfaSummary, PaddingGap, TypeLayout};
use super::target::{AbiStandard, TargetAbiSpec, align_up_checked, is_valid_alignment};
use super::types::{CFieldDef, CLayoutError, CStructDef, CType, CTypeArena, LayoutAttr};

#[derive(Clone, Copy)]
struct ActiveBitUnit {
    offset: u64,
    unit_bytes: u64,
    used_bits: u8,
}

#[derive(Clone, Copy)]
struct BitFieldReq {
    bit_w: u8,
    unit_bytes: u64,
    eff_align: u64,
    natural_align: u64,
    pack: Option<u32>,
}

struct StructBuilder {
    cur_offset: u64,
    cur_bit: u64,
    max_align: u64,
    padding_gaps: Vec<PaddingGap>,
    fields_out: Vec<FieldLayout>,
    active_bf: Option<ActiveBitUnit>,
    has_unaligned: bool,
    hfa_state: Option<HfaSummary>,
    hfa_ok: bool,
}

impl StructBuilder {
    fn new(cap: usize) -> Self {
        Self {
            cur_offset: 0,
            cur_bit: 0,
            max_align: 1,
            padding_gaps: Vec::new(),
            fields_out: Vec::with_capacity(cap),
            active_bf: None,
            has_unaligned: false,
            hfa_state: None,
            hfa_ok: true,
        }
    }
}

pub(super) fn validate_attr(attr: LayoutAttr, ctx: &str) -> Result<(), CLayoutError> {
    if let Some(pack) = attr.pack
        && !is_valid_alignment(pack)
    {
        return Err(CLayoutError::InvalidPack {
            context: ctx.to_owned(),
            pack,
        });
    }
    if let Some(min_align) = attr.min_align
        && !is_valid_alignment(min_align)
    {
        return Err(CLayoutError::InvalidAlignment {
            context: ctx.to_owned(),
            align: min_align,
        });
    }
    Ok(())
}

pub(super) fn compute_struct_layout(
    spec: TargetAbiSpec,
    standard: AbiStandard,
    arena: &CTypeArena,
    solved: &[Option<TypeLayout>],
    def: &CStructDef,
) -> Result<TypeLayout, CLayoutError> {
    validate_attr(def.attr, &def.name)?;
    if def.fields.is_empty() {
        let align = u64::from(def.attr.min_align.unwrap_or(1));
        let size = match standard {
            AbiStandard::C11 => 0,
            AbiStandard::Cpp11 => align,
        };
        return Ok(TypeLayout {
            size,
            align,
            trailing_padding: size,
            padding_gaps: Vec::new(),
            fields: Vec::new(),
            tag_size: None,
            payload_offset: None,
            is_zero_sized: size == 0,
            has_unaligned_field: false,
            hfa: None,
        });
    }

    let mut st = StructBuilder::new(def.fields.len());
    let mut seen_names: FastHashSet<&str> = FastHashSet::default();
    for field in &def.fields {
        if !seen_names.insert(field.name.as_str()) {
            return Err(CLayoutError::DuplicateMember {
                owner: def.name.clone(),
                member: field.name.clone(),
            });
        }
        place_struct_field(spec, arena, solved, def, field, &mut st)?;
    }

    let final_align = st.max_align.max(u64::from(def.attr.min_align.unwrap_or(1)));
    let Some(total_size) = align_up_checked(st.cur_offset, final_align) else {
        return Err(CLayoutError::SizeOverflow {
            context: def.name.clone(),
        });
    };
    let trailing_padding = total_size - st.cur_offset;
    let hfa = if st.hfa_ok && trailing_padding == 0 && !st.has_unaligned {
        st.hfa_state
    } else {
        None
    };

    Ok(TypeLayout {
        size: total_size,
        align: final_align,
        trailing_padding,
        padding_gaps: st.padding_gaps,
        fields: st.fields_out,
        tag_size: None,
        payload_offset: None,
        is_zero_sized: total_size == 0,
        has_unaligned_field: st.has_unaligned,
        hfa,
    })
}

fn place_struct_field(
    spec: TargetAbiSpec,
    arena: &CTypeArena,
    solved: &[Option<TypeLayout>],
    def: &CStructDef,
    field: &CFieldDef,
    st: &mut StructBuilder,
) -> Result<(), CLayoutError> {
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
    st.max_align = st.max_align.max(eff_align);

    if let Some(bit_w) = field.bit_width {
        st.hfa_ok = false;
        let req = BitFieldReq {
            bit_w,
            unit_bytes: f_layout.size,
            eff_align,
            natural_align,
            pack: def.attr.pack,
        };
        return place_bit_field(spec, arena, field, req, st);
    }

    st.active_bf = None;
    let placed = place_normal_field(field, eff_align, st.cur_offset, &mut st.padding_gaps)?;
    if placed % natural_align != 0 || f_layout.has_unaligned_field {
        st.has_unaligned = true;
    }
    if !st.padding_gaps.is_empty() || placed != st.cur_offset {
        st.hfa_ok = false;
    }
    st.hfa_ok = merge_hfa(&mut st.hfa_state, f_layout.hfa, st.hfa_ok);

    let next_off =
        placed
            .checked_add(f_layout.size)
            .ok_or_else(|| CLayoutError::OffsetOverflow {
                field: field.name.clone(),
            })?;
    st.cur_offset = next_off;
    st.cur_bit = next_off.saturating_mul(8);
    st.fields_out.push(FieldLayout {
        name: field.name.clone(),
        ty: field.ty,
        offset: placed,
        size: f_layout.size,
        align: eff_align,
        bit_field: None,
        endian: field.endian,
    });
    Ok(())
}

fn validate_bit_field_req(
    spec: TargetAbiSpec,
    arena: &CTypeArena,
    field: &CFieldDef,
    bit_w: u8,
) -> Result<(), CLayoutError> {
    let Some(CType::Prim(prim)) = arena.get(field.ty) else {
        return Err(CLayoutError::InvalidBitField {
            field: field.name.clone(),
            reason: "bit-field type must be an integer primitive".to_owned(),
        });
    };
    let Some(max_bits) = spec.int_prim_bits(*prim) else {
        return Err(CLayoutError::InvalidBitField {
            field: field.name.clone(),
            reason: format!("`{}` is not a valid bit-field integer type", prim.c_name()),
        });
    };
    let max_bits_u8 = u8::try_from(max_bits).unwrap_or(128);
    if bit_w == 0 || bit_w > max_bits_u8 {
        return Err(CLayoutError::InvalidBitField {
            field: field.name.clone(),
            reason: format!("bit width `{bit_w}` must be in `1..={max_bits_u8}`"),
        });
    }
    if field.explicit_offset.is_some() {
        return Err(CLayoutError::InvalidBitField {
            field: field.name.clone(),
            reason: "bit-fields cannot combine with explicit byte offset `at(...)`".to_owned(),
        });
    }
    Ok(())
}

fn place_bit_field(
    spec: TargetAbiSpec,
    arena: &CTypeArena,
    field: &CFieldDef,
    req: BitFieldReq,
    st: &mut StructBuilder,
) -> Result<(), CLayoutError> {
    validate_bit_field_req(spec, arena, field, req.bit_w)?;
    if spec.msvc_bitfield_rules {
        place_msvc_bit_field(field, req, st)
    } else {
        place_sysv_bit_field(field, req, st)
    }
}

fn place_sysv_bit_field(
    field: &CFieldDef,
    req: BitFieldReq,
    st: &mut StructBuilder,
) -> Result<(), CLayoutError> {
    let unit_bits = req.unit_bytes * 8;
    let align_bits = req.eff_align * 8;
    let bit_w = u64::from(req.bit_w);
    let prev_byte_end = st.cur_offset;

    // Under SysV AMD64 / AAPCS64 (GCC/Clang), `#pragma pack(p)` packs bit-fields
    // strictly bit-adjacent; unpacked bit-fields align up to `align_bits` whenever
    // placing `bit_w` bits at `cur_bit` would straddle a natural storage unit.
    let start_bit = if req.pack.is_some() {
        st.cur_bit
    } else if (st.cur_bit % align_bits) + bit_w > unit_bits {
        align_up_checked(st.cur_bit, align_bits).ok_or_else(|| CLayoutError::OffsetOverflow {
            field: field.name.clone(),
        })?
    } else {
        st.cur_bit
    };

    let field_byte_off = start_bit / 8;
    let bit_in_byte = (start_bit % 8) as u8;
    if field_byte_off > prev_byte_end {
        st.padding_gaps.push(PaddingGap {
            offset: prev_byte_end,
            size: field_byte_off - prev_byte_end,
        });
    }
    let nat_bits = req.natural_align * 8;
    if req.pack.is_some()
        && (req.eff_align < req.natural_align || (start_bit % nat_bits) + bit_w > unit_bits)
    {
        st.has_unaligned = true;
    }

    let end_bit = start_bit
        .checked_add(bit_w)
        .ok_or_else(|| CLayoutError::OffsetOverflow {
            field: field.name.clone(),
        })?;
    st.cur_bit = end_bit;
    st.cur_offset = end_bit.div_ceil(8);
    st.fields_out.push(FieldLayout {
        name: field.name.clone(),
        ty: field.ty,
        offset: field_byte_off,
        size: req.unit_bytes,
        align: req.eff_align,
        bit_field: Some(BitFieldPlacement {
            bit_offset: bit_in_byte,
            bit_width: req.bit_w,
            storage_unit_bytes: req.unit_bytes,
        }),
        endian: field.endian,
    });
    Ok(())
}

fn place_msvc_bit_field(
    field: &CFieldDef,
    req: BitFieldReq,
    st: &mut StructBuilder,
) -> Result<(), CLayoutError> {
    let can_pack = st.active_bf.is_some_and(|u| {
        let unit_cap = u8::try_from(u.unit_bytes.saturating_mul(8)).unwrap_or(128);
        u.unit_bytes == req.unit_bytes && u.used_bits.saturating_add(req.bit_w) <= unit_cap
    });

    if can_pack && let Some(unit) = st.active_bf.as_mut() {
        let bit_off = unit.used_bits;
        unit.used_bits += req.bit_w;
        st.fields_out.push(FieldLayout {
            name: field.name.clone(),
            ty: field.ty,
            offset: unit.offset,
            size: unit.unit_bytes,
            align: req.eff_align,
            bit_field: Some(BitFieldPlacement {
                bit_offset: bit_off,
                bit_width: req.bit_w,
                storage_unit_bytes: unit.unit_bytes,
            }),
            endian: field.endian,
        });
        return Ok(());
    }

    let Some(placed) = align_up_checked(st.cur_offset, req.eff_align) else {
        return Err(CLayoutError::OffsetOverflow {
            field: field.name.clone(),
        });
    };
    if placed > st.cur_offset {
        st.padding_gaps.push(PaddingGap {
            offset: st.cur_offset,
            size: placed - st.cur_offset,
        });
    }
    if placed % req.natural_align != 0 {
        st.has_unaligned = true;
    }
    let Some(next_off) = placed.checked_add(req.unit_bytes) else {
        return Err(CLayoutError::OffsetOverflow {
            field: field.name.clone(),
        });
    };
    st.cur_offset = next_off;
    st.cur_bit = next_off.saturating_mul(8);
    st.active_bf = Some(ActiveBitUnit {
        offset: placed,
        unit_bytes: req.unit_bytes,
        used_bits: req.bit_w,
    });
    st.fields_out.push(FieldLayout {
        name: field.name.clone(),
        ty: field.ty,
        offset: placed,
        size: req.unit_bytes,
        align: req.eff_align,
        bit_field: Some(BitFieldPlacement {
            bit_offset: 0,
            bit_width: req.bit_w,
            storage_unit_bytes: req.unit_bytes,
        }),
        endian: field.endian,
    });
    Ok(())
}

fn place_normal_field(
    field: &CFieldDef,
    eff_align: u64,
    cur_offset: u64,
    padding_gaps: &mut Vec<PaddingGap>,
) -> Result<u64, CLayoutError> {
    let placed = match field.explicit_offset {
        Some(req) => {
            if req < cur_offset {
                return Err(CLayoutError::ExplicitOffsetOverlap {
                    field: field.name.clone(),
                    requested: req,
                    min_offset: cur_offset,
                });
            }
            if req % eff_align != 0 {
                return Err(CLayoutError::ExplicitOffsetMisaligned {
                    field: field.name.clone(),
                    offset: req,
                    required_align: eff_align,
                });
            }
            req
        }
        None => {
            let Some(aligned) = align_up_checked(cur_offset, eff_align) else {
                return Err(CLayoutError::OffsetOverflow {
                    field: field.name.clone(),
                });
            };
            aligned
        }
    };
    if placed > cur_offset {
        padding_gaps.push(PaddingGap {
            offset: cur_offset,
            size: placed - cur_offset,
        });
    }
    Ok(placed)
}

fn merge_hfa(acc: &mut Option<HfaSummary>, next: Option<HfaSummary>, ok: bool) -> bool {
    if !ok {
        return false;
    }
    let Some(n) = next else {
        return false;
    };
    match *acc {
        None => {
            *acc = Some(n);
            true
        }
        Some(cur) if cur.base == n.base && cur.count.saturating_add(n.count) <= 4 => {
            *acc = Some(HfaSummary {
                base: cur.base,
                count: cur.count + n.count,
            });
            true
        }
        Some(_) => false,
    }
}
