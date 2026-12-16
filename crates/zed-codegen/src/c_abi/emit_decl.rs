//! Strictly iterative C11/C++11 declarator synthesis (`emit_c_declarator`) and
//! layout-faithful aggregate declaration emission (`#pragma pack`, `_Alignas` /
//! `alignas`, explicit padding fields) for [`super::emit`].

#![forbid(unsafe_code)]

use std::fmt::Write as _;

pub use super::emit_declarator::{c_type_reference, emit_c_declarator};
use super::layout::{LayoutCache, TypeLayout};
use super::target::AbiStandard;
use super::types::{
    CEnumDef, CLayoutError, CPrim, CStructDef, CTaggedUnionDef, CType, CTypeArena, CTypeId,
    CUnionDef,
};

/// Emits a self-contained C11/C++11 `struct`, `union`, `enum`, or tagged-union
/// declaration with explicit `uint8_t _padN[k]` padding fields, `#pragma pack`,
/// and `_Alignas`/`alignas` qualifiers matching solved layouts (`design/05-06 §9.1(2)`).
pub fn emit_c_type_decl(
    arena: &CTypeArena,
    cache: &LayoutCache,
    tid: CTypeId,
) -> Result<String, CLayoutError> {
    let ty = arena.get(tid).ok_or(CLayoutError::UnknownTypeId(tid))?;
    let layout = cache.get(tid).ok_or(CLayoutError::UnknownTypeId(tid))?;
    let mut out = String::new();
    match ty {
        CType::Struct(def) => emit_c_struct_decl(arena, cache, def, layout, &mut out),
        CType::Union(def) => emit_c_union_decl(arena, cache, def, layout, &mut out),
        CType::Enum(def) => emit_c_enum_decl(cache.standard(), def, &mut out),
        CType::TaggedUnion(def) => emit_c_tagged_decl(arena, cache, def, layout, &mut out),
        _ => {
            let c_ref = c_type_reference(arena, tid, cache.standard());
            let _ = writeln!(out, "/* scalar/pointer type: {c_ref} */");
        }
    }
    Ok(out)
}

fn format_c_enum_lit(value: i128) -> String {
    if i32::try_from(value).is_ok() {
        format!("{value}")
    } else if value == i128::from(i64::MIN) {
        "(-9223372036854775807LL - 1LL)".to_owned()
    } else if value < 0 {
        format!("{value}LL")
    } else {
        format!("{value}ULL")
    }
}

fn emit_c_enum_decl(std: AbiStandard, def: &CEnumDef, out: &mut String) {
    let repr = if matches!((def.repr, std), (CPrim::Bool, AbiStandard::Cpp11)) {
        "bool"
    } else {
        def.repr.c_name()
    };
    if std == AbiStandard::Cpp11 {
        let _ = writeln!(out, "enum {} : {repr} {{", def.name);
        for v in &def.variants {
            let lit = format_c_enum_lit(v.value);
            let _ = writeln!(out, "    {} = {lit},", v.name);
        }
        let _ = writeln!(out, "}};");
        return;
    }
    let _ = writeln!(out, "typedef {repr} {};", def.name);
    if def.variants.is_empty() {
        return;
    }
    if def.variants.iter().all(|v| i32::try_from(v.value).is_ok()) {
        let _ = writeln!(out, "enum {{");
        for v in &def.variants {
            let _ = writeln!(out, "    {} = {},", v.name, v.value);
        }
        let _ = writeln!(out, "}};");
    } else {
        for v in &def.variants {
            let lit = format_c_enum_lit(v.value);
            let _ = writeln!(out, "#define {} (({repr}){lit})", v.name);
        }
    }
}

fn field_align_spec(cache: &LayoutCache, tid: CTypeId, requested: Option<u32>) -> Option<u32> {
    let nat = cache.get(tid).map_or(1, |l| l.align);
    requested.filter(|&a| u64::from(a) > nat)
}

fn prim_align_spec(cache: &LayoutCache, prim: CPrim, requested: Option<u32>) -> Option<u32> {
    let nat = cache.spec().prim_layout(prim).map_or(1, |(_, al)| al);
    requested.filter(|&a| u64::from(a) > nat)
}

fn emit_c_struct_decl(
    arena: &CTypeArena,
    cache: &LayoutCache,
    def: &CStructDef,
    layout: &TypeLayout,
    out: &mut String,
) {
    let std = cache.standard();
    let eff_min_align = def.attr.min_align.filter(|&a| u64::from(a) >= layout.align);
    let wrap_align_union = std == AbiStandard::C11
        && !def.fields.is_empty()
        && eff_min_align.is_some()
        && (def.attr.pack.is_some()
            || layout.fields.first().is_some_and(|f| f.bit_field.is_some()));
    if wrap_align_union {
        let _ = writeln!(out, "struct {} {{", def.name);
        let _ = writeln!(out, "    union {{");
        if let Some(p) = def.attr.pack {
            let _ = writeln!(out, "#pragma pack(push, {p})");
        }
        let _ = writeln!(out, "        struct {{");
        emit_struct_members(arena, cache, def, layout, None, "            ", out);
        let _ = writeln!(out, "        }};");
        if def.attr.pack.is_some() {
            let _ = writeln!(out, "#pragma pack(pop)");
        }
        if let Some(a) = eff_min_align {
            let _ = writeln!(
                out,
                "        _Alignas({a}) uint8_t _align_storage[{}];",
                layout.size
            );
        }
        let _ = writeln!(out, "    }};");
        let _ = writeln!(out, "}};");
        return;
    }

    if let Some(p) = def.attr.pack {
        let _ = writeln!(out, "#pragma pack(push, {p})");
    }
    if std == AbiStandard::Cpp11
        && let Some(a) = eff_min_align
    {
        let _ = writeln!(out, "struct alignas({a}) {} {{", def.name);
    } else {
        let _ = writeln!(out, "struct {} {{", def.name);
    }
    if std == AbiStandard::C11
        && def.fields.is_empty()
        && let Some(a) = eff_min_align
    {
        let _ = writeln!(out, "    _Alignas({a}) uint8_t _align_anchor[0];");
    }
    let c11_min_align = (std == AbiStandard::C11).then_some(eff_min_align).flatten();
    emit_struct_members(arena, cache, def, layout, c11_min_align, "    ", out);
    let _ = writeln!(out, "}};");
    if def.attr.pack.is_some() {
        let _ = writeln!(out, "#pragma pack(pop)");
    }
}

fn emit_struct_members(
    arena: &CTypeArena,
    cache: &LayoutCache,
    def: &CStructDef,
    layout: &TypeLayout,
    mut pending_c11_align: Option<u32>,
    indent: &str,
    out: &mut String,
) {
    let std = cache.standard();
    let align_kw = align_keyword(std);
    let mut pad_idx = 0usize;
    let mut gap_cursor = 0usize;
    for (f, f_def) in layout.fields.iter().zip(def.fields.iter()) {
        while gap_cursor < layout.padding_gaps.len()
            && layout.padding_gaps[gap_cursor].offset < f.offset
        {
            let g = layout.padding_gaps[gap_cursor];
            if g.offset == 0
                && let Some(a) = pending_c11_align.take()
            {
                let _ = writeln!(
                    out,
                    "{indent}_Alignas({a}) uint8_t _pad{pad_idx}[{}];",
                    g.size
                );
                pad_idx += 1;
            } else if !gap_is_natural_sse_pad(arena, layout, def, g) {
                let _ = writeln!(out, "{indent}uint8_t _pad{pad_idx}[{}];", g.size);
                pad_idx += 1;
            }
            gap_cursor += 1;
        }
        if let Some(bf) = f.bit_field {
            let f_ty = c_type_reference(arena, f.ty, std);
            let _ = writeln!(out, "{indent}{f_ty} {} : {};", f.name, bf.bit_width);
        } else {
            let raw_req = if f.offset == 0
                && let Some(a) = pending_c11_align.take()
            {
                Some(f_def.explicit_align.unwrap_or(1).max(a))
            } else {
                f_def.explicit_align
            };
            let decl = emit_c_declarator(arena, f.ty, &f.name, std);
            if let Some(a) = field_align_spec(cache, f.ty, raw_req) {
                let _ = writeln!(out, "{indent}{align_kw}({a}) {decl};");
            } else {
                let _ = writeln!(out, "{indent}{decl};");
            }
        }
    }
    if layout.trailing_padding > 0
        && !layout.fields.is_empty()
        && !trailing_pad_corrupts_sse(arena, layout)
    {
        let _ = writeln!(
            out,
            "{indent}uint8_t _pad{pad_idx}[{}];",
            layout.trailing_padding
        );
    }
}

fn is_sse_prim(arena: &CTypeArena, ty: CTypeId) -> bool {
    matches!(
        arena.get(ty),
        Some(CType::Prim(
            super::prim::CPrim::F32 | super::prim::CPrim::F64
        ))
    )
}

fn eightbyte_is_sse_only(arena: &CTypeArena, layout: &TypeLayout, eb_idx: u64) -> bool {
    let eb_lo = eb_idx * 8;
    let eb_hi = eb_lo + 8;
    let mut saw_sse = false;
    for f in &layout.fields {
        let f_hi = f.offset.saturating_add(f.size);
        if f.offset < eb_hi && f_hi > eb_lo {
            if is_sse_prim(arena, f.ty) {
                saw_sse = true;
            } else {
                return false;
            }
        }
    }
    saw_sse
}

fn gap_is_natural_sse_pad(
    arena: &CTypeArena,
    layout: &TypeLayout,
    def: &CStructDef,
    g: super::layout::PaddingGap,
) -> bool {
    if g.offset == 0 || layout.size > 16 || def.attr.pack.is_some() {
        return false;
    }
    let next_has_explicit = layout
        .fields
        .iter()
        .zip(def.fields.iter())
        .find(|(f, _)| f.offset >= g.offset + g.size)
        .is_some_and(|(_, fd)| fd.explicit_offset.is_some());
    !next_has_explicit && eightbyte_is_sse_only(arena, layout, g.offset / 8)
}

fn trailing_pad_corrupts_sse(arena: &CTypeArena, layout: &TypeLayout) -> bool {
    if layout.size > 16 {
        return false;
    }
    let trail_off = layout.size.saturating_sub(layout.trailing_padding);
    eightbyte_is_sse_only(arena, layout, trail_off / 8)
}

fn emit_c_union_decl(
    arena: &CTypeArena,
    cache: &LayoutCache,
    def: &CUnionDef,
    layout: &TypeLayout,
    out: &mut String,
) {
    let std = cache.standard();
    let align_kw = align_keyword(std);
    let eff_min_align = def.attr.min_align.filter(|&a| u64::from(a) >= layout.align);
    if std == AbiStandard::C11
        && let Some(p) = def.attr.pack
        && let Some(a) = eff_min_align
    {
        let _ = writeln!(out, "union {} {{", def.name);
        let _ = writeln!(out, "#pragma pack(push, {p})");
        let _ = writeln!(out, "    union {{");
        for (f, f_def) in layout.fields.iter().zip(def.fields.iter()) {
            let decl = emit_c_declarator(arena, f.ty, &f.name, std);
            if let Some(fa) = field_align_spec(cache, f.ty, f_def.explicit_align) {
                let _ = writeln!(out, "        {align_kw}({fa}) {decl};");
            } else {
                let _ = writeln!(out, "        {decl};");
            }
        }
        let _ = writeln!(out, "    }};");
        let _ = writeln!(out, "#pragma pack(pop)");
        let _ = writeln!(
            out,
            "    _Alignas({a}) uint8_t _align_storage[{}];",
            layout.size
        );
        let _ = writeln!(out, "}};");
        return;
    }
    if let Some(p) = def.attr.pack {
        let _ = writeln!(out, "#pragma pack(push, {p})");
    }
    if std == AbiStandard::Cpp11
        && let Some(a) = eff_min_align
    {
        let _ = writeln!(out, "union alignas({a}) {} {{", def.name);
    } else {
        let _ = writeln!(out, "union {} {{", def.name);
    }
    let mut pending_c11_align = (std == AbiStandard::C11).then_some(eff_min_align).flatten();
    for (f, f_def) in layout.fields.iter().zip(def.fields.iter()) {
        let raw_req = if let Some(a) = pending_c11_align.take() {
            Some(f_def.explicit_align.unwrap_or(1).max(a))
        } else {
            f_def.explicit_align
        };
        let decl = emit_c_declarator(arena, f.ty, &f.name, std);
        if let Some(a) = field_align_spec(cache, f.ty, raw_req) {
            let _ = writeln!(out, "    {align_kw}({a}) {decl};");
        } else {
            let _ = writeln!(out, "    {decl};");
        }
    }
    let _ = writeln!(out, "}};");
    if def.attr.pack.is_some() {
        let _ = writeln!(out, "#pragma pack(pop)");
    }
}

fn emit_c_tagged_decl(
    arena: &CTypeArena,
    cache: &LayoutCache,
    def: &CTaggedUnionDef,
    layout: &TypeLayout,
    out: &mut String,
) {
    let std = cache.standard();
    let eff_min_align = def.attr.min_align.filter(|&a| u64::from(a) >= layout.align);
    if std == AbiStandard::C11
        && let Some(p) = def.attr.pack
        && let Some(a) = eff_min_align
    {
        let _ = writeln!(out, "struct {} {{", def.name);
        let _ = writeln!(out, "    union {{");
        let _ = writeln!(out, "#pragma pack(push, {p})");
        let _ = writeln!(out, "        struct {{");
        emit_tagged_body(arena, std, def, layout, None, "            ", out);
        let _ = writeln!(out, "        }};");
        let _ = writeln!(out, "#pragma pack(pop)");
        let _ = writeln!(
            out,
            "        _Alignas({a}) uint8_t _align_storage[{}];",
            layout.size
        );
        let _ = writeln!(out, "    }};");
        let _ = writeln!(out, "}};");
        return;
    }
    if let Some(p) = def.attr.pack {
        let _ = writeln!(out, "#pragma pack(push, {p})");
    }
    if std == AbiStandard::Cpp11
        && let Some(a) = eff_min_align
    {
        let _ = writeln!(out, "struct alignas({a}) {} {{", def.name);
    } else {
        let _ = writeln!(out, "struct {} {{", def.name);
    }
    let raw_tag_align = (std == AbiStandard::C11).then_some(eff_min_align).flatten();
    let tag_align = prim_align_spec(cache, def.tag_repr, raw_tag_align);
    emit_tagged_body(arena, std, def, layout, tag_align, "    ", out);
    let _ = writeln!(out, "}};");
    if def.attr.pack.is_some() {
        let _ = writeln!(out, "#pragma pack(pop)");
    }
}

fn emit_tagged_body(
    arena: &CTypeArena,
    std: AbiStandard,
    def: &CTaggedUnionDef,
    layout: &TypeLayout,
    tag_align: Option<u32>,
    indent: &str,
    out: &mut String,
) {
    if let Some(a) = tag_align {
        let _ = writeln!(out, "{indent}_Alignas({a}) {} tag;", def.tag_repr.c_name());
    } else {
        let _ = writeln!(out, "{indent}{} tag;", def.tag_repr.c_name());
    }
    for (idx, g) in layout.padding_gaps.iter().enumerate() {
        let _ = writeln!(out, "{indent}uint8_t _pad{idx}[{}];", g.size);
    }
    if layout.payload_offset.is_some() {
        let _ = writeln!(out, "{indent}union {{");
        for v in &def.variants {
            if let Some(pid) = v.payload {
                let decl = emit_c_declarator(arena, pid, &v.name, std);
                let _ = writeln!(out, "{indent}    {decl};");
            }
        }
        let _ = writeln!(out, "{indent}}} payload;");
    }
    if layout.trailing_padding > 0 {
        let _ = writeln!(
            out,
            "{indent}uint8_t _pad_tail[{}];",
            layout.trailing_padding
        );
    }
}

const fn align_keyword(std: AbiStandard) -> &'static str {
    match std {
        AbiStandard::C11 => "_Alignas",
        AbiStandard::Cpp11 => "alignas",
    }
}
