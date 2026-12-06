//! Strictly iterative C11/C++11 declarator synthesis (`emit_c_declarator`) and
//! layout-faithful aggregate declaration emission (`#pragma pack`, `_Alignas` /
//! `alignas`, explicit padding fields) for [`super::emit`].

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::FastHashSet;

use super::layout::{LayoutCache, TypeLayout};
use super::target::AbiStandard;
use super::types::{
    CLayoutError, CPrim, CStructDef, CTaggedUnionDef, CType, CTypeArena, CTypeId, CUnionDef,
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
        CType::Struct(def) => emit_c_struct_decl(arena, cache.standard(), def, layout, &mut out),
        CType::Union(def) => emit_c_union_decl(arena, cache.standard(), def, layout, &mut out),
        CType::Enum(def) => {
            let _ = writeln!(out, "enum {} {{", def.name);
            for v in &def.variants {
                let _ = writeln!(out, "    {} = {},", v.name, v.value);
            }
            let _ = writeln!(out, "}};");
        }
        CType::TaggedUnion(def) => {
            emit_c_tagged_decl(arena, cache.standard(), def, layout, &mut out);
        }
        _ => {
            let c_ref = c_type_reference(arena, tid, cache.standard());
            let _ = writeln!(out, "/* scalar/pointer type: {c_ref} */");
        }
    }
    Ok(out)
}

fn emit_c_struct_decl(
    arena: &CTypeArena,
    std: AbiStandard,
    def: &CStructDef,
    layout: &TypeLayout,
    out: &mut String,
) {
    if let Some(p) = def.attr.pack {
        let _ = writeln!(out, "#pragma pack(push, {p})");
    }
    let align_kw = align_keyword(std);
    if std == AbiStandard::Cpp11
        && let Some(a) = def.attr.min_align
    {
        let _ = writeln!(out, "struct alignas({a}) {} {{", def.name);
    } else {
        let _ = writeln!(out, "struct {} {{", def.name);
    }

    let mut applied_struct_align = std == AbiStandard::Cpp11 || def.attr.min_align.is_none();
    let first_needs_anchor = !applied_struct_align
        && layout
            .fields
            .first()
            .is_none_or(|f| f.offset > 0 || f.bit_field.is_some());
    if first_needs_anchor && let Some(a) = def.attr.min_align {
        let _ = writeln!(out, "    _Alignas({a}) uint8_t _align_anchor[0];");
        applied_struct_align = true;
    }
    let mut pad_idx = 0usize;
    let mut gap_cursor = 0usize;
    for (f, f_def) in layout.fields.iter().zip(def.fields.iter()) {
        while gap_cursor < layout.padding_gaps.len()
            && layout.padding_gaps[gap_cursor].offset < f.offset
        {
            let g = layout.padding_gaps[gap_cursor];
            let _ = writeln!(out, "    uint8_t _pad{pad_idx}[{}];", g.size);
            pad_idx += 1;
            gap_cursor += 1;
        }
        if let Some(bf) = f.bit_field {
            let f_ty = c_type_reference(arena, f.ty, std);
            let _ = writeln!(out, "    {f_ty} {} : {};", f.name, bf.bit_width);
        } else {
            let align_req = if !applied_struct_align && f.offset == 0 {
                applied_struct_align = true;
                Some(
                    f_def
                        .explicit_align
                        .unwrap_or(1)
                        .max(def.attr.min_align.unwrap_or(1)),
                )
            } else {
                f_def.explicit_align
            };
            let decl = emit_c_declarator(arena, f.ty, &f.name, std);
            if let Some(a) = align_req {
                let _ = writeln!(out, "    {align_kw}({a}) {decl};");
            } else {
                let _ = writeln!(out, "    {decl};");
            }
        }
    }
    if layout.trailing_padding > 0 && !layout.fields.is_empty() {
        let _ = writeln!(
            out,
            "    uint8_t _pad{pad_idx}[{}];",
            layout.trailing_padding
        );
    }
    let _ = writeln!(out, "}};");
    if def.attr.pack.is_some() {
        let _ = writeln!(out, "#pragma pack(pop)");
    }
}

fn emit_c_union_decl(
    arena: &CTypeArena,
    std: AbiStandard,
    def: &CUnionDef,
    layout: &TypeLayout,
    out: &mut String,
) {
    if let Some(p) = def.attr.pack {
        let _ = writeln!(out, "#pragma pack(push, {p})");
    }
    let align_kw = align_keyword(std);
    if std == AbiStandard::Cpp11
        && let Some(a) = def.attr.min_align
    {
        let _ = writeln!(out, "union alignas({a}) {} {{", def.name);
    } else {
        let _ = writeln!(out, "union {} {{", def.name);
    }
    let mut applied_union_align = std == AbiStandard::Cpp11 || def.attr.min_align.is_none();
    for (f, f_def) in layout.fields.iter().zip(def.fields.iter()) {
        let align_req = if !applied_union_align {
            applied_union_align = true;
            Some(
                f_def
                    .explicit_align
                    .unwrap_or(1)
                    .max(def.attr.min_align.unwrap_or(1)),
            )
        } else {
            f_def.explicit_align
        };
        let decl = emit_c_declarator(arena, f.ty, &f.name, std);
        if let Some(a) = align_req {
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
    std: AbiStandard,
    def: &CTaggedUnionDef,
    layout: &TypeLayout,
    out: &mut String,
) {
    if let Some(p) = def.attr.pack {
        let _ = writeln!(out, "#pragma pack(push, {p})");
    }
    if std == AbiStandard::Cpp11
        && let Some(a) = def.attr.min_align
    {
        let _ = writeln!(out, "struct alignas({a}) {} {{", def.name);
    } else {
        let _ = writeln!(out, "struct {} {{", def.name);
    }
    if std == AbiStandard::C11
        && let Some(a) = def.attr.min_align
    {
        let _ = writeln!(out, "    _Alignas({a}) {} tag;", def.tag_repr.c_name());
    } else {
        let _ = writeln!(out, "    {} tag;", def.tag_repr.c_name());
    }
    for (idx, g) in layout.padding_gaps.iter().enumerate() {
        let _ = writeln!(out, "    uint8_t _pad{idx}[{}];", g.size);
    }
    if layout.payload_offset.is_some() {
        let _ = writeln!(out, "    union {{");
        for v in &def.variants {
            if let Some(pid) = v.payload {
                let decl = emit_c_declarator(arena, pid, &v.name, std);
                let _ = writeln!(out, "        {decl};");
            }
        }
        let _ = writeln!(out, "    }} payload;");
    }
    if layout.trailing_padding > 0 {
        let _ = writeln!(out, "    uint8_t _pad_tail[{}];", layout.trailing_padding);
    }
    let _ = writeln!(out, "}};");
    if def.attr.pack.is_some() {
        let _ = writeln!(out, "#pragma pack(pop)");
    }
}

const fn align_keyword(std: AbiStandard) -> &'static str {
    match std {
        AbiStandard::C11 => "_Alignas",
        AbiStandard::Cpp11 => "alignas",
    }
}

/// Formats an abstract C11/C++11 type name (no identifier), suitable for
/// `sizeof(...)`, `alignof(...)`, `offsetof(...)`, and parameter lists.
#[must_use]
pub fn c_type_reference(arena: &CTypeArena, root: CTypeId, std: AbiStandard) -> String {
    emit_c_declarator(arena, root, "", std)
}

#[derive(Clone, Copy)]
enum DeclLayer {
    Ptr { is_const: bool },
    Arr { len: u64 },
    FnPtr { param_count: usize, variadic: bool },
}

enum DeclTask {
    Expand {
        tid: CTypeId,
        ident: String,
    },
    Assemble {
        layers: Vec<DeclLayer>,
        base: String,
        ident: String,
        total_params: usize,
    },
}

/// Strictly iterative inside-out C11/C++11 declarator formatter supporting
/// arrays (`uint8_t bytes[4096]`), pointer-to-array (`uint8_t (*p)[4]`),
/// array-of-pointers (`int32_t * arr[4]`), and typed function pointers
/// (`double (*cb)(int32_t, const uint8_t *)`).
#[must_use]
pub fn emit_c_declarator(
    arena: &CTypeArena,
    root: CTypeId,
    ident: &str,
    std: AbiStandard,
) -> String {
    let mut stack = vec![DeclTask::Expand {
        tid: root,
        ident: ident.to_owned(),
    }];
    let mut results: Vec<String> = Vec::new();
    let mut expand_budget = 4_096usize;

    while let Some(task) = stack.pop() {
        match task {
            DeclTask::Expand { tid, ident } => {
                if expand_budget == 0 {
                    results.push(format_leaf_with_ident("void", &ident));
                    continue;
                }
                expand_budget -= 1;
                let (layers, base, param_tids) = unwrap_declarator_chain(arena, tid, std);
                let total_params = param_tids.len();
                stack.push(DeclTask::Assemble {
                    layers,
                    base,
                    ident,
                    total_params,
                });
                for pt in param_tids.into_iter().rev() {
                    stack.push(DeclTask::Expand {
                        tid: pt,
                        ident: String::new(),
                    });
                }
            }
            DeclTask::Assemble {
                layers,
                base,
                ident,
                total_params,
            } => {
                let start = results.len().saturating_sub(total_params);
                let params: Vec<String> = results.drain(start..).collect();
                results.push(assemble_declarator(&layers, &base, &ident, &params));
            }
        }
    }
    if let Some(res) = results.pop() {
        res
    } else {
        "void".to_owned()
    }
}

fn unwrap_declarator_chain(
    arena: &CTypeArena,
    root: CTypeId,
    std: AbiStandard,
) -> (Vec<DeclLayer>, String, Vec<CTypeId>) {
    let mut layers = Vec::new();
    let mut param_tids = Vec::new();
    let mut seen: FastHashSet<CTypeId> = FastHashSet::default();
    let mut cur = root;
    let base = loop {
        if !seen.insert(cur) {
            break "void".to_owned();
        }
        let Some(ty) = arena.get(cur) else {
            break "void".to_owned();
        };
        match ty {
            CType::Pointer {
                pointee, is_const, ..
            } => {
                layers.push(DeclLayer::Ptr {
                    is_const: *is_const,
                });
                cur = *pointee;
            }
            CType::Array { elem, len } => {
                layers.push(DeclLayer::Arr { len: *len });
                cur = *elem;
            }
            CType::FnPtr(sig) => {
                layers.push(DeclLayer::FnPtr {
                    param_count: sig.params.len(),
                    variadic: sig.variadic,
                });
                param_tids.extend(sig.params.iter().copied());
                cur = sig.ret;
            }
            CType::Prim(p) => {
                if matches!((p, std), (CPrim::Bool, AbiStandard::Cpp11)) {
                    break "bool".to_owned();
                }
                break p.c_name().to_owned();
            }
            CType::Enum(e) => break format_tag_name("enum", &e.name, std),
            CType::Struct(s) => break format_tag_name("struct", &s.name, std),
            CType::Union(u) => break format_tag_name("union", &u.name, std),
            CType::TaggedUnion(t) => break format_tag_name("struct", &t.name, std),
            CType::Opaque { name } => break format_tag_name("struct", name, std),
        }
    };
    (layers, base, param_tids)
}

fn assemble_declarator(layers: &[DeclLayer], base: &str, ident: &str, params: &[String]) -> String {
    let mut decl = ident.to_owned();
    let mut base_const = false;
    let mut prev_ptr = false;
    let mut param_cursor = 0usize;

    for (idx, &layer) in layers.iter().enumerate() {
        let next = layers.get(idx + 1).copied();
        match layer {
            DeclLayer::Ptr { is_const } => {
                let qualifies_base = next.is_none() || matches!(next, Some(DeclLayer::Arr { .. }));
                let const_prefix = if is_const && !qualifies_base {
                    "const "
                } else {
                    ""
                };
                if is_const && qualifies_base {
                    base_const = true;
                }
                let tight = matches!(next, Some(DeclLayer::Arr { .. } | DeclLayer::FnPtr { .. }));
                if decl.is_empty() {
                    decl = format!("{const_prefix}*");
                } else if tight || decl.starts_with('*') {
                    decl = format!("{const_prefix}*{decl}");
                } else {
                    decl = format!("{const_prefix}* {decl}");
                }
                prev_ptr = true;
            }
            DeclLayer::Arr { len } => {
                if prev_ptr {
                    decl = format!("({decl})[{len}]");
                } else {
                    decl = format!("{decl}[{len}]");
                }
                prev_ptr = false;
            }
            DeclLayer::FnPtr {
                param_count,
                variadic,
            } => {
                let end = (param_cursor + param_count).min(params.len());
                let slice = &params[param_cursor..end];
                param_cursor = end;
                let params_str = format_fn_params(slice, variadic);
                decl = format!("(*{decl})({params_str})");
                prev_ptr = false;
            }
        }
    }

    let full_base = if base_const {
        format!("const {base}")
    } else {
        base.to_owned()
    };
    format_leaf_with_ident(&full_base, &decl)
}

fn format_fn_params(params: &[String], variadic: bool) -> String {
    if params.is_empty() && !variadic {
        return "void".to_owned();
    }
    let mut s = params.join(", ");
    if variadic {
        if !s.is_empty() {
            s.push_str(", ");
        }
        s.push_str("...");
    }
    s
}

fn format_leaf_with_ident(base: &str, decl: &str) -> String {
    if decl.is_empty() {
        base.to_owned()
    } else {
        format!("{base} {decl}")
    }
}

fn format_tag_name(kind: &str, name: &str, std: AbiStandard) -> String {
    match std {
        AbiStandard::C11 => format!("{kind} {name}"),
        AbiStandard::Cpp11 => name.to_owned(),
    }
}
