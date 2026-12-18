//! Self-contained ISO C11/C++11 `<prefix>.h` header generator and canonical
//! `zedc abi dump --json` schema emitter (`design/05-06 §§9.1–9.5`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_rt::ffi_arena::{
    ARENA_HEADER_BYTES, ARENA_NODE_BYTES, DLPACK_FLAG_BITMASK_IS_COPIED,
    DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED, DLPACK_FLAG_BITMASK_READ_ONLY,
    DLPACK_MAJOR_VERSION, DLPACK_MINOR_VERSION,
};

use crate::c_abi::{
    AbiStandard, CPrim, CType, CTypeArena, LayoutCache, emit_abi_hash_define, emit_c_declarator,
    emit_c_type_decl, emit_static_asserts,
};

use super::header_layout::{
    emit_dlpack_sizeof_asserts, emit_wrapper_struct_asserts, format_json_fields,
};
use super::plan::{ExportManifest, ExportedFnPlan};
use super::spec::{ExportReturnMode, FfiExportError};

/// Emits a complete, self-contained ISO C11/C++11 header (`<prefix>.h`) for
/// `manifest` reusing [`crate::c_abi::emit_c_type_decl`] and
/// [`crate::c_abi::emit_static_asserts`] (`design/05-06 §§9.1–9.5`).
pub fn emit_c_header(
    arena: &CTypeArena,
    cache: &LayoutCache,
    manifest: &ExportManifest,
) -> Result<String, FfiExportError> {
    let pfx = &manifest.prefix;
    let upper = pfx.to_ascii_uppercase();
    let mut out = String::with_capacity(4096);

    emit_header_prologue(&mut out, pfx, &upper, manifest);
    emit_canonical_helpers(&mut out, pfx, &upper, manifest);
    if manifest.uses_dlpack {
        emit_dlpack_v1_decls(&mut out, manifest.target, manifest.standard)?;
    }
    emit_exported_types(&mut out, arena, cache, manifest)?;
    for f in &manifest.functions {
        emit_exported_fn(&mut out, arena, cache, manifest, f)?;
    }
    let _ = writeln!(out, "#ifdef __cplusplus");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "#endif /* {upper}_H */");
    Ok(out)
}

fn emit_header_prologue(out: &mut String, pfx: &str, upper: &str, manifest: &ExportManifest) {
    let _ = writeln!(out, "#ifndef {upper}_H");
    let _ = writeln!(out, "#define {upper}_H");
    let _ = writeln!(
        out,
        "#if !defined(__cplusplus) && (!defined(__STDC_VERSION__) || __STDC_VERSION__ < 201112L)"
    );
    let _ = writeln!(out, "#error \"Zed C ABI header requires ISO C11 or C++11\"");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "#include <stddef.h>");
    let _ = writeln!(out, "#include <stdint.h>");
    let _ = writeln!(out, "#include <stdbool.h>");
    let _ = writeln!(out);
    let _ = writeln!(out, "#ifdef __cplusplus");
    let _ = writeln!(out, "extern \"C\" {{");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out);
    let _ = writeln!(out, "#define {upper}_VERSION \"{}\"", manifest.version);
    out.push_str(&emit_abi_hash_define(upper, manifest.abi_hash));
    match manifest.standard {
        AbiStandard::C11 => {
            let _ = writeln!(
                out,
                "#define {upper}_LAYOUT(T, sz, al) _Static_assert(\
                sizeof(T) == (sz) && _Alignof(T) == (al), \"layout mismatch\")"
            );
            let _ = writeln!(
                out,
                "#define {upper}_FIELD(T, f, off) _Static_assert(\
                offsetof(T, f) == (off), \"field offset mismatch\")"
            );
        }
        AbiStandard::Cpp11 => {
            let _ = writeln!(
                out,
                "#define {upper}_LAYOUT(T, sz, al) static_assert(\
                sizeof(T) == (sz) && alignof(T) == (al), \"layout mismatch\")"
            );
            let _ = writeln!(
                out,
                "#define {upper}_FIELD(T, f, off) static_assert(\
                offsetof(T, f) == (off), \"field offset mismatch\")"
            );
        }
    }
    let _ = writeln!(out, "const char *{pfx}_abi_hash(void);");
    let _ = writeln!(out);
}

fn emit_canonical_helpers(out: &mut String, pfx: &str, upper: &str, manifest: &ExportManifest) {
    let _ = writeln!(out, "struct {pfx}_str {{");
    let _ = writeln!(out, "    size_t len;");
    let _ = writeln!(out, "    const char *ptr;");
    let _ = writeln!(out, "}};");
    let _ = writeln!(out, "struct {pfx}_str {pfx}_str_of(const char *cstr);");
    let _ = writeln!(
        out,
        "int {pfx}_str_cmp(struct {pfx}_str a, struct {pfx}_str b);"
    );
    let _ = writeln!(out, "void {pfx}_free(void *root);");
    if manifest.uses_arena {
        let _ = writeln!(out);
        let _ = writeln!(out, "struct {pfx}_arena_header {{");
        let _ = writeln!(out, "    uint8_t magic[8];");
        let _ = writeln!(out, "    uint32_t version;");
        let _ = writeln!(out, "    uint32_t flags;");
        let _ = writeln!(out, "    uint32_t node_count;");
        let _ = writeln!(out, "    uint32_t root_id;");
        let _ = writeln!(out, "    uint64_t payload_offset;");
        let _ = writeln!(out, "    uint8_t content_hash[32];");
        let _ = writeln!(out, "}};");
        let _ = writeln!(
            out,
            "{upper}_LAYOUT(struct {pfx}_arena_header, {ARENA_HEADER_BYTES}, 8);"
        );
        let _ = writeln!(out, "struct {pfx}_arena_node {{");
        let _ = writeln!(out, "    uint8_t kind;");
        let _ = writeln!(out, "    uint8_t flags;");
        let _ = writeln!(out, "    uint16_t aux;");
        let _ = writeln!(out, "    uint32_t meta;");
        let _ = writeln!(out, "    uint64_t data_a;");
        let _ = writeln!(out, "    uint64_t data_b;");
        let _ = writeln!(out, "}};");
        let _ = writeln!(
            out,
            "{upper}_LAYOUT(struct {pfx}_arena_node, {ARENA_NODE_BYTES}, 8);"
        );
    }
    let _ = writeln!(out);
}

fn emit_dlpack_v1_decls(
    out: &mut String,
    target: crate::c_abi::CAbiTarget,
    std: AbiStandard,
) -> Result<(), FfiExportError> {
    let assert_kw = match std {
        AbiStandard::C11 => "_Static_assert",
        AbiStandard::Cpp11 => "static_assert",
    };
    let _ = writeln!(out, "#ifndef DLPACK_MAJOR_VERSION");
    let _ = writeln!(out, "#define DLPACK_MAJOR_VERSION {DLPACK_MAJOR_VERSION}");
    let _ = writeln!(out, "#define DLPACK_MINOR_VERSION {DLPACK_MINOR_VERSION}");
    let _ = writeln!(
        out,
        "#define DLPACK_FLAG_BITMASK_READ_ONLY ({DLPACK_FLAG_BITMASK_READ_ONLY}ULL)"
    );
    let _ = writeln!(
        out,
        "#define DLPACK_FLAG_BITMASK_IS_COPIED ({DLPACK_FLAG_BITMASK_IS_COPIED}ULL)"
    );
    let _ = writeln!(
        out,
        "#define DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED ({DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED}ULL)"
    );
    let _ = writeln!(
        out,
        "typedef struct {{ uint32_t major; uint32_t minor; }} DLPackVersion;"
    );
    let _ = writeln!(
        out,
        "typedef struct {{ int32_t device_type; int32_t device_id; }} DLDevice;"
    );
    let _ = writeln!(
        out,
        "typedef struct {{ uint8_t code; uint8_t bits; uint16_t lanes; }} DLDataType;"
    );
    let _ = writeln!(out, "typedef struct {{");
    let _ = writeln!(out, "    void *data;");
    let _ = writeln!(out, "    DLDevice device;");
    let _ = writeln!(out, "    int32_t ndim;");
    let _ = writeln!(out, "    DLDataType dtype;");
    let _ = writeln!(out, "    int64_t *shape;");
    let _ = writeln!(out, "    int64_t *strides;");
    let _ = writeln!(out, "    uint64_t byte_offset;");
    let _ = writeln!(out, "}} DLTensor;");
    let _ = writeln!(out, "typedef struct DLManagedTensorVersioned {{");
    let _ = writeln!(out, "    DLPackVersion version;");
    let _ = writeln!(out, "    void *manager_ctx;");
    let _ = writeln!(
        out,
        "    void (*deleter)(struct DLManagedTensorVersioned *self);"
    );
    let _ = writeln!(out, "    uint64_t flags;");
    let _ = writeln!(out, "    DLTensor dl_tensor;");
    let _ = writeln!(out, "}} DLManagedTensorVersioned;");
    let _ = writeln!(out, "#endif /* DLPACK_MAJOR_VERSION */");
    let _ = writeln!(
        out,
        "{assert_kw}(sizeof(DLPackVersion) == 8, \"DLPackVersion size\");"
    );
    let _ = writeln!(
        out,
        "{assert_kw}(sizeof(DLDevice) == 8, \"DLDevice size\");"
    );
    let _ = writeln!(
        out,
        "{assert_kw}(sizeof(DLDataType) == 4, \"DLDataType size\");"
    );
    emit_dlpack_sizeof_asserts(out, target, std)?;
    let _ = writeln!(out);
    Ok(())
}

fn emit_exported_types(
    out: &mut String,
    arena: &CTypeArena,
    cache: &LayoutCache,
    manifest: &ExportManifest,
) -> Result<(), FfiExportError> {
    let mut emitted_fwd = false;
    for opaque in &manifest.type_plan.opaque_names {
        let _ = writeln!(out, "struct {opaque};");
        emitted_fwd = true;
    }
    for entry in &manifest.type_plan.ordered_types {
        match arena.get(entry.tid) {
            Some(CType::Struct(_) | CType::TaggedUnion(_)) => {
                let _ = writeln!(
                    out,
                    "typedef struct {} {};",
                    entry.canonical_name, entry.canonical_name
                );
                emitted_fwd = true;
            }
            Some(CType::Union(_)) => {
                let _ = writeln!(
                    out,
                    "typedef union {} {};",
                    entry.canonical_name, entry.canonical_name
                );
                emitted_fwd = true;
            }
            _ => {}
        }
    }
    if emitted_fwd {
        let _ = writeln!(out);
    }
    let str_tag = format!("{}_str", manifest.prefix);
    for entry in &manifest.type_plan.ordered_types {
        if entry.canonical_name != str_tag {
            let decl = emit_c_type_decl(arena, cache, entry.tid)?;
            out.push_str(&decl);
        }
        let asserts = emit_static_asserts(arena, cache, entry.tid)?;
        out.push_str(&asserts);
        let _ = writeln!(out);
    }
    Ok(())
}

fn emit_exported_fn(
    out: &mut String,
    arena: &CTypeArena,
    cache: &LayoutCache,
    manifest: &ExportManifest,
    plan: &ExportedFnPlan,
) -> Result<(), FfiExportError> {
    emit_fn_opts_and_result(out, arena, manifest, plan);
    emit_wrapper_struct_asserts(out, arena, cache, manifest, plan)?;
    emit_fn_prototype(out, arena, manifest, plan);
    Ok(())
}

fn emit_fn_opts_and_result(
    out: &mut String,
    arena: &CTypeArena,
    manifest: &ExportManifest,
    plan: &ExportedFnPlan,
) {
    let f = &plan.spec;
    let sym = &f.c_symbol;
    if let Some(opts_name) = &plan.opts_struct_name {
        let _ = writeln!(out, "struct {opts_name} {{");
        for p in &f.params {
            if p.has_default {
                let _ = writeln!(out, "    bool has_{};", p.name);
                let decl = emit_c_declarator(arena, p.c_ty, &p.name, manifest.standard);
                let _ = writeln!(out, "    {decl};");
            }
        }
        let _ = writeln!(out, "}};");
    }

    let _ = writeln!(out, "enum {sym}_result_tag {{");
    let _ = writeln!(out, "    {sym}_result_ok = 0,");
    let _ = writeln!(out, "    {sym}_result_invalidArgument = 1,");
    for (idx, atom) in f.failure_atoms.iter().enumerate() {
        let _ = writeln!(out, "    {sym}_result_{atom} = {},", idx + 2);
    }
    let _ = writeln!(out, "}};");

    let _ = writeln!(out, "struct {} {{", plan.result_struct_name);
    let _ = writeln!(out, "    uint32_t tag;");
    let _ = writeln!(out, "    uint32_t invalid_param_index;");
    match &f.ret_mode {
        ExportReturnMode::DirectValue => {
            if !matches!(arena.get(f.ret_c_ty), Some(CType::Prim(CPrim::Void))) {
                let ok_decl = emit_c_declarator(arena, f.ret_c_ty, "value", manifest.standard);
                let _ = writeln!(out, "    {ok_decl};");
            }
        }
        ExportReturnMode::ContiguousDagArena => {
            let _ = writeln!(out, "    void *arena_root;");
            let _ = writeln!(out, "    size_t arena_bytes;");
        }
        ExportReturnMode::DlPackReadOnlyTensor { .. } => {
            let _ = writeln!(out, "    DLManagedTensorVersioned *tensor;");
        }
    }
    let _ = writeln!(out, "}};");
}

fn emit_fn_prototype(
    out: &mut String,
    arena: &CTypeArena,
    manifest: &ExportManifest,
    plan: &ExportedFnPlan,
) {
    let f = &plan.spec;
    let sym = &f.c_symbol;
    let mut param_list = String::new();
    let mut first = true;
    for p in &f.params {
        if p.has_default {
            continue;
        }
        if !first {
            param_list.push_str(", ");
        }
        first = false;
        param_list.push_str(&emit_c_declarator(
            arena,
            p.c_ty,
            &p.name,
            manifest.standard,
        ));
    }
    if let Some(opts_name) = &plan.opts_struct_name {
        if !first {
            param_list.push_str(", ");
        }
        let _ = write!(param_list, "const struct {opts_name} *opts");
    }
    if param_list.is_empty() {
        param_list.push_str("void");
    }
    let _ = writeln!(
        out,
        "struct {} {sym}({param_list});",
        plan.result_struct_name
    );
    if plan.needs_arena_return {
        let _ = writeln!(
            out,
            "void {}_free(struct {} *res);",
            plan.result_struct_name, plan.result_struct_name
        );
    }
    let _ = writeln!(out);
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

/// Emits a deterministic canonical JSON ABI schema matching `zedc abi dump --json`
/// (`design/05-06 §9.1(3)`).
pub fn emit_abi_dump_json(
    arena: &CTypeArena,
    cache: &LayoutCache,
    manifest: &ExportManifest,
) -> Result<String, FfiExportError> {
    let mut out = String::with_capacity(2048);
    let _ = writeln!(out, "{{");
    let _ = writeln!(out, "  \"prefix\": \"{}\",", escape_json(&manifest.prefix));
    let _ = writeln!(
        out,
        "  \"version\": \"{}\",",
        escape_json(&manifest.version)
    );
    let _ = writeln!(out, "  \"target\": \"{:?}\",", manifest.target);
    let _ = writeln!(out, "  \"standard\": \"{:?}\",", manifest.standard);
    let _ = writeln!(out, "  \"abi_hash\": \"{}\",", manifest.abi_hash.to_hex());
    let _ = writeln!(out, "  \"uses_arena\": {},", manifest.uses_arena);
    let _ = writeln!(out, "  \"uses_dlpack\": {},", manifest.uses_dlpack);
    let _ = writeln!(out, "  \"types\": [");
    for (ti, t) in manifest.type_plan.ordered_types.iter().enumerate() {
        let comma = if ti + 1 == manifest.type_plan.ordered_types.len() {
            ""
        } else {
            ","
        };
        let layout = cache
            .get(t.tid)
            .ok_or(crate::c_abi::CLayoutError::UnknownTypeId(t.tid))?;
        let fields_json = format_json_fields(layout, escape_json);
        let _ = writeln!(
            out,
            "    {{\"name\": \"{}\", \"size\": {}, \"align\": {}, \
            \"padding_gaps\": {}, \"fields\": {}, \"digest\": \"{}\"}}{comma}",
            escape_json(&t.canonical_name),
            t.size,
            t.align,
            layout.padding_gaps.len(),
            fields_json,
            t.abi_digest.to_hex()
        );
    }
    let _ = writeln!(out, "  ],");
    let _ = writeln!(out, "  \"functions\": [");
    for (fi, f) in manifest.functions.iter().enumerate() {
        let comma = if fi + 1 == manifest.functions.len() {
            ""
        } else {
            ","
        };
        let ret_ty = emit_c_declarator(arena, f.spec.ret_c_ty, "", manifest.standard);
        let _ = writeln!(
            out,
            "    {{\"c_symbol\": \"{}\", \"zed_name\": \"{}\", \"ret_c\": \"{}\", \
            \"fp_isolation\": \"{}\", \"boundary_checks\": {}, \"needs_arena\": {}, \
            \"needs_dlpack\": {}, \"call_digest\": \"{}\"}}{comma}",
            escape_json(&f.spec.c_symbol),
            escape_json(&f.spec.zed_name),
            escape_json(&ret_ty),
            f.fp_isolation.as_str(),
            f.boundary_checks.len(),
            f.needs_arena_return,
            f.needs_dlpack,
            f.call_digest.to_hex()
        );
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::escape_json;

    #[test]
    fn escape_json_handles_all_special_and_control_chars() {
        assert_eq!(
            escape_json("a\"b\\c\nd\re\tf\x01"),
            "a\\\"b\\\\c\\nd\\re\\tf\\u0001"
        );
    }
}
