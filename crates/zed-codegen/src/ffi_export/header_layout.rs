//! Target-exact `_Static_assert` emitters for DLPack v1.0 descriptors,
//! synthesized `_opts`/`_result` wrapper structs, and JSON field-offset dumps
//! (`design/05-06 §9.1(3)`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use crate::c_abi::{
    AbiStandard, CAbiTarget, CFieldDef, CPrim, CType, CTypeArena, LayoutAttr, LayoutCache,
    TypeLayout, align_up_checked, solve_all_layouts,
};

use super::plan::{ExportManifest, ExportedFnPlan};
use super::spec::{ExportReturnMode, FfiExportError};

/// Emits target-exact `_Static_assert` / `static_assert` size checks for
/// `DLTensor` and `DLManagedTensorVersioned` matching `target`.
pub(super) fn emit_dlpack_sizeof_asserts(
    out: &mut String,
    target: CAbiTarget,
    std: AbiStandard,
) -> Result<(), FfiExportError> {
    let mut dl = CTypeArena::new();
    let t_u8 = dl.prim(CPrim::U8);
    let t_u16 = dl.prim(CPrim::U16);
    let t_i32 = dl.prim(CPrim::I32);
    let t_u32 = dl.prim(CPrim::U32);
    let t_i64 = dl.prim(CPrim::I64);
    let t_u64 = dl.prim(CPrim::U64);
    let t_void = dl.prim(CPrim::Void);
    let t_void_ptr = dl.ptr(t_void, false, true);
    let t_i64_ptr = dl.ptr(t_i64, false, true);

    let t_ver = dl.c_struct(
        "DLPackVersion",
        vec![
            CFieldDef::new("major", t_u32),
            CFieldDef::new("minor", t_u32),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_dev = dl.c_struct(
        "DLDevice",
        vec![
            CFieldDef::new("device_type", t_i32),
            CFieldDef::new("device_id", t_i32),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_dtype = dl.c_struct(
        "DLDataType",
        vec![
            CFieldDef::new("code", t_u8),
            CFieldDef::new("bits", t_u8),
            CFieldDef::new("lanes", t_u16),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_tensor = dl.c_struct(
        "DLTensor",
        vec![
            CFieldDef::new("data", t_void_ptr),
            CFieldDef::new("device", t_dev),
            CFieldDef::new("ndim", t_i32),
            CFieldDef::new("dtype", t_dtype),
            CFieldDef::new("shape", t_i64_ptr),
            CFieldDef::new("strides", t_i64_ptr),
            CFieldDef::new("byte_offset", t_u64),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_managed = dl.c_struct(
        "DLManagedTensorVersioned",
        vec![
            CFieldDef::new("version", t_ver),
            CFieldDef::new("manager_ctx", t_void_ptr),
            CFieldDef::new("deleter", t_void_ptr),
            CFieldDef::new("flags", t_u64),
            CFieldDef::new("dl_tensor", t_tensor),
        ],
        LayoutAttr::DEFAULT,
    );
    let cache = solve_all_layouts(&dl, target, std)?;
    let assert_kw = assert_keyword(std);
    let tensor_sz = cache.get(t_tensor).map_or(0, |l| l.size);
    let managed_sz = cache.get(t_managed).map_or(0, |l| l.size);
    let _ = writeln!(
        out,
        "{assert_kw}(sizeof(DLTensor) == {tensor_sz}, \"DLTensor size\");"
    );
    let _ = writeln!(
        out,
        "{assert_kw}(sizeof(DLManagedTensorVersioned) == {managed_sz}, \"DLManagedTensorVersioned size\");"
    );
    Ok(())
}

/// Emits `_Static_assert` / `static_assert` size, alignment, and field-offset
/// checks for a function's synthesized `_opts` (if present) and `_result` structs
/// in `O(params)` time using `cache` directly (zero full-arena cloning).
pub(super) fn emit_wrapper_struct_asserts(
    out: &mut String,
    arena: &CTypeArena,
    cache: &LayoutCache,
    manifest: &ExportManifest,
    plan: &ExportedFnPlan,
) -> Result<(), FfiExportError> {
    let f = &plan.spec;
    let spec = cache.spec();
    let ptr_sz = spec.pointer_size;
    let ptr_al = spec.pointer_align;

    if let Some(opts_name) = &plan.opts_struct_name {
        let mut fields: Vec<(String, u64, u64)> = Vec::new();
        for p in &f.params {
            if p.has_default {
                let lay = cache
                    .get(p.c_ty)
                    .ok_or(crate::c_abi::CLayoutError::UnknownTypeId(p.c_ty))?;
                fields.push((format!("has_{}", p.name), 1, 1));
                fields.push((p.name.clone(), lay.size, lay.align));
            }
        }
        emit_plain_struct_asserts(out, opts_name, &fields, manifest.standard)?;
    }

    let mut res_fields: Vec<(String, u64, u64)> = vec![
        ("tag".to_owned(), 4, 4),
        ("invalid_param_index".to_owned(), 4, 4),
    ];
    match &f.ret_mode {
        ExportReturnMode::DirectValue => {
            if !matches!(arena.get(f.ret_c_ty), Some(CType::Prim(CPrim::Void))) {
                let lay = cache
                    .get(f.ret_c_ty)
                    .ok_or(crate::c_abi::CLayoutError::UnknownTypeId(f.ret_c_ty))?;
                res_fields.push(("value".to_owned(), lay.size, lay.align));
            }
        }
        ExportReturnMode::ContiguousDagArena => {
            res_fields.push(("arena_root".to_owned(), ptr_sz, ptr_al));
            res_fields.push(("arena_bytes".to_owned(), ptr_sz, ptr_al));
        }
        ExportReturnMode::DlPackReadOnlyTensor { .. } => {
            res_fields.push(("tensor".to_owned(), ptr_sz, ptr_al));
        }
    }
    emit_plain_struct_asserts(
        out,
        &plan.result_struct_name,
        &res_fields,
        manifest.standard,
    )
}

fn emit_plain_struct_asserts(
    out: &mut String,
    struct_name: &str,
    fields: &[(String, u64, u64)],
    std: AbiStandard,
) -> Result<(), FfiExportError> {
    let ovf = || {
        FfiExportError::from(crate::c_abi::CLayoutError::SizeOverflow {
            context: struct_name.to_owned(),
        })
    };
    let mut off = 0u64;
    let mut max_align = 1u64;
    let mut placed: Vec<(&str, u64)> = Vec::with_capacity(fields.len());
    for (name, sz, al) in fields {
        let a = (*al).max(1);
        max_align = max_align.max(a);
        let aligned = align_up_checked(off, a).ok_or_else(ovf)?;
        placed.push((name.as_str(), aligned));
        off = aligned.checked_add(*sz).ok_or_else(ovf)?;
    }
    let total_size = align_up_checked(off, max_align).ok_or_else(ovf)?;
    let kw = assert_keyword(std);
    let align_kw = match std {
        AbiStandard::C11 => "_Alignof",
        AbiStandard::Cpp11 => "alignof",
    };
    let _ = writeln!(
        out,
        "{kw}(sizeof(struct {struct_name}) == {total_size}, \"sizeof(struct {struct_name}) mismatch\");"
    );
    let _ = writeln!(
        out,
        "{kw}({align_kw}(struct {struct_name}) == {max_align}, \"alignof(struct {struct_name}) mismatch\");"
    );
    for (fname, foff) in placed {
        let _ = writeln!(
            out,
            "{kw}(offsetof(struct {struct_name}, {fname}) == {foff}, \
            \"offsetof(struct {struct_name}, {fname}) mismatch\");"
        );
    }
    Ok(())
}

/// Formats the `"fields": [...]` JSON fragment for one exported type layout,
/// reusing `escape_fn` for field names (`design/05-06 §9.1(3)`).
pub(super) fn format_json_fields(
    layout: &TypeLayout,
    escape_fn: impl Fn(&str) -> String,
) -> String {
    let mut buf = String::from("[");
    for (idx, field) in layout.fields.iter().enumerate() {
        if idx > 0 {
            buf.push_str(", ");
        }
        let _ = write!(
            buf,
            "{{\"name\": \"{}\", \"offset\": {}, \"size\": {}}}",
            escape_fn(&field.name),
            field.offset,
            field.size
        );
    }
    buf.push(']');
    buf
}

const fn assert_keyword(std: AbiStandard) -> &'static str {
    match std {
        AbiStandard::C11 => "_Static_assert",
        AbiStandard::Cpp11 => "static_assert",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_struct_asserts_rejects_size_overflow() {
        let mut out = String::new();
        let fields = vec![("a".to_owned(), u64::MAX, 1), ("b".to_owned(), 8, 8)];
        assert!(emit_plain_struct_asserts(&mut out, "Ovf", &fields, AbiStandard::C11).is_err());
    }
}
