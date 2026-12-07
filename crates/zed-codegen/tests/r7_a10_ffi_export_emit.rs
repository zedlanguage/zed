//! Regression tests for generated C wrappers (`emit_c_wrappers`), C11/C++23
//! keyword & reserved identifier rejection, nested struct boundary checks,
//! `_opts`/`_result` & DLPack `_Static_assert`s, `#ifndef DLPACK_MAJOR_VERSION`
//! include guards, and JSON field-offset dumps.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;

use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CFieldDef, CPrim, CTaggedVariant, CTypeArena, LayoutAttr,
};
use zed_codegen::ffi_export::{
    BoundaryCheckKind, ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam,
    ExportParamContract, ExportReturnMode, emit_abi_dump_json, emit_c_header, emit_c_wrappers,
    is_valid_c_ident, plan_c_exports,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_dlpack_str_map_spec() -> (CTypeArena, ExportModuleSpec) {
    let mut arena = CTypeArena::new();
    let t_u8 = arena.prim(CPrim::U8);
    let t_i32 = arena.prim(CPrim::I32);
    let t_f64 = arena.prim(CPrim::F64);
    let t_void = arena.prim(CPrim::Void);
    let t_usize = arena.prim(CPrim::SizeT);
    let t_const_u8 = arena.ptr(t_u8, true, true);
    let t_str = arena.c_struct(
        "zexp_str",
        vec![
            CFieldDef::new("len", t_usize),
            CFieldDef::new("ptr", t_const_u8),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_str_ptr = arena.ptr(t_str, true, true);
    let t_f64_ptr = arena.ptr(t_f64, true, true);
    let t_str_map = arena.c_struct(
        "StrMap",
        vec![
            CFieldDef::new("len", t_usize),
            CFieldDef::new("keys", t_str_ptr),
            CFieldDef::new("values", t_f64_ptr),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_dl = arena.opaque("DLManagedTensorVersioned");
    let t_dl_ptr = arena.ptr(t_dl, true, true);
    let spec = ExportModuleSpec {
        prefix: "zexp".into(),
        version: "1.0.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: vec![t_str_map],
        functions: vec![
            ExportFnSpec {
                c_symbol: "zexp_eval".into(),
                zed_name: "eval".into(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam::plain("m", t_str_map).with_contract(ExportParamContract::LentMap),
                    ExportParam::plain("t", t_dl_ptr).with_contract(
                        ExportParamContract::HeldTensorInput {
                            require_read_only: true,
                            aligned: 16,
                            held_by: None,
                        },
                    ),
                    ExportParam::plain("opt_s", t_const_u8)
                        .with_contract(ExportParamContract::LentUtf8String)
                        .with_default(),
                ],
                ret_c_ty: t_i32,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
            ExportFnSpec {
                c_symbol: "zexp_dag".into(),
                zed_name: "dag".into(),
                kind: ExportKind::C,
                params: Vec::new(),
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::ContiguousDagArena,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
        ],
    };
    (arena, spec)
}

#[test]
fn c11_cpp23_keywords_and_reserved_underscore_identifiers_rejected() {
    for kw in [
        "delete",
        "throw",
        "and",
        "or",
        "not",
        "xor",
        "bitand",
        "bitor",
        "compl",
        "and_eq",
        "or_eq",
        "xor_eq",
        "not_eq",
        "char8_t",
        "co_await",
        "concept",
        "consteval",
        "_Foo",
        "__x",
        "_Static_assert",
    ] {
        assert!(!is_valid_c_ident(kw), "expected `{kw}` to be rejected");
    }
    assert!(is_valid_c_ident("valid_name_1"));
    assert!(is_valid_c_ident("_lower_ok"));
}

fn build_nested_req_spec() -> (CTypeArena, ExportModuleSpec) {
    let mut arena = CTypeArena::new();
    let (t_u8, t_i32, t_usize) = (
        arena.prim(CPrim::U8),
        arena.prim(CPrim::I32),
        arena.prim(CPrim::SizeT),
    );
    let (t_u8_ptr, t_i32_ptr) = (arena.ptr(t_u8, true, true), arena.ptr(t_i32, true, true));
    let t_str = arena.c_struct(
        "zmod_str",
        vec![
            CFieldDef::new("len", t_usize),
            CFieldDef::new("ptr", t_u8_ptr),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_slice = arena.c_struct(
        "IntSlice",
        vec![
            CFieldDef::new("len", t_usize),
            CFieldDef::new("items", t_i32_ptr),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_choice = arena.tagged_union(
        "Choice",
        CPrim::U32,
        vec![
            CTaggedVariant {
                name: "none".into(),
                tag: 0,
                payload: None,
            },
            CTaggedVariant {
                name: "val".into(),
                tag: 1,
                payload: Some(t_i32),
            },
        ],
        LayoutAttr::DEFAULT,
    );
    let t_req = arena.c_struct(
        "Req",
        vec![
            CFieldDef::new("s", t_str),
            CFieldDef::new("nums", t_slice),
            CFieldDef::new("choice", t_choice),
        ],
        LayoutAttr::DEFAULT,
    );
    let spec = ExportModuleSpec {
        prefix: "zmod".into(),
        version: "1.0.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: vec![t_req],
        functions: vec![ExportFnSpec {
            c_symbol: "zmod_handle".into(),
            zed_name: "handle".into(),
            kind: ExportKind::C,
            params: vec![ExportParam::plain("req", t_req)],
            ret_c_ty: t_i32,
            ret_mode: ExportReturnMode::DirectValue,
            monomorph_args: Vec::new(),
            failure_atoms: Vec::new(),
        }],
    };
    (arena, spec)
}

#[test]
fn nested_struct_boundary_checks_cover_str_slice_and_tagged_union() -> TestRes {
    let (arena, spec) = build_nested_req_spec();
    let (cache, manifest) = plan_c_exports(&arena, &spec)?;
    let cs = &manifest.functions[0].boundary_checks;
    let has = |f: &str, pred: fn(&BoundaryCheckKind) -> bool| {
        cs.iter().any(|c| c.field_path == [f] && pred(&c.kind))
    };
    assert!(has("s", |k| *k == BoundaryCheckKind::Utf8AndTrailingNul));
    assert!(has("nums", |k| *k == BoundaryCheckKind::NonNullIfNonEmpty));
    assert!(has("choice", |k| matches!(
        k,
        BoundaryCheckKind::ValidUnionTag { .. }
    )));
    let c_src = emit_c_wrappers(&arena, &cache, &manifest)?;
    assert_eq!(c_src.matches("fegetenv(").count(), 1);
    assert!(c_src.contains("req.s.ptr") && c_src.contains("req.nums.items"));
    Ok(())
}

#[test]
fn emit_wrappers_static_asserts_and_json_offsets() -> TestRes {
    let (arena, spec) = build_dlpack_str_map_spec();
    let (cache, manifest) = plan_c_exports(&arena, &spec)?;
    let hdr = emit_c_header(&arena, &cache, &manifest)?;
    let c_src = emit_c_wrappers(&arena, &cache, &manifest)?;
    let json = emit_abi_dump_json(&arena, &cache, &manifest)?;

    assert!(hdr.contains("_Static_assert(sizeof(struct zexp_eval_result) =="));
    assert!(hdr.contains("_Static_assert(sizeof(struct zexp_eval_opts) =="));
    assert!(hdr.contains("_Static_assert(sizeof(DLTensor) == 48"));
    assert!(hdr.contains("_Static_assert(sizeof(DLManagedTensorVersioned) == 80"));
    assert!(hdr.contains("#ifndef DLPACK_MAJOR_VERSION"));
    assert!(json.contains("\"fields\": [{\"name\": \"len\", \"offset\": 0"));
    assert_eq!(c_src.matches("fegetenv(").count(), 2);
    assert_eq!(c_src.matches("zexp_str_cmp(").count(), 2);
    assert!(c_src.contains("void zexp_dag_result_free("));
    Ok(())
}

#[test]
fn dlpack_header_include_guard_compiles_cleanly_after_dlpack_h() -> TestRes {
    let (arena, spec) = build_dlpack_str_map_spec();
    let (cache, manifest) = plan_c_exports(&arena, &spec)?;
    let hdr = emit_c_header(&arena, &cache, &manifest)?;
    let tmp = std::env::temp_dir().join(format!("zed_dlpack_guard_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;
    fs::write(
        tmp.join("dlpack.h"),
        "#pragma once\n#include <stdint.h>\n#define DLPACK_MAJOR_VERSION 1\n\
         #define DLPACK_MINOR_VERSION 0\n\
         typedef struct { uint32_t major; uint32_t minor; } DLPackVersion;\n\
         typedef struct { int32_t device_type; int32_t device_id; } DLDevice;\n\
         typedef struct { uint8_t code; uint8_t bits; uint16_t lanes; } DLDataType;\n\
         typedef struct { void *data; DLDevice device; int32_t ndim; DLDataType dtype; int64_t *shape; int64_t *strides; uint64_t byte_offset; } DLTensor;\n\
         typedef struct DLManagedTensorVersioned { DLPackVersion version; void *manager_ctx; void (*deleter)(struct DLManagedTensorVersioned *); uint64_t flags; DLTensor dl_tensor; } DLManagedTensorVersioned;\n",
    )?;
    fs::write(tmp.join("zexp.h"), &hdr)?;
    let probe = tmp.join("probe.c");
    fs::write(&probe, "#include \"dlpack.h\"\n#include \"zexp.h\"\n")?;
    let out = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsyntax-only",
            probe.to_str().ok_or("utf8")?,
        ])
        .output()?;
    let _ = fs::remove_dir_all(&tmp);
    assert!(
        out.status.success(),
        "clang dlpack+header syntax check failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}
