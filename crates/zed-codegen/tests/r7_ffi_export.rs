//! Comprehensive `@export("c")` and `@export("dlpack")` planning, C11/C++11
//! header emission, JSON ABI dump, BLAKE3 digest sensitivity, and fail-closed
//! validation tests (`R7-03a/dag-export`).

#![forbid(unsafe_code)]

use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CEnumVariant, CFieldDef, CPrim, CTaggedVariant, CTypeArena, CTypeId,
    LayoutAttr, ReturnPassing,
};
use zed_codegen::ffi_export::{
    BoundaryCheckKind, ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam,
    ExportParamContract, ExportReturnMode, FfiExportError, FpIsolationPlan, MAX_DLPACK_RANK,
    emit_abi_dump_json, emit_c_header, is_valid_c_ident, plan_c_exports,
};
use zed_rt::ffi_arena::{DLDataType, DLDataTypeCode, DLDevice, DLDeviceType};

fn build_rich_module(
    target: CAbiTarget,
    standard: AbiStandard,
) -> (CTypeArena, ExportModuleSpec, CTypeId, CTypeId) {
    let mut arena = CTypeArena::new();
    let t_void = arena.prim(CPrim::Void);
    let t_u8 = arena.prim(CPrim::U8);
    let t_i32 = arena.prim(CPrim::I32);
    let t_u32 = arena.prim(CPrim::U32);
    let t_f64 = arena.prim(CPrim::F64);
    let t_usize = arena.prim(CPrim::SizeT);

    let t_color = arena.c_enum(
        "Color",
        CPrim::U8,
        vec![
            CEnumVariant {
                name: "Color_Red".into(),
                value: 0,
            },
            CEnumVariant {
                name: "Color_Green".into(),
                value: 1,
            },
        ],
    );
    let t_inner = arena.c_struct(
        "InnerVec",
        vec![
            CFieldDef::new("x", t_f64),
            CFieldDef::new("y", t_f64),
            CFieldDef::new("tag", t_color),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_union = arena.c_union(
        "RawVal",
        vec![CFieldDef::new("i", t_i32), CFieldDef::new("d", t_f64)],
        LayoutAttr::DEFAULT,
    );
    let t_tu = arena.tagged_union(
        "Shape",
        CPrim::U32,
        vec![
            CTaggedVariant {
                name: "none".into(),
                tag: 0,
                payload: None,
            },
            CTaggedVariant {
                name: "vec".into(),
                tag: 1,
                payload: Some(t_inner),
            },
        ],
        LayoutAttr::DEFAULT,
    );
    let t_arr = arena.array(t_u8, 4);
    let t_outer = arena.c_struct(
        "OuterPacket",
        vec![
            CFieldDef::new("inner", t_inner),
            CFieldDef::new("raw", t_union),
            CFieldDef::new("shape", t_tu),
            CFieldDef::new("magic", t_arr),
        ],
        LayoutAttr::DEFAULT,
    );
    let t_opaque = arena.opaque("OpaqueCtx");
    let t_ctx_ptr = arena.ptr(t_opaque, false, false);
    let t_const_u8_ptr = arena.ptr(t_u8, true, true);
    let t_cb = arena.fn_ptr(vec![t_i32, t_f64], t_u32, false);

    let spec = ExportModuleSpec {
        prefix: "mylib".into(),
        version: "1.2.3".into(),
        target,
        standard,
        exported_types: vec![t_outer],
        functions: vec![
            ExportFnSpec {
                c_symbol: "mylib_analyze".into(),
                zed_name: "analyze".into(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam::plain("ctx", t_ctx_ptr),
                    ExportParam::plain("label", t_const_u8_ptr)
                        .with_contract(ExportParamContract::LentUtf8String),
                    ExportParam::plain("items", t_const_u8_ptr)
                        .with_contract(ExportParamContract::LentSlice),
                    ExportParam::plain("keys", t_const_u8_ptr)
                        .with_contract(ExportParamContract::LentSet),
                    ExportParam::plain("table", t_const_u8_ptr)
                        .with_contract(ExportParamContract::LentMap),
                    ExportParam::plain("shape", t_tu).with_contract(
                        ExportParamContract::LentTaggedUnion {
                            valid_tags: vec![0, 1],
                        },
                    ),
                    ExportParam::plain("cb", t_cb),
                    ExportParam::plain("limit", t_usize).with_default(),
                ],
                ret_c_ty: t_outer,
                ret_mode: ExportReturnMode::ContiguousDagArena,
                monomorph_args: vec![("T".into(), "f64".into())],
                failure_atoms: vec!["notFound".into(), "overflow".into()],
            },
            ExportFnSpec {
                c_symbol: "mylib_export_weights".into(),
                zed_name: "export_weights".into(),
                kind: ExportKind::DlPack,
                params: vec![
                    ExportParam::plain("holder", t_ctx_ptr),
                    ExportParam::plain("input_t", t_const_u8_ptr).with_contract(
                        ExportParamContract::HeldTensorInput {
                            require_read_only: true,
                            held_by: Some("holder".into()),
                            aligned: 64,
                        },
                    ),
                ],
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::DlPackReadOnlyTensor {
                    dtype: DLDataType::F32,
                    device: DLDevice::CPU,
                    rank: 2,
                    read_only: true,
                    held_by_param: Some("holder".into()),
                },
                monomorph_args: Vec::new(),
                failure_atoms: vec!["shapeMismatch".into()],
            },
            ExportFnSpec {
                c_symbol: "mylib_ping".into(),
                zed_name: "ping".into(),
                kind: ExportKind::C,
                params: Vec::new(),
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
            ExportFnSpec {
                c_symbol: "mylib_add_i32".into(),
                zed_name: "add_i32".into(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam::plain("a", t_i32),
                    ExportParam::plain("b", t_i32),
                ],
                ret_c_ty: t_i32,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
        ],
    };
    (arena, spec, t_inner, t_outer)
}

#[test]
fn plan_header_and_json_across_all_six_targets_and_both_standards() {
    let all_targets = [
        (CAbiTarget::SysVAmd64, FpIsolationPlan::SaveRestoreMxcsr),
        (CAbiTarget::Aarch64Aapcs64, FpIsolationPlan::SaveRestoreFpcr),
        (CAbiTarget::Win64, FpIsolationPlan::SaveRestoreMxcsr),
        (CAbiTarget::Wasm32, FpIsolationPlan::WasmFixedIeee),
        (CAbiTarget::Rv32Im, FpIsolationPlan::SaveRestoreFcsr),
        (CAbiTarget::CortexM, FpIsolationPlan::SaveRestoreFpscr),
    ];

    for (target, expected_fp) in all_targets {
        for standard in [AbiStandard::C11, AbiStandard::Cpp11] {
            let (arena, spec, t_inner, t_outer) = build_rich_module(target, standard);
            let (cache, manifest) = plan_c_exports(&arena, &spec).expect("plan must succeed");
            assert!(manifest.uses_arena);
            assert!(manifest.uses_dlpack);
            assert_eq!(manifest.functions.len(), 4);
            // P0-3: CallAbiPlan must classify the exact emitted wrapper signature
            // (struct <fn>_result return + required params + trailing const struct <fn>_opts *).
            assert_eq!(manifest.functions[0].call_abi.params.len(), 8); // 7 required + 1 opts*
            assert_eq!(manifest.functions[2].call_abi.params.len(), 0);
            if target == CAbiTarget::Win64 {
                // struct mylib_analyze_result is 24 B (> 8 B Win64 threshold) -> IndirectSret!
                assert!(matches!(
                    manifest.functions[0].call_abi.ret,
                    ReturnPassing::IndirectSret { .. }
                ));
            }
            assert_eq!(manifest.functions[0].fp_isolation, expected_fp);
            assert_eq!(
                manifest.functions[0].fp_isolation.as_str(),
                expected_fp.as_str()
            );
            assert!(manifest.functions[0].opts_struct_name.is_some());
            assert_eq!(manifest.functions[0].boundary_checks.len(), 5);
            assert_eq!(
                manifest.functions[0].boundary_checks[0].kind,
                BoundaryCheckKind::Utf8AndTrailingNul
            );
            assert_eq!(
                manifest.functions[0].boundary_checks[1].kind,
                BoundaryCheckKind::NonNullIfNonEmpty
            );
            assert_eq!(
                manifest.functions[0].boundary_checks[2].kind,
                BoundaryCheckKind::NonNullAndAscendingKeys
            );
            assert_eq!(
                manifest.functions[0].boundary_checks[3].kind,
                BoundaryCheckKind::NonNullPairAndAscendingKeys
            );
            assert!(matches!(
                manifest.functions[0].boundary_checks[4].kind,
                BoundaryCheckKind::ValidUnionTag { .. }
            ));

            // Topological order: InnerVec must appear before OuterPacket, O(1) name_by_tid works.
            assert_eq!(
                manifest
                    .type_plan
                    .name_by_tid
                    .get(&t_inner)
                    .map(String::as_str),
                Some("InnerVec")
            );
            assert_eq!(
                manifest
                    .type_plan
                    .name_by_tid
                    .get(&t_outer)
                    .map(String::as_str),
                Some("OuterPacket")
            );
            assert_eq!(manifest.type_plan.name_by_tid.get(&CTypeId(9999)), None);
            let inner_pos = manifest
                .type_plan
                .ordered_types
                .iter()
                .position(|t| t.tid == t_inner)
                .expect("inner");
            let outer_pos = manifest
                .type_plan
                .ordered_types
                .iter()
                .position(|t| t.tid == t_outer)
                .expect("outer");
            assert!(
                inner_pos < outer_pos,
                "dependency must precede outer struct"
            );

            let hdr = emit_c_header(&arena, &cache, &manifest).expect("emit header");
            assert!(hdr.contains("#ifndef MYLIB_H"));
            assert!(hdr.contains("struct OpaqueCtx;"));
            assert!(hdr.contains("#define MYLIB_VERSION \"1.2.3\""));
            assert!(hdr.contains("#define MYLIB_ABI_HASH \""));
            assert!(hdr.contains("const char *mylib_abi_hash(void);"));
            assert!(hdr.contains("struct mylib_str {"));
            assert!(hdr.contains("void mylib_free(void *root);"));
            assert!(hdr.contains("struct mylib_arena_header {"));
            assert!(hdr.contains("struct mylib_arena_node {"));
            assert!(hdr.contains("DLPACK_FLAG_BITMASK_READ_ONLY"));
            assert!(hdr.contains("DLManagedTensorVersioned"));
            assert!(hdr.contains("struct mylib_analyze_opts {"));
            assert!(hdr.contains("mylib_analyze_result_invalidArgument = 1,"));
            assert!(hdr.contains("mylib_analyze_result_notFound = 2,"));
            assert!(
                hdr.contains("void mylib_analyze_result_free(struct mylib_analyze_result *res);")
            );
            assert!(hdr.contains("struct mylib_ping_result mylib_ping(void);"));
            match standard {
                AbiStandard::C11 => assert!(hdr.contains("_Static_assert(")),
                AbiStandard::Cpp11 => assert!(hdr.contains("static_assert(")),
            }

            let json = emit_abi_dump_json(&arena, &cache, &manifest).expect("emit json");
            assert!(json.contains("\"prefix\": \"mylib\""));
            assert!(json.contains(&manifest.abi_hash.to_hex()));
            assert!(json.contains("\"c_symbol\": \"mylib_export_weights\""));
            assert!(json.contains("\"name\": \"OuterPacket\""));
        }
    }
}

#[test]
fn manifest_digest_is_deterministic_and_sensitive() {
    let (arena, spec_a, _, _) = build_rich_module(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let (_, m1) = plan_c_exports(&arena, &spec_a).expect("plan 1");
    let (_, m2) = plan_c_exports(&arena, &spec_a).expect("plan 2");
    assert_eq!(m1.abi_hash, m2.abi_hash);

    // Changing standard, target, version, or failure atom must change abi_hash.
    let mut spec_b = spec_a.clone();
    spec_b.standard = AbiStandard::Cpp11;
    let (_, mb) = plan_c_exports(&arena, &spec_b).expect("plan b");
    assert_ne!(m1.abi_hash, mb.abi_hash);

    let mut spec_c = spec_a.clone();
    spec_c.target = CAbiTarget::Aarch64Aapcs64;
    let (_, mc) = plan_c_exports(&arena, &spec_c).expect("plan c");
    assert_ne!(m1.abi_hash, mc.abi_hash);

    let mut spec_d = spec_a.clone();
    spec_d.functions[0].failure_atoms.push("extraFail".into());
    let (_, md) = plan_c_exports(&arena, &spec_d).expect("plan d");
    assert_ne!(m1.abi_hash, md.abi_hash);

    // P0-3: abi_hash must be sensitive to has_default, param.name, HeldTensorInput.held_by,
    // DLPack dtype/device/rank/held_by_param, and opaque_names.
    let mut spec_def = spec_a.clone();
    spec_def.functions[0].params[7].has_default = false;
    assert_ne!(
        m1.abi_hash,
        plan_c_exports(&arena, &spec_def).expect("def").1.abi_hash
    );
    let mut spec_pname = spec_a.clone();
    spec_pname.functions[3].params[0].name = "lhs".into();
    assert_ne!(
        m1.abi_hash,
        plan_c_exports(&arena, &spec_pname)
            .expect("pname")
            .1
            .abi_hash
    );
    let mut spec_held = spec_a.clone();
    spec_held.functions[1].params[1].contract = ExportParamContract::HeldTensorInput {
        require_read_only: true,
        held_by: None,
        aligned: 64,
    };
    assert_ne!(
        m1.abi_hash,
        plan_c_exports(&arena, &spec_held).expect("held").1.abi_hash
    );
    let mut spec_dl = spec_a.clone();
    spec_dl.functions[1].ret_mode = ExportReturnMode::DlPackReadOnlyTensor {
        dtype: DLDataType::F64,
        device: DLDevice::CPU,
        rank: 3,
        read_only: true,
        held_by_param: None,
    };
    assert_ne!(
        m1.abi_hash,
        plan_c_exports(&arena, &spec_dl).expect("dl").1.abi_hash
    );

    // P0-4: JSON output escapes quotes and backslashes in zed_name cleanly.
    let mut spec_json = spec_a;
    spec_json.functions[3].zed_name = "add\"\\i32".into();
    let (cj, mj) = plan_c_exports(&arena, &spec_json).expect("json escape");
    let dumped = emit_abi_dump_json(&arena, &cj, &mj).expect("dump");
    assert!(dumped.contains("\"zed_name\": \"add\\\"\\\\i32\""));

    // Also test a module with neither arena nor DLPack (covers false branches of uses_arena/uses_dlpack).
    let mut arena_min = CTypeArena::new();
    let t_i32 = arena_min.prim(CPrim::I32);
    let spec_min = ExportModuleSpec {
        prefix: "plain".into(),
        version: "0.1.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![ExportFnSpec {
            c_symbol: "plain_id".into(),
            zed_name: "id".into(),
            kind: ExportKind::C,
            params: vec![ExportParam::plain("x", t_i32).with_default()],
            ret_c_ty: t_i32,
            ret_mode: ExportReturnMode::DirectValue,
            monomorph_args: Vec::new(),
            failure_atoms: Vec::new(),
        }],
    };
    let (cache_min, m_min) = plan_c_exports(&arena_min, &spec_min).expect("plan min");
    assert!(!m_min.uses_arena);
    assert!(!m_min.uses_dlpack);
    let hdr_min = emit_c_header(&arena_min, &cache_min, &m_min).expect("hdr min");
    assert!(!hdr_min.contains("arena_header"));
    assert!(!hdr_min.contains("DLManagedTensorVersioned"));
    assert!(hdr_min.contains("const struct plain_id_opts *opts"));
}

#[test]
fn fail_closed_validation_rejects_every_invalid_export_contract() {
    assert!(!is_valid_c_ident(""));
    assert!(!is_valid_c_ident("1abc"));
    assert!(!is_valid_c_ident("a-b"));
    assert!(!is_valid_c_ident("class"));
    assert!(!is_valid_c_ident("restrict"));
    assert!(is_valid_c_ident("_valid_ident_9"));

    let mut arena = CTypeArena::new();
    let t_i32 = arena.prim(CPrim::I32);
    let t_opaque = arena.opaque("Handle");
    let t_dup1 = arena.c_struct(
        "DupName",
        vec![CFieldDef::new("a", t_i32)],
        LayoutAttr::DEFAULT,
    );
    let t_dup2 = arena.c_struct(
        "DupName",
        vec![CFieldDef::new("b", t_i32)],
        LayoutAttr::DEFAULT,
    );
    let t_bad_name = arena.c_struct(
        "struct",
        vec![CFieldDef::new("a", t_i32)],
        LayoutAttr::DEFAULT,
    );

    let base_fn = ExportFnSpec {
        c_symbol: "ok_fn".into(),
        zed_name: "ok".into(),
        kind: ExportKind::C,
        params: vec![ExportParam::plain("a", t_i32)],
        ret_c_ty: t_i32,
        ret_mode: ExportReturnMode::DirectValue,
        monomorph_args: Vec::new(),
        failure_atoms: Vec::new(),
    };
    let base_mod = ExportModuleSpec {
        prefix: "okmod".into(),
        version: "1.0.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: Vec::new(),
        functions: vec![base_fn.clone()],
    };

    // Invalid prefix & version.
    let mut m = base_mod.clone();
    m.prefix = "class".into();
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidIdentifier { role: "prefix", .. })
    ));
    let mut m = base_mod.clone();
    m.version = "1.0\"bad".into();
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidVersion(_))
    ));

    // Invalid & duplicate c_symbol.
    let mut m = base_mod.clone();
    m.functions[0].c_symbol = "9bad".into();
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidIdentifier {
            role: "c_symbol",
            ..
        })
    ));
    let mut m = base_mod.clone();
    m.functions.push(base_fn.clone());
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::DuplicateExportSymbol(_))
    ));

    // Invalid & duplicate param name.
    let mut m = base_mod.clone();
    m.functions[0].params[0].name = "while".into();
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidIdentifier { role: "param", .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].params.push(ExportParam::plain("a", t_i32));
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::DuplicateParamName { .. })
    ));

    // P0-4: empty/control zed_name, Void parameter, and `has_<name>` default collision rejected.
    let mut m = base_mod.clone();
    m.functions[0].zed_name = String::new();
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidIdentifier {
            role: "zed_name",
            ..
        })
    ));
    let t_void = arena.prim(CPrim::Void);
    let mut m = base_mod.clone();
    m.functions[0].params[0].c_ty = t_void;
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidParamType { .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].params = vec![
        ExportParam::plain("x", t_i32).with_default(),
        ExportParam::plain("has_x", t_i32).with_default(),
    ];
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::DuplicateParamName { .. })
    ));

    // Opaque by value in param & return.
    let mut m = base_mod.clone();
    m.functions[0].params[0].c_ty = t_opaque;
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::OpaqueByValue { .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].ret_c_ty = t_opaque;
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::OpaqueByValue { .. })
    ));

    // Invalid & duplicate failure atoms (including reserved "ok" / "invalidArgument").
    let mut m = base_mod.clone();
    m.functions[0].failure_atoms = vec!["invalidArgument".into()];
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidIdentifier {
            role: "failure_atom",
            ..
        })
    ));
    let mut m = base_mod.clone();
    m.functions[0].failure_atoms = vec!["errA".into(), "errA".into()];
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::DuplicateFailureAtom { .. })
    ));

    // Invalid tagged union contract (empty & duplicate).
    let mut m = base_mod.clone();
    m.functions[0].params[0].contract = ExportParamContract::LentTaggedUnion {
        valid_tags: Vec::new(),
    };
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidUnionContract { .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].params[0].contract = ExportParamContract::LentTaggedUnion {
        valid_tags: vec![1, 1],
    };
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidUnionContract { .. })
    ));

    // Invalid alignment & unknown/self held(by:) on HeldTensorInput.
    let mut m = base_mod.clone();
    m.functions[0].params[0].contract = ExportParamContract::HeldTensorInput {
        require_read_only: true,
        held_by: None,
        aligned: 3,
    };
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidAlignment { align: 3, .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].params[0].contract = ExportParamContract::HeldTensorInput {
        require_read_only: true,
        held_by: Some("a".into()),
        aligned: 16,
    };
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::UnknownHeldByHolder { .. })
    ));

    // Invalid DLPack kind + DirectValue mismatch, writable, rank overflow, invalid dtype, unknown holder.
    let mut m = base_mod.clone();
    m.functions[0].kind = ExportKind::DlPack;
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidDlPackSpec { .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].ret_mode = ExportReturnMode::DlPackReadOnlyTensor {
        dtype: DLDataType::F32,
        device: DLDevice {
            device_type: DLDeviceType::Cpu,
            device_id: 0,
        },
        rank: 2,
        read_only: false,
        held_by_param: None,
    };
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::DlPackMustBeReadOnly { .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].ret_mode = ExportReturnMode::DlPackReadOnlyTensor {
        dtype: DLDataType::F32,
        device: DLDevice::CPU,
        rank: MAX_DLPACK_RANK + 1,
        read_only: true,
        held_by_param: None,
    };
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidDlPackSpec { .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].ret_mode = ExportReturnMode::DlPackReadOnlyTensor {
        dtype: DLDataType {
            code: DLDataTypeCode::Int,
            bits: 0,
            lanes: 1,
        },
        device: DLDevice::CPU,
        rank: 1,
        read_only: true,
        held_by_param: None,
    };
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidDlPackSpec { .. })
    ));
    let mut m = base_mod.clone();
    m.functions[0].ret_mode = ExportReturnMode::DlPackReadOnlyTensor {
        dtype: DLDataType::F32,
        device: DLDevice::CPU,
        rank: 1,
        read_only: true,
        held_by_param: Some("missing_holder".into()),
    };
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::UnknownHeldByHolder { .. })
    ));

    // Duplicate & invalid C type names + unknown CTypeId.
    let mut m = base_mod.clone();
    m.exported_types = vec![t_dup1, t_dup2];
    assert_eq!(
        plan_c_exports(&arena, &m).unwrap_err(),
        FfiExportError::DuplicateTypeName("DupName".into())
    );
    let mut m = base_mod.clone();
    m.exported_types = vec![t_bad_name];
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidIdentifier {
            role: "type_name",
            ..
        })
    ));
    // Invalid opaque struct name behind pointer rejected.
    let t_bad_opaque = arena.opaque("class");
    let t_bad_opaque_ptr = arena.ptr(t_bad_opaque, false, false);
    let mut m = base_mod.clone();
    m.functions[0].params[0].c_ty = t_bad_opaque_ptr;
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::InvalidIdentifier {
            role: "type_name",
            ..
        })
    ));
    let mut m = base_mod;
    m.exported_types = vec![CTypeId(9999)];
    assert!(matches!(
        plan_c_exports(&arena, &m),
        Err(FfiExportError::CLayout(_))
    ));
}
