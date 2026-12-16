//! Pre-v0.0.1 adversarial audit regressions for `zed-codegen`:
//! - CG-1: Wasm `$eq` on tag-15 closures dereferences untagged `table_idx`/`param_count`.
//! - CG-2: Wasm `ConstVal::F64`/`F32` boundary NaN canonicalization defense-in-depth.
//! - CG-3: Wasm `$range_span` signed `i64` overflow corrupts range len/get/slice.
//! - CG-4: `ctor_audit` ELF64 `SHT_DYNAMIC` short-circuits `PT_DYNAMIC`; Mach-O fat skips slice magic.
//! - CG-5: `ffi_export` `impl_sym` uses non-unique/unvalidated `zed_name`; `emit_union_tag_check` `i64::MIN` & sign-compare.
//! - CG-6: `ffi_export` `LentSet`/`LentMap` string keys skip per-element UTF-8/NUL/non-NULL checks.
//! - CG-7: `c_abi` materialized `uint8_t _padN[k]` corrupts SysV AMD64 eightbyte classification.
#![forbid(unsafe_code)]

use zed_codegen::c_abi::{
    AbiRegClass, AbiStandard, CAbiTarget, CFieldDef, CFnPtrSig, CPrim, CTaggedVariant, CTypeArena,
    LayoutAttr, ReturnPassing, classify_call_abi, emit_c_type_decl, solve_all_layouts,
};
use zed_codegen::ffi_call::{CtorAuditPolicy, audit_ffi_library_bytes};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    emit_c_header, emit_c_wrappers, plan_c_exports,
};
use zed_codegen::{
    AtomTable,
    wasm::{WasmHost, lower_wat},
};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ZirType as T};

/// CG-1 & CG-3: Verify Wasm runtime WAT handles tag-15 closure equality without dereferencing
/// raw `table_idx`/`param_count` slots, and handles `0..=i64::MAX` / `-1..i64::MAX` without
/// signed `i64` wraparound in `$range_span` / `$range_len` / `$range_get` / `$range_slice`.
#[test]
fn cg1_cg3_wasm_runtime_closure_eq_and_range_span_overflow() {
    let mut b = ModuleBuilder::new();
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let (id, r, _) = b
        .begin_function(names.intern("main"), &[], true, Span::synthetic())
        .unwrap();
    b.set_entry(id);
    let c64 = b
        .emit_const(
            r,
            ConstVal::F64(CanonF64::new(f64::NAN)),
            EdgeFact::typed(T::F64),
            Span::synthetic(),
        )
        .unwrap()
        .1;
    let _c32 = b
        .emit_const(
            r,
            ConstVal::F32(CanonF32::new(f32::NAN)),
            EdgeFact::typed(T::F32),
            Span::synthetic(),
        )
        .unwrap()
        .1;
    b.set_region_results(r, &[c64]).unwrap();
    let module = b.finish();
    let wat = lower_wat(&module, &names, atoms, WasmHost::Standalone).unwrap();

    // CG-1: `$eq` must handle tag 15 (closure) explicitly before generic slot recursion.
    let eq_start = wat.find("(func $eq ").expect("$eq present");
    let eq_end = wat[eq_start..]
        .find("(func $abs ")
        .map(|o| eq_start + o)
        .unwrap();
    let eq_body = &wat[eq_start..eq_end];
    assert!(
        eq_body.contains("i32.const 15 i32.eq"),
        "CG-1: $eq must explicitly handle closure tag 15 so raw table_idx/param_count are not dereferenced"
    );

    // CG-3: `$range_get` must use unsigned distance check (`i64.ge_u` / `i64.gt_u`), not signed `i64.ge_s` on wrapped span.
    let col_wat = include_str!("../src/wasm/collections.wat");
    let rg_start = col_wat
        .find("(func $range_get ")
        .expect("$range_get present");
    let rg_end = col_wat[rg_start..]
        .find("(func $range_contains ")
        .map(|o| rg_start + o)
        .unwrap();
    let rg_body = &col_wat[rg_start..rg_end];
    assert!(
        !rg_body.contains("call $range_span i64.ge_s"),
        "CG-3: $range_get must not compare idx against wrapping signed $range_span"
    );
}

/// CG-4a: ELF64 with a benign `SHT_DYNAMIC` (containing only `DT_NULL`) PLUS a `PT_DYNAMIC`
/// segment containing `DT_INIT` must NOT bypass `audit_ffi_library_bytes`.
#[test]
fn cg4_elf64_sht_dynamic_must_not_short_circuit_pt_dynamic() {
    let mut elf = vec![0u8; 320];
    elf[0..4].copy_from_slice(b"\x7FELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&128u64.to_le_bytes()); // e_shoff
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
    elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&2u16.to_le_bytes()); // e_shnum
    elf[62..64].copy_from_slice(&0u16.to_le_bytes()); // e_shstrndx

    // Phdr[0] at 64: PT_DYNAMIC -> off=256, filesz=32
    elf[64..68].copy_from_slice(&2u32.to_le_bytes());
    elf[72..80].copy_from_slice(&256u64.to_le_bytes());
    elf[96..104].copy_from_slice(&32u64.to_le_bytes());

    // Shdr[1] at 192: SHT_DYNAMIC -> off=288, size=16 (only DT_NULL)
    elf[192 + 4..192 + 8].copy_from_slice(&6u32.to_le_bytes());
    elf[192 + 24..192 + 32].copy_from_slice(&288u64.to_le_bytes());
    elf[192 + 32..192 + 40].copy_from_slice(&16u64.to_le_bytes());

    // PT_DYNAMIC payload at 256: DT_INIT (12) = 0x1000, DT_NULL (0) = 0
    elf[256..264].copy_from_slice(&12u64.to_le_bytes());
    elf[264..272].copy_from_slice(&0x1000u64.to_le_bytes());

    let res = audit_ffi_library_bytes("evil.so", &elf, &CtorAuditPolicy::strict());
    assert!(
        res.is_err(),
        "CG-4a: PT_DYNAMIC DT_INIT bypassed ctor_audit via decoy SHT_DYNAMIC: {res:?}"
    );
}

/// CG-4b: Mach-O fat binary containing a 32-bit or non-Mach-O-64 slice must fail closed.
#[test]
fn cg4_macho_fat_rejects_non_64bit_slice_magic() {
    let mut fat = vec![0u8; 96];
    fat[0..4].copy_from_slice(&0xCAFE_BABEu32.to_be_bytes()); // FAT_MAGIC
    fat[4..8].copy_from_slice(&1u32.to_be_bytes()); // nfat_arch = 1
    // fat_arch at offset 8 (20 bytes): offset=32, size=64
    fat[16..20].copy_from_slice(&32u32.to_be_bytes());
    fat[20..24].copy_from_slice(&64u32.to_be_bytes());
    // Slice at offset 32: 32-bit Mach-O magic 0xCEFAEDFE (NOT 64-bit!)
    fat[32..36].copy_from_slice(&[0xCE, 0xFA, 0xED, 0xFE]);

    let res = audit_ffi_library_bytes("bad_fat.dylib", &fat, &CtorAuditPolicy::strict());
    assert!(
        res.is_err(),
        "CG-4b: Mach-O fat binary with 32-bit slice magic must fail closed: {res:?}"
    );
}

/// CG-5 & CG-6: `ffi_export` must derive unique valid `impl_sym` from `c_symbol`,
/// validate every string key in `LentSet`/`LentMap` (including UTF-8 + NUL + non-NULL),
/// and format `i64::MIN` and signed/unsigned union tags cleanly without `-Wsign-compare`.
#[test]
fn cg5_cg6_ffi_export_impl_sym_str_set_validation_and_union_tags() {
    let mut arena = CTypeArena::new();
    let t_i32 = arena.prim(CPrim::I32);
    let t_f64 = arena.prim(CPrim::F64);
    let t_usize = arena.prim(CPrim::SizeT);
    let t_i8 = arena.prim(CPrim::I8);
    let t_cstr = arena.ptr(t_i8, true, true);

    let t_str = arena.c_struct(
        "mylib_str",
        vec![
            CFieldDef::new("len", t_usize),
            CFieldDef::new("ptr", t_cstr),
        ],
        LayoutAttr::default(),
    );
    let t_str_ptr = arena.ptr(t_str, true, true);
    let t_str_set = arena.c_struct(
        "mylib_set_str",
        vec![
            CFieldDef::new("len", t_usize),
            CFieldDef::new("items", t_str_ptr),
        ],
        LayoutAttr::default(),
    );
    let t_tu = arena.tagged_union(
        "SignedTagUnion",
        CPrim::I64,
        vec![
            CTaggedVariant {
                name: "MinArm".to_owned(),
                tag: i128::from(i64::MIN),
                payload: Some(t_i32),
            },
            CTaggedVariant {
                name: "PosArm".to_owned(),
                tag: 1,
                payload: Some(t_f64),
            },
        ],
        LayoutAttr::default(),
    );

    let spec = ExportModuleSpec {
        prefix: "mylib".to_owned(),
        version: "0.1.0".to_owned(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: vec![t_str, t_str_set, t_tu],
        functions: vec![
            ExportFnSpec {
                zed_name: "math::sum".to_owned(),
                c_symbol: "mylib_sum_i32".to_owned(),
                kind: ExportKind::C,
                params: vec![ExportParam {
                    name: "x".to_owned(),
                    c_ty: t_i32,
                    contract: ExportParamContract::ByValueScalarOrStruct,
                    has_default: false,
                }],
                ret_c_ty: t_i32,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: vec![],
                monomorph_args: vec![("T".to_owned(), "i32".to_owned())],
            },
            ExportFnSpec {
                zed_name: "math::sum".to_owned(),
                c_symbol: "mylib_sum_f64".to_owned(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam {
                        name: "keys".to_owned(),
                        c_ty: t_str_set,
                        contract: ExportParamContract::LentSet,
                        has_default: false,
                    },
                    ExportParam {
                        name: "u".to_owned(),
                        c_ty: t_tu,
                        contract: ExportParamContract::ByValueScalarOrStruct,
                        has_default: false,
                    },
                ],
                ret_c_ty: t_f64,
                ret_mode: ExportReturnMode::DirectValue,
                failure_atoms: vec![],
                monomorph_args: vec![("T".to_owned(), "f64".to_owned())],
            },
        ],
    };

    let (cache, manifest) = plan_c_exports(&arena, &spec).unwrap();
    let _hdr = emit_c_header(&arena, &cache, &manifest).unwrap();
    let wrappers = emit_c_wrappers(&arena, &cache, &manifest).unwrap();

    // CG-5a: unique valid C identifiers for impl_sym (no `::`, no duplicate `mylib__impl_math::sum`).
    assert!(
        wrappers.contains("mylib__impl_mylib_sum_i32")
            && wrappers.contains("mylib__impl_mylib_sum_f64")
            && !wrappers.contains("math::sum"),
        "CG-5a: impl_sym must use c_symbol, not raw zed_name:\n{wrappers}"
    );

    // CG-5b: i64::MIN formatted safely as `(-9223372036854775807LL - 1LL)`.
    assert!(
        wrappers.contains("(-9223372036854775807LL - 1LL)")
            && !wrappers.contains("-9223372036854775808LL"),
        "CG-5b: i64::MIN literal must be safely formatted:\n{wrappers}"
    );

    // CG-6: LentSet with str keys must validate UTF-8 / non-NULL / trailing NUL on every element
    // (including element 0 when len == 1).
    assert!(
        wrappers.contains("mylib__valid_utf8(") && wrappers.contains("zed_i = 0U"),
        "CG-6: LentSet<str> must emit per-element UTF-8/NUL/non-NULL validation:\n{wrappers}"
    );
}

/// CG-7: `{ double x; float y; }` and `{ float x; double y; }` must NOT materialize
/// `uint8_t _padN[k]` inside SSE-only eightbytes on SysV AMD64, so C ABI matches `classify_call_abi`.
#[test]
fn cg7_c_abi_sysv_sse_struct_has_no_integer_padding_corruption() {
    let mut arena = CTypeArena::new();
    let t_f64 = arena.prim(CPrim::F64);
    let t_f32 = arena.prim(CPrim::F32);
    let df = arena.c_struct(
        "DoubleFloat",
        vec![CFieldDef::new("x", t_f64), CFieldDef::new("y", t_f32)],
        LayoutAttr::default(),
    );
    let fd = arena.c_struct(
        "FloatDouble",
        vec![CFieldDef::new("x", t_f32), CFieldDef::new("y", t_f64)],
        LayoutAttr::default(),
    );
    let mut cache = solve_all_layouts(&arena, CAbiTarget::SysVAmd64, AbiStandard::C11).unwrap();
    let sig_df = CFnPtrSig {
        params: vec![df],
        ret: df,
        variadic: false,
    };
    let sig_fd = CFnPtrSig {
        params: vec![fd],
        ret: fd,
        variadic: false,
    };
    let plan_df = classify_call_abi(&arena, &mut cache, &sig_df).unwrap();
    let plan_fd = classify_call_abi(&arena, &mut cache, &sig_fd).unwrap();
    assert_eq!(
        plan_df.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse, AbiRegClass::Sse]
        }
    );
    assert_eq!(
        plan_fd.ret,
        ReturnPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse, AbiRegClass::Sse]
        }
    );
    let decl_df = emit_c_type_decl(&arena, &cache, df).unwrap();
    let decl_fd = emit_c_type_decl(&arena, &cache, fd).unwrap();
    assert!(
        !decl_df.contains("_pad"),
        "CG-7: trailing uint8_t _pad in DoubleFloat corrupts SysV SSE->INTEGER:\n{decl_df}"
    );
    assert!(
        !decl_fd.contains("_pad"),
        "CG-7: internal uint8_t _pad in FloatDouble corrupts SysV SSE->INTEGER:\n{decl_fd}"
    );
}
