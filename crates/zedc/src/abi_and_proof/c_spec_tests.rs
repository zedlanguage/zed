//! Unit tests covering target ABI selectors, ABI standards, and export spec
//! lowering branches in `c_spec.rs`.

#![forbid(unsafe_code)]

use anyhow::Result;
use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CTypeArena};
use zed_codegen::ffi_export::{ExportParamContract, ExportReturnMode};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

use super::{build_export_spec_checked, host_c_abi_target, parse_abi_standard, parse_target_abi};

#[test]
fn target_abi_and_standard_parsers_cover_all_targets_and_errors() -> Result<()> {
    let host = host_c_abi_target();
    assert!(matches!(
        host,
        CAbiTarget::SysVAmd64
            | CAbiTarget::Aarch64Aapcs64
            | CAbiTarget::Aarch64Apple
            | CAbiTarget::Aarch64Windows
            | CAbiTarget::Win64
            | CAbiTarget::Wasm32
    ));

    let target_cases = [
        ("sysv-amd64", CAbiTarget::SysVAmd64),
        ("sysv", CAbiTarget::SysVAmd64),
        (" X86_64 ", CAbiTarget::SysVAmd64),
        ("aarch64-aapcs64", CAbiTarget::Aarch64Aapcs64),
        ("aarch64", CAbiTarget::Aarch64Aapcs64),
        ("arm64", CAbiTarget::Aarch64Aapcs64),
        ("aarch64-apple", CAbiTarget::Aarch64Apple),
        ("apple-arm64", CAbiTarget::Aarch64Apple),
        ("macos-arm64", CAbiTarget::Aarch64Apple),
        ("aarch64-windows", CAbiTarget::Aarch64Windows),
        ("windows-arm64", CAbiTarget::Aarch64Windows),
        ("win-arm64", CAbiTarget::Aarch64Windows),
        ("win64", CAbiTarget::Win64),
        ("msvc", CAbiTarget::Win64),
        ("wasm32", CAbiTarget::Wasm32),
        ("wasm", CAbiTarget::Wasm32),
        ("rv32im", CAbiTarget::Rv32Im),
        ("riscv32", CAbiTarget::Rv32Im),
        ("cortex-m", CAbiTarget::CortexM),
        ("cortexm", CAbiTarget::CortexM),
    ];
    for (raw, expected) in target_cases {
        assert_eq!(parse_target_abi(raw)?, expected, "failed on `{raw}`");
    }
    assert!(parse_target_abi("sparc64").is_err());

    assert_eq!(parse_abi_standard(" c11 ")?, AbiStandard::C11);
    assert_eq!(parse_abi_standard("cpp11")?, AbiStandard::Cpp11);
    assert_eq!(parse_abi_standard("C++11")?, AbiStandard::Cpp11);
    assert!(parse_abi_standard("c89").is_err());
    Ok(())
}

#[test]
fn build_export_spec_covers_unannotated_defaults_and_implicit_void() -> Result<()> {
    // Unannotated module (`only_annotated_exports = false`, `has_explicit_export = false`)
    // covers `main` / `__*` / `local` filtering, default parameter value, and implicit `Void`.
    let unann_src = r#"
main() -> i32 = 0;
__internal_helper(x: i32) -> i32 = x;
local local_helper(x: i32) -> i32 = x;
plain_void(x: i32 = 7) = x;
"#;
    let mut int1 = Interner::new();
    let p1 = parse_module(FileId(0), unann_src, &mut int1);
    assert!(p1.errors.is_empty(), "{:?}", p1.errors);
    let mut arena1 = CTypeArena::new();
    let spec1 = build_export_spec_checked(
        &mut arena1,
        &p1.arena,
        &p1.top_decls,
        &int1,
        "demo",
        CAbiTarget::Aarch64Apple,
        AbiStandard::Cpp11,
        false,
    )?;
    assert_eq!(spec1.target, CAbiTarget::Aarch64Apple);
    assert_eq!(spec1.standard, AbiStandard::Cpp11);
    assert_eq!(spec1.functions.len(), 1);
    assert_eq!(spec1.functions[0].c_symbol, "demo_plain_void");
    assert!(spec1.functions[0].params[0].has_default);
    assert_eq!(spec1.functions[0].ret_mode, ExportReturnMode::DirectValue);
    Ok(())
}

#[test]
fn build_export_spec_covers_dlpack_and_arena_return_modes() -> Result<()> {
    // Explicit `@export("dlpack", name: ...)` + arena heap returns (`Utf8String`, `Bytes`,
    // `Set`, non-empty tuple, empty tuple, fixed array, deduplicated failure atoms).
    let arena_src = r#"
unexported_fn(x: i32) -> i32 = x;

@export("dlpack", name: "custom_dl_sym")
dl_fn(x: i32) -> i32 = x;

@export("c", arena: true)
arena_str(s: Utf8String = "hi") -> Utf8String | #err | #err = s;

@export("c", arena: true)
arena_bytes(x: i32) -> Bytes = x;

@export("c", arena: true)
arena_set() -> Set(i64) = {};

@export("c", arena: true)
arena_tup() -> (i32, i32) = (1, 2);

@export("c", arena: true)
arena_unit() -> () = ();

@export("c", arena: true)
arena_fixed() -> [u8; 4] = [0, 0, 0, 0];
"#;
    let mut int2 = Interner::new();
    let p2 = parse_module(FileId(0), arena_src, &mut int2);
    assert!(p2.errors.is_empty(), "{:?}", p2.errors);
    let mut arena2 = CTypeArena::new();
    let spec2 = build_export_spec_checked(
        &mut arena2,
        &p2.arena,
        &p2.top_decls,
        &int2,
        "pkg",
        CAbiTarget::Aarch64Windows,
        AbiStandard::C11,
        false,
    )?;
    assert_eq!(spec2.functions.len(), 7);
    assert_eq!(spec2.functions[0].c_symbol, "custom_dl_sym");
    assert_eq!(
        spec2.functions[1].params[0].contract,
        ExportParamContract::LentUtf8String
    );
    assert_eq!(spec2.functions[1].failure_atoms, vec!["err".to_owned()]);
    assert_eq!(
        spec2.functions[1].ret_mode,
        ExportReturnMode::ContiguousDagArena
    );
    assert_eq!(
        spec2.functions[2].ret_mode,
        ExportReturnMode::ContiguousDagArena
    );
    assert_eq!(
        spec2.functions[3].ret_mode,
        ExportReturnMode::ContiguousDagArena
    );
    assert_eq!(
        spec2.functions[4].ret_mode,
        ExportReturnMode::ContiguousDagArena
    );
    assert_eq!(spec2.functions[5].ret_mode, ExportReturnMode::DirectValue);
    assert_eq!(spec2.functions[6].ret_mode, ExportReturnMode::DirectValue);
    Ok(())
}
