//! End-to-end FFI audit verifying real host C11/C++11 compiler `_Static_assert`
//! / `static_assert` layout agreement, adversarial layout-tamper rejection,
//! `zed_check::ffi` AST unit parity, Sealed Object Boundary local-binding checks,
//! real ELF `.note.zed.native` + `DT_NEEDED` transitive closure verification,
//! and zero-preprocessor `variants` target resolution (`R7-03a/ffi-audit`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::ffi::{FfiTargetAbi, check_unit_ffi};
use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CEnumVariant, CFieldDef, CPrim, CTaggedVariant, CTypeArena, CTypeId,
    LayoutAttr,
};
use zed_codegen::ffi_call::{
    ElfArchitecture, ElfEndianness, FfiCallError, NativeAuditMode, NativeBundleLock,
    NativeLibraryArtifact, NativeNotePayload, NativePinEntry, ObjectSymbolRecord,
    SealedBoundaryPolicy, SymbolBinding, SymbolVisibility, VariantExportSig,
    audit_dt_needed_closure, audit_link_plan_paths, audit_sealed_elf_bytes,
    audit_sealed_object_symbols, build_native_note_elf_object, compute_variant_manifest_digest,
    extract_and_verify_native_note, extract_elf_dt_needed, extract_elf_rpaths,
    extract_elf_symbol_records, format_native_bundle_lock, format_variants_spec, hash_native_bytes,
    parse_native_bundle_lock, parse_variants_spec, resolve_variant_dir,
    verify_variant_interface_parity,
};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    emit_abi_dump_json, emit_c_header, plan_c_exports,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, inspect_elf64};
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_rt::ffi_arena::{DLDataType, DLDevice};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_ffi_audit_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn host_c_abi_target() -> CAbiTarget {
    #[cfg(target_arch = "aarch64")]
    {
        CAbiTarget::Aarch64Aapcs64
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        CAbiTarget::SysVAmd64
    }
}

fn host_elf_arch() -> ElfArchitecture {
    #[cfg(target_arch = "aarch64")]
    {
        ElfArchitecture::Aarch64
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        ElfArchitecture::X86_64
    }
}

fn ev(name: &str, value: i128) -> CEnumVariant {
    CEnumVariant {
        name: name.into(),
        value,
    }
}

fn tv(name: &str, tag: i128, payload: Option<CTypeId>) -> CTaggedVariant {
    CTaggedVariant {
        name: name.into(),
        tag,
        payload,
    }
}

fn build_comprehensive_export_module(
    standard: AbiStandard,
) -> (CTypeArena, ExportModuleSpec, Vec<CTypeId>) {
    let mut arena = CTypeArena::new();
    let t_void = arena.prim(CPrim::Void);
    let t_bool = arena.prim(CPrim::Bool);
    let t_u8 = arena.prim(CPrim::U8);
    let t_i32 = arena.prim(CPrim::I32);
    let t_u32 = arena.prim(CPrim::U32);
    let t_u64 = arena.prim(CPrim::U64);
    let t_f64 = arena.prim(CPrim::F64);
    let t_usize = arena.prim(CPrim::SizeT);

    // Fixed-width enums across 1, 2, 4, 8-byte widths, bool, empty, and 64-bit extremes.
    let t_color = arena.c_enum(
        "Color",
        CPrim::U8,
        vec![
            ev("Color_Red", 0),
            ev("Color_Green", 1),
            ev("Color_Blue", 255),
        ],
    );
    let t_short_code = arena.c_enum(
        "ShortCode",
        CPrim::I16,
        vec![ev("ShortCode_Neg", -300), ev("ShortCode_Pos", 300)],
    );
    let t_big_signed = arena.c_enum(
        "BigSigned",
        CPrim::I64,
        vec![
            ev("BigSigned_Min", i128::from(i64::MIN)),
            ev("BigSigned_Neg", -5_000_000_000),
            ev("BigSigned_Pos", 5_000_000_000),
        ],
    );
    let t_big_unsigned = arena.c_enum(
        "BigUnsigned",
        CPrim::U64,
        vec![ev("BigUnsigned_Max", i128::from(u64::MAX))],
    );
    let t_bool_enum = arena.c_enum(
        "FlagMode",
        CPrim::Bool,
        vec![ev("FlagMode_Off", 0), ev("FlagMode_On", 1)],
    );
    let t_empty_enum = arena.c_enum("EmptyEnum", CPrim::U8, Vec::new());

    let t_inner = arena.c_struct(
        "InnerVec",
        vec![
            CFieldDef::new("x", t_f64),
            CFieldDef::new("y", t_f64),
            CFieldDef::new("tag", t_color),
            CFieldDef::new("code", t_short_code),
            CFieldDef::new("flag", t_bool_enum),
            CFieldDef::new("active", t_bool),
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
        vec![tv("none", 0, None), tv("vec", 1, Some(t_inner))],
        LayoutAttr::DEFAULT,
    );
    let t_arr4 = arena.array(t_u8, 4);
    let t_ptr_arr4 = arena.ptr(t_arr4, false, true);
    let t_const_u8 = arena.ptr(t_u8, true, true);
    let t_cb = arena.fn_ptr(vec![t_i32, t_const_u8], t_f64, false);

    // Packed + over-aligned struct, `at(N)` + align, bit-field-first + align, packed union & tagged union.
    let t_complex = arena.c_struct(
        "ComplexWire",
        vec![
            CFieldDef::new("bytes", t_arr4),
            CFieldDef::new("cb", t_cb),
            CFieldDef::new("row", t_ptr_arr4).with_align(16),
        ],
        LayoutAttr::packed_and_aligned(1, 32),
    );
    let t_at_first = arena.c_struct(
        "AtFirst",
        vec![CFieldDef::new("val", t_u32).with_offset(8)],
        LayoutAttr::aligned(16),
    );
    let t_bf_first = arena.c_struct(
        "BfFirst",
        vec![
            CFieldDef::new("lo", t_u32).with_bits(5),
            CFieldDef::new("hi", t_u32).with_bits(11),
            CFieldDef::new("val", t_u32),
        ],
        LayoutAttr::aligned(16),
    );
    let t_packed_u = arena.c_union(
        "PackedU",
        vec![
            CFieldDef::new("raw", t_arr4),
            CFieldDef::new("cb", t_cb).with_align(16),
        ],
        LayoutAttr::packed_and_aligned(2, 16),
    );
    // P0-1 regression: packed union where `pack(2) < align(4) < natural_align(u64) == 8`.
    let t_packed_u2 = arena.c_union(
        "PackedU2",
        vec![CFieldDef::new("a", t_u64)],
        LayoutAttr::packed_and_aligned(2, 4),
    );
    let t_packed_tu = arena.tagged_union(
        "TaggedArr",
        CPrim::U8,
        vec![tv("empty", 0, None), tv("buf", 1, Some(t_arr4))],
        LayoutAttr::packed_and_aligned(1, 8),
    );
    let t_aligned_s = arena.c_struct(
        "AlignedStruct",
        vec![CFieldDef::new("a", t_u8), CFieldDef::new("b", t_u32)],
        LayoutAttr::aligned(16),
    );
    let t_aligned_u = arena.c_union(
        "AlignedUnion",
        vec![CFieldDef::new("a", t_u8), CFieldDef::new("b", t_u32)],
        LayoutAttr::aligned(16),
    );
    let t_aligned_tu = arena.tagged_union(
        "AlignedTagged",
        CPrim::U8,
        vec![tv("none", 0, None), tv("val", 1, Some(t_u32))],
        LayoutAttr::aligned(16),
    );
    // P0-2 regressions: floor alignments (`min_align`/`explicit_align` < natural align 8)
    // across unpacked struct, packed struct, union, and tagged union (`tag_repr = u64`).
    let t_floor_s = arena.c_struct(
        "FloorAlignStruct",
        vec![CFieldDef::new("x", t_f64).with_align(4)],
        LayoutAttr::aligned(4),
    );
    let t_floor_ps = arena.c_struct(
        "FloorAlignPackedStruct",
        vec![CFieldDef::new("x", t_f64).with_align(4)],
        LayoutAttr::packed_and_aligned(1, 4),
    );
    let t_floor_u = arena.c_union(
        "FloorAlignUnion",
        vec![CFieldDef::new("d", t_f64).with_align(4)],
        LayoutAttr::aligned(4),
    );
    let t_floor_tu = arena.tagged_union(
        "FloorAlignTagged",
        CPrim::U64,
        vec![tv("empty", 0, None), tv("v", 1, Some(t_f64))],
        LayoutAttr::aligned(4),
    );
    let t_outer = arena.c_struct(
        "OuterPacket",
        vec![
            CFieldDef::new("inner", t_inner),
            CFieldDef::new("raw", t_union),
            CFieldDef::new("shape", t_tu),
            CFieldDef::new("wire", t_complex),
            CFieldDef::new("at_first", t_at_first),
            CFieldDef::new("bf_first", t_bf_first),
            CFieldDef::new("packed_u", t_packed_u),
            CFieldDef::new("packed_u2", t_packed_u2),
            CFieldDef::new("packed_tu", t_packed_tu),
            CFieldDef::new("aligned_s", t_aligned_s),
            CFieldDef::new("aligned_u", t_aligned_u),
            CFieldDef::new("aligned_tu", t_aligned_tu),
            CFieldDef::new("floor_s", t_floor_s),
            CFieldDef::new("floor_ps", t_floor_ps),
            CFieldDef::new("floor_u", t_floor_u),
            CFieldDef::new("floor_tu", t_floor_tu),
            CFieldDef::new("big_s", t_big_signed),
            CFieldDef::new("big_u", t_big_unsigned),
            CFieldDef::new("empty_e", t_empty_enum),
            CFieldDef::new("magic", t_arr4),
            CFieldDef::new("seq", t_u64),
        ],
        LayoutAttr::DEFAULT,
    );

    let t_opaque = arena.opaque("OpaqueCtx");
    let t_ctx_ptr = arena.ptr(t_opaque, false, false);

    let spec = ExportModuleSpec {
        prefix: "zaudit".into(),
        version: "1.0.0".into(),
        target: host_c_abi_target(),
        standard,
        exported_types: vec![t_outer],
        functions: vec![
            ExportFnSpec {
                c_symbol: "zaudit_analyze".into(),
                zed_name: "analyze".into(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam::plain("ctx", t_ctx_ptr),
                    ExportParam::plain("label", t_const_u8)
                        .with_contract(ExportParamContract::LentUtf8String),
                    ExportParam::plain("items", t_const_u8)
                        .with_contract(ExportParamContract::LentSlice),
                    ExportParam::plain("shape", t_tu).with_contract(
                        ExportParamContract::LentTaggedUnion {
                            valid_tags: vec![0, 1],
                        },
                    ),
                    ExportParam::plain("limit", t_usize).with_default(),
                ],
                ret_c_ty: t_outer,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: vec![("T".into(), "i32".into())],
                failure_atoms: vec!["overflow".into()],
            },
            ExportFnSpec {
                c_symbol: "zaudit_export_dag".into(),
                zed_name: "exportDag".into(),
                kind: ExportKind::C,
                params: vec![ExportParam::plain("ctx", t_ctx_ptr)],
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::ContiguousDagArena,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
            ExportFnSpec {
                c_symbol: "zaudit_tensor".into(),
                zed_name: "tensorView".into(),
                kind: ExportKind::DlPack,
                params: vec![ExportParam::plain("holder", t_ctx_ptr)],
                ret_c_ty: t_void,
                ret_mode: ExportReturnMode::DlPackReadOnlyTensor {
                    dtype: DLDataType::F32,
                    device: DLDevice::CPU,
                    rank: 2,
                    read_only: true,
                    held_by_param: Some("holder".into()),
                },
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            },
        ],
    };

    (
        arena,
        spec,
        vec![
            t_outer,
            t_inner,
            t_complex,
            t_at_first,
            t_bf_first,
            t_packed_u,
            t_packed_tu,
        ],
    )
}

fn compiler_available(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn compile_and_run_tu(
    compiler: &str,
    std_flag: &str,
    src_path: &Path,
    out_path: &Path,
    expect_ok: bool,
) -> TestRes {
    let out = Command::new(compiler)
        .args([
            std_flag,
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            src_path.to_str().ok_or("utf8 src path")?,
            "-o",
            out_path.to_str().ok_or("utf8 out path")?,
        ])
        .output()?;
    if expect_ok {
        assert!(
            out.status.success(),
            "[{compiler} {std_flag}] failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let run = Command::new(out_path).output()?;
        assert!(
            run.status.success(),
            "[{compiler} {std_flag}] binary failed: {:?}",
            run
        );
    } else {
        assert!(
            !out.status.success(),
            "[{compiler} {std_flag}] unexpectedly succeeded on tampered layout assertion!"
        );
    }
    Ok(())
}

#[test]
fn c11_and_cpp11_real_compiler_static_asserts_and_negative_controls() -> TestRes {
    let tmp = TempDirGuard::new("c11_cpp11")?;

    // 1. Real C11 compilation under BOTH `cc` (GCC) and `clang` with strict `-pedantic -Werror`.
    let (arena_c, spec_c, tids_c) = build_comprehensive_export_module(AbiStandard::C11);
    let (cache_c, manifest_c) = plan_c_exports(&arena_c, &spec_c)?;
    let header_c = emit_c_header(&arena_c, &cache_c, &manifest_c)?;
    let json_c = emit_abi_dump_json(&arena_c, &cache_c, &manifest_c)?;
    assert!(json_c.contains(&manifest_c.abi_hash.to_hex()));
    assert!(header_c.contains("#define ZAUDIT_ABI_HASH"));
    assert!(header_c.contains("ZAUDIT_LAYOUT(struct zaudit_arena_header, 64, 8);"));

    let outer_l = cache_c.get(tids_c[0]).ok_or("outer layout")?;
    let at_l = cache_c.get(tids_c[3]).ok_or("at_first layout")?;
    let bf_l = cache_c.get(tids_c[4]).ok_or("bf_first layout")?;

    let c_hdr_path = tmp.path().join("zaudit_c11.h");
    fs::write(&c_hdr_path, &header_c)?;
    let c_src_path = tmp.path().join("verify_c11.c");
    let c_driver = format!(
        "#include \"zaudit_c11.h\"\n\
         #include <string.h>\n\
         ZAUDIT_LAYOUT(struct OuterPacket, {}, {});\n\
         ZAUDIT_LAYOUT(union PackedU2, 8, 4);\n\
         ZAUDIT_LAYOUT(struct FloorAlignStruct, 8, 8);\n\
         ZAUDIT_LAYOUT(struct FloorAlignPackedStruct, 8, 4);\n\
         ZAUDIT_LAYOUT(union FloorAlignUnion, 8, 8);\n\
         ZAUDIT_LAYOUT(struct FloorAlignTagged, 16, 8);\n\
         ZAUDIT_FIELD(struct AtFirst, val, {});\n\
         ZAUDIT_FIELD(struct BfFirst, val, {});\n\
         int main(void) {{\n\
             struct OuterPacket pkt;\n\
             memset(&pkt, 0, sizeof(pkt));\n\
             pkt.inner.tag = Color_Blue;\n\
             pkt.inner.code = ShortCode_Neg;\n\
             pkt.inner.flag = FlagMode_On;\n\
             pkt.at_first.val = 77U;\n\
             pkt.bf_first.lo = 19U;\n\
             pkt.bf_first.hi = 1023U;\n\
             pkt.bf_first.val = 99U;\n\
             pkt.packed_u2.a = 0x1122334455667788ULL;\n\
             pkt.floor_s.x = 1.5;\n\
             pkt.floor_ps.x = 2.5;\n\
             pkt.floor_u.d = 3.5;\n\
             pkt.floor_tu.tag = 1ULL;\n\
             pkt.floor_tu.payload.v = 4.5;\n\
             pkt.big_s = BigSigned_Min;\n\
             pkt.big_u = BigUnsigned_Max;\n\
             pkt.packed_tu.tag = 1U;\n\
             pkt.packed_tu.payload.buf[3] = 0xAAU;\n\
             if (strlen(ZAUDIT_ABI_HASH) != 64U) return 1;\n\
             if (pkt.inner.tag != 255U || pkt.inner.code != -300) return 2;\n\
             if (pkt.bf_first.lo != 19U || pkt.bf_first.val != 99U) return 3;\n\
             if (pkt.big_s != (-9223372036854775807LL - 1LL)) return 4;\n\
             if (pkt.big_u != 18446744073709551615ULL) return 5;\n\
             if (pkt.packed_u2.a != 0x1122334455667788ULL) return 6;\n\
             return 0;\n\
         }}\n",
        outer_l.size, outer_l.align, at_l.fields[0].offset, bf_l.fields[2].offset
    );
    fs::write(&c_src_path, &c_driver)?;

    let mut c_compilers = vec!["cc"];
    if compiler_available("clang") {
        c_compilers.push("clang");
    }
    for compiler in c_compilers {
        let bin = tmp.path().join(format!("verify_c11_{compiler}"));
        compile_and_run_tu(compiler, "-std=c11", &c_src_path, &bin, true)?;
    }

    // 2. Real C++11 compilation under BOTH `c++` (G++) and `clang++` with strict `-pedantic -Werror`.
    let (arena_cpp, spec_cpp, tids_cpp) = build_comprehensive_export_module(AbiStandard::Cpp11);
    let (cache_cpp, manifest_cpp) = plan_c_exports(&arena_cpp, &spec_cpp)?;
    let header_cpp = emit_c_header(&arena_cpp, &cache_cpp, &manifest_cpp)?;
    let outer_cpp = cache_cpp.get(tids_cpp[0]).ok_or("outer cpp layout")?;
    assert_eq!(
        (outer_l.size, outer_l.align),
        (outer_cpp.size, outer_cpp.align),
        "C11 and C++11 layouts must agree on every non-empty composite"
    );

    let cpp_hdr_path = tmp.path().join("zaudit_cpp11.h");
    fs::write(&cpp_hdr_path, &header_cpp)?;
    let cpp_src_path = tmp.path().join("verify_cpp11.cpp");
    let cpp_driver = format!(
        "#include \"zaudit_cpp11.h\"\n\
         #include <cstring>\n\
         ZAUDIT_LAYOUT(OuterPacket, {}, {});\n\
         ZAUDIT_LAYOUT(PackedU2, 8, 4);\n\
         ZAUDIT_LAYOUT(FloorAlignStruct, 8, 8);\n\
         ZAUDIT_LAYOUT(FloorAlignPackedStruct, 8, 4);\n\
         ZAUDIT_LAYOUT(FloorAlignUnion, 8, 8);\n\
         ZAUDIT_LAYOUT(FloorAlignTagged, 16, 8);\n\
         ZAUDIT_FIELD(AtFirst, val, {});\n\
         ZAUDIT_FIELD(BfFirst, val, {});\n\
         int main() {{\n\
             OuterPacket pkt;\n\
             std::memset(&pkt, 0, sizeof(pkt));\n\
             pkt.inner.tag = Color_Blue;\n\
             pkt.inner.code = ShortCode_Pos;\n\
             pkt.packed_u2.a = 0x1122334455667788ULL;\n\
             pkt.floor_s.x = 1.5;\n\
             pkt.floor_ps.x = 2.5;\n\
             pkt.floor_u.d = 3.5;\n\
             pkt.floor_tu.tag = 1ULL;\n\
             pkt.floor_tu.payload.v = 4.5;\n\
             pkt.big_s = BigSigned_Pos;\n\
             pkt.big_u = BigUnsigned_Max;\n\
             if (std::strlen(ZAUDIT_ABI_HASH) != 64U) return 1;\n\
             return (pkt.inner.tag == Color_Blue && pkt.inner.code == ShortCode_Pos && pkt.packed_u2.a == 0x1122334455667788ULL) ? 0 : 2;\n\
         }}\n",
        outer_cpp.size, outer_cpp.align, at_l.fields[0].offset, bf_l.fields[2].offset
    );
    fs::write(&cpp_src_path, &cpp_driver)?;

    let mut cpp_compilers = vec!["c++"];
    if compiler_available("clang++") {
        cpp_compilers.push("clang++");
    }
    for compiler in cpp_compilers {
        let bin = tmp.path().join(format!("verify_cpp11_{compiler}"));
        compile_and_run_tu(compiler, "-std=c++11", &cpp_src_path, &bin, true)?;
    }

    // 3. Adversarial negative controls: tampered sizeof, offsetof, and alignof MUST fail compilation!
    let wrong_size = header_c.replacen(
        &format!("sizeof(struct OuterPacket) == {}", outer_l.size),
        &format!("sizeof(struct OuterPacket) == {}", outer_l.size + 1),
        1,
    );
    assert_ne!(wrong_size, header_c, "tamper sizeof must mutate header");
    let bad_sz_h = tmp.path().join("bad_sz.h");
    fs::write(&bad_sz_h, &wrong_size)?;
    let bad_sz_c = tmp.path().join("bad_sz.c");
    fs::write(
        &bad_sz_c,
        "#include \"bad_sz.h\"\nint main(void){return 0;}\n",
    )?;
    compile_and_run_tu(
        "cc",
        "-std=c11",
        &bad_sz_c,
        &tmp.path().join("bad_sz"),
        false,
    )?;

    let wrong_off = header_c.replacen(
        "offsetof(struct AtFirst, val) == 8",
        "offsetof(struct AtFirst, val) == 9",
        1,
    );
    assert_ne!(wrong_off, header_c, "tamper offsetof must mutate header");
    let bad_off_h = tmp.path().join("bad_off.h");
    fs::write(&bad_off_h, &wrong_off)?;
    let bad_off_c = tmp.path().join("bad_off.c");
    fs::write(
        &bad_off_c,
        "#include \"bad_off.h\"\nint main(void){return 0;}\n",
    )?;
    let off_cc = if compiler_available("clang") {
        "clang"
    } else {
        "cc"
    };
    compile_and_run_tu(
        off_cc,
        "-std=c11",
        &bad_off_c,
        &tmp.path().join("bad_off"),
        false,
    )?;

    let wrong_align = header_cpp.replacen(
        "alignof(ComplexWire) == 32",
        "alignof(ComplexWire) == 64",
        1,
    );
    assert_ne!(wrong_align, header_cpp, "tamper alignof must mutate header");
    let bad_al_h = tmp.path().join("bad_al.h");
    fs::write(&bad_al_h, &wrong_align)?;
    let bad_al_cpp = tmp.path().join("bad_al.cpp");
    fs::write(
        &bad_al_cpp,
        "#include \"bad_al.h\"\nint main(){return 0;}\n",
    )?;
    compile_and_run_tu(
        "c++",
        "-std=c++11",
        &bad_al_cpp,
        &tmp.path().join("bad_al"),
        false,
    )?;

    // 4. Cross-verify `zed_check::ffi::check_unit_ffi` AST layout & `@erased` zero-byte invariance.
    let zed_src = r#"
@foreign
struct Ring {}

@foreign
@erased(ghost)
struct Packet {
    tag: u8 = 0,
    local ghost: int = 0,
    val: u64 = 0,
    data: [u32; 4] = [0, 0, 0, 0]
}

@foreign("uringshim", "ring_submit")
ringSubmit: (ring: Ptr(Ring), pkt: Packet) -> i32 | #lost;

@export("c")
addC(a: i32, b: i32) -> i32 = a + b;
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), zed_src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let rep = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(
        rep.is_ok(),
        "unexpected FFI violations: {:?}",
        rep.violations
    );
    let pkt_sym = interner.intern("Packet");
    let ghost_sym = interner.intern("ghost");
    assert_eq!(rep.struct_size_align(pkt_sym), Some((32, 8)));
    assert!(rep.is_struct_field_erased(pkt_sym, ghost_sym));
    assert!(rep.is_verified_import(interner.intern("ringSubmit")));
    assert!(rep.is_verified_export(interner.intern("addC")));
    Ok(())
}

#[test]
fn sealed_object_boundary_native_note_dt_needed_and_variants_audit() -> TestRes {
    let tmp = TempDirGuard::new("sealed_native")?;

    // 1. Compile a real Zed module to both relocatable `.o` AND stripped standalone AOT ELF (< 1 MB).
    let src = "double_it(x: int) -> int = x * 2;\nmain() -> int = double_it(21);\n";
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty() && !staged.typed.has_errors());
    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let atoms = AtomTable::from_interner(&mut interner);
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;

    // Audit relocatable ELF `.o` symbols for zero compiler-symbol leaks and zero host rpaths.
    let obj_syms = extract_elf_symbol_records(&obj.bytes)?;
    assert!(!obj_syms.is_empty());
    for sym in &obj_syms {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.to_ascii_lowercase().contains(bad),
                "compiler symbol `{}` leaked into relocatable object",
                sym.name
            );
        }
    }
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let exe_path = tmp.path().join("sealed_demo");
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in &info.defined {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.to_ascii_lowercase().contains(bad),
                "compiler symbol `{}` leaked into stripped AOT ELF",
                sym.name
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run_out = Command::new(&linked.path).output()?;
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8(run_out.stdout)?.trim(), "int:42");

    // 2. Sealed Object Boundary allowlist + adversarial rejections.
    let policy = SealedBoundaryPolicy::with_standard_os_abi(
        ["zaudit_analyze".to_owned()],
        ["foreign_hash".to_owned()],
    );
    let clean_syms = vec![
        ObjectSymbolRecord {
            name: "zaudit_analyze".into(),
            binding: SymbolBinding::Global,
            visibility: SymbolVisibility::Default,
            is_defined: true,
        },
        ObjectSymbolRecord {
            name: "foreign_hash".into(),
            binding: SymbolBinding::Global,
            visibility: SymbolVisibility::Default,
            is_defined: false,
        },
        ObjectSymbolRecord {
            name: "malloc".into(),
            binding: SymbolBinding::Global,
            visibility: SymbolVisibility::Default,
            is_defined: false,
        },
        ObjectSymbolRecord {
            name: "zed_rt_heap_alloc".into(),
            binding: SymbolBinding::Local,
            visibility: SymbolVisibility::Default,
            is_defined: true,
        },
    ];
    let seal_rep = audit_sealed_object_symbols(&clean_syms, &policy)?;
    assert_eq!(seal_rep.verified_exports, vec!["zaudit_analyze"]);
    assert_eq!(seal_rep.localized_internal_count, 1);

    // Adversarial: defined STB_WEAK override, unlocalized zed_rt_*, STV_HIDDEN, undeclared import, compiler leak.
    let weak_def = vec![ObjectSymbolRecord {
        name: "zaudit_analyze".into(),
        binding: SymbolBinding::Weak,
        visibility: SymbolVisibility::Default,
        is_defined: true,
    }];
    assert!(matches!(
        audit_sealed_object_symbols(&weak_def, &policy),
        Err(FfiCallError::WeakSymbolOverride { .. })
    ));

    let leaked_rt = vec![ObjectSymbolRecord {
        name: "zed_rt_alloc".into(),
        binding: SymbolBinding::Global,
        visibility: SymbolVisibility::Default,
        is_defined: true,
    }];
    assert!(matches!(
        audit_sealed_object_symbols(&leaked_rt, &policy),
        Err(FfiCallError::UnlocalizedRuntimeSymbol { .. })
    ));

    let hidden_global = vec![ObjectSymbolRecord {
        name: "internal_helper".into(),
        binding: SymbolBinding::Global,
        visibility: SymbolVisibility::Hidden,
        is_defined: true,
    }];
    assert!(matches!(
        audit_sealed_object_symbols(&hidden_global, &policy),
        Err(FfiCallError::InsufficientLocalization { .. })
    ));

    let undeclared_imp = vec![ObjectSymbolRecord {
        name: "sneaky_dlopen".into(),
        binding: SymbolBinding::Global,
        visibility: SymbolVisibility::Default,
        is_defined: false,
    }];
    assert!(matches!(
        audit_sealed_object_symbols(&undeclared_imp, &policy),
        Err(FfiCallError::UndeclaredImportSymbol { .. })
    ));

    let compiler_leak = vec![ObjectSymbolRecord {
        name: "zed_check_internal_sym".into(),
        binding: SymbolBinding::Local,
        visibility: SymbolVisibility::Default,
        is_defined: true,
    }];
    assert!(matches!(
        audit_sealed_object_symbols(&compiler_leak, &policy),
        Err(FfiCallError::CompilerSymbolLeak { .. })
    ));

    // Host-path leak checks for cross-target link plans.
    assert!(audit_link_plan_paths(&["-Wl,-rpath,$ORIGIN/lib".into(), "-lm".into()]).is_ok());
    for bad_args in [
        vec!["-L".into(), "/usr/local/lib".into()],
        vec!["-Wl,-rpath,/opt/vendor/lib".into()],
        vec![
            "-Xlinker".into(),
            "-rpath".into(),
            "-Xlinker".into(),
            "/tmp/host".into(),
        ],
        vec!["-L../escape".into()],
    ] {
        assert!(
            matches!(
                audit_link_plan_paths(&bad_args),
                Err(FfiCallError::HostPathLeak { .. })
            ),
            "expected HostPathLeak for {bad_args:?}"
        );
    }

    // 3. Build TWO real ELF shared libraries (`libzleaf.so`, `libztop.so -> libzleaf.so -> libc.so.6`)
    //    and verify real ELF `DT_NEEDED` parsing + `NativeBundleLock` + `.note.zed.native` round-trip!
    let leaf_c = tmp.path().join("leaf.c");
    fs::write(&leaf_c, "int zleaf_add(int a, int b) { return a + b; }\n")?;
    let leaf_so = tmp.path().join("libzleaf.so");
    let st_leaf = Command::new("cc")
        .args([
            "-std=c11",
            "-shared",
            "-fPIC",
            "-Wl,-soname,libzleaf.so",
            leaf_c.to_str().ok_or("utf8")?,
            "-o",
            leaf_so.to_str().ok_or("utf8")?,
        ])
        .output()?;
    assert!(st_leaf.status.success(), "build libzleaf.so failed");

    let top_c = tmp.path().join("top.c");
    fs::write(
        &top_c,
        "extern int zleaf_add(int a, int b);\nint ztop_calc(int x) { return zleaf_add(x, 10); }\n",
    )?;
    let top_so = tmp.path().join("libztop.so");
    let st_top = Command::new("cc")
        .args([
            "-std=c11",
            "-shared",
            "-fPIC",
            "-Wl,-soname,libztop.so",
            "-Wl,--no-as-needed",
            top_c.to_str().ok_or("utf8")?,
            "-L",
            tmp.path().to_str().ok_or("utf8")?,
            "-lzleaf",
            "-o",
            top_so.to_str().ok_or("utf8")?,
        ])
        .output()?;
    assert!(st_top.status.success(), "build libztop.so failed");

    let leaf_bytes = fs::read(&leaf_so)?;
    let top_bytes = fs::read(&top_so)?;
    let top_needed = extract_elf_dt_needed(&top_bytes)?;
    assert!(
        top_needed.iter().any(|s| s == "libzleaf.so"),
        "expected real ELF DT_NEEDED `libzleaf.so`, got {top_needed:?}"
    );
    // Verify real `audit_sealed_elf_bytes` fails closed on unallowed dynamic exports in raw `.so`.
    assert!(audit_sealed_elf_bytes(&top_bytes, &policy).is_err());

    let mut lock = NativeBundleLock::new();
    lock.insert(NativePinEntry {
        target: "x86_64-linux".into(),
        library: "libztop.so".into(),
        digest: hash_native_bytes(&top_bytes),
    })?;
    lock.insert(NativePinEntry {
        target: "x86_64-linux".into(),
        library: "libzleaf.so".into(),
        digest: hash_native_bytes(&leaf_bytes),
    })?;
    let lock_text = format_native_bundle_lock(&lock);
    let reparsed = parse_native_bundle_lock(&lock_text)?;
    assert_eq!(reparsed, lock);

    let mut artifacts = BTreeMap::new();
    artifacts.insert(
        "libztop.so".into(),
        NativeLibraryArtifact::from_elf("libztop.so", top_bytes.clone()),
    );
    artifacts.insert(
        "libzleaf.so".into(),
        NativeLibraryArtifact::from_elf("libzleaf.so", leaf_bytes.clone()),
    );

    let closure = audit_dt_needed_closure(
        "x86_64-linux",
        &["libztop.so".into()],
        &artifacts,
        &reparsed,
        NativeAuditMode::Strict,
        true,
    )?;
    assert!(closure.entries.len() >= 2);
    assert!(closure.entries.iter().any(|e| e.soname == "libztop.so"));
    assert!(closure.entries.iter().any(|e| e.soname == "libzleaf.so"));

    // Embed real `.note.zed.native` ELF section and verify strict round-trip + tamper detection.
    let note_payload = NativeNotePayload::new(closure.closure_digest, true);
    let note_elf =
        build_native_note_elf_object(host_elf_arch(), ElfEndianness::Little, note_payload)?;
    let verified_note = extract_and_verify_native_note(&note_elf, closure.closure_digest)?;
    assert_eq!(verified_note, note_payload);
    assert!(verified_note.is_strict());

    // Tampered expected digest MUST fail closed.
    let wrong_digest = hash_native_bytes(b"tampered-closure");
    assert!(matches!(
        extract_and_verify_native_note(&note_elf, wrong_digest),
        Err(FfiCallError::InvalidNativeNote(_))
    ));
    // Missing `.note.zed.native` section in plain AOT ELF MUST fail closed.
    assert!(matches!(
        extract_and_verify_native_note(&elf_bytes, closure.closure_digest),
        Err(FfiCallError::InvalidNativeNote(_))
    ));
    // Unpinned transitive `DT_NEEDED` under `NativeAuditMode::Strict` MUST fail closed.
    let mut partial_lock = NativeBundleLock::new();
    partial_lock.insert(NativePinEntry {
        target: "x86_64-linux".into(),
        library: "libztop.so".into(),
        digest: hash_native_bytes(&top_bytes),
    })?;
    assert!(matches!(
        audit_dt_needed_closure(
            "x86_64-linux",
            &["libztop.so".into()],
            &artifacts,
            &partial_lock,
            NativeAuditMode::Strict,
            true,
        ),
        Err(FfiCallError::UnpinnedNativeLibrary { .. })
    ));

    // 4. Zero-`#ifdef` `variants = "..."` directory resolution, symlink-escape & parity checks.
    let pkg_root = tmp.path().join("pkg");
    let lin_dir = pkg_root.join("os/linux");
    let mac_dir = pkg_root.join("os/macos");
    let outside_dir = tmp.path().join("outside");
    fs::create_dir_all(&lin_dir)?;
    fs::create_dir_all(&mac_dir)?;
    fs::create_dir_all(&outside_dir)?;
    symlink(&outside_dir, pkg_root.join("os/escape"))?;

    let vspec = r#"variants = "x86_64-linux = os/linux, aarch64-macos = os/macos;";"#;
    let table = parse_variants_spec(vspec)?;
    assert_eq!(parse_variants_spec(&format_variants_spec(&table))?, table);
    let resolved = resolve_variant_dir(&pkg_root, &table, "x86_64-linux")?;
    assert_eq!(resolved.canonical_dir, fs::canonicalize(&lin_dir)?);

    // Path traversal & symlink escape MUST fail closed.
    assert!(parse_variants_spec(r#"variants = "x86_64-linux = ../outside;";"#).is_err());
    let esc_table = parse_variants_spec(r#"variants = "x86_64-linux = os/escape;";"#)?;
    assert!(resolve_variant_dir(&pkg_root, &esc_table, "x86_64-linux").is_err());

    // Interface parity across variants: matching passes, mismatched signature fails closed.
    let mut h = Hasher::new(Domain::Type);
    h.write_str("fn_sig_v1");
    let sig_a = h.finish();
    let mut h2 = Hasher::new(Domain::Type);
    h2.write_str("fn_sig_v2");
    let sig_b = h2.finish();

    let req_sigs = vec![VariantExportSig {
        name: "poll_io".into(),
        signature_hash: sig_a,
    }];
    let ok_sigs = vec![VariantExportSig {
        name: "poll_io".into(),
        signature_hash: sig_a,
    }];
    let bad_sigs = vec![VariantExportSig {
        name: "poll_io".into(),
        signature_hash: sig_b,
    }];
    verify_variant_interface_parity("x86_64-linux", &req_sigs, &ok_sigs)?;
    let v_digest =
        compute_variant_manifest_digest("x86_64-linux", vspec.as_bytes(), b"linux-variant");
    assert_eq!(v_digest.to_hex().len(), 64);
    assert!(verify_variant_interface_parity("aarch64-macos", &req_sigs, &bad_sigs).is_err());
    Ok(())
}
