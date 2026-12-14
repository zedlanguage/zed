//! Consolidated coverage closure tests (Batch B: pure_zed_be, unit_link/interp, prelude).
#![forbid(unsafe_code)]

use std::fs;
use std::path::Path;

use zed_syntax::SyntaxMode;

use crate::agent_targets_triples::ReleaseTargetTriple;
use crate::audit_cross_binary;
use crate::oracle::TempDirGuard;
use crate::prelude::{
    compile_source_with_prelude_interface, embedded_prelude_exports, embedded_prelude_hash,
    prepare_source_with_custom_interface, prepare_source_with_interface,
    prepare_source_with_prelude,
};
use crate::prelude_scan::might_reference_prelude_interface;
use crate::pure_zed_be::{
    PureZedArch, PureZedBeError, PureZedCompilerOrigin, PureZedConfig, PureZedObjectFormat, arm64,
    cache, link,
};
use crate::{CompileConfig, PackageConfig, compile_workspace_file};
use zed_resolve::PreludeInterface;

fn put_u16(buf: &mut [u8], o: usize, v: u16) {
    buf[o..o + 2].copy_from_slice(&v.to_le_bytes());
}

fn put_u32(buf: &mut [u8], o: usize, v: u32) {
    buf[o..o + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u32_be(buf: &mut [u8], o: usize, v: u32) {
    buf[o..o + 4].copy_from_slice(&v.to_be_bytes());
}

fn put_u64(buf: &mut [u8], o: usize, v: u64) {
    buf[o..o + 8].copy_from_slice(&v.to_le_bytes());
}

fn make_valid_elf64(a64: bool) -> Vec<u8> {
    let mut b = vec![0u8; 256];
    b[..4].copy_from_slice(b"\x7fELF");
    b[4] = 2;
    b[5] = 1;
    b[6] = 1;
    put_u16(&mut b, 16, 2);
    put_u32(&mut b, 20, 1);
    put_u16(&mut b, 52, 64);
    put_u16(&mut b, 18, if a64 { 183 } else { 62 });
    put_u64(&mut b, 32, 64);
    put_u16(&mut b, 54, 56);
    put_u16(&mut b, 56, 1);
    put_u32(&mut b, 64, 1);
    put_u32(&mut b, 68, 5);
    put_u64(&mut b, 72, 0);
    put_u64(&mut b, 96, 128);
    put_u64(&mut b, 112, if a64 { 65_536 } else { 4_096 });
    b
}

fn make_valid_macho64(a64: bool) -> Vec<u8> {
    let page = if a64 { 16_384u64 } else { 4_096u64 };
    let mut b = vec![0u8; 512];
    put_u32(&mut b, 0, 0xFEED_FACF);
    put_u32(&mut b, 4, if a64 { 0x0100_000C } else { 0x0100_0007 });
    put_u32(&mut b, 16, 6);
    let mut off = 32usize;
    // 1. LC_SEGMENT_64 (72 bytes)
    put_u32(&mut b, off, 0x19);
    put_u32(&mut b, off + 4, 72);
    put_u64(&mut b, off + 24, page);
    put_u64(&mut b, off + 32, page);
    put_u64(&mut b, off + 40, 0);
    put_u64(&mut b, off + 48, 256);
    off += 72;
    // 2. LC_MAIN (24 bytes)
    put_u32(&mut b, off, 0x8000_0028);
    put_u32(&mut b, off + 4, 24);
    put_u64(&mut b, off + 8, 64);
    off += 24;
    // 3. LC_LOAD_DYLIB (48 bytes)
    put_u32(&mut b, off, 0x0C);
    put_u32(&mut b, off + 4, 48);
    let dylib = b"/usr/lib/libSystem.B.dylib";
    b[off + 16..off + 16 + dylib.len()].copy_from_slice(dylib);
    off += 48;
    // 4. LC_DYLD_CHAINED_FIXUPS (16 bytes) -> points to 256..296
    put_u32(&mut b, off, 0x8000_0034);
    put_u32(&mut b, off + 4, 16);
    put_u32(&mut b, off + 8, 256);
    put_u32(&mut b, off + 12, 40);
    off += 16;
    // 5. LC_CODE_SIGNATURE (16 bytes) -> points to 320..448
    put_u32(&mut b, off, 0x1D);
    put_u32(&mut b, off + 4, 16);
    put_u32(&mut b, off + 8, 320);
    put_u32(&mut b, off + 12, 128);
    off += 16;
    // 6. Unknown load command (8 bytes)
    put_u32(&mut b, off, 0x99);
    put_u32(&mut b, off + 4, 8);
    off += 8;
    put_u32(&mut b, 20, (off - 32) as u32);
    // Fixups payload at 256..296
    put_u32(&mut b, 256 + 8, 28);
    put_u32(&mut b, 256 + 12, 32);
    put_u32(&mut b, 256 + 16, 1);
    put_u32(&mut b, 256 + 28, 0);
    b[256 + 32..256 + 37].copy_from_slice(b"_exit");
    // CodeSignature at 320..448
    put_u32_be(&mut b, 320, 0xFADE_0CC0);
    put_u32_be(&mut b, 340, 0xFADE_0C02);
    put_u32_be(&mut b, 340 + 32, 320);
    b[340 + 36] = 32;
    b[340 + 37] = 2;
    b[340 + 39] = 12;
    b
}

fn make_valid_pe32plus(a64: bool) -> Vec<u8> {
    let mut b = vec![0u8; 512];
    b[..2].copy_from_slice(b"MZ");
    let pe = 0x40usize;
    put_u32(&mut b, 0x3C, pe as u32);
    b[pe..pe + 4].copy_from_slice(b"PE\0\0");
    put_u16(&mut b, pe + 4, if a64 { 0xAA64 } else { 0x8664 });
    put_u16(&mut b, pe + 6, 3);
    let opt = pe + 24;
    let opt_sz = 160usize;
    put_u16(&mut b, pe + 20, opt_sz as u16);
    put_u16(&mut b, opt, 0x020B);
    put_u32(&mut b, opt + 32, 4_096);
    put_u32(&mut b, opt + 36, 512);
    put_u32(&mut b, opt + 120, 0x2010);
    put_u32(&mut b, opt + 136, 0x3000);
    put_u32(&mut b, opt + 140, 24);
    let tbl = opt + opt_sz;
    let secs: [(&[u8], u32, u32); 3] = [
        (b".text\0\0\0", 0x1000, 64),
        (b".rdata\0\0", 0x2000, 128),
        (b".pdata\0\0", 0x3000, 24),
    ];
    for (i, (nm, va, vsz)) in secs.iter().enumerate() {
        let s = tbl + i * 40;
        b[s..s + 8].copy_from_slice(nm);
        put_u32(&mut b, s + 8, *vsz);
        put_u32(&mut b, s + 12, *va);
        put_u32(&mut b, s + 16, 16);
        put_u32(&mut b, s + 20, 480);
    }
    b
}

#[test]
fn cov_b_pure_zed_cross_audit_all_targets_and_errors() {
    use ReleaseTargetTriple as T;
    // ELF64 x86_64 and aarch64
    for (triple, a64) in [(T::X86_64Linux, false), (T::Aarch64Linux, true)] {
        let ok = make_valid_elf64(a64);
        assert!(audit_cross_binary(triple, &ok).is_ok());
        assert!(audit_cross_binary(triple, b"short").is_err());
        let mut bad_ph = ok.clone();
        put_u16(&mut bad_ph, 56, 0);
        assert!(audit_cross_binary(triple, &bad_ph).is_err());
        let mut bad_align = ok.clone();
        put_u64(&mut bad_align, 112, 16);
        assert!(audit_cross_binary(triple, &bad_align).is_err());
        let mut no_exec = ok.clone();
        put_u32(&mut no_exec, 68, 4);
        assert!(audit_cross_binary(triple, &no_exec).is_err());
    }
    // Mach-O 64 x86_64 and aarch64
    for (triple, a64) in [(T::X86_64Macos, false), (T::Aarch64Macos, true)] {
        let ok = make_valid_macho64(a64);
        assert!(audit_cross_binary(triple, &ok).is_ok());
        assert!(audit_cross_binary(triple, b"short").is_err());
        let mut bad_cmds = ok.clone();
        put_u32(&mut bad_cmds, 16, 0);
        assert!(audit_cross_binary(triple, &bad_cmds).is_err());
        let mut trunc_cmd = ok.clone();
        put_u32(&mut trunc_cmd, 20, 4);
        assert!(audit_cross_binary(triple, &trunc_cmd).is_err());
        let mut bad_sz = ok.clone();
        put_u32(&mut bad_sz, 36, 4);
        assert!(audit_cross_binary(triple, &bad_sz).is_err());
        let mut bad_seg = ok.clone();
        put_u64(&mut bad_seg, 32 + 24, 1);
        assert!(audit_cross_binary(triple, &bad_seg).is_err());
        let mut bad_main = ok.clone();
        put_u64(&mut bad_main, 32 + 72 + 8, 9999);
        assert!(audit_cross_binary(triple, &bad_main).is_err());
        let mut bad_fix_oob = ok.clone();
        put_u32(&mut bad_fix_oob, 32 + 72 + 24 + 48 + 12, 10);
        assert!(audit_cross_binary(triple, &bad_fix_oob).is_err());
        let mut bad_fix_tbl = ok.clone();
        put_u32(&mut bad_fix_tbl, 256 + 16, 999);
        assert!(audit_cross_binary(triple, &bad_fix_tbl).is_err());
        let mut bad_fix_sym = ok.clone();
        bad_fix_sym[256 + 32] = b'x';
        assert!(audit_cross_binary(triple, &bad_fix_sym).is_err());
        let mut bad_cs_off = ok.clone();
        put_u32(&mut bad_cs_off, 32 + 72 + 24 + 48 + 16 + 8, 321);
        assert!(audit_cross_binary(triple, &bad_cs_off).is_err());
        let mut bad_cd = ok.clone();
        put_u32_be(&mut bad_cd, 320, 0x1234);
        assert!(audit_cross_binary(triple, &bad_cd).is_err());
        let mut no_cs = ok.clone();
        put_u32(&mut no_cs, 32 + 72 + 24 + 48 + 16, 0x99);
        assert!(audit_cross_binary(triple, &no_cs).is_err());
        let mut no_dylib = ok.clone();
        no_dylib[32 + 72 + 24 + 16] = b'X';
        assert!(audit_cross_binary(triple, &no_dylib).is_err());
    }
}

#[test]
fn cov_b_pure_zed_cross_audit_pe_and_wasm() {
    use ReleaseTargetTriple as T;
    // PE32+ x86_64 and aarch64
    for (triple, a64) in [(T::X86_64Windows, false), (T::Aarch64Windows, true)] {
        let ok = make_valid_pe32plus(a64);
        assert!(audit_cross_binary(triple, &ok).is_ok());
        assert!(audit_cross_binary(triple, b"short").is_err());
        let mut bad_sig = ok.clone();
        bad_sig[0x40] = b'X';
        assert!(audit_cross_binary(triple, &bad_sig).is_err());
        let mut bad_align = ok.clone();
        put_u32(&mut bad_align, 0x40 + 24 + 32, 1024);
        assert!(audit_cross_binary(triple, &bad_align).is_err());
        let mut bad_nsecs = ok.clone();
        put_u16(&mut bad_nsecs, 0x40 + 6, 0);
        assert!(audit_cross_binary(triple, &bad_nsecs).is_err());
        let mut bad_va = ok.clone();
        put_u32(&mut bad_va, 0x40 + 24 + 160 + 12, 123);
        assert!(audit_cross_binary(triple, &bad_va).is_err());
        let mut no_pdata = ok.clone();
        no_pdata[0x40 + 24 + 160 + 80] = b'X';
        assert!(audit_cross_binary(triple, &no_pdata).is_err());
        let mut bad_rva = ok.clone();
        put_u32(&mut bad_rva, 0x40 + 24 + 136, 0x9000);
        assert!(audit_cross_binary(triple, &bad_rva).is_err());
    }
    // Wasm32-WASI
    let mut wasm = b"\x00asm\x01\x00\x00\x00".to_vec();
    wasm.extend_from_slice(b"wasi_snapshot_preview1");
    assert!(audit_cross_binary(T::Wasm32Wasi, &wasm).is_ok());
    assert!(audit_cross_binary(T::Wasm32Wasi, b"\x00asm").is_err());
}

#[test]
fn cov_b_pure_zed_be_arm64_link_cache_and_errors() {
    assert_eq!(PureZedArch::X86_64.as_str(), "x86_64");
    assert_eq!(PureZedArch::Aarch64.as_str(), "aarch64");
    assert_eq!(PureZedObjectFormat::Elf64.as_str(), "elf64");
    assert_eq!(PureZedObjectFormat::MachO64.as_str(), "macho64");

    let tmp = TempDirGuard::new("cov_b_pure_zed").unwrap();
    // arm64 validation error branches
    assert!(arm64::validate_arm64_object(b"bad".to_vec(), PureZedObjectFormat::Elf64).is_err());
    assert!(arm64::validate_arm64_object(b"bad".to_vec(), PureZedObjectFormat::MachO64).is_err());
    let mut good_a64_elf = vec![0u8; 64];
    good_a64_elf[..4].copy_from_slice(b"\x7fELF");
    good_a64_elf[4] = 2;
    good_a64_elf[5] = 1;
    put_u16(&mut good_a64_elf, 16, 1);
    put_u16(&mut good_a64_elf, 18, 183);
    assert!(arm64::validate_arm64_object(good_a64_elf, PureZedObjectFormat::Elf64).is_ok());
    let mut good_a64_macho = vec![0u8; 32];
    put_u32(&mut good_a64_macho, 0, 0xFEED_FACF);
    put_u32(&mut good_a64_macho, 4, 0x0100_000C);
    put_u32(&mut good_a64_macho, 12, 1);
    assert!(arm64::validate_arm64_object(good_a64_macho, PureZedObjectFormat::MachO64).is_ok());
    assert!(link::audit_standalone_elf_bytes(b"short", None, true).is_err());

    // Cache discovery & copy_tree_io error branches
    assert!(matches!(
        cache::discover_pure_zed_root_in_seeds(None, &[tmp.dir.join("absent")]),
        Err(PureZedBeError::CompilerNotFound(_))
    ));
    assert!(cache::compute_pure_zed_compiler_fingerprint(&tmp.dir).is_err());
    assert!(cache::stage_combined_compiler_workspace(&tmp.dir).is_err());
    assert!(cache::copy_tree_io(&tmp.dir.join("absent"), &tmp.dir.join("dst")).is_err());
    let reg = tmp.dir.join("reg.txt");
    fs::write(&reg, b"x").unwrap();
    let src_dir = tmp.dir.join("src_dir");
    fs::create_dir_all(&src_dir).unwrap();
    fs::write(src_dir.join("a.zed"), "a() -> int = 1;\n").unwrap();
    assert!(cache::copy_tree_io(&src_dir, &reg).is_err());
}

#[test]
fn cov_b_pure_zed_link_c_obj_and_archives() {
    let tmp = TempDirGuard::new("cov_b_pure_zed").unwrap();
    let reg = tmp.dir.join("reg");
    fs::write(&reg, "x").unwrap();
    // Build a real C object file and exercise static/shared/exe link helpers
    let c_src = tmp.dir.join("t.c");
    let obj_path = tmp.dir.join("t.o");
    fs::write(
        &c_src,
        "int zed_c_fn(int x) { return x + 1; }\nint main(void) { return 0; }\n",
    )
    .unwrap();
    let cc_ok = std::process::Command::new("cc")
        .args(["-c", "-fPIC"])
        .arg(&c_src)
        .arg("-o")
        .arg(&obj_path)
        .status()
        .map(|s| s.success())
        .unwrap_or(false);
    let obj_bytes_opt = if cc_ok {
        Some(fs::read(&obj_path).unwrap())
    } else {
        None
    };

    // Minimal synthetic stage1 cache test (bootstrap_stage2: false -> fast!)
    check_mini_root_cache(&tmp, &reg, obj_bytes_opt);
}

fn check_mini_root_cache(
    tmp: &TempDirGuard,
    reg: &std::path::Path,
    obj_bytes_opt: Option<Vec<u8>>,
) {
    let mini_root = tmp.dir.join("mini_repo");
    for rel in [
        "zed/selfhost/span",
        "zed/selfhost/intern",
        "zed/selfhost/hash",
        "zed/selfhost/ds",
        "zed/selfhost/syntax",
        "zed/selfhost/stage1_driver",
        "zed/backend/x64_full",
        "zed/backend/arm64_full",
    ] {
        fs::create_dir_all(mini_root.join(rel)).unwrap();
    }
    let real_root = cache::discover_pure_zed_root().unwrap();
    fs::write(
        mini_root.join("zed/selfhost/stage1_driver/zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    fs::copy(
        real_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
        mini_root.join("zed/selfhost/stage1_driver/rt_shim.c"),
    )
    .unwrap();
    fs::write(
        mini_root.join("zed/selfhost/stage1_driver/main.zed"),
        "main(m: MainArgs) -> int = 0;\n",
    )
    .unwrap();
    fs::write(
        mini_root.join("zed/backend/x64_full/elf64.zed"),
        "f() -> int = 1;\n",
    )
    .unwrap();
    fs::write(
        mini_root.join("zed/backend/arm64_full/suite.zed"),
        "g() -> int = 1;\n",
    )
    .unwrap();
    let mini_cache = tmp.dir.join("mini_cache");
    let cfg = PureZedConfig {
        cache_dir: Some(mini_cache),
        bootstrap_stage2: false,
        ..PureZedConfig::default()
    };
    let s1 = cache::discover_or_build_compiler_at_root(&mini_root, &cfg).unwrap();
    assert_eq!(s1.origin, PureZedCompilerOrigin::BuiltStage1);
    let s1_hit = cache::discover_or_build_compiler_at_root(&mini_root, &cfg).unwrap();
    assert_eq!(s1_hit.origin, PureZedCompilerOrigin::CachedStage1);
    let _ = Path::new(&s1.compiler_bin);
    if let Some(obj_bytes) = obj_bytes_opt {
        let obj_out = crate::pure_zed_be::PureZedObjectOutput {
            arch: PureZedArch::X86_64,
            format: PureZedObjectFormat::Elf64,
            bytes: obj_bytes,
            compiler_origin: Some(s1.origin),
            compiler_bin: Some(s1.compiler_bin.clone()),
            defined_symbols: Vec::new(),
            undefined_symbols: Vec::new(),
            text_bytes: 0,
            rodata_bytes: 0,
        };
        let out_a = tmp.dir.join("sub_a/libt.a");
        let out_so = tmp.dir.join("sub_so/libt.so");
        let _ = link::build_c_library_artifact(&obj_out, &out_a, &s1, &cfg);
        let _ = link::build_c_library_artifact(&obj_out, &out_so, &s1, &cfg);
        assert!(out_a.exists() && out_so.exists());
        let bad_dir = reg.join("impossible/out.a");
        assert!(link::build_c_library_artifact(&obj_out, &bad_dir, &s1, &cfg).is_err());
    }
}

#[test]
fn cov_b_unit_link_string_interpolation_and_prelude() {
    let tmp = TempDirGuard::new("cov_b_interp_ws").unwrap();
    fs::write(
        tmp.dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .unwrap();
    fs::write(
        tmp.dir.join("helper.zed"),
        "struct Boxed { v: int }\n\
         Utf8String(b: Boxed) -> Utf8String = \"B\";\n\
         Utf8String(n: int) -> Utf8String = \"I\";\n\
         Utf8String(x: bool) -> Utf8String = \"T\";\n\
         Utf8String(r: rat) -> Utf8String = \"R\";\n\
         Utf8String(f: f64) -> Utf8String = \"F\";\n\
         make_box(n: int) -> Boxed = { v: n };\n\
         greet(n: int, ok: bool, s: Utf8String) -> Utf8String = \"n=${n},ok=${ok},s=${s}\";\n",
    )
    .unwrap();
    fs::write(
        tmp.dir.join("main.zed"),
        "import helper.{Boxed, Utf8String, make_box, greet};\n\
         use_never(x: Never) -> Utf8String = \"nv=${x}\";\n\
         main() -> Utf8String {\n\
             b = make_box(7);\n\
             a = greet(1, true, \"hi\");\n\
             \"a=${a};b=${b};r=${1.5r};f=${2.5};nested=${3 + 4}\"\n\
         }\n",
    )
    .unwrap();
    let cw = compile_workspace_file(
        &tmp.dir.join("main.zed"),
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )
    .unwrap();
    assert!(
        !cw.has_errors(),
        "unexpected workspace errors: {}",
        cw.render_diagnostics(crate::DiagFormat::Plain)
    );
}

#[test]
fn cov_b_prelude_and_prelude_scan_edges() {
    // Prelude & prelude_scan coverage
    let h = embedded_prelude_hash();
    assert_ne!(h.as_bytes(), &[0u8; 32]);
    let exports = embedded_prelude_exports();
    assert!(!exports.is_empty());
    let prep = prepare_source_with_prelude("main() -> f64 = sin(1.0);\n", true);
    let _ = prep.prelude_used;
    let prep_none = prepare_source_with_prelude("main() -> int = 1 + 2;\n", true);
    assert!(!prep_none.prelude_used);
    let iface = PreludeInterface::from_units(
        &[(
            &["custom_p"][..],
            "custom_p.zed",
            "abs_v(x: int) -> int = if x < 0 { -x } else { x };\n",
        )],
        1,
    );
    assert!(might_reference_prelude_interface(
        "main() -> int = abs_v(-1);\n",
        &iface
    ));
    assert!(!might_reference_prelude_interface(
        "main() -> int = 42;\n",
        &iface
    ));
    let emb_iface = zed_resolve::build_embedded_prelude_interface();
    let p_if = prepare_source_with_interface(
        "main() -> int = abs(-3);\n",
        true,
        SyntaxMode::Legacy,
        &emb_iface,
    );
    let _ = p_if.prelude_used;
    let p_cust = prepare_source_with_custom_interface(
        "main() -> int = abs_v(-4);\n",
        true,
        SyntaxMode::Legacy,
        &iface,
        &["abs_v(x: int) -> int = if x < 0 { -x } else { x };\n"],
    );
    assert!(p_cust.prelude_used);
    let unit = compile_source_with_prelude_interface(
        "p.zed",
        "main() -> int = abs(-9);\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
        &emb_iface,
    )
    .unwrap();
    assert!(!unit.has_errors());
}
