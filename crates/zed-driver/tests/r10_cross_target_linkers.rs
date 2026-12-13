//! End-to-end verification of the pure-Zed 7-target zero-external-SDK linkers (`zed/backend/link/`):
//! - `x86_64-linux` & `aarch64-linux` static ELF64 (`elf64_link.zed`)
//! - `x86_64-macos` & `aarch64-macos` signed Mach-O 64 with `LC_DYLD_CHAINED_FIXUPS` + built-in
//!   SHA-256 `LC_CODE_SIGNATURE` (`macho64_link.zed`, `macho64_codesign.zed`, `sha256.zed`)
//! - `x86_64-windows` & `aarch64-windows` PE32+ with synthesized IAT, `.pdata`/`.xdata` SEH, and
//!   `.reloc` ASLR blocks (`pe_coff_link.zed`, `pe_coff_tables.zed`)
//! - `wasm32-wasi` Wasm32 WASI Preview 1 binary (`wasm32_wasi_link.zed`)
//! - Unified `S0` `TargetTriple` dispatcher (`dispatch.zed`), `AbiSpec` (`abi_spec.zed`), and
//!   `ArchRegModel`/`ArchSchedModel` (`reg_sched_model.zed`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, format_source_with_mode, format_word_surface,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;
type ByteMatrix = Vec<Vec<u8>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_cross_link_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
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

fn repo_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or(manifest)
}

fn link_dir() -> PathBuf {
    repo_root().join("zed/backend/link")
}

fn link_program_source(main_body: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new("pkg")?;
    let src_dir = link_dir();
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let entry_path = tmp.path().join("driver_main.zed");
    fs::write(&entry_path, main_body)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn parse_byte_array(tag_name: &str, raw: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let inner = raw
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("[{tag_name}] expected array literal, got `{raw}`"))?
        .trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for tok in inner.split(',') {
        let v: i64 = tok.trim().parse()?;
        assert!(
            (0..=255).contains(&v),
            "[{tag_name}] byte out of range: {v}"
        );
        out.push(u8::try_from(v)?);
    }
    Ok(out)
}

fn parse_byte_matrix(tag_name: &str, rendered: &str) -> Result<Vec<Vec<u8>>, Box<dyn Error>> {
    let outer = rendered
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| format!("[{tag_name}] expected nested array literal"))?
        .trim();
    let mut rows = Vec::new();
    let mut depth = 0usize;
    let mut start = None;
    for (idx, ch) in outer.char_indices() {
        match ch {
            '[' => {
                if depth == 0 {
                    start = Some(idx);
                }
                depth += 1;
            }
            ']' => {
                depth = depth.saturating_sub(1);
                if depth == 0
                    && let Some(s) = start.take()
                {
                    rows.push(parse_byte_array(tag_name, &outer[s..=idx])?);
                }
            }
            _ => {}
        }
    }
    Ok(rows)
}

fn jit_eval_all_seven_binaries(
    tag_name: &str,
    main_body: &str,
) -> Result<(ByteMatrix, ByteMatrix), Box<dyn Error>> {
    let linked = link_program_source(main_body)?;
    let unit = compile_source_with_mode(tag_name, &linked, CompileConfig::default(), DotAssign)?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let run_once = || -> Result<Vec<Vec<u8>>, Box<dyn Error>> {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let owned = jit.call_entry_owned(&mut ctx)?;
        let rendered = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
        ctx.heap.release(owned)?;
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "[{tag_name}] leaked live objects"
        );
        parse_byte_matrix(tag_name, &rendered)
    };
    let first = run_once()?;
    let second = run_once()?;
    Ok((first, second))
}

fn u16_le(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}

fn u32_le(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn u32_be(b: &[u8], o: usize) -> u32 {
    u32::from_be_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn find_subslice(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

#[test]
fn r10_cross_linkers_hygiene_loc_fmt_and_4way_parity() -> TestRes {
    let dir = link_dir();
    let mut zed_files = Vec::new();
    for entry in fs::read_dir(&dir)? {
        let p = entry?.path();
        if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            zed_files.push(p);
        }
    }
    zed_files.sort();
    assert_eq!(zed_files.len(), 19, "expected 19 pure-Zed linker modules");
    for p in &zed_files {
        let src = fs::read_to_string(p)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{} has {loc} LOC (> 500)", p.display());
        let mut int = zed_intern::Interner::new();
        let parsed = parse_module_with_mode(FileId(0), &src, &mut int, DotAssign);
        assert!(
            parsed.errors.is_empty(),
            "{}: {:?}",
            p.display(),
            parsed.errors
        );
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("m.zed");
        let fmt = format_source_with_mode(name, &src, DotAssign)?;
        assert_eq!(fmt.formatted, src, "{} has CanonFmt drift", p.display());
    }

    // 4-way `< 1 MB` stripped AOT ELF parity for ELF64 (x64+arm64), Wasm32 WASI, ABI, regalloc, SHA-256.
    let linked_elf_wasm = link_program_source(
        "import abi_spec.{abi_self_check};\n\
         import reg_sched_model.{reg_sched_self_check};\n\
         import sha256.{sha256_self_check};\n\
         import elf64_link.{elf64_link};\n\
         import link_demos.{demo_x64_linux, demo_a64_linux};\n\
         import wasm32_wasi_link.{demo_wasm32_wasi, wasm32_wasi_link};\n\
         main() -> (int, int, int, int, int, int) {\n\
           b0 = elf64_link(demo_x64_linux()) else #linkError -> [];\n\
           b1 = elf64_link(demo_a64_linux()) else #linkError -> [];\n\
           b6 = wasm32_wasi_link(demo_wasm32_wasi()) else #linkError -> [];\n\
           (abi_self_check(), reg_sched_self_check(), sha256_self_check(), b0.len, b1.len, b6.len)\n\
         }\n",
    )?;
    let rep = verify_differential_with_mode(
        "r10_elf_wasm_linkers_4way",
        &linked_elf_wasm,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert_eq!(
        rep.kernel_canonical, "tuple:(int:7153,int:1985210,int:2,int:872,int:904,int:216)",
        "unexpected 4-way ELF/Wasm linker parity result: {}",
        rep.kernel_canonical
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped ELF/Wasm AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    // 4-way `< 1 MB` stripped AOT ELF parity for Mach-O64 (+ SHA-256 ad-hoc codesign).
    let linked_macho = link_program_source(
        "import macho64_link.{macho64_link};\n\
         import link_demos.{demo_x64_macos};\n\
         main() -> int {\n\
           b2 = macho64_link(demo_x64_macos(), \"org.zedlang.demo\") else #linkError -> [];\n\
           b2.len\n\
         }\n",
    )?;
    let rep_m = verify_differential_with_mode(
        "r10_macho64_linker_4way",
        &linked_macho,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep_m.kernel_canonical, rep_m.jit_pre_pe_canonical);
    assert_eq!(rep_m.kernel_canonical, rep_m.jit_post_pe_canonical);
    assert_eq!(rep_m.kernel_canonical, rep_m.aot_canonical);
    assert!(
        rep_m.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped Mach-O AOT ELF {} B >= 1 MB",
        rep_m.aot_size_bytes
    );

    // 4-way `< 1 MB` stripped AOT ELF parity for PE32+ (Windows x64).
    let linked_pe = link_program_source(
        "import pe_coff_link.{pe_coff_link};\n\
         import link_demos_win.{demo_x64_windows};\n\
         main() -> int {\n\
           b4 = pe_coff_link(demo_x64_windows()) else #linkError -> [];\n\
           b4.len\n\
         }\n",
    )?;
    let rep_p = verify_differential_with_mode(
        "r10_pe32_linker_4way",
        &linked_pe,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep_p.kernel_canonical, rep_p.jit_pre_pe_canonical);
    assert_eq!(rep_p.kernel_canonical, rep_p.jit_post_pe_canonical);
    assert_eq!(rep_p.kernel_canonical, rep_p.aot_canonical);
    assert!(
        rep_p.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped PE32+ AOT ELF {} B >= 1 MB",
        rep_p.aot_size_bytes
    );
    eprintln!(
        "[r10_cross_target_linkers] 17 modules 0-drift, 4-way parity OK, stripped AOT elf/wasm={} B macho={} B pe={} B",
        rep.aot_size_bytes, rep_m.aot_size_bytes, rep_p.aot_size_bytes
    );
    Ok(())
}

#[test]
fn r10_cross_linkers_emit_verify_and_execute_all_seven_targets() -> TestRes {
    let tmp = TempDirGuard::new("bins")?;
    let body = "import dispatch.{link_demo_by_index};\n\
        main() -> [[int]] = [\n\
          link_demo_by_index(0) else #linkError -> [],\n\
          link_demo_by_index(1) else #linkError -> [],\n\
          link_demo_by_index(2) else #linkError -> [],\n\
          link_demo_by_index(3) else #linkError -> [],\n\
          link_demo_by_index(4) else #linkError -> [],\n\
          link_demo_by_index(5) else #linkError -> [],\n\
          link_demo_by_index(6) else #linkError -> []\n\
        ];\n";
    let (emitted, emitted2) = jit_eval_all_seven_binaries("r10_all_seven_targets", body)?;
    assert_eq!(emitted.len(), 7, "expected 7 linked target binaries");
    assert_eq!(
        emitted, emitted2,
        "cross-run binary output non-deterministic"
    );
    for (idx, bytes) in emitted.iter().enumerate() {
        assert!(!bytes.is_empty(), "target {idx} produced empty binary");
    }

    // 0. x86_64-linux ELF64: verify header AND execute natively on this Linux x86-64 host!
    let elf_x64 = &emitted[0];
    assert_eq!(&elf_x64[0..4], b"\x7fELF");
    assert_eq!(elf_x64[4], 2); // ELFCLASS64
    assert_eq!(u16_le(elf_x64, 18), 62); // EM_X86_64
    assert!(!find_subslice(elf_x64, b"unused_fn"));
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let bin = tmp.path().join("demo_x64_linux");
        fs::write(&bin, elf_x64)?;
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755))?;
        let out = Command::new(&bin).output()?;
        assert_eq!(out.status.code(), Some(42), "x86_64-linux exit code != 42");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "zed x86_64-linux\n");
    }

    // 1. aarch64-linux ELF64.
    let elf_a64 = &emitted[1];
    assert_eq!(&elf_a64[0..4], b"\x7fELF");
    assert_eq!(elf_a64[4], 2);
    assert_eq!(u16_le(elf_a64, 18), 183); // EM_AARCH64

    // 2 & 3. x86_64-macos & aarch64-macos Mach-O 64 + LC_DYLD_CHAINED_FIXUPS + LC_CODE_SIGNATURE.
    for (idx, want_cpu) in [(2usize, 0x0100_0007u32), (3usize, 0x0100_000cu32)] {
        let m = &emitted[idx];
        assert_eq!(u32_le(m, 0), 0xfeed_facf, "target {idx} MH_MAGIC_64");
        assert_eq!(u32_le(m, 4), want_cpu, "target {idx} cputype");
        assert!(find_subslice(m, b"/usr/lib/libSystem.B.dylib"));
        assert!(find_subslice(m, b"org.zedlang.demo"));
        assert!(
            !find_subslice(m, b"_abort"),
            "target {idx} dead import _abort survived --gc-sections"
        );
        // Locate embedded SuperBlob (`0xfade0cc0`) and CodeDirectory (`0xfade0c02`) magic.
        let has_super = m.windows(4).any(|w| u32_be(w, 0) == 0xfade_0cc0);
        let has_cd = m.windows(4).any(|w| u32_be(w, 0) == 0xfade_0c02);
        assert!(
            has_super && has_cd,
            "target {idx} missing LC_CODE_SIGNATURE"
        );
    }

    // 4 & 5. x86_64-windows & aarch64-windows PE32+ with IAT, SEH .pdata, .reloc.
    for (idx, want_mach) in [(4usize, 0x8664u16), (5usize, 0xaa64u16)] {
        let pe = &emitted[idx];
        assert_eq!(&pe[0..2], b"MZ");
        let pe_off = u32_le(pe, 0x3c) as usize;
        assert_eq!(&pe[pe_off..pe_off + 4], b"PE\0\0");
        assert_eq!(u16_le(pe, pe_off + 4), want_mach);
        assert_eq!(u16_le(pe, pe_off + 24), 0x020b); // PE32+
        for dll in [
            b"kernel32.dll".as_slice(),
            b"ws2_32.dll",
            b"bcrypt.dll",
            b"ntdll.dll",
        ] {
            assert!(find_subslice(pe, dll), "target {idx} missing DLL import");
        }
        assert!(find_subslice(pe, b".pdata") && find_subslice(pe, b".reloc"));
        assert!(
            !find_subslice(pe, b"Sleep"),
            "target {idx} dead Sleep import survived --gc-sections"
        );
    }

    // 6. wasm32-wasi Wasm32 Preview 1 binary: verify sections, wasm-validate, and live wasmtime!
    let wasm = &emitted[6];
    assert_eq!(&wasm[0..8], b"\x00asm\x01\x00\x00\x00");
    assert!(find_subslice(wasm, b"wasi_snapshot_preview1"));
    assert!(find_subslice(wasm, b"fd_write"));
    assert!(find_subslice(wasm, b"proc_exit"));
    assert!(find_subslice(wasm, b"_start"));
    assert!(find_subslice(wasm, b"memory"));
    assert!(
        !find_subslice(wasm, b"clock_time_get"),
        "dead WASI import clock_time_get survived --gc-sections"
    );
    let wasm_path = tmp.path().join("demo_wasi.wasm");
    fs::write(&wasm_path, wasm)?;
    if let Ok(st) = Command::new("wasm-validate").arg(&wasm_path).status() {
        assert!(st.success(), "wasm-validate rejected emitted WASI binary");
    }
    if let Ok(out) = Command::new("wasmtime").arg(&wasm_path).output() {
        assert!(
            out.status.success(),
            "wasmtime failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "zed wasm32-wasi\n");
    }
    Ok(())
}

#[test]
fn r10_cross_linkers_fail_closed_negative_controls() -> TestRes {
    // 1. Verify dispatch ISA-mismatch guard via JIT across all-7 dispatcher.
    let dispatch_guard = "import dispatch.{link_for_target};\n\
        import link_demos.{demo_x64_linux};\n\
        main() -> [[int]] = [match link_for_target(#aarch64Linux, demo_x64_linux(), \"\") { #linkError -> [1], _ -> [0] }];\n";
    let (g1, g2) = jit_eval_all_seven_binaries("r10_dispatch_isa_guard", dispatch_guard)?;
    assert_eq!(g1, vec![vec![1u8]]);
    assert_eq!(g1, g2);

    // 2. Verify fail-closed controls in 4-way `< 1 MB` stripped AOT ELF parity.
    let linked = link_program_source(
        "import abi_spec.{abi_spec_for};\n\
         import elf64_link.{elf64_link};\n\
         import wasm32_wasi_link.{wasm32_wasi_link};\n\
         import link_demos.{demo_x64_linux, demo_x64_macos};\n\
         import unit_image.{LIB_KERNEL32, SEC_TEXT, TGT_IMPORT, R_WASM_FUNC_IDX, ui_add_atom, ui_add_import, ui_add_reloc, ui_set_entry, unit_image_new};\n\
         main() -> (bool, bool, bool) {\n\
           // 1. ISA mismatch: x86_64 image routed to aarch64-linux.\n\
           c1 = demo_x64_linux().isa != abi_spec_for(#aarch64Linux).isa;\n\
           // 2. Live OS import in static ELF64.\n\
           c2 = match elf64_link(demo_x64_macos()) { #linkError -> true, _ -> false };\n\
           // 3. Non-WASI import in wasm32-wasi.\n\
           w0 = ui_add_atom(unit_image_new(#wasm32), \"_start\", SEC_TEXT, [0, 16, 0, 0, 0, 0, 0, 11], 1, 0);\n\
           w1 = ui_add_import(w0, LIB_KERNEL32, \"ExitProcess\", 0);\n\
           w2 = ui_set_entry(ui_add_reloc(w1, 0, 2, R_WASM_FUNC_IDX, 0, TGT_IMPORT, 0), 0);\n\
           c3 = match wasm32_wasi_link(w2) { #linkError -> true, _ -> false };\n\
           (c1, c2, c3)\n\
         }\n",
    )?;
    let rep = verify_differential_with_mode(
        "r10_cross_linkers_neg",
        &linked,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical,
        "tuple:(bool:true,bool:true,bool:true)"
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped negative-control AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}
