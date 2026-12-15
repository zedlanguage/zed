//! Cross-target backend ABI, container alignment, relocation, and fail-closed linker audit
//! across all 6 native targets (`{linux, macos, windows} x {x86_64, aarch64}`) + `wasm32-wasi`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    ALL_RELEASE_TARGET_TRIPLES, CompileConfig, CrossBuildConfig, CrossLinkerSession, DiagFormat,
    PackageConfig, ReleaseTargetTriple, audit_cross_binary, build_cross_target_with_session,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_abi_link_{tag}_{}_{seq}",
            std::process::id()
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

fn u16_le(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}

fn u32_le(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

fn u64_le(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}

fn put_u16(b: &mut [u8], o: usize, v: u16) {
    b[o..o + 2].copy_from_slice(&v.to_le_bytes());
}

fn put_u32(b: &mut [u8], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u64(b: &mut [u8], o: usize, v: u64) {
    b[o..o + 8].copy_from_slice(&v.to_le_bytes());
}

fn mutate_elf64_negatives(triple: ReleaseTargetTriple, base: &[u8]) {
    assert!(audit_cross_binary(triple, &base[..16]).is_err());

    let mut bad_lsb = base.to_vec();
    bad_lsb[5] = 2;
    assert!(audit_cross_binary(triple, &bad_lsb).is_err());

    let mut bad_phnum = base.to_vec();
    put_u16(&mut bad_phnum, 56, 0);
    assert!(audit_cross_binary(triple, &bad_phnum).is_err());

    let phoff = u64_le(base, 32) as usize;
    let phent = usize::from(u16_le(base, 54));
    let phnum = usize::from(u16_le(base, 56));

    let mut bad_align = base.to_vec();
    put_u64(&mut bad_align, phoff + 48, 16);
    assert!(audit_cross_binary(triple, &bad_align).is_err());

    let mut no_exec = base.to_vec();
    for i in 0..phnum {
        let o = phoff + i * phent;
        if u32_le(&no_exec, o) == 1 {
            let fl = u32_le(&no_exec, o + 4) & !1;
            put_u32(&mut no_exec, o + 4, fl);
        }
    }
    assert!(audit_cross_binary(triple, &no_exec).is_err());
}

fn find_macho_cmd(b: &[u8], target_cmd: u32) -> usize {
    let ncmds = u32_le(b, 16) as usize;
    let mut off = 32usize;
    for _ in 0..ncmds {
        let (cmd, sz) = (u32_le(b, off), u32_le(b, off + 4) as usize);
        if cmd == target_cmd {
            return off;
        }
        off += sz;
    }
    0
}

fn mutate_macho64_negatives(triple: ReleaseTargetTriple, base: &[u8]) {
    assert!(audit_cross_binary(triple, &base[..16]).is_err());

    let mut bad_ncmds = base.to_vec();
    put_u32(&mut bad_ncmds, 16, 0);
    assert!(audit_cross_binary(triple, &bad_ncmds).is_err());

    let mut trunc_lc = base.to_vec();
    put_u32(&mut trunc_lc, 20, 4);
    assert!(audit_cross_binary(triple, &trunc_lc).is_err());

    let mut bad_lcsz = base.to_vec();
    put_u32(&mut bad_lcsz, 36, 4);
    assert!(audit_cross_binary(triple, &bad_lcsz).is_err());

    let seg_off = find_macho_cmd(base, 0x19);
    let mut bad_seg = base.to_vec();
    put_u64(&mut bad_seg, seg_off + 24, 1);
    assert!(audit_cross_binary(triple, &bad_seg).is_err());

    let main_off = find_macho_cmd(base, 0x8000_0028);
    let mut bad_main = base.to_vec();
    put_u64(&mut bad_main, main_off + 8, base.len() as u64 + 64);
    assert!(audit_cross_binary(triple, &bad_main).is_err());

    let dylib_off = find_macho_cmd(base, 0x0C);
    let mut bad_dylib = base.to_vec();
    put_u32(&mut bad_dylib, dylib_off, 0xFF);
    assert!(audit_cross_binary(triple, &bad_dylib).is_err());

    let fx_off = find_macho_cmd(base, 0x8000_0034);
    let fx_data = u32_le(base, fx_off + 8) as usize;
    let mut bad_fx_oob = base.to_vec();
    put_u32(&mut bad_fx_oob, fx_off + 12, 8);
    assert!(audit_cross_binary(triple, &bad_fx_oob).is_err());

    let mut bad_fx_tbl = base.to_vec();
    put_u32(&mut bad_fx_tbl, fx_data + 12, 0x00FF_FFFF);
    assert!(audit_cross_binary(triple, &bad_fx_tbl).is_err());

    let sym_off = u32_le(base, fx_data + 12) as usize;
    let imp_off = u32_le(base, fx_data + 8) as usize;
    let name_off = (u32_le(base, fx_data + imp_off) >> 9) as usize;
    let mut bad_prefix = base.to_vec();
    bad_prefix[fx_data + sym_off + name_off] = b'X';
    assert!(audit_cross_binary(triple, &bad_prefix).is_err());

    let cs_lc = find_macho_cmd(base, 0x1D);
    let cs_off = u32_le(base, cs_lc + 8) as usize;
    let mut no_cs = base.to_vec();
    put_u32(&mut no_cs, cs_lc, 0xFF);
    assert!(audit_cross_binary(triple, &no_cs).is_err());

    let mut bad_cs_align = base.to_vec();
    put_u32(&mut bad_cs_align, cs_lc + 8, cs_off as u32 + 4);
    assert!(audit_cross_binary(triple, &bad_cs_align).is_err());

    let mut bad_cd = base.to_vec();
    bad_cd[cs_off + 20 + 37] = 1;
    assert!(audit_cross_binary(triple, &bad_cd).is_err());
}

fn mutate_pe32plus_negatives(triple: ReleaseTargetTriple, base: &[u8]) {
    assert!(audit_cross_binary(triple, b"NOPE").is_err());

    let pe = u32_le(base, 0x3C) as usize;
    let opt = pe + 24;
    let opt_sz = usize::from(u16_le(base, pe + 20));
    let tbl = opt + opt_sz;

    let mut bad_pe = base.to_vec();
    bad_pe[pe] = b'X';
    assert!(audit_cross_binary(triple, &bad_pe).is_err());

    let mut bad_align = base.to_vec();
    put_u32(&mut bad_align, opt + 32, 2048);
    assert!(audit_cross_binary(triple, &bad_align).is_err());

    let mut bad_nsecs = base.to_vec();
    put_u16(&mut bad_nsecs, pe + 6, 0);
    assert!(audit_cross_binary(triple, &bad_nsecs).is_err());

    let mut bad_sec_va = base.to_vec();
    put_u32(&mut bad_sec_va, tbl + 12, 123);
    assert!(audit_cross_binary(triple, &bad_sec_va).is_err());

    let mut no_pdata = base.to_vec();
    let nsecs = usize::from(u16_le(base, pe + 6));
    for i in 0..nsecs {
        let s = tbl + i * 40;
        if no_pdata[s..s + 8].starts_with(b".pdata\0") {
            no_pdata[s + 1] = b'z';
        }
    }
    assert!(audit_cross_binary(triple, &no_pdata).is_err());

    let mut bad_exc = base.to_vec();
    put_u32(&mut bad_exc, opt + 140, 0);
    assert!(audit_cross_binary(triple, &bad_exc).is_err());
}

#[test]
fn seven_target_strict_container_audit_and_fail_closed_negatives() -> TestRes {
    let tmp = TempDirGuard::new("7tgt_neg")?;
    let entry = tmp.path().join("app.zed");
    fs::write(
        &entry,
        "main(m: MainArgs) -> int {\n  m.stdout <- ZED_TARGET_TRIPLE ++ \"\\n\";\n  0\n}\n",
    )?;
    let session = CrossLinkerSession::load()?;

    for &triple in ALL_RELEASE_TARGET_TRIPLES {
        let out = tmp.path().join(format!("bin_{}", triple.as_str()));
        let cfg = CrossBuildConfig::for_triple(triple);
        let built = build_cross_target_with_session(&session, &entry, &out, &cfg)?;
        let bytes = fs::read(&out)?;
        assert_eq!(bytes.len() as u64, built.size_bytes);
        audit_cross_binary(triple, &bytes)?;

        match triple {
            ReleaseTargetTriple::X86_64Linux | ReleaseTargetTriple::Aarch64Linux => {
                mutate_elf64_negatives(triple, &bytes);
            }
            ReleaseTargetTriple::X86_64Macos | ReleaseTargetTriple::Aarch64Macos => {
                mutate_macho64_negatives(triple, &bytes);
            }
            ReleaseTargetTriple::X86_64Windows | ReleaseTargetTriple::Aarch64Windows => {
                mutate_pe32plus_negatives(triple, &bytes);
            }
            ReleaseTargetTriple::Wasm32Wasi => {
                assert!(audit_cross_binary(triple, b"\x00asm\x01\x00\x00\x00").is_err());
            }
        }
    }
    Ok(())
}

#[test]
fn pure_zed_linker_double_mangle_guard_and_arm64_seh_zero_len_reject() -> TestRes {
    let link_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/backend/link");
    let tmp = TempDirGuard::new("zed_link_neg")?;
    for entry in fs::read_dir(&link_dir)? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let drv = tmp.path().join("audit_drv.zed");
    fs::write(
        &drv,
        r#"import abi_spec.{abi_spec_for};
import link_bytes.{contains};
import macho64_link.{macho64_link};
import pe_coff_link.{pe_coff_link};
import reg_sched_model.{arch_reg_model};
import unit_image.{
  LIB_LIBSYSTEM, R_X64_PLT32, SEC_TEXT, TGT_IMPORT, ui_add_atom, ui_add_import, ui_add_reloc,
  ui_add_unwind, ui_set_entry, unit_image_new,
};

main() -> int {
  // 1. x18 reserved on Apple Silicon & Windows ARM64, allocatable on Linux AArch64.
  m_mac = arch_reg_model(abi_spec_for(#aarch64Macos));
  m_win = arch_reg_model(abi_spec_for(#aarch64Windows));
  m_lnx = arch_reg_model(abi_spec_for(#aarch64Linux));
  x18_ok = !contains(m_mac.allocatable_gpr, 18)
    && !contains(m_win.allocatable_gpr, 18)
    && contains(m_lnx.allocatable_gpr, 18);

  // 2. Win64 ABI table checks: shadow space 32, callee-saved rdi(7)/rsi(6)/xmm6..15, SEH true.
  w64 = abi_spec_for(#x86_64Windows);
  w64_ok = w64.shadow_space_bytes == 32
    && w64.stack_probe_threshold == 4096
    && w64.emit_seh_unwind
    && contains(w64.callee_saved_gpr, 6)
    && contains(w64.callee_saved_gpr, 7)
    && w64.callee_saved_vec.len == 10;

  // 3. Mach-O linker must not double-mangle an already `_`-prefixed import name.
  mo0 = ui_add_atom(unit_image_new(#x86_64), "entry", SEC_TEXT, [232, 0, 0, 0, 0, 195], 16, 0);
  mo1 = ui_add_import(mo0, LIB_LIBSYSTEM, "_exit", 0);
  mo2 = ui_set_entry(ui_add_reloc(mo1, 0, 1, R_X64_PLT32, 0, TGT_IMPORT, -4), 0);
  mo_ok = match macho64_link(mo2, "org.zedlang.mangle") {
    #linkError -> false,
    bs -> bs.len > 4096,
  };

  // 4. ARM64 PE SEH must reject 0-byte function unwind entries (fail closed).
  pe0 = ui_add_atom(unit_image_new(#aarch64), "empty_fn", SEC_TEXT, [], 4, 0);
  pe1 = ui_set_entry(ui_add_unwind(pe0, 0, 0, 16, 1), 0);
  pe_reject = match pe_coff_link(pe1) {
    #linkError -> true,
    _ -> false,
  };

  // 5. PE unwind validation negative controls: reject fp=2, x64 prolog=0 with fp=1 or frame>0.
  pe_base = ui_set_entry(
    ui_add_atom(unit_image_new(#x86_64), "main", SEC_TEXT, [85, 72, 131, 236, 32, 195], 16, 0),
    0,
  );
  pe_bad_fp = ui_add_unwind(pe_base, 0, 4, 32, 2);
  pe_bad_p0_fp = ui_add_unwind(pe_base, 0, 0, 0, 1);
  pe_bad_p0_fr = ui_add_unwind(pe_base, 0, 0, 16, 0);
  pe_ok_leaf = ui_add_unwind(pe_base, 0, 0, 0, 0);
  pe_unw_ok = match pe_coff_link(pe_bad_fp) { #linkError -> true, _ -> false }
    && match pe_coff_link(pe_bad_p0_fp) { #linkError -> true, _ -> false }
    && match pe_coff_link(pe_bad_p0_fr) { #linkError -> true, _ -> false }
    && match pe_coff_link(pe_ok_leaf) { #linkError -> false, _ -> true };

  if x18_ok && w64_ok && mo_ok && pe_reject && pe_unw_ok then 1 else 0
}
"#,
    )?;
    assert_eq!(run_jit_file("abi_link_drv", &drv)?, 1);
    Ok(())
}

#[test]
fn t05_release_v0_0_1_workflow_covers_all_top_level_part_suites_in_native_and_wasi() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let wf = fs::read_to_string(root.join(".github/workflows/release-v0.0.1.yml"))?;
    for pat in [
        "\"$BIN\" check --deny-warnings --dot-assign \"$suite\"",
        "\"$BIN\" test --no-cache --dot-assign \"$suite\"",
        "\"$HOST_ZEDC\" check --deny-warnings --dot-assign \"$suite\"",
        "\"$HOST_ZEDC\" test --no-cache --dot-assign \"$suite\"",
    ] {
        assert!(wf.contains(pat), "missing workflow loop command: {pat}");
    }
    for suite in [
        "zed/tests/part16_waves_o8_o17_audit_test.zed",
        "zed/tests/part17_pre_retirement_closure_test.zed",
        "zed/tests/part18_cli_flags_and_reject_parity_test.zed",
        "zed/tests/part19_backend_adversarial_audit_test.zed",
        "zed/tests/part19_wave_opts_and_runtime_parity_test.zed",
        "zed/tests/part20_cross_target_and_intrinsics_test.zed",
        "zed/tests/part20_lib_prelude_adversarial_audit_test.zed",
        "zed/tests/part20_selfhost_fe_audit_test.zed",
        "zed/tests/part21_selfhost_rt_arch_driver_audit_test.zed",
        "zed/tests/part22_opt_codegen_soundness_audit_test.zed",
        "zed/tests/cross_fn_zero_ram_fusion_test.zed",
        "zed/tests/pure_zed_gap_closure",
    ] {
        assert!(wf.matches(suite).count() >= 2, "missing {suite}");
    }
    Ok(())
}

fn copy_tree(src: &Path, dst: &Path) -> Result<(), Box<dyn Error>> {
    fs::create_dir_all(dst)?;
    for e in fs::read_dir(src)? {
        let p = e?.path();
        let to = dst.join(p.file_name().ok_or("fname")?);
        if p.is_dir() {
            copy_tree(&p, &to)?;
        } else {
            fs::copy(&p, &to)?;
        }
    }
    Ok(())
}

fn run_jit_entry_in_dir(
    tag: &str,
    ws_dir: &Path,
    subdirs: &[&str],
    entry_src: &str,
) -> Result<i64, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    if subdirs.is_empty() {
        copy_tree(ws_dir, tmp.path())?;
    } else {
        fs::copy(ws_dir.join("zed.manifest"), tmp.path().join("zed.manifest"))?;
        for sub in subdirs {
            copy_tree(&ws_dir.join(sub), &tmp.path().join(sub))?;
        }
    }
    let entry = tmp.path().join("_entry.zed");
    fs::write(&entry, entry_src)?;
    run_jit_file(tag, &entry)
}

fn run_jit_file(tag: &str, entry: &Path) -> Result<i64, Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(entry, &cfg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] {}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out.as_int().ok_or("expected int")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(val)
}

#[test]
fn t06_arm64_dwarf_cfi_odd_gpr_alignment_and_selfhost_ffi_targets() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cfi_src = r#"import seh_cfi.{DW_CFA_DEF_CFA, emit_dwarf_cfi_data};
import spec.{TARGET_AARCH64_LINUX, TARGET_AARCH64_MACOS, abi_spec_for_target};
import util.{gi};
main() -> int {
  ok_lin = match abi_spec_for_target(TARGET_AARCH64_LINUX) {
    #invalidTarget -> false,
    s -> {
      cfi = emit_dwarf_cfi_data(s, [19, 20, 21], [8, 9], 160);
      cfi.enabled && gi(cfi.saved_cfa_offs, 0, 0) == -160 && gi(cfi.saved_cfa_offs, 1, 0) == -152
        && gi(cfi.saved_cfa_offs, 2, 0) == -144 && gi(cfi.saved_cfa_offs, 4, 0) == -128
        && gi(cfi.saved_cfa_offs, 5, 0) == -112 && gi(cfi.saved_cfa_offs, 6, 0) == -104
        && gi(cfi.cfa_bytes, 0, -1) == DW_CFA_DEF_CFA && gi(cfi.cfa_bytes, 6, -1) == 157
        && gi(cfi.cfa_bytes, 7, -1) == 20 && gi(cfi.cfa_bytes, 8, -1) == 158
        && gi(cfi.cfa_bytes, 9, -1) == 19 && gi(cfi.cfa_bytes, 16, -1) == 5
        && gi(cfi.cfa_bytes, 17, -1) == 72 && gi(cfi.cfa_bytes, 18, -1) == 14
        && gi(cfi.cfa_bytes, 21, -1) == 13
    },
  };
  ok_mac = match abi_spec_for_target(TARGET_AARCH64_MACOS) {
    #invalidTarget -> false,
    s -> gi(emit_dwarf_cfi_data(s, [19], [8], 128).saved_cfa_offs, 3, 0) == -96,
  };
  if ok_lin && ok_mac then 1 else 0
}"#;
    assert_eq!(
        run_jit_entry_in_dir("arm64_cfi_odd", &root.join("zed/backend/abi"), &[], cfi_src)?,
        1
    );

    let ffi_src = r#"import codegen.ffi_call.lower_ssa.{c_abi_target_for_host, plan_foreign_import_for_target};
import zir.ffi_meta.{ZirForeignImport};
main() -> int {
  imp = ZirForeignImport(
    func: 0, library: "libm.so.6", symbol: "hypot8", isolated: false, commutes_all: true,
    params: [#i64, #i64, #i64, #i64, #i64, #i64, #i64, #i64],
    param_consumes: [false, false, false, false, false, false, false, false],
    ret: #i64, ret_must_consume: false, release_symbol: #none,
    lost_atom: 0, signal_atom: 1, exit_atom: 2, none_atom: 3,
  );
  t_win = c_abi_target_for_host("windows", "x86_64");
  t_arm = c_abi_target_for_host("macos", "aarch64");
  t_wasm = c_abi_target_for_host("wasi", "wasm32");
  t_lin = c_abi_target_for_host("linux", "x86_64");
  ok = t_win == #win64 && t_arm == #aarch64Aapcs64 && t_wasm == #wasm32 && t_lin == #sysVAmd64
    && match plan_foreign_import_for_target(imp, t_win) { #ok(p) -> p.abi.target == #win64 && p.abi.shadow_space_bytes == 32, #err(_) -> false }
    && match plan_foreign_import_for_target(imp, t_arm) { #ok(p) -> p.abi.target == #aarch64Aapcs64 && p.abi.stack_arg_bytes == 0, #err(_) -> false }
    && match plan_foreign_import_for_target(imp, t_wasm) { #ok(p) -> p.abi.target == #wasm32, #err(_) -> false }
    && match plan_foreign_import_for_target(imp, t_lin) { #ok(p) -> p.abi.target == #sysVAmd64 && p.abi.stack_arg_bytes == 16, #err(_) -> false };
  if ok then 1 else 0
}"#;
    let subs = [
        "ds", "hash", "intern", "num", "rt", "span", "zir", "codegen",
    ];
    assert_eq!(
        run_jit_entry_in_dir(
            "selfhost_ffi_tgts",
            &root.join("zed/selfhost"),
            &subs,
            ffi_src
        )?,
        1
    );
    Ok(())
}
