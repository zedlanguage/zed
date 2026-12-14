//! End-to-end `@export("c")` native C library (`.so` / `.a`) + ISO C11/C++11
//! `<prefix>.h` + `<prefix>.abi.json` artifact builder with Sealed Object
//! Boundary auditing (`R7-03a/dag-export`, `design/05-06 §9`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_hash::Digest;
use zed_intern::Interner;
use zed_zir::{ModuleRcPlan, TreeShakeRoots, ZirModule, tree_shake_with_rc};

use crate::abi_map::AtomTable;
use crate::c_abi::CTypeArena;
use crate::ffi_call::{
    SealedBoundaryPolicy, SymbolBinding, audit_sealed_object_symbols, extract_elf_dt_needed,
    extract_elf_rpaths, extract_elf_symbol_records, is_system_libc,
};
use crate::ffi_export::{
    ExportManifest, ExportModuleSpec, emit_abi_dump_json, emit_c_header, emit_c_wrappers,
    plan_c_exports,
};
use crate::lld_link::{ensure_parent_dir, safe_cc_path, temp_parent_dir};
use crate::obj_emit::{
    AotConfig, COMPILER_SYMBOL_DENYLIST, check_standalone_elf, emit_module_object,
};
use crate::rt_archive::{RuntimeArchiveConfig, ensure_runtime_archive};
use crate::{CodegenError, OptLevel, io_err, link_err};

use super::c_lib_bridge::{emit_c_bridge_source, find_export_func_id};

static TMP_CLIB_SEQ: AtomicU64 = AtomicU64::new(0);

/// Configuration for [`build_c_library`].
#[derive(Clone, Debug)]
pub struct CLibraryConfig {
    /// Output library path (`.a` builds a self-contained static archive; otherwise shared `.so`).
    pub output_path: PathBuf,
    /// Strip debug and non-exported local symbols from shared libraries.
    pub strip: bool,
    /// Cranelift backend optimization level.
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations (`proof-opts`).
    pub enable_proof_opts: bool,
    /// Built-in failure atom table baked into `.rodata`.
    pub atoms: AtomTable,
    /// Runtime static archive build/cache settings.
    pub archive: RuntimeArchiveConfig,
}

impl CLibraryConfig {
    /// Creates a default release C-library configuration targeting `output_path`.
    #[must_use]
    pub fn new(output_path: impl Into<PathBuf>) -> Self {
        Self {
            output_path: output_path.into(),
            strip: true,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::default(),
            archive: RuntimeArchiveConfig::default(),
        }
    }
}

/// Complete output artifact set produced by [`build_c_library`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CLibraryArtifact {
    /// Emitted linkable `.so` or `.a` library path.
    pub library_path: PathBuf,
    /// Emitted ISO C11/C++11 `<prefix>.h` header path.
    pub header_path: PathBuf,
    /// Emitted canonical `<prefix>.abi.json` schema path.
    pub abi_json_path: PathBuf,
    /// `true` for static `.a` archive, `false` for shared `.so`.
    pub is_static: bool,
    /// Byte length of the emitted library file.
    pub size_bytes: u64,
    /// Canonical BLAKE3 ABI manifest hash.
    pub abi_hash: Digest,
    /// Publicly exported C symbol names verified against `SealedBoundaryPolicy`.
    pub exported_symbols: Vec<String>,
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn create_temp_build_dir(output: &Path) -> Result<TempDirGuard, CodegenError> {
    let parent = temp_parent_dir(output);
    let pid = std::process::id();
    loop {
        let seq = TMP_CLIB_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = parent.join(format!(".zed_clib_tmp_{pid}_{seq}"));
        match fs::create_dir(&dir) {
            Ok(()) => return Ok(TempDirGuard(dir)),
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(io_err(err)),
        }
    }
}

/// Compiles `module` + `spec` into a linkable `.so` or `.a` library with
/// sibling `<prefix>.h` and `<prefix>.abi.json`, verifying zero compiler
/// symbols, zero host `DT_RPATH`/`DT_RUNPATH` leaks, and exact Sealed Object
/// Boundary symbol exports.
pub fn build_c_library(
    module: &ZirModule,
    _rc_plan: &ModuleRcPlan,
    spec: &ExportModuleSpec,
    arena: &CTypeArena,
    names: Option<&Interner>,
    config: &CLibraryConfig,
) -> Result<CLibraryArtifact, CodegenError> {
    ensure_parent_dir(&config.output_path)?;
    let (manifest, header_src, abi_json_src, wrappers_src) = emit_c_lib_sources(arena, spec)?;
    let (shaken_zir, shaken_rc) = prepare_c_library_module(module, &manifest, names)?;
    let bridge_src = emit_c_bridge_source(&shaken_zir, &shaken_rc, arena, &manifest, names)?;

    let aot_cfg = AotConfig {
        opt_level: config.opt_level,
        enable_proof_opts: config.enable_proof_opts,
        atoms: config.atoms,
        emit_dwarf: false,
        emit_main: false,
        module_name: manifest.prefix.clone(),
        ..AotConfig::default()
    };
    let zed_obj = emit_module_object(&shaken_zir, &shaken_rc, None, names, &aot_cfg)?;
    let archive = ensure_runtime_archive(&config.archive)?;

    let tmp = create_temp_build_dir(&config.output_path)?;
    let (zed_o, wrap_c, bridge_c) = write_c_lib_build_inputs(
        &tmp.0,
        &manifest.prefix,
        &header_src,
        &wrappers_src,
        &bridge_src,
        &zed_obj.bytes,
    )?;

    let exported_symbols = collect_public_export_symbols(&manifest);
    let is_static = config
        .output_path
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("a"));
    link_c_library_artifact(
        is_static,
        &tmp.0,
        &zed_o,
        &wrap_c,
        &bridge_c,
        &archive.archive_path,
        &exported_symbols,
        config,
    )?;

    let out_dir = temp_parent_dir(&config.output_path);
    let header_path = out_dir.join(format!("{}.h", manifest.prefix));
    let abi_json_path = out_dir.join(format!("{}.abi.json", manifest.prefix));
    write_all_files(&[
        (&header_path, header_src.as_bytes()),
        (&abi_json_path, abi_json_src.as_bytes()),
    ])?;
    let size_bytes = fs::metadata(&config.output_path).map_or(0, |m| m.len());
    Ok(CLibraryArtifact {
        library_path: config.output_path.clone(),
        header_path,
        abi_json_path,
        is_static,
        size_bytes,
        abi_hash: manifest.abi_hash,
        exported_symbols,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches static vs shared C-library linking with prebuilt object/source paths"
)]
fn link_c_library_artifact(
    is_static: bool,
    tmp_dir: &Path,
    zed_o: &Path,
    wrap_c: &Path,
    bridge_c: &Path,
    archive_path: &Path,
    exported_symbols: &[String],
    config: &CLibraryConfig,
) -> Result<(), CodegenError> {
    if is_static {
        build_static_c_archive(
            tmp_dir,
            zed_o,
            wrap_c,
            bridge_c,
            archive_path,
            &config.output_path,
        )
    } else {
        build_shared_c_library(
            tmp_dir,
            zed_o,
            wrap_c,
            bridge_c,
            archive_path,
            exported_symbols,
            config,
        )?;
        audit_shared_library(&config.output_path, exported_symbols)
    }
}

fn map_export_err(err: crate::ffi_export::FfiExportError) -> CodegenError {
    CodegenError::Backend(format!("C export failed: {err}"))
}

fn map_call_err(err: crate::ffi_call::FfiCallError) -> CodegenError {
    CodegenError::Backend(format!("C library ELF audit failed: {err}"))
}

fn emit_c_lib_sources(
    arena: &CTypeArena,
    spec: &ExportModuleSpec,
) -> Result<(ExportManifest, String, String, String), CodegenError> {
    let (cache, manifest) = plan_c_exports(arena, spec).map_err(map_export_err)?;
    let header_src = emit_c_header(arena, &cache, &manifest).map_err(map_export_err)?;
    let abi_json_src = emit_abi_dump_json(arena, &cache, &manifest).map_err(map_export_err)?;
    let wrappers_src = emit_c_wrappers(arena, &cache, &manifest).map_err(map_export_err)?;
    Ok((manifest, header_src, abi_json_src, wrappers_src))
}

fn write_all_files(files: &[(&Path, &[u8])]) -> Result<(), CodegenError> {
    for &(path, bytes) in files {
        fs::write(path, bytes).map_err(io_err)?;
    }
    Ok(())
}

fn write_c_lib_build_inputs(
    dir: &Path,
    pfx: &str,
    header_src: &str,
    wrappers_src: &str,
    bridge_src: &str,
    zed_obj_bytes: &[u8],
) -> Result<(PathBuf, PathBuf, PathBuf), CodegenError> {
    let hdr_tmp = dir.join(format!("{pfx}.h"));
    let wrap_c = dir.join(format!("{pfx}.c"));
    let bridge_c = dir.join(format!("{pfx}__bridge.c"));
    let zed_o = dir.join(format!("{pfx}__zed.o"));
    write_all_files(&[
        (&hdr_tmp, header_src.as_bytes()),
        (&wrap_c, wrappers_src.as_bytes()),
        (&bridge_c, bridge_src.as_bytes()),
        (&zed_o, zed_obj_bytes),
    ])?;
    Ok((zed_o, wrap_c, bridge_c))
}

fn prepare_c_library_module(
    module: &ZirModule,
    manifest: &ExportManifest,
    names: Option<&Interner>,
) -> Result<(ZirModule, ModuleRcPlan), CodegenError> {
    let mut lib_mod = module.clone();
    lib_mod.entry = None;
    for (_, fdef) in lib_mod.funcs.iter_enumerated_mut() {
        fdef.exported = false;
    }
    let mut roots = Vec::with_capacity(manifest.functions.len());
    for plan in &manifest.functions {
        let Some(fid) = find_export_func_id(&lib_mod, &plan.spec.zed_name, names) else {
            return Err(CodegenError::Backend(format!(
                "exported function `{}` missing from ZIR module",
                plan.spec.zed_name
            )));
        };
        if let Some(fdef) = lib_mod.funcs.get_mut(fid) {
            fdef.exported = true;
        }
        roots.push(fid);
    }
    let (shaken, rc_plan, _) = tree_shake_with_rc(&lib_mod, &TreeShakeRoots::Explicit(roots))
        .map_err(crate::backend_err)?;
    Ok((shaken, rc_plan))
}

fn collect_public_export_symbols(manifest: &ExportManifest) -> Vec<String> {
    let pfx = &manifest.prefix;
    let mut syms = vec![
        format!("{pfx}_abi_hash"),
        format!("{pfx}_str_of"),
        format!("{pfx}_str_cmp"),
        format!("{pfx}_free"),
    ];
    for f in &manifest.functions {
        syms.push(f.spec.c_symbol.clone());
        if f.needs_arena_return {
            syms.push(format!("{}_free", f.result_struct_name));
        }
    }
    syms.sort();
    syms.dedup();
    syms
}

fn build_shared_c_library(
    tmp_dir: &Path,
    zed_o: &Path,
    wrap_c: &Path,
    bridge_c: &Path,
    archive_path: &Path,
    exported_symbols: &[String],
    config: &CLibraryConfig,
) -> Result<(), CodegenError> {
    let map_path = tmp_dir.join("exports.map");
    let mut map_src = String::from("{\n  global:\n");
    for sym in exported_symbols {
        map_src.push_str("    ");
        map_src.push_str(sym);
        map_src.push_str(";\n");
    }
    map_src.push_str("  local:\n    *;\n};\n");
    write_all_files(&[(&map_path, map_src.as_bytes())])?;

    let mut cmd = Command::new("cc");
    cmd.args([
        "-shared", "-fPIC", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-I",
    ])
    .arg(safe_cc_path(tmp_dir))
    .arg(safe_cc_path(zed_o))
    .arg(safe_cc_path(wrap_c))
    .arg(safe_cc_path(bridge_c))
    .arg(safe_cc_path(archive_path))
    .arg("-Xlinker")
    .arg(format!(
        "--version-script={}",
        safe_cc_path(&map_path).display()
    ))
    .args([
        "-Wl,--gc-sections",
        "-Wl,--exclude-libs=ALL",
        "-Wl,--as-needed",
    ]);
    if config.strip {
        cmd.arg("-Wl,--strip-all");
    }
    cmd.args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(safe_cc_path(&config.output_path));
    run_tool_checked(cmd, "shared C library link")
}

fn build_static_c_archive(
    tmp_dir: &Path,
    zed_o: &Path,
    wrap_c: &Path,
    bridge_c: &Path,
    archive_path: &Path,
    output_path: &Path,
) -> Result<(), CodegenError> {
    let wrap_o = tmp_dir.join("wrap.o");
    let bridge_o = tmp_dir.join("bridge.o");
    for (src, dst) in [(wrap_c, &wrap_o), (bridge_c, &bridge_o)] {
        let mut cc = Command::new("cc");
        cc.args([
            "-c", "-fPIC", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-I",
        ])
        .arg(safe_cc_path(tmp_dir))
        .arg(safe_cc_path(src))
        .arg("-o")
        .arg(safe_cc_path(dst));
        run_tool_checked(cc, "static C wrapper compile")?;
    }
    if output_path.exists() {
        let _ = fs::remove_file(output_path);
    }
    let abs_out = std::path::absolute(output_path).map_err(io_err)?;
    let mri = format!(
        "CREATE {}\nADDMOD {}\nADDMOD {}\nADDMOD {}\nADDLIB {}\nSAVE\nEND\n",
        mri_safe_path(&abs_out)?,
        mri_safe_path(zed_o)?,
        mri_safe_path(&wrap_o)?,
        mri_safe_path(&bridge_o)?,
        mri_safe_path(archive_path)?,
    );
    let mut child = Command::new("ar")
        .arg("-M")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(link_err)?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(mri.as_bytes()).map_err(io_err)?;
    }
    let out = child.wait_with_output().map_err(link_err)?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(link_err(format!(
            "ar -M failed ({}):\n{stderr}",
            out.status
        )));
    }
    Ok(())
}

pub(crate) fn mri_safe_path(path: &Path) -> Result<&str, CodegenError> {
    let s = path
        .to_str()
        .ok_or_else(|| link_err("non-UTF8 path in static archive MRI script"))?;
    if s.is_empty()
        || s.bytes().any(|b| {
            b <= 0x20 || b == 0x7f || matches!(b, b'"' | b'\'' | b',' | b';' | b'(' | b')')
        })
    {
        return Err(link_err(format!("unsafe path for ar -M script: `{s}`")));
    }
    Ok(s)
}

fn audit_shared_library(so_path: &Path, exported_symbols: &[String]) -> Result<(), CodegenError> {
    let elf_bytes = fs::read(so_path).map_err(io_err)?;
    audit_shared_library_bytes(&elf_bytes, exported_symbols)
}

/// Audits raw shared-library ELF bytes against compiler-symbol, host-rpath,
/// `DT_NEEDED`, and Sealed Object Boundary policies.
#[doc(hidden)]
pub fn audit_shared_library_bytes(
    elf_bytes: &[u8],
    exported_symbols: &[String],
) -> Result<(), CodegenError> {
    let _ = check_standalone_elf(elf_bytes, COMPILER_SYMBOL_DENYLIST, None)?;
    let rpaths = extract_elf_rpaths(elf_bytes).map_err(map_call_err)?;
    if !rpaths.is_empty() {
        return Err(CodegenError::Backend(format!(
            "emitted C library leaked host rpath(s): {}",
            rpaths.join(", ")
        )));
    }
    let dt_needed = extract_elf_dt_needed(elf_bytes).map_err(map_call_err)?;
    for lib in &dt_needed {
        if !is_system_libc(lib) {
            return Err(CodegenError::Backend(format!(
                "emitted C library carries unexpected DT_NEEDED `{lib}`"
            )));
        }
    }
    let records = extract_elf_symbol_records(elf_bytes).map_err(map_call_err)?;
    let mut fixed_os = BTreeSet::new();
    let mut weak_os = BTreeSet::new();
    for rec in &records {
        if !rec.is_defined {
            match rec.binding {
                SymbolBinding::Global => {
                    fixed_os.insert(rec.name.clone());
                }
                SymbolBinding::Weak => {
                    weak_os.insert(rec.name.clone());
                }
                _ => {}
            }
        }
    }
    let policy = SealedBoundaryPolicy {
        allowed_exports: exported_symbols.iter().cloned().collect(),
        allowed_foreign_imports: BTreeSet::new(),
        fixed_os_abi_imports: fixed_os,
        allowed_weak_os_symbols: weak_os,
        require_all_exports: true,
    };
    let _ = audit_sealed_object_symbols(&records, &policy).map_err(map_call_err)?;
    Ok(())
}

fn run_tool_checked(mut cmd: Command, label: &str) -> Result<(), CodegenError> {
    let out = cmd.output().map_err(link_err)?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(link_err(format!(
            "{label} failed ({}):\n{stderr}",
            out.status
        )));
    }
    Ok(())
}

#[cfg(test)]
#[path = "c_lib_build_tests.rs"]
mod tests;
