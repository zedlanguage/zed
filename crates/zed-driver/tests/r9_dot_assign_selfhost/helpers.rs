//! Shared test harness, workspace linker, JIT byte/int invocation helpers,
//! `TraceOrderCert` verifier, and 4-way `< 1 MB` stripped AOT ELF audit for
//! `r9_dot_assign_selfhost`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    emit_module_ddg_ranks, format_source_verified_with_mode, format_source_with_mode,
    inspect_elf64, link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{executable_entry_roots, shake_residual_zir};
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::parse_module_with_mode;
use zed_verify::{Grade, verify_trace_order_cert};

pub type TestRes = Result<(), Box<dyn Error>>;

pub const COMPILER_DA_FILES: [&str; 10] = [
    "zed/compiler/dot_assign/model.zed",
    "zed/compiler/dot_assign/lex.zed",
    "zed/compiler/dot_assign/syntax_lhs.zed",
    "zed/compiler/dot_assign/syntax_core.zed",
    "zed/compiler/dot_assign/syntax.zed",
    "zed/compiler/dot_assign/check.zed",
    "zed/compiler/dot_assign/single_write.zed",
    "zed/compiler/dot_assign/unused_val.zed",
    "zed/compiler/dot_assign/format.zed",
    "zed/compiler/dot_assign.zed",
];

pub const STANDALONE_DA_FILE: &str = "zed/bootstrap_full/compiler/dot_assign.zed";
pub const BOOTSTRAP_FMT_FILE: &str = "zed/bootstrap_full/compiler/format.zed";

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_da_selfhost_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

pub fn strip_main(src: &str) -> String {
    if let Some(idx) = src.rfind("\nmain()") {
        src[..idx].to_string()
    } else if src.starts_with("main()") {
        String::new()
    } else {
        src.to_string()
    }
}

pub fn dot_assign_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

pub fn detect_external_mode(src: &str) -> SyntaxMode {
    if src.contains("initial .") {
        return SyntaxMode::DotAssign;
    }
    let mut i = Interner::new();
    let p = parse_module_with_mode(FileId(0), src, &mut i, SyntaxMode::DotAssign);
    if p.errors.is_empty() && !src.contains("\n    local ") && !src.contains("\n  local ") {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

pub fn link_dot_assign_src() -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join("zed/compiler/dot_assign.zed");
    let ws = load_workspace_from_file(&entry, &dot_assign_pkg())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

pub fn compile_checked_unit(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let mode = detect_external_mode(src);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

pub fn compile_unit_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?)
}

pub fn alloc_byte_vec(ctx: &mut RtContext, s: &str) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(s.len());
    for &b in s.as_bytes() {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

pub fn call_jit_ints(
    unit: &CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[&OwnedWord],
) -> Result<Vec<i64>, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing JIT symbol `{fn_name}`"))?;
    let out = jit.call_by_name_owned(sym, ctx, args)?;
    let val = word_to_kernel(ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    let Value::Tuple(items) = &val else {
        return Err(format!("[{fn_name}] expected int array, got {val:?}").into());
    };
    let mut res = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let Value::Int(n) = item else {
            return Err(format!("[{fn_name}][{idx}] expected int").into());
        };
        res.push(n.to_i64().ok_or("int out of i64 range")?);
    }
    Ok(res)
}

pub fn call_jit_string(
    unit: &CompiledUnit,
    jit: &JitModule,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[&OwnedWord],
) -> Result<String, Box<dyn Error>> {
    let ints = call_jit_ints(unit, jit, ctx, fn_name, args)?;
    let mut bytes = Vec::with_capacity(ints.len());
    for v in ints {
        bytes.push(u8::try_from(v)?);
    }
    Ok(String::from_utf8(bytes)?)
}

pub fn audit_stripped_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] retained debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected host RPATH/RUNPATH"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(&bad.to_ascii_lowercase()),
                "[{tag}] disallowed compiler symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

pub fn assert_4way_and_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let mode = detect_external_mode(src);
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] output mismatch");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_checked_unit(tag, src)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected, "[{tag}] JIT output mismatch");
    assert_eq!(jit_out.live_objects, 0, "[{tag}] JIT leaked RC objects");
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf_strict(tag, &fs::read(&built.binary.path)?)
}

pub fn verify_zed_file_hygiene(rel: &str, check_110_cols: bool) -> TestRes {
    let abs = repo_root().join(rel);
    let src = fs::read_to_string(&abs)?;
    let loc = src.lines().count();
    assert!(loc <= 500, "{rel} exceeds 500 LOC ceiling ({loc})");
    if check_110_cols {
        for (idx, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{} exceeds 110 cols ({cols})", idx + 1);
        }
    }
    let mode = if rel.starts_with("zed/compiler/") {
        SyntaxMode::DotAssign
    } else {
        detect_external_mode(&src)
    };
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, mode);
    assert!(p1.errors.is_empty(), "{rel} parse errors: {:?}", p1.errors);
    let fmt1 = format_source_verified_with_mode(rel, &src, mode)?.formatted;
    let fmt2 = format_source_with_mode(rel, &fmt1, mode)?.formatted;
    assert_eq!(fmt1, fmt2, "{rel} formatter is not idempotent");
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &fmt1, &mut i2, mode);
    assert!(p2.errors.is_empty(), "{rel} reparse errors");
    assert!(
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            mode,
        )
        .is_ok(),
        "{rel} formatter altered AST"
    );
    Ok(())
}

pub fn verify_exec_trace_order_proved(tag: &str, src: &str) -> TestRes {
    let unit = compile_checked_unit(tag, src)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let roots = executable_entry_roots(&res.residual_module, &[]);
    let (mut exec_res, _) = shake_residual_zir(res, &roots)?;
    let cert = emit_module_ddg_ranks(&mut exec_res.residual_module, &unit.interner)?;
    let rep = verify_trace_order_cert(&exec_res.residual_module, &cert, &unit.interner)?;
    assert_eq!(
        rep.grade,
        Grade::Proved,
        "[{tag}] TraceOrderCert not Proved"
    );
    Ok(())
}
