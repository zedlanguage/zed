//! Shared harness for self-hosted codecs and Perceus VFS differential parity
//! and 4-way + stripped AOT ELF verification (`zed/bootstrap_full/rt/**`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, format_source_verified_with_mode, format_source_with_mode,
    inspect_elf64, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

pub type TestRes = Result<(), Box<dyn Error>>;

pub const ALL_RT_ZED_MODULES: &[&str] = &[
    "zed/bootstrap_full/rt/codec_text_tsv.zed",
    "zed/bootstrap_full/rt/codec_archive.zed",
    "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/gzip_dec.zed",
    "zed/bootstrap_full/rt/codec_archive/deflate_enc.zed",
    "zed/bootstrap_full/rt/codec_archive/bzip2.zed",
    "zed/bootstrap_full/rt/codec_archive/bzip2_enc.zed",
    "zed/bootstrap_full/rt/codec_archive/lzma2.zed",
    "zed/bootstrap_full/rt/codec_archive/xz.zed",
    "zed/bootstrap_full/rt/codec_archive/tar.zed",
    "zed/bootstrap_full/rt/codec_archive/zip.zed",
    "zed/bootstrap_full/rt/codec_archive/rar.zed",
    "zed/bootstrap_full/rt/codec_archive/zip_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/zip_enc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/wrap.zed",
    "zed/bootstrap_full/rt/vfs/cache_budget.zed",
    "zed/bootstrap_full/rt/vfs/slice.zed",
    "zed/bootstrap_full/rt/vfs/tar_view.zed",
    "zed/bootstrap_full/rt/vfs.zed",
    "zed/bootstrap_full/rt/vfs/gzip_mount.zed",
];

pub const STANDALONE_RT_MODULES: &[&str] = &[
    "zed/bootstrap_full/rt/codec_text_tsv.zed",
    "zed/bootstrap_full/rt/codec_archive.zed",
    "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/deflate_enc.zed",
    "zed/bootstrap_full/rt/codec_archive/bzip2.zed",
    "zed/bootstrap_full/rt/codec_archive/bzip2_enc.zed",
    "zed/bootstrap_full/rt/codec_archive/lzma2.zed",
    "zed/bootstrap_full/rt/codec_archive/xz.zed",
    "zed/bootstrap_full/rt/codec_archive/tar.zed",
    "zed/bootstrap_full/rt/codec_archive/zip.zed",
    "zed/bootstrap_full/rt/codec_archive/rar.zed",
    "zed/bootstrap_full/rt/vfs/cache_budget.zed",
    "zed/bootstrap_full/rt/vfs/slice.zed",
];

pub const ARCHIVE_ZED_MODULES: &[&str] = &[
    "zed/bootstrap_full/rt/codec_archive.zed",
    "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/gzip_dec.zed",
    "zed/bootstrap_full/rt/codec_archive/deflate_enc.zed",
    "zed/bootstrap_full/rt/codec_archive/bzip2.zed",
    "zed/bootstrap_full/rt/codec_archive/bzip2_enc.zed",
    "zed/bootstrap_full/rt/codec_archive/lzma2.zed",
    "zed/bootstrap_full/rt/codec_archive/xz.zed",
    "zed/bootstrap_full/rt/codec_archive/tar.zed",
    "zed/bootstrap_full/rt/codec_archive/zip.zed",
    "zed/bootstrap_full/rt/codec_archive/rar.zed",
    "zed/bootstrap_full/rt/codec_archive/zip_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/zip_enc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/wrap.zed",
];

pub const VFS_ZED_MODULES: &[&str] = &[
    "zed/bootstrap_full/rt/codec_archive/crc_deflate.zed",
    "zed/bootstrap_full/rt/codec_archive/gzip_dec.zed",
    "zed/bootstrap_full/rt/vfs/cache_budget.zed",
    "zed/bootstrap_full/rt/vfs/slice.zed",
    "zed/bootstrap_full/rt/vfs/tar_view.zed",
    "zed/bootstrap_full/rt/vfs.zed",
    "zed/bootstrap_full/rt/vfs/gzip_mount.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        Self::new_under(&std::env::temp_dir(), tag)
    }

    pub fn new_in_repo(tag: &str) -> Result<Self, Box<dyn Error>> {
        Self::new_under(&repo_root().join("build"), tag)
    }

    fn new_under(base: &Path, tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = base.join(format!(
            "zed_r9_codecs_vfs_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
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

pub fn load_rt_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

pub fn load_merged(rels: &[&str], trailer: &str) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in rels {
        out.push_str(&load_rt_zed(rel)?);
        out.push('\n');
    }
    if !trailer.is_empty() {
        out.push_str(trailer);
        out.push('\n');
    }
    Ok(out)
}

pub fn verify_zed_parse_and_format(label: &str, src: &str, check_loc: bool) -> TestRes {
    if check_loc {
        let loc = src.lines().count();
        assert!(loc <= 500, "`{label}` has {loc} LOC (> 500 limit)");
    }
    let mut p_int = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut p_int, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "parse errors in `{label}`: {:?}",
        parsed.errors
    );
    let fmt1 = format_source_verified_with_mode(label, src, SyntaxMode::DotAssign)
        .map_err(|e| format!("format_source_verified failed for `{label}`: {e}"))?
        .formatted;
    let fmt2 = format_source_with_mode(label, &fmt1, SyntaxMode::DotAssign)
        .map_err(|e| format!("second format_source failed for `{label}`: {e}"))?
        .formatted;
    assert_eq!(fmt1, fmt2, "formatter not idempotent on `{label}`");
    Ok(())
}

pub fn verify_zed_source_clean(label: &str, src: &str, check_loc: bool) -> TestRes {
    verify_zed_parse_and_format(label, src, check_loc)?;
    let mut c_int = Interner::new();
    let checked =
        check_module_source_with_config(FileId(0), src, &mut c_int, CheckConfig::DOT_ASSIGN);
    assert!(
        checked.2.diags.is_empty(),
        "zed-check diagnostics in `{label}`: {:?}",
        checked.2.diags
    );
    Ok(())
}

pub fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "compile errors in `{name}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

pub struct CompiledJit {
    pub unit: CompiledUnit,
    pub jit: JitModule,
}

impl CompiledJit {
    pub fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_checked(name, src)?;
        let elab = unit.elaborated().ok_or("missing elaborated module")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    pub fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing Zed symbol `{name}`").into())
    }

    pub fn call_int(
        &self,
        fn_name: &str,
        ctx: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<i64, Box<dyn Error>> {
        let sym = self.sym(fn_name)?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let val = out
            .as_ref(&ctx.heap)?
            .as_int()
            .ok_or_else(|| format!("`{fn_name}` did not return int"))?;
        ctx.heap.release(out)?;
        Ok(val)
    }

    pub fn call_bytes(
        &self,
        fn_name: &str,
        ctx: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<Vec<u8>, Box<dyn Error>> {
        let sym = self.sym(fn_name)?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let bytes = pvec_to_bytes(ctx, &out)?;
        ctx.heap.release(out)?;
        Ok(bytes)
    }
}

pub fn fresh_ctx() -> RtContext {
    RtContext::new(DEFAULT_STACK_LIMIT)
}

pub fn bytes_to_pvec(ctx: &mut RtContext, data: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let words: Vec<OwnedWord> = data.iter().map(|&b| OwnedWord::int(i64::from(b))).collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

pub fn vec_bytes_to_pvec(
    ctx: &mut RtContext,
    items: &[&[u8]],
) -> Result<OwnedWord, Box<dyn Error>> {
    let mut owned = Vec::with_capacity(items.len());
    for item in items {
        owned.push(bytes_to_pvec(ctx, item)?);
    }
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let res = ctx.heap.alloc_pvec_owned(&refs)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    Ok(res)
}

pub fn ints_to_pvec(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let words: Vec<OwnedWord> = vals.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = words.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

pub fn pvec_to_bytes(ctx: &RtContext, word: &OwnedWord) -> Result<Vec<u8>, Box<dyn Error>> {
    let items = ctx.heap.inspect_pvec_items(word.as_ref(&ctx.heap)?)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let v = item.as_int().ok_or("expected int byte in Vec(int)")?;
        let b = u8::try_from(v).map_err(|_| format!("byte out of range: {v}"))?;
        out.push(b);
    }
    Ok(out)
}

pub fn pvec_to_ints(ctx: &RtContext, word: &OwnedWord) -> Result<Vec<i64>, Box<dyn Error>> {
    let items = ctx.heap.inspect_pvec_items(word.as_ref(&ctx.heap)?)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(item.as_int().ok_or("expected int in Vec(int)")?);
    }
    Ok(out)
}

pub fn assert_4way_and_elf_audit(
    tag: &str,
    full_src: &str,
    expected: &str,
    enforce_1mb: bool,
) -> TestRes {
    let unit = compile_checked(&format!("{tag}.zed"), full_src)?;
    let cfg = OracleConfig {
        strip_aot: enforce_1mb,
        ..OracleConfig::default()
    };
    let rep = verify_differential_with_mode(tag, full_src, &cfg, SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    if enforce_1mb {
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{tag}] AOT ELF {} B >= 1 MB",
            rep.aot_size_bytes
        );
    }
    audit_emitted_stripped_elf(tag, &unit, &rep.aot_canonical, enforce_1mb)
}

fn audit_emitted_stripped_elf(
    tag: &str,
    unit: &CompiledUnit,
    expected_out: &str,
    enforce_1mb: bool,
) -> TestRes {
    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    if enforce_1mb {
        assert!(
            linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{tag}] stripped ELF {} B >= 1 MB",
            linked.size_bytes
        );
    }
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected_out);
    eprintln!(
        "[r9_port_codecs_vfs] {tag}: 4-way + ELF PASS canonical={expected_out} aot_bytes={}",
        linked.size_bytes
    );
    Ok(())
}

pub fn call_err_bytes_tuple(
    jit: &CompiledJit,
    fn_name: &str,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<(i64, Vec<u8>), Box<dyn Error>> {
    let sym = jit.sym(fn_name)?;
    let out = jit.jit.call_by_name_owned(sym, ctx, args)?;
    let tup = ctx.heap.inspect_tuple_items(out.as_ref(&ctx.heap)?)?;
    let err = tup[0].as_int().ok_or("missing err")?;
    let items = ctx.heap.inspect_pvec_items(tup[1])?;
    let mut bytes = Vec::with_capacity(items.len());
    for it in items {
        bytes.push(u8::try_from(it.as_int().ok_or("byte int")?)?);
    }
    ctx.heap.release(out)?;
    Ok((err, bytes))
}

pub fn call_err_cnt_bytes_triple(
    jit: &CompiledJit,
    fn_name: &str,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<(i64, i64, Vec<u8>), Box<dyn Error>> {
    let sym = jit.sym(fn_name)?;
    let out = jit.jit.call_by_name_owned(sym, ctx, args)?;
    let tup = ctx.heap.inspect_tuple_items(out.as_ref(&ctx.heap)?)?;
    let err = tup[0].as_int().ok_or("missing err")?;
    let cnt = tup[1].as_int().ok_or("missing cnt")?;
    let items = ctx.heap.inspect_pvec_items(tup[2])?;
    let mut bytes = Vec::with_capacity(items.len());
    for it in items {
        bytes.push(u8::try_from(it.as_int().ok_or("byte int")?)?);
    }
    ctx.heap.release(out)?;
    Ok((err, cnt, bytes))
}

pub fn build_valid_rar4_stored(name: &str, payload: &[u8]) -> Vec<u8> {
    use zed_rt::codec_archive::{RAR4_MAGIC, crc32_ieee};

    let mut out = Vec::from(RAR4_MAGIC);
    let main_h = [0x73_u8, 0x00, 0x00, 13, 0, 0, 0, 0, 0, 0, 0];
    let mcrc = (crc32_ieee(&main_h) & 0xffff) as u16;
    out.extend_from_slice(&mcrc.to_le_bytes());
    out.extend_from_slice(&main_h);

    let nb = name.as_bytes();
    let hsize = (32 + nb.len()) as u16;
    let mut fh = Vec::new();
    fh.push(0x74);
    fh.extend_from_slice(&0x8000_u16.to_le_bytes());
    fh.extend_from_slice(&hsize.to_le_bytes());
    fh.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    fh.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    fh.push(3);
    fh.extend_from_slice(&crc32_ieee(payload).to_le_bytes());
    fh.extend_from_slice(&0_u32.to_le_bytes());
    fh.push(29);
    fh.push(0x30);
    fh.extend_from_slice(&(nb.len() as u16).to_le_bytes());
    fh.extend_from_slice(&0_u32.to_le_bytes());
    fh.extend_from_slice(nb);
    let fcrc = (crc32_ieee(&fh) & 0xffff) as u16;
    out.extend_from_slice(&fcrc.to_le_bytes());
    out.extend_from_slice(&fh);
    out.extend_from_slice(payload);

    let end_h = [0x7b_u8, 0x00, 0x40, 7, 0];
    let ecrc = (crc32_ieee(&end_h) & 0xffff) as u16;
    out.extend_from_slice(&ecrc.to_le_bytes());
    out.extend_from_slice(&end_h);
    out
}
