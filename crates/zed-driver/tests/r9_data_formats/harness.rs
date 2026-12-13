//! Shared compilation, heap-marshaling, and 4-way differential parity helpers for
//! `r9_data_formats.rs` (`R9-02c/data-formats`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, format_word_surface, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{ObjTag, OwnedWord, RtContext, RtHeap, Word, WordRef};
use zed_span::FileId;
use zed_stage::{
    MixConfig, MixResidualCache, StageLimits, compile_unit_interleaved_with_mode, mix_staged_unit,
};
use zed_syntax::{SyntaxMode, format_module, parse_module_with_mode};

pub type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_formats_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn hex_decode(hex: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(hex.len() / 2);
    for pair in hex.as_bytes().as_chunks::<2>().0 {
        out.push(u8::from_str_radix(std::str::from_utf8(pair)?, 16)?);
    }
    Ok(out)
}

pub fn load_zed_lib(rel_path: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/lib")
        .join(rel_path);
    let raw = fs::read_to_string(&path)?;
    if raw.starts_with("import ") || raw.contains("\nimport ") {
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&path, &pkg)?;
        assert!(
            !ws.has_errors(),
            "workspace load {rel_path}: {:?}",
            ws.diagnostics
        );
        return Ok(link_workspace_to_source(&ws));
    }
    Ok(raw)
}

pub struct CompiledLib {
    pub jit: JitModule,
    pub interner: Interner,
}

impl CompiledLib {
    pub fn compile(src: &str) -> Result<Self, Box<dyn Error>> {
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            src,
            zed_check::intrinsics::IntrinsicCheckConfig::default(),
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            staged.parsed.errors.is_empty(),
            "parse: {:?}",
            staged.parsed.errors
        );
        assert!(
            staged.resolved.errors.is_empty(),
            "resolve: {:?}",
            staged.resolved.errors
        );
        assert!(!staged.typed.has_errors(), "type: {:?}", staged.typed.diags);
        let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
        let atoms = AtomTable::from_interner(&mut interner);
        let cfg = JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        Ok(Self {
            jit: JitModule::compile(&elab.module, &elab.rc_plan, cfg)?,
            interner,
        })
    }

    pub fn call(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("unknown fn `{fn_name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, ctx, args)?)
    }

    pub fn expect_surface(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
        want: &str,
    ) -> TestRes {
        let out = self.call(ctx, fn_name, args)?;
        assert_eq!(take_surface(ctx, out, &self.interner)?, want);
        Ok(())
    }

    pub fn call_bytes_surface(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        raw: &[u8],
        extra: &[&OwnedWord],
    ) -> Result<String, Box<dyn Error>> {
        let inp = alloc_bytes(ctx, raw)?;
        let mut args = Vec::with_capacity(1 + extra.len());
        args.push(&inp);
        args.extend_from_slice(extra);
        let res = self.call_surface(ctx, fn_name, &args);
        ctx.heap.release(inp)?;
        res
    }

    pub fn expect_bytes_err(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        raw: &[u8],
        extra: &[&OwnedWord],
        want: &str,
    ) -> TestRes {
        assert_eq!(self.call_bytes_surface(ctx, fn_name, raw, extra)?, want);
        Ok(())
    }

    pub fn call_surface(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
    ) -> Result<String, Box<dyn Error>> {
        let out = self.call(ctx, fn_name, args)?;
        take_surface(ctx, out, &self.interner)
    }

    pub fn call_int(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
    ) -> Result<i64, Box<dyn Error>> {
        let out = self.call(ctx, fn_name, args)?;
        take_int(ctx, out)
    }
}

pub fn iw(n: i64) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(OwnedWord::from_scalar(Word::int(n))?)
}

pub fn bw(b: bool) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(OwnedWord::from_scalar(Word::bool(b))?)
}

pub fn release_all(ctx: &mut RtContext, ws: impl IntoIterator<Item = OwnedWord>) -> TestRes {
    for w in ws {
        ctx.heap.release(w)?;
    }
    Ok(())
}

fn alloc_arr(ctx: &mut RtContext, elems: Vec<OwnedWord>) -> Result<OwnedWord, Box<dyn Error>> {
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    release_all(ctx, elems)?;
    Ok(arr)
}

pub fn alloc_bytes(ctx: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    alloc_arr(
        ctx,
        bytes
            .iter()
            .map(|&b| iw(i64::from(b)))
            .collect::<Result<Vec<_>, _>>()?,
    )
}

pub fn alloc_ints(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    alloc_arr(
        ctx,
        vals.iter().map(|&v| iw(v)).collect::<Result<Vec<_>, _>>()?,
    )
}

fn read_list_ints(heap: &RtHeap, wref: WordRef<'_>) -> Result<Vec<i64>, Box<dyn Error>> {
    let items = match heap.inspect_obj_tag(wref)? {
        ObjTag::Array => heap.inspect_array_items(wref)?,
        ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => heap.inspect_pvec_items(wref)?,
        ObjTag::PamSeq => heap.inspect_pam_seq_items(wref)?,
        other => return Err(format!("expected list, got {other:?}").into()),
    };
    items
        .into_iter()
        .map(|it| it.as_int().ok_or_else(|| "non-int".into()))
        .collect()
}

pub fn take_bytes(ctx: &mut RtContext, val: OwnedWord) -> Result<Vec<u8>, Box<dyn Error>> {
    let ints = read_list_ints(&ctx.heap, val.as_ref(&ctx.heap)?)?;
    ctx.heap.release(val)?;
    ints.into_iter()
        .map(|v| u8::try_from(v).map_err(Into::into))
        .collect()
}

pub fn take_ints(ctx: &mut RtContext, val: OwnedWord) -> Result<Vec<i64>, Box<dyn Error>> {
    let out = read_list_ints(&ctx.heap, val.as_ref(&ctx.heap)?)?;
    ctx.heap.release(val)?;
    Ok(out)
}

pub fn take_int(ctx: &mut RtContext, val: OwnedWord) -> Result<i64, Box<dyn Error>> {
    let v = val.as_ref(&ctx.heap)?.as_int().ok_or("expected int")?;
    ctx.heap.release(val)?;
    Ok(v)
}

pub fn take_surface(
    ctx: &mut RtContext,
    val: OwnedWord,
    interner: &Interner,
) -> Result<String, Box<dyn Error>> {
    let text = format_word_surface(ctx, val.as_ref(&ctx.heap)?, interner);
    ctx.heap.release(val)?;
    Ok(text)
}

/// Parses an integer field `key: <num>` from Zed record surface text.
pub fn field_i64(surface: &str, key: &str) -> Result<i64, Box<dyn Error>> {
    let needle = format!("{key}: ");
    let start = surface
        .find(&needle)
        .ok_or_else(|| format!("missing `{key}` in `{surface}`"))?
        + needle.len();
    let rest = &surface[start..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit() && c != '-')
        .unwrap_or(rest.len());
    Ok(rest[..end].parse::<i64>()?)
}

pub fn verify_module_four_way_and_hygiene(tag: &str, rel_path: &str, expected: &str) -> TestRes {
    let raw_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/lib")
        .join(rel_path);
    let raw = fs::read_to_string(&raw_path)?;
    assert!(raw.lines().count() <= 500, "[{tag}] {rel_path} > 500 LOC");
    let src = load_zed_lib(rel_path)?;
    let mut chk_int = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &src, &mut chk_int, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "[{tag}] resolve: {:?}",
        resolved.errors
    );
    assert!(
        typed.diags.as_slice().is_empty(),
        "[{tag}] diags: {:?}",
        typed.diags.as_slice()
    );

    let fmt1 = format_module(&parsed.arena, &chk_int, &parsed.top_decls);
    let mut fmt_int = Interner::new();
    let p_fmt = parse_module_with_mode(FileId(0), &fmt1, &mut fmt_int, SyntaxMode::DotAssign);
    assert!(
        p_fmt.errors.is_empty(),
        "[{tag}] re-parse: {:?}",
        p_fmt.errors
    );
    assert_eq!(
        fmt1,
        format_module(&p_fmt.arena, &fmt_int, &p_fmt.top_decls)
    );

    let rep =
        verify_differential_with_mode(tag, &src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [expected, expected, expected, expected]
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES && rep.max_check_executions <= 1);

    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_mode(
        FileId(0),
        &src,
        zed_check::intrinsics::IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )?;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing residual")?;
    let atoms = AtomTable::from_interner(&mut interner);
    let obj = emit_module_object(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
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
    let tmp = TempDirGuard::new(tag)?;
    let mut link_cfg = LinkConfig::new(tmp.0.join(tag));
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    eprintln!(
        "[r9_data_formats] {tag}: 4-way={expected}, stripped_aot_elf={} B (< 1 MB), 0 compiler symbols, 0 host rpaths",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = sym.to_ascii_lowercase();
        assert!(
            COMPILER_SYMBOL_DENYLIST
                .iter()
                .all(|bad| !lower.contains(bad)),
            "[{tag}] leaked `{sym}`"
        );
    }
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] host rpaths"
    );
    let run = Command::new(&linked.path).output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == expected);
    Ok(())
}
