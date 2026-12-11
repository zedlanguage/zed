//! Shared harness utilities for the Ring-2 ecosystem sign-off suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, check_standalone_elf, emit_module_object, find_disallowed_symbols,
    link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    SyntaxMode, compile_source_with_mode, format_source_with_mode, format_word_surface,
    inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

pub type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub const CONFORMANCE_FILES: [(&str, &str, &str); 4] = [
    (
        "pins_diamond",
        "zed/apps/conformance/pins_diamond.zed",
        "int:222",
    ),
    ("pillars", "zed/apps/conformance/pillars.zed", "int:6"),
    (
        "corpus_backend",
        "zed/apps/conformance/corpus_backend.zed",
        "int:318",
    ),
    ("conformance", "zed/apps/conformance.zed", "int:531"),
];

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_ecosys_{tag}_{}_{}",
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

pub fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

pub fn discover_libzed_root() -> Result<PathBuf, Box<dyn Error>> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR")
        && !raw.is_empty()
    {
        let p = PathBuf::from(raw);
        if p.join("zed.manifest").is_file() {
            return Ok(p);
        }
        return Err(format!("ZED_LIBZED_DIR `{}` missing zed.manifest", p.display()).into());
    }
    let root = repo_root();
    for rel in ["../libzed", "libzed"] {
        let cand = root.join(rel);
        if cand.join("zed.manifest").is_file() {
            return Ok(cand);
        }
    }
    Err("libzed root not found (set ZED_LIBZED_DIR or place libzed/ beside workspace)".into())
}

pub fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

const PILLAR_LIB_DEPS: [&str; 3] = [
    "zed/lib/crypto.zed",
    "zed/lib/net/protobuf.zed",
    "zed/lib/formats/csv_tsv.zed",
];

pub fn compose_pillars_src() -> Result<String, Box<dyn Error>> {
    let mut parts = Vec::with_capacity(PILLAR_LIB_DEPS.len() + 1);
    for dep in PILLAR_LIB_DEPS {
        parts.push(strip_main(&read_rel(dep)?));
    }
    parts.push(read_rel("zed/apps/conformance/pillars.zed")?);
    Ok(parts.join("\n\n"))
}

pub fn compose_conformance_bundle(main_expr: &str) -> Result<String, Box<dyn Error>> {
    let mut parts = Vec::with_capacity(PILLAR_LIB_DEPS.len() + CONFORMANCE_FILES.len() + 1);
    for dep in PILLAR_LIB_DEPS {
        parts.push(strip_main(&read_rel(dep)?));
    }
    for &(_, rel, _) in &CONFORMANCE_FILES {
        parts.push(strip_main(&read_rel(rel)?));
    }
    parts.push(format!("main() -> int = {main_expr};"));
    Ok(parts.join("\n\n"))
}

pub fn check_hygiene(label: &str, text: &str) -> TestRes {
    let lower = text.to_ascii_lowercase();
    for &(a, b) in &[
        ("/", "home/"),
        ("/", "users/"),
        ("zed-", "impl"),
        ("zed-dev-", "dag"),
        ("single source ", "of truth"),
        ("russian ", "doll"),
    ] {
        let pat = format!("{a}{b}");
        assert!(
            !lower.contains(&pat),
            "[{label}] banned substring `{pat}` found"
        );
    }
    let word_pairs: &[(&str, &str)] = &[
        ("go", "lden"),
        ("se", "am"),
        ("se", "ams"),
        ("ga", "te"),
        ("ga", "tes"),
        ("ga", "ted"),
        ("ga", "ting"),
        ("leve", "rage"),
        ("guard", "rail"),
        ("fall", "back"),
        ("ro", "bust"),
        ("compre", "hensive"),
        ("open", "ai"),
        ("anth", "ropic"),
        ("clau", "de"),
        ("gemi", "ni"),
        ("cod", "ex"),
        ("op", "us"),
    ];
    let banned: Vec<String> = word_pairs.iter().map(|(a, b)| format!("{a}{b}")).collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        for word in &banned {
            assert_ne!(tok, word, "[{label}] banned word `{word}` found");
        }
    }
    Ok(())
}

pub fn check_max_fn_loc(label: &str, src: &str, max_loc: usize) {
    let mut in_fn = false;
    let mut depth = 0_i32;
    let mut start = 0_usize;
    let mut fname = "";
    for (idx, line) in src.lines().enumerate() {
        let ln = idx + 1;
        let t = line.trim_start();
        if !in_fn && !t.starts_with("//") {
            let head = t.strip_prefix("local ").unwrap_or(t);
            let is_fn_head = head.split_once('(').is_some_and(|(lhs, _)| {
                !lhs.is_empty()
                    && lhs.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && lhs.as_bytes()[0].is_ascii_lowercase()
            }) && !head.starts_with("if ")
                && !head.starts_with("while ");
            if is_fn_head {
                in_fn = true;
                start = ln;
                depth = 0;
                fname = t;
            }
        }
        if in_fn {
            let opens = line.bytes().filter(|&b| b == b'{').count() as i32;
            let closes = line.bytes().filter(|&b| b == b'}').count() as i32;
            depth += opens - closes;
            if (depth <= 0 && opens + closes > 0) || (depth == 0 && t.ends_with(';')) {
                let len = ln - start + 1;
                assert!(
                    len <= max_loc,
                    "[{label}:{start}] fn `{fname}` has {len} LOC > {max_loc}"
                );
                in_fn = false;
            }
        }
    }
}

pub fn compile_checked_with_mode(
    name: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<CompiledUnit, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "[{name}] parse errors: {:?}",
        parsed.errors
    );
    let fmt1 = format_source_with_mode(name, src, mode)?;
    let fmt2 = format_source_with_mode(name, &fmt1.formatted, mode)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] formatter not idempotent"
    );
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

pub fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    compile_checked_with_mode(name, src, SyntaxMode::DotAssign)
}

pub fn verify_four_way_and_elf(
    tag: &str,
    src: &str,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let unit = compile_checked(&format!("{tag}.zed"), src)?;
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert!(rep.max_check_executions <= 1, "[{tag}] duplicate check");
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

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
    let elf_bytes = fs::read(&linked.path)?;
    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(summary.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let info = inspect_elf64(&elf_bytes)?;
    assert_eq!(info.debug_bytes, 0, "[{tag}] stripped ELF kept debug bytes");
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for &bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] ELF exited non-zero");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);

    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = jit.call_entry_owned(&mut ctx)?;
    ctx.heap.release(res)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(summary.total_bytes as u64)
}

pub struct CompiledBundle {
    pub jit: JitModule,
    pub interner: Interner,
}

impl CompiledBundle {
    pub fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        Self::compile_with_proof_opts(name, src, true)
    }

    pub fn compile_with_proof_opts(
        name: &str,
        src: &str,
        enable_proof_opts: bool,
    ) -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_checked(name, src)?;
        let elab = unit.elaborated().ok_or("missing elaborated")?;
        let m = elab.module.clone();
        let rc = elab.rc_plan.clone();
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts,
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    pub fn call_surface(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
    ) -> Result<String, Box<dyn Error>> {
        let sym = self
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing fn `{fn_name}`"))?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let surf = {
            let w = out.as_ref(&ctx.heap)?;
            format_word_surface(ctx, w, &self.interner)
        };
        ctx.heap.release(out)?;
        Ok(surf)
    }
}

pub fn alloc_bytes(ctx: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bytes.len());
    for &b in bytes {
        elems.push(OwnedWord::int(i64::from(b)));
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for e in elems {
        ctx.heap.release(e)?;
    }
    Ok(arr)
}

pub fn alloc_ints(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(vals.len());
    for &v in vals {
        elems.push(OwnedWord::int(v));
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for e in elems {
        ctx.heap.release(e)?;
    }
    Ok(arr)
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

pub fn run_zed_entry_int(
    tag: &str,
    rel: &str,
    fn_name: Option<&str>,
) -> Result<i64, Box<dyn Error>> {
    let path = repo_root().join(rel);
    let raw = fs::read_to_string(&path)?;
    let mode = if rel.starts_with("zed/lib/")
        || rel.starts_with("zed/apps/")
        || rel.starts_with("zed/verify/self_proofs")
    {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    };
    let mut src = if mode == SyntaxMode::DotAssign
        && (raw.starts_with("import ") || raw.contains("\nimport "))
    {
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&path, &pkg)?;
        assert!(
            !ws.has_errors(),
            "[{tag}] workspace errors: {:?}",
            ws.diagnostics
        );
        link_workspace_to_source(&ws)
    } else {
        raw
    };
    if let Some(f) = fn_name {
        src.push_str(&format!("\nmain() -> int = {f}();\n"));
    }
    let mut unit = compile_checked_with_mode(&format!("{tag}.zed"), &src, mode)?;
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let m = elab.module.clone();
    let rc = elab.rc_plan.clone();
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    let b = CompiledBundle {
        jit,
        interner: unit.interner,
    };
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = b.jit.call_entry_owned(&mut ctx)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_int()
        .ok_or_else(|| format!("[{tag}] expected int return"))?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] leaked RtHeap objects");
    Ok(val)
}

pub fn parse_surface_i64(surf: &str, field: &str) -> Result<i64, Box<dyn Error>> {
    let needle = format!("{field}: ");
    let start = surf
        .find(&needle)
        .ok_or_else(|| format!("missing field `{field}` in `{surf}`"))?
        + needle.len();
    let rest = &surf[start..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit() && c != '-')
        .unwrap_or(rest.len());
    Ok(rest[..end].parse::<i64>()?)
}

pub fn decode_canonical_trace(canon: &str) -> Result<(i64, i64, i64, i64), Box<dyn Error>> {
    if let Some(rest) = canon.strip_prefix("int:") {
        Ok((1, rest.parse::<i64>()?, 0, 0))
    } else if let Some(hex) = canon.strip_prefix("f64:0x") {
        let bits = u64::from_str_radix(hex, 16)?;
        let lo = i64::from((bits & 0xFFFF_FFFF) as u32);
        let hi = i64::from((bits >> 32) as u32);
        Ok((2, lo, hi, 0))
    } else {
        Err(format!("unsupported canonical trace `{canon}`").into())
    }
}
