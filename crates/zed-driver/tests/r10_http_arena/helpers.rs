//! Shared 4-way differential parity, ELF audit, hygiene, and JIT helpers for Step 8 HttpArena.
#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_codegen::COMPILER_SYMBOL_DENYLIST;
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, build_workspace_aot, compile_source_with_mode, format_source_with_mode,
    inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

pub type Res<T> = Result<T, Box<dyn Error>>;

pub const ALL_NEW_NET_FILES: [&str; 15] = [
    "zed/lib/net/http_types.zed",
    "zed/lib/net/http1.zed",
    "zed/lib/net/http1_multipart.zed",
    "zed/lib/net/router.zed",
    "zed/lib/net/hpack_huffman.zed",
    "zed/lib/net/hpack.zed",
    "zed/lib/net/http2_helpers.zed",
    "zed/lib/net/http2.zed",
    "zed/lib/net/quic_frame.zed",
    "zed/lib/net/qpack_static.zed",
    "zed/lib/net/http3.zed",
    "zed/lib/net/grpc.zed",
    "zed/lib/net/websocket.zed",
    "zed/lib/net/http_arena_endpoints.zed",
    "zed/lib/net/http_arena.zed",
];

pub struct TempWork(PathBuf);

impl Drop for TempWork {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl TempWork {
    pub fn new(tag: &str) -> Res<Self> {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../build")
            .join(format!(
                "http-arena-{tag}-{}-{}",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir_all(&dir)?;
        let this = Self(dir);
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib");
        for file in [
            "zed.manifest",
            "net/protobuf.zed",
            "net/http_types.zed",
            "net/http1.zed",
            "net/http1_multipart.zed",
            "net/router.zed",
            "net/hpack_huffman.zed",
            "net/hpack.zed",
            "net/http2_helpers.zed",
            "net/http2.zed",
            "net/quic_frame.zed",
            "net/qpack_static.zed",
            "net/http3.zed",
            "net/grpc.zed",
            "net/websocket.zed",
            "net/http_arena_endpoints.zed",
            "net/http_arena.zed",
        ] {
            let dst = this.0.join(file);
            fs::create_dir_all(dst.parent().ok_or("missing parent dir")?)?;
            fs::copy(root.join(file), dst)?;
        }
        Ok(this)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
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
            if depth <= 0 && (opens > 0 || closes > 0 || t.ends_with(';')) {
                let span = ln - start + 1;
                assert!(
                    span <= max_loc,
                    "[{label}:{start}] `{fname}` is {span} LOC > {max_loc}"
                );
                in_fn = false;
            }
        }
    }
}

pub fn check_module_static(rel: &str) -> Res<()> {
    let path = repo_root().join(rel);
    let src = fs::read_to_string(&path)?;
    let loc = src.lines().count();
    assert!(loc <= 500, "[{rel}] {loc} LOC > 500");
    check_max_fn_loc(rel, &src, 80);

    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "[{rel}] parse errors: {:?}",
        parsed.errors
    );

    let f1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
    assert_eq!(f1.formatted, src, "[{rel}] CanonFmt drift detected");
    let f2 = format_source_with_mode(rel, &f1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(
        f1.formatted, f2.formatted,
        "[{rel}] CanonFmt not idempotent"
    );

    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&path, &pkg)?;
    assert!(
        !ws.has_errors(),
        "[{rel}] workspace errors: {:?}",
        ws.diagnostics
    );
    Ok(())
}

fn audit_elf_and_heap_clean(
    tag: &str,
    entry: &Path,
    linked: &str,
    pkg: PackageConfig,
) -> Res<usize> {
    let exe = entry.with_file_name("audited_elf");
    let audited = build_workspace_aot(entry, pkg, &BuildConfig::new(&exe))?;
    assert!(audited.binary.stripped, "[{tag}] AOT ELF must be stripped");
    assert!(
        audited.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] audited ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        audited.binary.size_bytes
    );
    let bytes = fs::read(&exe)?;
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF bytes {} >= {MAX_STANDALONE_AOT_BYTES}",
        bytes.len()
    );
    let rpaths = extract_elf_rpaths(&bytes)?;
    assert!(
        rpaths.is_empty(),
        "[{tag}] unexpected host RPATHs: {rpaths:?}"
    );
    let elf = inspect_elf64(&bytes)?;
    for sym in elf
        .defined
        .iter()
        .map(|s| &s.name)
        .chain(elf.undefined.iter())
    {
        let lower = sym.to_ascii_lowercase();
        assert!(
            COMPILER_SYMBOL_DENYLIST
                .iter()
                .all(|bad| !lower.contains(bad)),
            "[{tag}] disallowed compiler symbol `{sym}`"
        );
    }
    let unit =
        compile_source_with_mode(tag, linked, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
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
    let main_sym = unit.interner.get("main").ok_or("missing `main`")?;
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(1));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] heap leak detected");
    Ok(bytes.len())
}

pub fn verify_four_way_program(tag: &str, program: &str) -> Res<usize> {
    let work = TempWork::new(tag)?;
    let entry = work.path().join("entry.zed");
    fs::write(&entry, program)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors: {:?}",
        ws.diagnostics
    );
    let linked = link_workspace_to_source(&ws);

    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical,
        ],
        ["int:1"; 4],
        "[{tag}] 4-way mismatch: kernel={}, pre={}, post={}, aot={}",
        rep.kernel_canonical,
        rep.jit_pre_pe_canonical,
        rep.jit_post_pe_canonical,
        rep.aot_canonical
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );

    let audited_len = audit_elf_and_heap_clean(tag, &entry, &linked, pkg)?;
    eprintln!(
        "[r10_http_arena_parity] {tag}: 4-way=int:1, ELF={} B (audited={} B), live_objects=0",
        rep.aot_size_bytes, audited_len
    );
    Ok(audited_len)
}

pub fn compile_linked_jit(tag: &str, rel: &str) -> Res<(CompiledUnit, JitModule)> {
    let path = repo_root().join(rel);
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
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    Ok((unit, jit))
}

pub fn alloc_byte_array(ctx: &mut RtContext, data: &[u8]) -> Res<OwnedWord> {
    let mut elems = Vec::with_capacity(data.len());
    for &b in data {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

pub fn take_byte_array(ctx: &mut RtContext, word: OwnedWord) -> Res<Vec<u8>> {
    let items = {
        let wref = word.as_ref(&ctx.heap)?;
        match ctx.heap.inspect_obj_tag(wref)? {
            ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
            ObjTag::FlatI64 | ObjTag::FlatF64 => ctx.heap.inspect_flat_items(wref)?,
            ObjTag::PVecRoot => ctx.heap.inspect_pvec_items(wref)?,
            ObjTag::PamSeq => ctx.heap.inspect_pam_seq_items(wref)?,
            other => return Err(format!("expected list tag, got {other:?}").into()),
        }
    };
    let mut out = Vec::with_capacity(items.len());
    for it in items {
        out.push(u8::try_from(
            it.as_word().as_int().ok_or("non-int element")?,
        )?);
    }
    ctx.heap.release(word)?;
    Ok(out)
}
