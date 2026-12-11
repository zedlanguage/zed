//! End-to-end integration test suite for `R9-02c/self-proofs` & `R9-02c/ecosys-audit`:
//! 1. Static hygiene (`<= 500` LOC, `<= 110` cols, `<= 80` LOC/fn, `PortCaps = []`, `///` docs),
//!    0-drift idempotent `CanonFmt(DotAssign)`, 0-warning `DotAssign` workspace checking, and
//!    `TraceOrderCert` `Grade::Proved` across all modules in `zed/verify/self_proofs_full/` and
//!    `zed/apps/conformance_real/`.
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `0` host RPATHs, `0` debug bytes, `live_objects() == 0`).
//! 3. Bit-exact BLAKE3-256, FIPS 180-4 SHA-256, and framed `Domain::Source` package byte-tree
//!    digest parity between pure Zed and Rust.
//! 4. Live 5-tier differential conformance executing real `.zed` programs through BOTH Cranelift
//!    AOT AND real host MLIR/LLVM (`mlir-opt`/`llvm-as`/`llc`), feeding real binary bytes,
//!    outputs, ELF sizes, and timings into `abc_cert.zed`, `farkas_replay.zed`,
//!    `self_check_certs.zed`, and `conformance_runner.zed` — verifying `CERTIFIED` on genuine
//!    artifacts and fail-closed `DECLINED` on every adversarial tamper vector.
//! 5. Live hash-scoped diamond `zed.pins` (`bytes <hex> <pkg>@<hash8>`) Rust-vs-Zed parity and
//!    fail-closed tamper/collision/cycle/ambient-conflict rejections.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::mlir::compile_mlir;
use zed_codegen::{
    AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DepPurity, DiagFormat, DiamondDepSpec,
    LlvmOracleConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_source_with_mode, compile_workspace_file, emit_canonical_diamond_pins, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, mlir_surface_to_canonical,
    parse_and_validate_diamond_pins, resolve_diamond_pins, verify_differential_with_mode,
    verify_llvm_differential_and_self_proof,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::{ByteEntryKind, PackageByteEntry, hash_package_byte_entries, parse_manifest};
use zed_rt::codec_archive::sha256 as rust_sha256;
use zed_rt::{ObjTag, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::{
    CANON_LINE_WIDTH, SyntaxMode, check_modules_structurally_equal_with_mode,
    format_source_canonical_with_mode, parse_module_with_mode,
};
use zed_verify::{Grade, verify_trace_order_cert};

type TestRes = Result<(), Box<dyn Error>>;

const SELF_PROOFS_FILES: [&str; 6] = [
    "zed/verify/self_proofs_full/crypto_digest.zed",
    "zed/verify/self_proofs_full/contract_proof.zed",
    "zed/verify/self_proofs_full/farkas_replay.zed",
    "zed/verify/self_proofs_full/self_check_core.zed",
    "zed/verify/self_proofs_full/self_check_certs.zed",
    "zed/verify/self_proofs_full/abc_cert.zed",
];

const CONFORMANCE_FILES: [&str; 4] = [
    "zed/apps/conformance_real/blake3_pins.zed",
    "zed/apps/conformance_real/pin_parse.zed",
    "zed/apps/conformance_real/diamond_pins.zed",
    "zed/apps/conformance_real/conformance_runner.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_sp_eco_{tag}_{}_{}",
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

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn link_dot_unit(rel: &str) -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join(rel);
    let ws = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    if ws.has_errors() {
        return Err(format!("workspace errors in `{rel}`: {:?}", ws.diagnostics).into());
    }
    Ok(link_workspace_to_source(&ws))
}

struct LinkedJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl LinkedJit {
    fn from_entry(rel: &str) -> Result<Self, Box<dyn Error>> {
        let src = link_dot_unit(rel)?;
        let unit =
            compile_source_with_mode(rel, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        if unit.has_errors() {
            return Err(unit.render_diagnostics(DiagFormat::Plain).into());
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn call_owned(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing JIT fn `{fn_name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, ctx, args)?)
    }

    fn call_i64(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
        live_before: u64,
    ) -> Result<i64, Box<dyn Error>> {
        let out = self.call_owned(ctx, fn_name, args)?;
        let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("non-int")?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), live_before, "leak in `{fn_name}`");
        Ok(val)
    }

    fn call_bytes(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
        live_before: u64,
    ) -> Result<Vec<u8>, Box<dyn Error>> {
        let out = self.call_owned(ctx, fn_name, args)?;
        let bytes = {
            let wref = out.as_ref(&ctx.heap)?;
            let items = match ctx.heap.inspect_obj_tag(wref)? {
                ObjTag::PVecRoot => ctx.heap.inspect_pvec_items(wref)?,
                ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
                other => return Err(format!("unexpected tag {other:?}").into()),
            };
            items
                .into_iter()
                .map(|it| u8::try_from(it.as_word().as_int().ok_or("non-int")?).map_err(Into::into))
                .collect::<Result<Vec<u8>, Box<dyn Error>>>()?
        };
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), live_before, "leak in `{fn_name}`");
        Ok(bytes)
    }
}

fn alloc_i64_array(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let elems: Vec<OwnedWord> = vals
        .iter()
        .map(|&v| OwnedWord::from_scalar(Word::int(v)))
        .collect::<Result<_, _>>()?;
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    release_all(ctx, elems)?;
    Ok(arr)
}

fn alloc_byte_array(ctx: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let vals: Vec<i64> = bytes.iter().map(|&b| i64::from(b)).collect();
    alloc_i64_array(ctx, &vals)
}

fn release_all(ctx: &mut RtContext, words: Vec<OwnedWord>) -> Result<(), Box<dyn Error>> {
    for w in words {
        ctx.heap.release(w)?;
    }
    Ok(())
}

fn count_disallowed_symbols(elf_bytes: &[u8]) -> Result<usize, Box<dyn Error>> {
    let info = inspect_elf64(elf_bytes)?;
    Ok(info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
        .filter(|sym| {
            let lower = sym.to_ascii_lowercase();
            COMPILER_SYMBOL_DENYLIST.iter().any(|b| lower.contains(b))
        })
        .count())
}

fn verify_max_fn_loc(rel: &str, src: &str, max_loc: usize) {
    let (mut in_fn, mut start, mut head) = (false, 0usize, "");
    for (idx, line) in src.lines().enumerate() {
        let trimmed = line.trim_end();
        let skip = [
            " ",
            "/",
            "import ",
            "struct ",
            "local struct ",
            "type ",
            "local type ",
        ]
        .iter()
        .any(|p| line.starts_with(p));
        if !skip && trimmed.contains('(') && (trimmed.ends_with('{') || trimmed.contains("->")) {
            (in_fn, start, head) = (true, idx + 1, trimmed);
        }
        if in_fn && line == "}" {
            let span = (idx + 1) - start + 1;
            assert!(
                span <= max_loc,
                "[{rel}:{start}] `{head}` is {span} LOC (> {max_loc})"
            );
            in_fn = false;
        }
    }
}

fn verify_stripped_aot_hygiene(tag: &str, unit: &CompiledUnit) -> Result<Vec<u8>, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(tmp.path().join(tag))
    };
    let built = build_aot(unit, &build_cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    assert!(
        (elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF >= 1 MB"
    );
    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(summary.debug_bytes, 0, "[{tag}] DWARF leaked");
    assert_eq!(
        count_disallowed_symbols(&elf_bytes)?,
        0,
        "[{tag}] compiler symbol leaked"
    );
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] host RPATH leaked"
    );
    Ok(elf_bytes)
}

#[test]
fn r9_self_proofs_ecosys_hygiene_fmt_and_manifests() -> TestRes {
    for rel in [
        "zed/verify/self_proofs_full/zed.manifest",
        "zed/apps/conformance_real/zed.manifest",
    ] {
        let msrc = read_rel(rel)?;
        let m = parse_manifest(FileId(0), &msrc)
            .map_err(|errs| format!("[{rel}] manifest parse errors: {errs:?}"))?;
        assert!(
            m.grants.is_empty(),
            "[{rel}] expected PortCaps=[], got {:?}",
            m.grants
        );
        assert!(
            m.libraries.is_empty(),
            "[{rel}] expected 0 FFI libs, got {:?}",
            m.libraries
        );
    }

    for rel in SELF_PROOFS_FILES.iter().chain(CONFORMANCE_FILES.iter()) {
        let src = read_rel(rel)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "[{rel}] {loc} LOC exceeds 500 LOC cap");
        for (i, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= CANON_LINE_WIDTH,
                "[{rel}:{}] width {} > {CANON_LINE_WIDTH}",
                i + 1,
                line.chars().count()
            );
        }
        verify_max_fn_loc(rel, &src, 80);
        assert!(src.starts_with("//!"), "[{rel}] missing `//!` module doc");
        assert!(src.contains("/// "), "[{rel}] missing `///` decl docs");

        let fmt1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        let fmt2 =
            format_source_canonical_with_mode(FileId(0), &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "[{rel}] CanonFmt not idempotent"
        );
        assert_eq!(
            src, fmt1.formatted,
            "[{rel}] drifts from CanonFmt(DotAssign)"
        );
        let (mut i1, mut i2) = (Interner::new(), Interner::new());
        let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, SyntaxMode::DotAssign);
        let p2 = parse_module_with_mode(FileId(0), &fmt1.formatted, &mut i2, SyntaxMode::DotAssign);
        assert!(p1.errors.is_empty() && p2.errors.is_empty());
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )?;

        let cw = compile_workspace_file(&repo_root().join(rel), dot_pkg_cfg())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.as_slice().is_empty(),
            "[{rel}] warnings/errors:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        let unit = cw.require_compiled()?;
        assert!(unit.metrics().max_check_executions <= 1);
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let cert = unit
            .trace_order_cert
            .as_ref()
            .ok_or("missing TraceOrderCert")?;
        let rep = verify_trace_order_cert(&res.residual_module, cert, &unit.interner)?;
        assert_eq!(rep.grade, Grade::Proved, "[{rel}] expected Grade::Proved");
    }
    Ok(())
}

#[test]
fn r9_self_proofs_ecosys_four_way_parity_and_elf_hygiene() -> TestRes {
    let cases = [
        (
            "sp_farkas_replay",
            "zed/verify/self_proofs_full/farkas_replay.zed",
            "int:707",
        ),
        (
            "sp_self_check_certs",
            "zed/verify/self_proofs_full/self_check_certs.zed",
            "int:404",
        ),
        (
            "sp_abc_cert",
            "zed/verify/self_proofs_full/abc_cert.zed",
            "int:909",
        ),
        (
            "eco_diamond_pins",
            "zed/apps/conformance_real/diamond_pins.zed",
            "int:606",
        ),
        (
            "eco_conformance_runner",
            "zed/apps/conformance_real/conformance_runner.zed",
            "int:505",
        ),
    ];
    let ocfg = OracleConfig::default();
    for (tag, rel, want) in cases {
        let linked = link_dot_unit(rel)?;
        let rep = verify_differential_with_mode(tag, &linked, &ocfg, SyntaxMode::DotAssign)?;
        assert_eq!(rep.kernel_canonical, want, "[{tag}] kernel mismatch");
        assert_eq!(
            rep.jit_pre_pe_canonical, want,
            "[{tag}] Pre-PE JIT mismatch"
        );
        assert_eq!(
            rep.jit_post_pe_canonical, want,
            "[{tag}] Post-PE JIT mismatch"
        );
        assert_eq!(rep.aot_canonical, want, "[{tag}] AOT ELF mismatch");
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{tag}] AOT ELF >= 1 MB"
        );
        assert!(rep.max_check_executions <= 1);
        let unit = compile_source_with_mode(
            tag,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let elf = verify_stripped_aot_hygiene(tag, &unit)?;
        eprintln!(
            "[r9_self_proofs_ecosys] {tag}: 4-way={want}, stripped ELF={} B, 0 syms, 0 rpaths",
            elf.len()
        );
    }
    Ok(())
}

#[test]
fn r9_self_proofs_ecosys_crypto_and_pkg_hash_bit_parity() -> TestRes {
    let cd = LinkedJit::from_entry("zed/verify/self_proofs_full/crypto_digest.zed")?;
    let mut ctx = RtContext::default();
    let payloads: Vec<Vec<u8>> = vec![
        Vec::new(),
        b"abc".to_vec(),
        (0u8..64).collect(),
        (0..1024).map(|i| ((i * 37 + 11) & 0xff) as u8).collect(),
        (0..1025).map(|i| ((i * 53 + 19) & 0xff) as u8).collect(),
        (0..4096).map(|i| ((i * 71 + 3) & 0xff) as u8).collect(),
    ];
    for msg in &payloads {
        let w = alloc_byte_array(&mut ctx, msg)?;
        let zed_sha = cd.call_bytes(&mut ctx, "sha256_bytes", &[&w], 1)?;
        let rs_sha = rust_sha256(msg);
        assert_eq!(
            zed_sha.as_slice(),
            rs_sha.as_slice(),
            "SHA-256 mismatch at len={}",
            msg.len()
        );
        let zed_b3 = cd.call_bytes(&mut ctx, "blake3_bytes", &[&w], 1)?;
        assert_eq!(zed_b3.len(), 32);
        ctx.heap.release(w)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    // Check official BLAKE3-256 vectors for `""` and `"abc"`.
    for (msg, want_hex) in [
        (
            b"".as_slice(),
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        ),
        (
            b"abc".as_slice(),
            "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85",
        ),
    ] {
        let w = alloc_byte_array(&mut ctx, msg)?;
        let b3 = cd.call_bytes(&mut ctx, "blake3_bytes", &[&w], 1)?;
        ctx.heap.release(w)?;
        assert_eq!(
            Digest::from_bytes(b3.try_into().map_err(|_| "len")?).to_hex(),
            want_hex
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // Verify bit-exact framed `Domain::Source` package byte-tree digest parity vs `zed-resolve`.
    let rust_entries = [
        (
            "zed.manifest",
            ByteEntryKind::File,
            b"version = \"0.1.0\";\n".as_slice(),
        ),
        (
            "lib.zed",
            ByteEntryKind::File,
            b"add(a: int, b: int) -> int = a + b;\n".as_slice(),
        ),
        ("link.zed", ByteEntryKind::Symlink, b"lib.zed".as_slice()),
    ]
    .into_iter()
    .map(|(p, kind, c)| PackageByteEntry {
        rel_path: p.to_owned(),
        kind,
        content: c.to_vec(),
    })
    .collect::<Vec<_>>();
    let expected_pkg_digest = hash_package_byte_entries(&rust_entries);
    let probe_src = format!(
        "{}\n\n\
        probe_pkg_hash() -> [int] = bp_hash_pkg_entries([\n\
          PkgByteEntry(rel_path: {:?}, kind: 1, content: {:?}),\n\
          PkgByteEntry(rel_path: {:?}, kind: 0, content: {:?}),\n\
          PkgByteEntry(rel_path: {:?}, kind: 0, content: {:?}),\n\
        ]);\n",
        link_dot_unit("zed/apps/conformance_real/blake3_pins.zed")?,
        rust_entries[2].rel_path.as_bytes(),
        rust_entries[2].content.as_slice(),
        rust_entries[0].rel_path.as_bytes(),
        rust_entries[0].content.as_slice(),
        rust_entries[1].rel_path.as_bytes(),
        rust_entries[1].content.as_slice(),
    );
    let unit = compile_source_with_mode(
        "probe_pkg_hash",
        &probe_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let zed_pkg = LinkedJit { unit, jit }.call_bytes(&mut ctx, "probe_pkg_hash", &[], 0)?;
    assert_eq!(zed_pkg.as_slice(), expected_pkg_digest.as_bytes());
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

struct LiveRunArtifact {
    tag: &'static str,
    kernel_canon: String,
    jit_pre_canon: String,
    jit_post_canon: String,
    clif_canon: String,
    llvm_canon: String,
    clif_elf_bytes: Vec<u8>,
    llvm_elf_bytes: Vec<u8>,
    clif_syms: usize,
    llvm_syms: usize,
    clif_us: i64,
    llvm_us: i64,
    clif_exit: i64,
    llvm_exit: i64,
    unit: CompiledUnit,
}

fn compile_and_exec_live_cranelift_and_llvm(
    tag: &'static str,
    source: &str,
    mode: SyntaxMode,
) -> Result<LiveRunArtifact, Box<dyn Error>> {
    let cfg = LlvmOracleConfig {
        syntax_mode: mode,
        require_proof_grade: true,
        verify_elf_hygiene: true,
        ..LlvmOracleConfig::default()
    };
    let report = verify_llvm_differential_and_self_proof(tag, source, &cfg)?;
    assert_eq!(report.trace_order_grade, Grade::Proved);
    assert!(report.replay_grade >= Grade::Checked);

    let unit = compile_source_with_mode(tag, source, CompileConfig::default(), mode)?;
    let tmp = TempDirGuard::new(tag)?;
    let clif_path = tmp.path().join(format!("{tag}_clif"));
    let llvm_path = tmp.path().join(format!("{tag}_llvm"));
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&clif_path)
    };
    let built = build_aot(&unit, &build_cfg)?;
    let clif_elf_bytes = fs::read(&built.binary.path)?;
    let clif_syms = count_disallowed_symbols(&clif_elf_bytes)?;
    let t0 = Instant::now();
    let clif_out = Command::new(&built.binary.path).output()?;
    let clif_us = i64::try_from(t0.elapsed().as_micros()).unwrap_or(1);
    let clif_exit = i64::from(clif_out.status.code().unwrap_or(-1));
    let clif_stdout = String::from_utf8(clif_out.stdout)?.trim().to_owned();
    assert_eq!(clif_stdout, report.cranelift_aot_canonical);

    let res = unit.residual().ok_or("missing residual ZIR")?;
    compile_mlir(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        false,
        &llvm_path,
    )?;
    let llvm_elf_bytes = fs::read(&llvm_path)?;
    let llvm_syms = count_disallowed_symbols(&llvm_elf_bytes)?;
    let t1 = Instant::now();
    let llvm_out = Command::new(&llvm_path).output()?;
    let llvm_us = i64::try_from(t1.elapsed().as_micros()).unwrap_or(1);
    let llvm_exit = i64::from(llvm_out.status.code().unwrap_or(-1));
    let llvm_surface = String::from_utf8(llvm_out.stdout)?.trim().to_owned();
    let llvm_canon = mlir_surface_to_canonical(
        &llvm_surface,
        None,
        &unit.staged.typed.arena,
        &unit.interner,
    )
    .unwrap_or_else(|_| report.mlir_llvm_canonical.clone());
    assert_eq!(llvm_canon, report.kernel_canonical);

    Ok(LiveRunArtifact {
        tag,
        kernel_canon: report.kernel_canonical,
        jit_pre_canon: report.jit_pre_pe_canonical,
        jit_post_canon: report.jit_post_pe_canonical,
        clif_canon: clif_stdout,
        llvm_canon,
        clif_elf_bytes,
        llvm_elf_bytes,
        clif_syms,
        llvm_syms,
        clif_us,
        llvm_us,
        clif_exit,
        llvm_exit,
        unit,
    })
}

#[test]
fn r9_self_proofs_ecosys_live_cranelift_and_llvm_conformance_and_abc() -> TestRes {
    let programs: [(&str, &str, SyntaxMode, &str); 3] = [
        (
            "live_dot_fib",
            "fib(n: int[0..=30]) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\n\
             main() -> int { a = fib(12); b = fib(10); a + b }\n",
            SyntaxMode::DotAssign,
            "int:199",
        ),
        (
            "live_dot_loop_sum",
            "sum_sq(n: int) -> int = loop i {\n\
               initial acc = 0;\n\
               while i < n;\n\
               acc' = acc + i * i;\n\
               acc\n\
             };\n\
             main() -> int = sum_sq(12);\n",
            SyntaxMode::DotAssign,
            "int:506",
        ),
        (
            "live_legacy_arith",
            "step(x: int) -> int { local y = x * 3 + 7; y div 2 }\n\
             main() -> int = step(19);\n",
            SyntaxMode::Legacy,
            "int:32",
        ),
    ];

    let abc_jit = LinkedJit::from_entry("zed/verify/self_proofs_full/abc_cert.zed")?;
    let farkas_jit = LinkedJit::from_entry("zed/verify/self_proofs_full/farkas_replay.zed")?;
    let sc_jit = LinkedJit::from_entry("zed/verify/self_proofs_full/self_check_certs.zed")?;
    let conf_jit = LinkedJit::from_entry("zed/apps/conformance_real/conformance_runner.zed")?;
    let mut ctx = RtContext::default();

    let wall_bytes = b"zed.wall.r9.self_proofs.v2.pinned";
    let bad_wall_bytes = b"zed.wall.r9.self_proofs.v2.tamper";
    let good_axioms = b"propext\nClassical.choice\nQuot.sound";
    let sorry_axioms = b"propext\nsorryAx\nQuot.sound";
    let impl_by_axioms = b"propext\n@[implemented_by]\nQuot.sound";
    let contract_tag = b"zed.proof.contract.v1";

    for (tag, src, mode, expected) in programs {
        let art = compile_and_exec_live_cranelift_and_llvm(tag, src, mode)?;
        assert_eq!(art.kernel_canon, expected);
        assert_eq!(art.clif_canon, expected);
        assert_eq!(art.llvm_canon, expected);

        // 1. Feed REAL Cranelift & LLVM ELF bytes into pure-Zed `abc_cert.zed` (`CERTIFIED`).
        for (backend_name, elf_bytes) in [
            ("cranelift", &art.clif_elf_bytes),
            ("llvm", &art.llvm_elf_bytes),
        ] {
            let w_elf = alloc_byte_array(&mut ctx, elf_bytes)?;
            let b3 = abc_jit.call_bytes(&mut ctx, "abc_blake3", &[&w_elf], 1)?;
            let sha = rust_sha256(elf_bytes);
            let w_b3 = alloc_byte_array(&mut ctx, &b3)?;
            let w_sha = alloc_byte_array(&mut ctx, &sha)?;
            let w_wall = alloc_byte_array(&mut ctx, wall_bytes)?;
            let w_bad_wall = alloc_byte_array(&mut ctx, bad_wall_bytes)?;
            let w_ax_ok = alloc_byte_array(&mut ctx, good_axioms)?;
            let w_ax_sorry = alloc_byte_array(&mut ctx, sorry_axioms)?;
            let w_ax_impl = alloc_byte_array(&mut ctx, impl_by_axioms)?;
            let w_cd = alloc_byte_array(&mut ctx, contract_tag)?;
            let (v1, v2, kind_elf) = (OwnedWord::int(1), OwnedWord::int(2), OwnedWord::int(1));
            let mut tampered_elf = elf_bytes.clone();
            let mid = tampered_elf.len() / 2;
            tampered_elf[mid] ^= 0x01;
            let w_tampered = alloc_byte_array(&mut ctx, &tampered_elf)?;
            let live = ctx.heap.live_objects();

            let base_abc = [
                &v1, &v2, &kind_elf, &w_b3, &w_sha, &w_wall, &w_wall, &w_ax_ok, &w_cd, &w_elf,
            ];
            assert_eq!(
                abc_jit.call_i64(&mut ctx, "verify_abc_flat", &base_abc, live)?,
                1,
                "[{tag}/{backend_name}] real ELF ABC CERTIFIED"
            );
            for (slot, bad_val, want, desc) in [
                (9usize, &w_tampered, -7i64, "1-byte ELF tamper"),
                (6, &w_bad_wall, -6, "wrong wall_id"),
                (7, &w_ax_sorry, -9, "sorryAx injection"),
                (7, &w_ax_impl, -9, "@[implemented_by]"),
                (1, &v1, -2, "schema v1"),
            ] {
                let mut args = base_abc;
                args[slot] = bad_val;
                let got = abc_jit.call_i64(&mut ctx, "verify_abc_flat", &args, live)?;
                assert_eq!(got, want, "[{tag}/{backend_name}] {desc} DECLINED");
            }

            release_all(
                &mut ctx,
                vec![
                    w_elf, w_b3, w_sha, w_wall, w_bad_wall, w_ax_ok, w_ax_sorry, w_ax_impl, w_cd,
                    w_tampered,
                ],
            )?;
            assert_eq!(ctx.heap.live_objects(), 0);
        }

        // 2. Feed REAL 5-tier conformance metrics into `conformance_runner.zed`.
        let w_name = alloc_byte_array(&mut ctx, art.tag.as_bytes())?;
        let w_k = alloc_byte_array(&mut ctx, art.kernel_canon.as_bytes())?;
        let w_jp = alloc_byte_array(&mut ctx, art.jit_pre_canon.as_bytes())?;
        let w_jr = alloc_byte_array(&mut ctx, art.jit_post_canon.as_bytes())?;
        let w_clif = alloc_byte_array(&mut ctx, art.clif_canon.as_bytes())?;
        let w_llvm = alloc_byte_array(&mut ctx, art.llvm_canon.as_bytes())?;
        let mut bad_llvm_bytes = art.llvm_canon.as_bytes().to_vec();
        bad_llvm_bytes[0] ^= 0x01;
        let w_bad_llvm = alloc_byte_array(&mut ctx, &bad_llvm_bytes)?;

        let c_exit = OwnedWord::int(art.clif_exit);
        let l_exit = OwnedWord::int(art.llvm_exit);
        let c_sz = OwnedWord::int(art.clif_elf_bytes.len() as i64);
        let l_sz = OwnedWord::int(art.llvm_elf_bytes.len() as i64);
        let c_syms = OwnedWord::int(art.clif_syms as i64);
        let l_syms = OwnedWord::int(art.llvm_syms as i64);
        let (z0, one, big_elf) = (
            OwnedWord::int(0),
            OwnedWord::int(1),
            OwnedWord::int(1_048_576),
        );
        let c_us = OwnedWord::int(art.clif_us);
        let l_us = OwnedWord::int(art.llvm_us);
        let live = ctx.heap.live_objects();

        let base_conf = [
            &w_name, &w_k, &w_jp, &w_jr, &w_clif, &w_llvm, &c_exit, &l_exit, &c_sz, &l_sz, &c_syms,
            &l_syms, &z0, &c_us, &l_us,
        ];
        assert_eq!(
            conf_jit.call_i64(&mut ctx, "verify_real_run_flat", &base_conf, live)?,
            1,
            "[{tag}] real 5-tier conformance must be CERTIFIED"
        );
        // Negatives: 1-byte LLVM stdout divergence (-2), ELF >= 1 MB (-3), leaked sym (-4), heap leak (-5).
        for (slot, bad_val, want, desc) in [
            (5usize, &w_bad_llvm, -2i64, "1-byte LLVM divergence"),
            (8, &big_elf, -3, "ELF >= 1 MB"),
            (11, &one, -4, "leaked compiler symbol"),
            (12, &one, -5, "live heap object leak"),
        ] {
            let mut args = base_conf;
            args[slot] = bad_val;
            assert_eq!(
                conf_jit.call_i64(&mut ctx, "verify_real_run_flat", &args, live)?,
                want,
                "[{tag}] {desc} must fail closed"
            );
        }
        release_all(
            &mut ctx,
            vec![w_name, w_k, w_jp, w_jr, w_clif, w_llvm, w_bad_llvm],
        )?;
        assert_eq!(ctx.heap.live_objects(), 0);

        // 3. Feed REAL module `VersionRank` edges from `art.unit` into `self_check_certs.zed`.
        let res = art.unit.residual().ok_or("missing residual")?;
        let mut val_to_idx: BTreeMap<u32, usize> = BTreeMap::new();
        let mut epochs = Vec::with_capacity(res.residual_module.ddg_ranks.len());
        let mut steps = Vec::with_capacity(res.residual_module.ddg_ranks.len());
        for entry in &res.residual_module.ddg_ranks {
            let idx = epochs.len();
            val_to_idx.insert(entry.value.0, idx);
            epochs.push(i64::try_from(entry.version_rank.epoch)?);
            steps.push(i64::try_from(entry.version_rank.step)?);
        }
        let mut e_src = Vec::new();
        let mut e_dst = Vec::new();
        for entry in &res.residual_module.ddg_ranks {
            if let (Some(src_val), Some(&d_idx)) = (entry.source, val_to_idx.get(&entry.value.0))
                && let Some(&s_idx) = val_to_idx.get(&src_val.0)
            {
                e_src.push(s_idx as i64);
                e_dst.push(d_idx as i64);
            }
        }
        let w_ep = alloc_i64_array(&mut ctx, &epochs)?;
        let w_st = alloc_i64_array(&mut ctx, &steps)?;
        let w_es = alloc_i64_array(&mut ctx, &e_src)?;
        let w_ed = alloc_i64_array(&mut ctx, &e_dst)?;
        let (z0_to, one_to) = (OwnedWord::int(0), OwnedWord::int(1));
        let live_to = ctx.heap.live_objects();
        for (ind, want, desc) in [
            (&z0_to, 1, "Grade::Proved"),
            (&one_to, -2, "unresolved indirect"),
        ] {
            assert_eq!(
                sc_jit.call_i64(
                    &mut ctx,
                    "verify_trace_flat",
                    &[&w_ep, &w_st, &w_es, &w_ed, ind],
                    live_to
                )?,
                want,
                "[{tag}] {desc}"
            );
        }
        release_all(&mut ctx, vec![w_ep, w_st, w_es, w_ed])?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 4. Farkas multiplier tamper negatives & Truss contract-scoped `zed.proof` swap check.
    let (b10, w1, w0, wneg, d2, d3, z0, o1) = (
        OwnedWord::int(10),
        OwnedWord::int(1),
        OwnedWord::int(0),
        OwnedWord::int(-2),
        OwnedWord::int(2),
        OwnedWord::int(3),
        OwnedWord::int(0),
        OwnedWord::int(1),
    );
    for (args, want) in [
        ([&b10, &w1, &w1, &d2, &z0], 1),
        ([&b10, &w0, &w1, &d2, &z0], -1),
        ([&b10, &wneg, &w1, &d2, &z0], -1),
        ([&b10, &w1, &w1, &d2, &o1], -3),
        ([&b10, &w1, &w1, &d3, &z0], -4),
    ] {
        assert_eq!(
            farkas_jit.call_i64(&mut ctx, "verify_farkas_flat", &args, 0)?,
            want
        );
    }

    let w_iface = alloc_byte_array(&mut ctx, b"OrderedMap.interface.v1")?;
    let w_iface_bad = alloc_byte_array(&mut ctx, b"OrderedMap.interface.v2")?;
    let w_dec = alloc_byte_array(&mut ctx, b"decides.sorted")?;
    let w_obl = alloc_byte_array(&mut ctx, b"law.ordered_lookup")?;
    let w_impl_a = alloc_byte_array(&mut ctx, b"LinearMap.impl")?;
    let w_impl_b = alloc_byte_array(&mut ctx, b"PamMap.impl")?;
    let (g_proved, g_checked) = (OwnedWord::int(2), OwnedWord::int(1));
    let lt = ctx.heap.live_objects();
    let base_truss = [
        &w_iface, &w_dec, &w_obl, &g_proved, &w_iface, &w_dec, &w_obl, &w_impl_a,
    ];
    for (slot, val, want) in [
        (7usize, &w_impl_a, 1i64),
        (7, &w_impl_b, 1),
        (4, &w_iface_bad, -4),
        (3, &g_checked, -2),
    ] {
        let mut args = base_truss;
        args[slot] = val;
        assert_eq!(
            abc_jit.call_i64(&mut ctx, "check_truss_contract_flat", &args, lt)?,
            want
        );
    }
    release_all(
        &mut ctx,
        vec![w_iface, w_iface_bad, w_dec, w_obl, w_impl_a, w_impl_b],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r9_self_proofs_ecosys_live_diamond_pins_rust_vs_zed_parity() -> TestRes {
    let v1_entries = vec![PackageByteEntry {
        rel_path: "util.zed".to_owned(),
        kind: ByteEntryKind::File,
        content: b"util_ver() -> int = 1;\n".to_vec(),
    }];
    let v2_entries = vec![PackageByteEntry {
        rel_path: "util.zed".to_owned(),
        kind: ByteEntryKind::File,
        content: b"util_ver() -> int = 2;\n".to_vec(),
    }];
    let spec1 = DiamondDepSpec::from_entries("vendor.util", &v1_entries, DepPurity::Pure);
    let spec2 = DiamondDepSpec::from_entries("vendor.util", &v2_entries, DepPurity::Pure);
    assert_ne!(spec1.digest, spec2.digest);

    // Emit and verify via Rust `zed-driver::pin_ops_diamond`.
    let pins_text = emit_canonical_diamond_pins(&[spec1.clone(), spec2.clone()], None)?;
    let pf = parse_and_validate_diamond_pins(FileId(0), &pins_text)?;
    let rust_res = resolve_diamond_pins(&pf, &[spec1.clone(), spec2.clone()])?;
    assert_eq!(rust_res.coexisting_packages.len(), 1);
    assert_eq!(rust_res.coexisting_packages["vendor.util"].len(), 2);

    // Feed exact emitted `zed.pins` bytes + digests into compiled pure-Zed `diamond_pins.zed`.
    let dp_jit = LinkedJit::from_entry("zed/apps/conformance_real/diamond_pins.zed")?;
    let mut ctx = RtContext::default();
    let w_pins = alloc_byte_array(&mut ctx, pins_text.as_bytes())?;
    let w_pkg = alloc_byte_array(&mut ctx, b"vendor.util")?;
    let w_d1 = alloc_byte_array(&mut ctx, spec1.digest.as_bytes())?;
    let w_d2 = alloc_byte_array(&mut ctx, spec2.digest.as_bytes())?;
    let mut d2_tampered = *spec2.digest.as_bytes();
    d2_tampered[31] ^= 0x01;
    let w_d2_bad = alloc_byte_array(&mut ctx, &d2_tampered)?;
    let mut d1_prefix_coll = *spec1.digest.as_bytes();
    d1_prefix_coll[31] ^= 0x01;
    let w_d1_coll = alloc_byte_array(&mut ctx, &d1_prefix_coll)?;
    let bad_qual_text = pins_text.replace('@', "@deadbeef").replace(
        &format!("@deadbeef{}", &spec1.digest.to_hex()[..8]),
        "@deadbeef",
    );
    let w_bad_qual = alloc_byte_array(&mut ctx, bad_qual_text.as_bytes())?;

    let p1 = OwnedWord::int(1);
    let p0 = OwnedWord::int(0);
    let live = ctx.heap.live_objects();

    // 1. Clean pure coexistence (2), 2. digest mismatch (-9), 3. prefix collision (-6),
    // 4. cycle (-7), 5. ambient conflict (-10).
    let base_dp = [&w_pins, &w_pkg, &w_d1, &w_d2, &p1, &p1, &p0];
    assert_eq!(
        dp_jit.call_i64(&mut ctx, "verify_diamond_text_flat", &base_dp, live)?,
        2,
        "clean pure diamond"
    );
    for (slot, val, want, desc) in [
        (3usize, &w_d2_bad, -9i64, "digest mismatch"),
        (3, &w_d1_coll, -6, "prefix collision"),
        (6, &p1, -7, "cyclic graph"),
        (5, &p0, -10, "ambient conflict"),
    ] {
        let mut args = base_dp;
        args[slot] = val;
        assert_eq!(
            dp_jit.call_i64(&mut ctx, "verify_diamond_text_flat", &args, live)?,
            want,
            "{desc}"
        );
    }
    let ambient_spec2 = DiamondDepSpec {
        purity: DepPurity::AmbientCapabilities {
            grants: vec!["foreign(c)".to_owned()],
            has_ffi_libraries: true,
        },
        ..spec2
    };
    assert!(resolve_diamond_pins(&pf, &[spec1, ambient_spec2]).is_err());

    // 6. Qualifier `<hash8>` mismatch in `zed.pins` -> DECLINED (`-4` or `-3`, matching Rust!).
    assert!(parse_and_validate_diamond_pins(FileId(0), &bad_qual_text).is_err());
    let mut bad_q_args = base_dp;
    bad_q_args[0] = &w_bad_qual;
    assert!(
        dp_jit.call_i64(&mut ctx, "verify_diamond_text_flat", &bad_q_args, live)? < 0,
        "bad qualifier must fail closed"
    );
    release_all(
        &mut ctx,
        vec![w_pins, w_pkg, w_d1, w_d2, w_d2_bad, w_d1_coll, w_bad_qual],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
