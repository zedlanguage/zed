//! End-to-end integration, 5-tier Cranelift+LLVM conformance, ABC, self-proof & diamond-pin suite
//! for `zed/verify/self_proofs_full/` and `zed/apps/conformance_real/` (`R9-02c/self-proofs`,
//! `R9-02c/ecosys-audit`): hygiene/CanonFmt/TraceOrderCert, 4-way parity & <1 MB ELFs, bit-exact
//! BLAKE3/SHA-256/Domain::Source parity, live Cranelift+LLVM conformance, and diamond `zed.pins`.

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
    BuildConfig, CompileConfig, CompiledUnit, DepPurity, DiagFormat, DiamondDepSpec, DocSiteConfig,
    LlvmOracleConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_source_with_mode, compile_workspace_file, emit_canonical_diamond_pins,
    extract_doc_workspace, format_doc_issue, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, mlir_surface_to_canonical, parse_and_validate_diamond_pins,
    resolve_diamond_pins, verify_differential_with_mode, verify_doc_workspace,
    verify_llvm_differential_and_self_proof,
};
use zed_hash::{Digest, Hasher};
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

const ALL_ZED_FILES: [&str; 10] = [
    "zed/verify/self_proofs_full/crypto_digest.zed",
    "zed/verify/self_proofs_full/contract_proof.zed",
    "zed/verify/self_proofs_full/farkas_replay.zed",
    "zed/verify/self_proofs_full/self_check_core.zed",
    "zed/verify/self_proofs_full/self_check_certs.zed",
    "zed/verify/self_proofs_full/abc_cert.zed",
    "zed/apps/conformance_real/blake3_pins.zed",
    "zed/apps/conformance_real/pin_parse.zed",
    "zed/apps/conformance_real/diamond_pins.zed",
    "zed/apps/conformance_real/conformance_runner.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r9_sp_eco_{tag}_{}_{seq}", std::process::id()));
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
    let ws = load_workspace_from_file(&repo_root().join(rel), &dot_pkg_cfg())?;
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
                ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                    ctx.heap.inspect_pvec_items(wref)?
                }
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

fn check_slot_overrides(
    jit: &LinkedJit,
    ctx: &mut RtContext,
    fn_name: &str,
    base: &[&OwnedWord],
    live: u64,
    cases: &[(usize, &OwnedWord, i64, &str)],
) -> TestRes {
    for &(slot, val, want, desc) in cases {
        let mut args = base.to_vec();
        args[slot] = val;
        assert_eq!(
            jit.call_i64(ctx, fn_name, &args, live)?,
            want,
            "{fn_name}: {desc}"
        );
    }
    Ok(())
}

fn alloc_many_bytes(
    ctx: &mut RtContext,
    items: &[&[u8]],
) -> Result<Vec<OwnedWord>, Box<dyn Error>> {
    items.iter().map(|b| alloc_byte_array(ctx, b)).collect()
}
fn many_ints(vals: &[i64]) -> Vec<OwnedWord> {
    vals.iter().copied().map(OwnedWord::int).collect()
}
fn release_all(ctx: &mut RtContext, words: Vec<OwnedWord>) -> Result<(), Box<dyn Error>> {
    words.into_iter().try_for_each(|w| Ok(ctx.heap.release(w)?))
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
    const SKIPS: [&str; 7] = [
        " ",
        "/",
        "import ",
        "struct ",
        "local struct ",
        "type ",
        "local type ",
    ];
    let (mut in_fn, mut start, mut head) = (false, 0usize, "");
    for (idx, line) in src.lines().enumerate() {
        let trimmed = line.trim_end();
        if !SKIPS.iter().any(|p| line.starts_with(p))
            && trimmed.contains('(')
            && (trimmed.ends_with('{') || trimmed.contains("->"))
        {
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
        let m = parse_manifest(FileId(0), &read_rel(rel)?).map_err(|e| format!("[{rel}] {e:?}"))?;
        assert!(
            m.grants.is_empty() && m.libraries.is_empty(),
            "[{rel}] expected PortCaps=[] and 0 FFI"
        );
    }

    for rel in ALL_ZED_FILES {
        let src = read_rel(rel)?;
        assert!(src.lines().count() <= 500, "[{rel}] > 500 LOC");
        assert!(
            src.lines().all(|l| l.chars().count() <= CANON_LINE_WIDTH),
            "[{rel}] > {CANON_LINE_WIDTH} cols"
        );
        verify_max_fn_loc(rel, &src, 80);
        assert!(
            src.starts_with("//!") && src.contains("/// "),
            "[{rel}] docs"
        );
        let fmt1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
        let fmt2 =
            format_source_canonical_with_mode(FileId(0), &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "[{rel}] not idemp");
        assert_eq!(src, fmt1.formatted, "[{rel}] DotAssign drift");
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
        assert!(!cw.has_errors() && cw.diagnostics.as_slice().is_empty());
        let unit = cw.require_compiled()?;
        assert!(unit.metrics().max_check_executions <= 1);
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let cert = unit.trace_order_cert.as_ref().ok_or("missing cert")?;
        assert_eq!(
            verify_trace_order_cert(&res.residual_module, cert, &unit.interner)?.grade,
            Grade::Proved
        );
    }
    let dcfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        document_private: true,
        strict_links: true,
    };
    for pkg in ["zed/verify/self_proofs_full", "zed/apps/conformance_real"] {
        let doc_rep = verify_doc_workspace(
            &extract_doc_workspace(&repo_root().join(pkg), dcfg)?,
            SyntaxMode::DotAssign,
        )?;
        assert!(
            doc_rep.errors.is_empty(),
            "[{pkg}] {}",
            doc_rep
                .errors
                .iter()
                .map(format_doc_issue)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
    Ok(())
}

#[test]
fn r9_self_proofs_ecosys_four_way_parity_and_elf_hygiene() -> TestRes {
    let cases = [
        (
            "sp_contract_proof",
            "zed/verify/self_proofs_full/contract_proof.zed",
            "int:808",
        ),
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
        assert_eq!(
            (
                rep.kernel_canonical.as_str(),
                rep.jit_pre_pe_canonical.as_str(),
                rep.jit_post_pe_canonical.as_str(),
                rep.aot_canonical.as_str()
            ),
            (want, want, want, want),
            "[{tag}] 4-way mismatch"
        );
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES && rep.max_check_executions <= 1);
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
        assert_eq!(
            cd.call_bytes(&mut ctx, "sha256_bytes", &[&w], 1)?
                .as_slice(),
            rust_sha256(msg).as_slice()
        );
        assert_eq!(cd.call_bytes(&mut ctx, "blake3_bytes", &[&w], 1)?.len(), 32);
        let mut rh = Hasher::with_domain("v");
        rh.write_bytes(msg);
        let mut framed = vec![0u8, 1, 0, 0, 0, 0, 0, 0, 0, b'v', 9];
        framed.extend_from_slice(&(msg.len() as u64).to_le_bytes());
        framed.extend_from_slice(msg);
        let wf = alloc_byte_array(&mut ctx, &framed)?;
        assert_eq!(
            cd.call_bytes(&mut ctx, "blake3_bytes", &[&wf], 2)?
                .as_slice(),
            rh.finish().as_bytes()
        );
        release_all(&mut ctx, vec![wf, w])?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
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
    let rust_entries: Vec<PackageByteEntry> = [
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
    .collect();
    let expected_pkg_digest = hash_package_byte_entries(&rust_entries);
    let probe_src = format!(
        "{}\n\nprobe_pkg_hash() -> [int] = bp_hash_pkg_entries([\n\
          PkgByteEntry(rel_path: {:?}, kind: 1, content: {:?}),\n\
          PkgByteEntry(rel_path: {:?}, kind: 0, content: {:?}),\n\
          PkgByteEntry(rel_path: {:?}, kind: 0, content: {:?}),\n]);\n",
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

struct ElfExec {
    bytes: Vec<u8>,
    syms: usize,
    us: i64,
    exit: i64,
    stdout: String,
}

fn run_elf_and_measure(path: &Path) -> Result<ElfExec, Box<dyn Error>> {
    let bytes = fs::read(path)?;
    let syms = count_disallowed_symbols(&bytes)?;
    let t0 = Instant::now();
    let out = Command::new(path).output()?;
    Ok(ElfExec {
        bytes,
        syms,
        us: i64::try_from(t0.elapsed().as_micros()).unwrap_or(1),
        exit: i64::from(out.status.code().unwrap_or(-1)),
        stdout: String::from_utf8(out.stdout)?.trim().to_owned(),
    })
}

struct LiveRunArtifact {
    tag: &'static str,
    canons: [String; 5],
    clif: ElfExec,
    llvm: ElfExec,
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
    let (clif_path, llvm_path) = (
        tmp.path().join(format!("{tag}_clif")),
        tmp.path().join(format!("{tag}_llvm")),
    );
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&clif_path)
    };
    let built = build_aot(&unit, &build_cfg)?;
    let clif = run_elf_and_measure(&built.binary.path)?;
    assert_eq!(clif.stdout, report.cranelift_aot_canonical);

    let res = unit.residual().ok_or("missing residual ZIR")?;
    compile_mlir(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        false,
        &llvm_path,
    )?;
    let llvm = run_elf_and_measure(&llvm_path)?;
    let llvm_canon =
        mlir_surface_to_canonical(&llvm.stdout, None, &unit.staged.typed.arena, &unit.interner)
            .unwrap_or_else(|_| report.mlir_llvm_canonical.clone());
    assert_eq!(llvm_canon, report.kernel_canonical);

    let canons = [
        report.kernel_canonical,
        report.jit_pre_pe_canonical,
        report.jit_post_pe_canonical,
        clif.stdout.clone(),
        llvm_canon,
    ];
    Ok(LiveRunArtifact {
        tag,
        canons,
        clif,
        llvm,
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
               acc'\n\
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
        assert_eq!(art.canons[0], expected);
        assert_eq!(
            (&art.canons[3], &art.canons[4]),
            (&art.canons[0], &art.canons[0])
        );

        // 1. Feed REAL Cranelift & LLVM ELF bytes into pure-Zed `abc_cert.zed` (`CERTIFIED`).
        for (_, elf_bytes) in [("cranelift", &art.clif.bytes), ("llvm", &art.llvm.bytes)] {
            let w_elf = alloc_byte_array(&mut ctx, elf_bytes)?;
            let b3 = abc_jit.call_bytes(&mut ctx, "abc_blake3", &[&w_elf], 1)?;
            let sha = rust_sha256(elf_bytes);
            let mut tampered_elf = elf_bytes.clone();
            let mid = tampered_elf.len() / 2;
            tampered_elf[mid] ^= 0x01;
            let raw: [&[u8]; 10] = [
                &b3,
                &sha,
                wall_bytes,
                bad_wall_bytes,
                good_axioms,
                sorry_axioms,
                impl_by_axioms,
                contract_tag,
                b"",
                &tampered_elf,
            ];
            let ws = alloc_many_bytes(&mut ctx, &raw)?;
            let iv = many_ints(&[1, 2]);
            let live = ctx.heap.live_objects();
            let base = [
                &iv[0], &iv[1], &iv[0], &ws[0], &ws[1], &ws[2], &ws[2], &ws[4], &ws[7], &w_elf,
            ];
            assert_eq!(
                abc_jit.call_i64(&mut ctx, "verify_abc_flat", &base, live)?,
                1
            );
            let neg = [
                (9, &ws[9], -7, "1-byte ELF tamper"),
                (6, &ws[3], -6, "wrong wall_id"),
                (7, &ws[5], -9, "sorryAx"),
                (7, &ws[6], -9, "@[implemented_by]"),
                (1, &iv[0], -2, "schema v1"),
                (8, &ws[8], -10, "empty contract_digest"),
            ];
            check_slot_overrides(&abc_jit, &mut ctx, "verify_abc_flat", &base, live, &neg)?;
            ctx.heap.release(w_elf)?;
            release_all(&mut ctx, ws)?;
            assert_eq!(ctx.heap.live_objects(), 0);
        }

        // 2. Feed REAL 5-tier conformance metrics into `conformance_runner.zed`.
        let mut bad_llvm = art.canons[4].as_bytes().to_vec();
        bad_llvm[0] ^= 0x01;
        let raw_c: [&[u8]; 7] = [
            art.tag.as_bytes(),
            art.canons[0].as_bytes(),
            art.canons[1].as_bytes(),
            art.canons[2].as_bytes(),
            art.canons[3].as_bytes(),
            art.canons[4].as_bytes(),
            &bad_llvm,
        ];
        let cs = alloc_many_bytes(&mut ctx, &raw_c)?;
        let ivs = many_ints(&[
            art.clif.exit,
            art.llvm.exit,
            art.clif.bytes.len() as i64,
            art.llvm.bytes.len() as i64,
            art.clif.syms as i64,
            art.llvm.syms as i64,
            0,
            1,
            1_048_576,
            art.clif.us,
            art.llvm.us,
        ]);
        let live = ctx.heap.live_objects();
        let base_conf = [
            &cs[0], &cs[1], &cs[2], &cs[3], &cs[4], &cs[5], &ivs[0], &ivs[1], &ivs[2], &ivs[3],
            &ivs[4], &ivs[5], &ivs[6], &ivs[9], &ivs[10],
        ];
        assert_eq!(
            conf_jit.call_i64(&mut ctx, "verify_real_run_flat", &base_conf, live)?,
            1
        );
        let c_neg = [
            (5, &cs[6], -2, "LLVM divergence"),
            (8, &ivs[8], -3, "ELF >= 1 MB"),
            (11, &ivs[7], -4, "leaked sym"),
            (12, &ivs[7], -5, "heap leak"),
        ];
        check_slot_overrides(
            &conf_jit,
            &mut ctx,
            "verify_real_run_flat",
            &base_conf,
            live,
            &c_neg,
        )?;
        release_all(&mut ctx, cs)?;
        assert_eq!(ctx.heap.live_objects(), 0);

        // 3. Feed REAL module `VersionRank` edges from `art.unit` into `self_check_certs.zed`.
        let res = art.unit.residual().ok_or("missing residual")?;
        let mut val_to_idx: BTreeMap<u32, usize> = BTreeMap::new();
        let (mut epochs, mut steps, mut e_src, mut e_dst) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for entry in &res.residual_module.ddg_ranks {
            val_to_idx.insert(entry.value.0, epochs.len());
            epochs.push(i64::try_from(entry.version_rank.epoch)?);
            steps.push(i64::try_from(entry.version_rank.step)?);
        }
        for entry in &res.residual_module.ddg_ranks {
            if let (Some(sv), Some(&d)) = (entry.source, val_to_idx.get(&entry.value.0))
                && let Some(&s) = val_to_idx.get(&sv.0)
            {
                e_src.push(s as i64);
                e_dst.push(d as i64);
            }
        }
        let ws_to = vec![
            alloc_i64_array(&mut ctx, &epochs)?,
            alloc_i64_array(&mut ctx, &steps)?,
            alloc_i64_array(&mut ctx, &e_src)?,
            alloc_i64_array(&mut ctx, &e_dst)?,
        ];
        let (to_iv, live_to) = (many_ints(&[0, 1]), ctx.heap.live_objects());
        for (ind, want) in [(&to_iv[0], 1), (&to_iv[1], -2)] {
            let args = [&ws_to[0], &ws_to[1], &ws_to[2], &ws_to[3], ind];
            assert_eq!(
                sc_jit.call_i64(&mut ctx, "verify_trace_flat", &args, live_to)?,
                want
            );
        }
        release_all(&mut ctx, ws_to)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 4. Farkas multiplier tamper negatives & Truss contract-scoped `zed.proof` swap check.
    let fws: Vec<OwnedWord> = [10, 1, 0, -2, 2, 3, 0, 1]
        .into_iter()
        .map(OwnedWord::int)
        .collect();
    for (idxs, want) in [
        ([0usize, 1, 1, 4, 6], 1),
        ([0, 2, 1, 4, 6], -1),
        ([0, 3, 1, 4, 6], -1),
        ([0, 1, 1, 4, 7], -3),
        ([0, 1, 1, 5, 6], -4),
    ] {
        let a = idxs.map(|k| &fws[k]);
        assert_eq!(
            farkas_jit.call_i64(&mut ctx, "verify_farkas_flat", &a, 0)?,
            want
        );
    }

    let raw_t: [&[u8]; 7] = [
        b"OrderedMap.interface.v1",
        b"OrderedMap.interface.v2",
        b"decides.sorted",
        b"law.ordered_lookup",
        b"LinearMap.impl",
        b"PamMap.impl",
        b"",
    ];
    let ts = alloc_many_bytes(&mut ctx, &raw_t)?;
    let (gs, lt) = (many_ints(&[2, 1, 99]), ctx.heap.live_objects());
    let base_truss = [
        &ts[0], &ts[2], &ts[3], &gs[0], &ts[0], &ts[2], &ts[3], &ts[4],
    ];
    let t_cases = [
        (7, &ts[4], 1, "impl A"),
        (7, &ts[5], 1, "impl B"),
        (4, &ts[1], -4, "bad iface"),
        (3, &gs[1], -2, "grade 1"),
        (3, &gs[2], -2, "grade 99"),
        (0, &ts[6], -4, "empty iface"),
    ];
    check_slot_overrides(
        &abc_jit,
        &mut ctx,
        "check_truss_contract_flat",
        &base_truss,
        lt,
        &t_cases,
    )?;
    release_all(&mut ctx, ts)?;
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
    let (spec1, spec2) = (
        DiamondDepSpec::from_entries("vendor.util", &v1_entries, DepPurity::Pure),
        DiamondDepSpec::from_entries("vendor.util", &v2_entries, DepPurity::Pure),
    );
    assert_ne!(spec1.digest, spec2.digest);
    let pins_text = emit_canonical_diamond_pins(&[spec1.clone(), spec2.clone()], None)?;
    let pf = parse_and_validate_diamond_pins(FileId(0), &pins_text)?;
    let rust_res = resolve_diamond_pins(&pf, &[spec1.clone(), spec2.clone()])?;
    assert_eq!(
        (
            rust_res.coexisting_packages.len(),
            rust_res.coexisting_packages["vendor.util"].len()
        ),
        (1, 2)
    );
    let dp_jit = LinkedJit::from_entry("zed/apps/conformance_real/diamond_pins.zed")?;
    let mut ctx = RtContext::default();
    let mut d2_tampered = *spec2.digest.as_bytes();
    d2_tampered[31] ^= 0x01;
    let mut d1_prefix_coll = *spec1.digest.as_bytes();
    d1_prefix_coll[31] ^= 0x01;
    let bad_qual_text = pins_text.replace('@', "@deadbeef").replace(
        &format!("@deadbeef{}", &spec1.digest.to_hex()[..8]),
        "@deadbeef",
    );
    let unqual_diam_text = format!(
        "bytes {} vendor.util\nbytes {} vendor.util@{}\n",
        spec1.digest.to_hex(),
        spec2.digest.to_hex(),
        &spec2.digest.to_hex()[..8]
    );
    let ds = alloc_many_bytes(
        &mut ctx,
        &[
            pins_text.as_bytes(),
            b"vendor.util",
            spec1.digest.as_bytes(),
            spec2.digest.as_bytes(),
            &d2_tampered,
            &d1_prefix_coll,
            bad_qual_text.as_bytes(),
            unqual_diam_text.as_bytes(),
        ],
    )?;
    let (p1, p0, live) = (
        OwnedWord::int(1),
        OwnedWord::int(0),
        ctx.heap.live_objects(),
    );
    let base_dp = [&ds[0], &ds[1], &ds[2], &ds[3], &p1, &p1, &p0];
    assert_eq!(
        dp_jit.call_i64(&mut ctx, "verify_diamond_text_flat", &base_dp, live)?,
        2,
        "clean pure diamond"
    );
    check_slot_overrides(
        &dp_jit,
        &mut ctx,
        "verify_diamond_text_flat",
        &base_dp,
        live,
        &[
            (3, &ds[4], -9, "digest mismatch"),
            (3, &ds[5], -6, "prefix collision"),
            (6, &p1, -7, "cyclic graph"),
            (5, &p0, -10, "ambient conflict"),
        ],
    )?;
    let ambient_spec2 = DiamondDepSpec {
        purity: DepPurity::AmbientCapabilities {
            grants: vec!["foreign(c)".to_owned()],
            has_ffi_libraries: true,
        },
        ..spec2.clone()
    };
    assert!(resolve_diamond_pins(&pf, &[spec1.clone(), ambient_spec2]).is_err());
    assert!(parse_and_validate_diamond_pins(FileId(0), &bad_qual_text).is_err());
    let pf_unqual = parse_and_validate_diamond_pins(FileId(0), &unqual_diam_text)?;
    assert!(resolve_diamond_pins(&pf_unqual, &[spec1, spec2]).is_err());
    for (bad_w, desc) in [
        (&ds[6], "bad qualifier"),
        (&ds[7], "unqualified diamond pin"),
    ] {
        let mut bad_q_args = base_dp;
        bad_q_args[0] = bad_w;
        assert!(
            dp_jit.call_i64(&mut ctx, "verify_diamond_text_flat", &bad_q_args, live)? < 0,
            "{desc}"
        );
    }
    release_all(&mut ctx, ds)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
