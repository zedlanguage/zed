//! End-to-end verification of `R9-02c/self-proofs`: 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0`
//! compiler symbols, `0` host rpaths, `live_objects() == 0`), Lean 4 `T1..T13d`
//! & Rust `zed-verify` `TraceOrderCert` parity, checker self-proofs + binary
//! `zed.proof --replay-only` wire parity, real-ELF release packaging & BLAKE3
//! parity, live x86-64/ARM64/LLVM/kernel differential oracle, and a 32-case
//! adversarial tamper suite with zero false accepts.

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
use zed_hash::Hasher as RustHasher;
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;
use zed_verify::{
    Grade, LawContext, PROOF_KERNEL_VERSION, ProofCacheKey, ProofExpr, ProofKernelReplayInput,
    ProofTerm, ReplayContext, TraceOrderCert, WitnessBlock, WitnessKind, ZedProofArtifact,
    decode_proof_artifact, encode_proof_artifact, encode_proof_term, expr_digest, format_proof_pin,
    proof_artifact_digest, verify_proof_artifact_replay_only, verify_trace_order_cert,
};
use zed_zir::{DdgEdgeRank, ValueDdgRank, ValueId, VersionRank, alpha_hash_module};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_self_proofs_{tag}_{}_{}",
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
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn strip_main(src: &str) -> String {
    src.lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn compose_files(rels: &[&str], tail: &str) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in rels {
        out.push_str(&strip_main(&read_zed_file(rel)?));
        out.push_str("\n\n");
    }
    out.push_str(tail);
    Ok(out)
}

fn compose_all_self_proofs(tail: &str) -> Result<String, Box<dyn Error>> {
    compose_files(
        &[
            "zed/verify/self_proofs/trace_order_self.zed",
            "zed/verify/self_proofs/checker_invariants.zed",
            "zed/verify/self_proofs/proof_replay_self.zed",
            "zed/verify/self_proofs/release_pkg.zed",
            "zed/verify/self_proofs/llvm_oracle.zed",
            "zed/verify/self_proofs.zed",
        ],
        tail,
    )
}

fn compile_checked_with_mode(
    name: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = if mode == SyntaxMode::DotAssign {
        CheckConfig::DOT_ASSIGN
    } else {
        CheckConfig::UNIFORM_BLOCKS
    };
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(parsed.errors.is_empty(), "[{name}] {:?}", parsed.errors);
    let fmt1 = format_source_with_mode(name, src, mode)?;
    let fmt2 = format_source_with_mode(name, &fmt1.formatted, mode)?;
    assert_eq!(fmt1.formatted, fmt2.formatted, "[{name}] non-idempotent");
    let mut ci = Interner::new();
    let (pc, rc, tc) = check_module_source_with_config(FileId(0), src, &mut ci, cfg);
    assert!(pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty());
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    compile_checked_with_mode(name, src, SyntaxMode::DotAssign)
}

struct JitMod {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitMod {
    fn compile(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        Self::compile_with_mode(name, src, SyntaxMode::DotAssign)
    }

    fn compile_with_mode(name: &str, src: &str, mode: SyntaxMode) -> Result<Self, Box<dyn Error>> {
        let unit = compile_checked_with_mode(name, src, mode)?;
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn call_int(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
        live_before: u64,
    ) -> Result<i64, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let val = out
            .as_ref(&ctx.heap)?
            .as_word()
            .as_int()
            .ok_or("non-int return")?;
        ctx.heap.release(out)?;
        assert_eq!(
            ctx.heap.live_objects(),
            live_before,
            "heap leak after `{fn_name}`"
        );
        Ok(val)
    }

    fn call_vec(
        &self,
        ctx: &mut RtContext,
        fn_name: &str,
        args: &[&OwnedWord],
        live_before: u64,
    ) -> Result<Vec<i64>, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        let out = self.jit.call_by_name_owned(sym, ctx, args)?;
        let vals = {
            let wref = out.as_ref(&ctx.heap)?;
            let items = match ctx.heap.inspect_obj_tag(wref)? {
                ObjTag::PVecRoot | ObjTag::FlatI64 | ObjTag::FlatF64 => {
                    ctx.heap.inspect_pvec_items(wref)?
                }
                ObjTag::Array => ctx.heap.inspect_array_items(wref)?,
                other => return Err(format!("unexpected tag {other:?}").into()),
            };
            let mut buf = Vec::with_capacity(items.len());
            for item in items {
                buf.push(item.as_word().as_int().ok_or("non-int element")?);
            }
            buf
        };
        ctx.heap.release(out)?;
        assert_eq!(
            ctx.heap.live_objects(),
            live_before,
            "heap leak after `{fn_name}`"
        );
        Ok(vals)
    }
}

struct AuditedElf {
    bytes: Vec<u8>,
    defined: Vec<String>,
    undefined: Vec<String>,
}

fn build_and_audit_stripped_elf(
    tag: &str,
    unit: &CompiledUnit,
    expected_stdout: &str,
) -> Result<AuditedElf, Box<dyn Error>> {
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
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF >= 1 MB"
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    let defined: Vec<String> = info.defined.iter().map(|s| s.name.clone()).collect();
    let undefined: Vec<String> = info.undefined.clone();
    for sym in defined.iter().chain(undefined.iter()) {
        let lower = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "[{tag}] compiler symbol `{sym}` leaked"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected_stdout);
    eprintln!(
        "[r9_self_proofs] {tag}: stripped AOT ELF = {} B (< 1 MB), defined={}, undefined={}, rpaths=0",
        linked.size_bytes,
        defined.len(),
        undefined.len()
    );
    Ok(AuditedElf {
        bytes: elf_bytes,
        defined,
        undefined,
    })
}

fn verify_four_way_and_elf_audit(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked_default(&format!("{tag}.zed"), src)?;
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let _ = build_and_audit_stripped_elf(tag, &unit, &rep.aot_canonical)?;
    Ok(rep.aot_canonical)
}

fn release_all(ctx: &mut RtContext, ws: impl IntoIterator<Item = OwnedWord>) -> TestRes {
    for w in ws {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn alloc_i64_pvec(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let owned: Vec<OwnedWord> = vals.iter().map(|&v| OwnedWord::int(v)).collect();
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    Ok(ctx.heap.alloc_pvec_owned(&refs)?)
}

fn words_to_lower_hex(words: &[i64]) -> Result<String, Box<dyn Error>> {
    assert_eq!(words.len(), 8);
    let mut out = String::with_capacity(64);
    for &w in words {
        for b in u32::try_from(w)?.to_le_bytes() {
            out.push_str(&format!("{b:02x}"));
        }
    }
    Ok(out)
}

fn pack_symbol_csr(syms: &[String]) -> (Vec<i64>, Vec<i64>) {
    let mut off = Vec::with_capacity(syms.len() + 1);
    let mut bytes = Vec::new();
    off.push(0);
    for s in syms {
        bytes.extend(s.bytes().map(i64::from));
        off.push(bytes.len() as i64);
    }
    (off, bytes)
}

fn split_u64_to_u32_pair(bits: u64) -> (i64, i64) {
    (i64::from(bits as u32), i64::from((bits >> 32) as u32))
}

#[test]
fn r9_self_proofs_all_modules_four_way_parity_and_elf_audit() -> TestRes {
    const P: &str = "zed/verify/self_proofs";
    for (tag, sub, expected) in [
        ("r9_sp_root", ".zed", "int:756"),
        ("r9_sp_trace_order", "/trace_order_self.zed", "int:18028"),
        ("r9_sp_checker_inv", "/checker_invariants.zed", "int:54"),
        ("r9_sp_proof_replay", "/proof_replay_self.zed", "int:2"),
        ("r9_sp_release_pkg", "/release_pkg.zed", "int:3"),
        ("r9_sp_llvm_oracle", "/llvm_oracle.zed", "int:4"),
    ] {
        let rel = format!("{P}{sub}");
        let src = read_zed_file(&rel)?;
        let fmt = format_source_verified_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
        assert!(!fmt.changed, "[{rel}] CanonFmt(DotAssign) drift detected");
        assert_eq!(verify_four_way_and_elf_audit(tag, &src)?, expected);
    }

    let composed_core = compose_files(
        &[
            "zed/verify/self_proofs/trace_order_self.zed",
            "zed/verify/self_proofs/checker_invariants.zed",
            "zed/verify/self_proofs/proof_replay_self.zed",
            "zed/verify/self_proofs.zed",
        ],
        r#"main() -> int {
  lean_v = to_run_lean_vectors();
  to_ok = if lean_v == 18 then 0 else -1;
  ci_ok = ci_bench_self_proofs_linear(6);
  pr_ok = pr_self_check();
  att = sp_attest_all_pillars(to_ok, 6, ci_ok, 4, pr_ok, 0, 0, 111, 222);
  if att.status == 0 then att.pillars_passed * 1000 + lean_v else att.status
}
"#,
    )?;
    assert_eq!(
        verify_four_way_and_elf_audit("r9_sp_composed_core", &composed_core)?,
        "int:7018"
    );
    let composed_rel = compose_files(
        &[
            "zed/verify/self_proofs/release_pkg.zed",
            "zed/verify/self_proofs.zed",
        ],
        "main() -> int = sp_attest_all_pillars(0, 1, 1, 1, 1, if rp_self_check() == 3 { 0 } else { -70 }, 0, 111, 222).pillars_passed * 100 + 3;\n",
    )?;
    assert_eq!(
        verify_four_way_and_elf_audit("r9_sp_composed_release", &composed_rel)?,
        "int:703"
    );
    let composed_orc = compose_files(
        &[
            "zed/verify/self_proofs/llvm_oracle.zed",
            "zed/verify/self_proofs.zed",
        ],
        "main() -> int = sp_attest_all_pillars(0, 1, 1, 1, 1, 0, if lo_self_check() == 4 { 0 } else { -80 }, 111, 222).pillars_passed * 100 + 4;\n",
    )?;
    assert_eq!(
        verify_four_way_and_elf_audit("r9_sp_composed_oracle", &composed_orc)?,
        "int:704"
    );
    Ok(())
}

#[test]
fn r9_self_proofs_trace_order_lean_and_rust_parity() -> TestRes {
    let lean_src = fs::read_to_string(repo_root().join("verify/lean/ZedVerify.lean"))?;
    for sym in "def verifyTraceOrderCert,theorem sound_trace_order_cert,def t1Cert,def t2BadRank,def t3FutureRead,def t4DupDisjoint,def t5ZeroDot,def t6BadRec,def t7ZeroDelayCycle,def t8ErasedInnerDelay,def t9UnrankedSource,def t9bUnrankedVersionedRead,def t10BadOperandOrder,def t11UncertifiedInfRec,def t12UpwardScopeJump,def t12bVacuousEmptyRanks,def t13aUnrankedOperandIntermediate,def t13bUnresolvedIndirectOmega,def t13cResolvedLambdaCycle,def t13dResolvedNonRecLambda".split(',') {
        assert!(lean_src.contains(sym), "ZedVerify.lean missing `{sym}`");
    }

    let to_mod = JitMod::compile(
        "trace_order_self.zed",
        &read_zed_file("zed/verify/self_proofs/trace_order_self.zed")?,
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(
        to_mod.call_int(&mut ctx, "to_run_lean_vectors", &[], 0)?,
        18
    );

    // Cross-verify LIVE Rust `zed_verify::verify_trace_order_cert` vs Pure-Zed on a real ZIR module.
    let sample_unit = compile_checked_default(
        "sample_trace.zed",
        "f(x: int) -> int = x + 1;\nmain() -> int = f(41);\n",
    )?;
    let elab = sample_unit.elaborated().ok_or("missing elaborated unit")?;
    let mut valid_mod = elab.module.clone();
    valid_mod.ddg_ranks.clear();
    let (mut epochs, mut steps, mut edge_src, mut edge_dst) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for idx in 0..valid_mod.values.len() {
        let vid = ValueId(idx as u32);
        let prev = if idx > 0 {
            edge_src.push((idx - 1) as i64);
            edge_dst.push(idx as i64);
            Some(ValueId((idx - 1) as u32))
        } else {
            None
        };
        epochs.push(0i64);
        steps.push(idx as i64);
        valid_mod.ddg_ranks.push(ValueDdgRank {
            value: vid,
            version_rank: VersionRank {
                epoch: 0,
                step: idx as u64,
            },
            edge_rank: DdgEdgeRank::Tier1Static,
            source: prev,
        });
    }
    let alpha = alpha_hash_module(&valid_mod, &sample_unit.interner)?;
    let valid_cert = TraceOrderCert::new(alpha, Vec::new(), Vec::new(), Vec::new());
    assert_eq!(
        verify_trace_order_cert(&valid_mod, &valid_cert, &sample_unit.interner)?.grade,
        Grade::Proved
    );

    let re_w = alloc_i64_pvec(&mut ctx, &epochs)?;
    let rs_w = alloc_i64_pvec(&mut ctx, &steps)?;
    let es_w = alloc_i64_pvec(&mut ctx, &edge_src)?;
    let ed_w = alloc_i64_pvec(&mut ctx, &edge_dst)?;
    let lb = ctx.heap.live_objects();
    assert_eq!(
        to_mod.call_int(
            &mut ctx,
            "to_verify_rank_edges",
            &[&re_w, &rs_w, &es_w, &ed_w],
            lb
        )?,
        edge_src.len() as i64
    );

    // Reverse last DDG rank: BOTH Rust `zed-verify` and Pure-Zed reject fail-closed!
    let mut bad_mod = valid_mod.clone();
    if let Some(last) = bad_mod.ddg_ranks.last_mut() {
        last.version_rank = VersionRank { epoch: 0, step: 0 };
    }
    let bad_cert = TraceOrderCert::new(
        alpha_hash_module(&bad_mod, &sample_unit.interner)?,
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    assert!(verify_trace_order_cert(&bad_mod, &bad_cert, &sample_unit.interner).is_err());
    if let Some(last) = steps.last_mut() {
        *last = 0;
    }
    let bad_rs_w = alloc_i64_pvec(&mut ctx, &steps)?;
    let lb2 = ctx.heap.live_objects();
    assert_eq!(
        to_mod.call_int(
            &mut ctx,
            "to_verify_rank_edges",
            &[&re_w, &bad_rs_w, &es_w, &ed_w],
            lb2
        )?,
        -5
    );
    release_all(&mut ctx, [re_w, rs_w, es_w, ed_w, bad_rs_w])
}

#[test]
fn r9_self_proofs_proof_replay_binary_wire_parity_with_zed_verify() -> TestRes {
    let goal = ProofExpr::eq(ProofExpr::int_lit(42), ProofExpr::int_lit(42));
    let term = ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 1,
    };
    let law_ctx = LawContext::new();
    let subj = expr_digest(&goal);
    let cache_key = ProofCacheKey::new(subj, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());
    let witness = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&term));
    let artifact = ZedProofArtifact::build(PROOF_KERNEL_VERSION, vec![(subj, cache_key, witness)])?;
    let pin = format_proof_pin(proof_artifact_digest(&artifact), "zed_self_proofs")?;
    let replay_ctx = ReplayContext::new()
        .with_expected_subject(subj)
        .with_required_pin(&pin)
        .with_proof_kernel_input(
            subj,
            ProofKernelReplayInput {
                ctx: &law_ctx,
                goal: &goal,
            },
        );
    assert_eq!(
        verify_proof_artifact_replay_only(&artifact, &replay_ctx)?.grade,
        Grade::Proved
    );
    let wire_bytes = encode_proof_artifact(&artifact);
    assert_eq!(decode_proof_artifact(&wire_bytes)?, artifact);

    let pr_src = compose_files(
        &["zed/verify/self_proofs/proof_replay_self.zed"],
        "pr_wire_status(raw: Vec(int)) -> int = pr_decode_proof_wire(raw).status;\nmain() -> int = pr_self_check();\n",
    )?;
    let pr_mod = JitMod::compile("proof_replay_self.zed", &pr_src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let wire_i64: Vec<i64> = wire_bytes.iter().map(|&b| i64::from(b)).collect();
    let w_good = alloc_i64_pvec(&mut ctx, &wire_i64)?;
    let lb = ctx.heap.live_objects();
    assert_eq!(
        pr_mod.call_int(&mut ctx, "pr_wire_status", &[&w_good], lb)?,
        0
    );

    let (mut bad_magic, mut bad_ver, mut bad_kind, mut bad_obl, mut trailing) = (
        wire_bytes.clone(),
        wire_bytes.clone(),
        wire_bytes.clone(),
        wire_bytes.clone(),
        wire_bytes,
    );
    bad_magic[0] ^= 0xFF;
    bad_ver[8] = 9;
    bad_kind[10] = 7;
    bad_obl[45] ^= 0x01;
    trailing.push(0xAA);

    assert!(decode_proof_artifact(&bad_magic).is_err());
    assert!(decode_proof_artifact(&bad_ver).is_err());
    assert!(decode_proof_artifact(&bad_kind).is_err());
    assert!(decode_proof_artifact(&trailing).is_err());
    assert!(
        verify_proof_artifact_replay_only(&decode_proof_artifact(&bad_obl)?, &replay_ctx).is_err()
    );

    for (mut_bytes, exp) in [
        (&bad_magic, -50i64),
        (&bad_ver, -51),
        (&bad_kind, -52),
        (&bad_obl, -60),
        (&trailing, -66),
    ] {
        let mut_i64: Vec<i64> = mut_bytes.iter().map(|&b| i64::from(b)).collect();
        let w_mut = alloc_i64_pvec(&mut ctx, &mut_i64)?;
        let lb_m = ctx.heap.live_objects();
        assert_eq!(
            pr_mod.call_int(&mut ctx, "pr_wire_status", &[&w_mut], lb_m)?,
            exp
        );
        ctx.heap.release(w_mut)?;
    }
    release_all(&mut ctx, [w_good])
}

#[test]
fn r9_self_proofs_release_packaging_real_elf_and_blake3_parity() -> TestRes {
    let rp_src = compose_files(
        &["zed/verify/self_proofs/release_pkg.zed"],
        r#"rp_verify_pkg_status(
    hdr: Vec(int), dt: Vec(int), rpc: int, sz: int, doff: Vec(int), db: Vec(int),
    uoff: Vec(int), ub: Vec(int), mt: int, uid: int, gid: int, mode: int, plen: int,
    man: Vec(int), mdig: Vec(int), adig: Vec(int), pdig: Vec(int),
) -> int = rp_verify_release_pkg(hdr, dt, rpc, sz, doff, db, uoff, ub, mt, uid, gid, mode, plen, man, mdig, adig, pdig).status;
main() -> int = rp_self_check();"#,
    )?;
    let rp_mod = JitMod::compile("release_pkg.zed", &rp_src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Official BLAKE3-256 vectors + live 3-chunk Merkle tree vs Rust `zed-hash`.
    let empty_w = alloc_i64_pvec(&mut ctx, &[])?;
    let abc_w = alloc_i64_pvec(&mut ctx, &[97, 98, 99])?;
    let payload: Vec<u8> = (0..2048usize).map(|i| (i % 251) as u8).collect();
    let mut rust_h = RustHasher::with_domain("");
    rust_h.write_bytes(&payload);
    let expected_merkle_hex = rust_h.finish().to_hex();
    let mut merkle_in: Vec<i64> = vec![0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8, 0, 0, 0, 0, 0, 0];
    merkle_in.extend(payload.iter().map(|&b| i64::from(b)));
    let merkle_w = alloc_i64_pvec(&mut ctx, &merkle_in)?;
    let lb = ctx.heap.live_objects();
    assert_eq!(
        words_to_lower_hex(&rp_mod.call_vec(&mut ctx, "rp_blake3_256", &[&empty_w], lb)?)?,
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );
    assert_eq!(
        words_to_lower_hex(&rp_mod.call_vec(&mut ctx, "rp_blake3_256", &[&abc_w], lb)?)?,
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    );
    assert_eq!(
        words_to_lower_hex(&rp_mod.call_vec(&mut ctx, "rp_blake3_256", &[&merkle_w], lb)?)?,
        expected_merkle_hex
    );

    // 2. Verify a REAL stripped standalone AOT ELF from `zed/verify/self_proofs.zed`!
    let sp_unit = compile_checked_default(
        "self_proofs.zed",
        &read_zed_file("zed/verify/self_proofs.zed")?,
    )?;
    let elf = build_and_audit_stripped_elf("r9_sp_release_target", &sp_unit, "int:756")?;
    let (elf_bytes, def_syms, undef_syms) = (elf.bytes, elf.defined, elf.undefined);
    let rpaths = extract_elf_rpaths(&elf_bytes)?;
    let hdr_i64: Vec<i64> = elf_bytes.iter().take(16).map(|&b| i64::from(b)).collect();
    let (def_off, def_b) = pack_symbol_csr(&def_syms);
    let (undef_off, undef_b) = pack_symbol_csr(&undef_syms);
    let manifest_json = format!(
        "{{\"schema\":\"zed.release.v1\",\"target\":\"x86_64-linux-static\",\"size\":{},\"mtime\":0,\"mode\":493}}",
        elf_bytes.len()
    );
    let man_i64: Vec<i64> = manifest_json.bytes().map(i64::from).collect();
    let hdr_w = alloc_i64_pvec(&mut ctx, &hdr_i64)?;
    let dyn_w = alloc_i64_pvec(&mut ctx, &[1, 5, 6])?;
    let do_w = alloc_i64_pvec(&mut ctx, &def_off)?;
    let db_w = alloc_i64_pvec(&mut ctx, &def_b)?;
    let uo_w = alloc_i64_pvec(&mut ctx, &undef_off)?;
    let ub_w = alloc_i64_pvec(&mut ctx, &undef_b)?;
    let man_w = alloc_i64_pvec(&mut ctx, &man_i64)?;
    let lb2 = ctx.heap.live_objects();
    let mdig_v = rp_mod.call_vec(&mut ctx, "rp_blake3_256", &[&man_w], lb2)?;
    let mdig_w = alloc_i64_pvec(&mut ctx, &mdig_v)?;
    let (zero_w, rpath_w, size_w, mode_w, plen_w) = (
        OwnedWord::int(0),
        OwnedWord::int(rpaths.len() as i64),
        OwnedWord::int(elf_bytes.len() as i64),
        OwnedWord::int(493),
        OwnedWord::int(15),
    );
    let lb3 = ctx.heap.live_objects();
    assert_eq!(
        rp_mod.call_int(
            &mut ctx,
            "rp_verify_pkg_status",
            &[
                &hdr_w, &dyn_w, &rpath_w, &size_w, &do_w, &db_w, &uo_w, &ub_w, &zero_w, &zero_w,
                &zero_w, &mode_w, &plen_w, &man_w, &mdig_w, &mdig_w, &mdig_w,
            ],
            lb3
        )?,
        0
    );
    let mo_hdr = alloc_i64_pvec(&mut ctx, &[207, 250, 237, 254, 12, 0, 0, 1])?;
    let lb4 = ctx.heap.live_objects();
    assert_eq!(
        rp_mod.call_int(
            &mut ctx,
            "rp_verify_container_header",
            &[&mo_hdr, &dyn_w],
            lb4
        )?,
        0
    );

    release_all(
        &mut ctx,
        [
            empty_w, abc_w, merkle_w, hdr_w, dyn_w, do_w, db_w, uo_w, ub_w, man_w, mdig_w, mo_hdr,
        ],
    )
}

#[test]
fn r9_self_proofs_llvm_and_pure_zed_native_differential_oracle() -> TestRes {
    // 1. Emit & execute real x86-64 ELF64 machine code from `native_x64.zed` + `x64/elf64.zed` on host CPU.
    const LZ: &str = "zed/backend/lowzir_common.zed";
    let x64_src = compose_files(
        &[
            LZ,
            "zed/backend/native_x64.zed",
            "zed/backend/x64/elf64.zed",
        ],
        r#"local append_v(dst: Vec(int), src: Vec(int)) -> Vec(int) = loop {
    initial i = 0; initial .out = dst; while i < src.len;
    out' = out.push(x64_get(src, i, 0)); i' = i + 1;
}.out;
emit_oracle_x64_obj() -> Vec(int) {
    img0 = x64_compile_fn([1, 1, 2, 0, 4, 3, 10], [0, 0, 0, 0, 2, 4, 5], [0, 0, 1, 0, 3, 1, 0], [0, 1, 0, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], false, 5);
    img1 = x64_compile_fn([1, 1, 5, 10], [0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0], false, 5);
    code = append_v(img0.code, img1.code);
    x64_emit_elf64(code, [0, img0.code.len], [img0.code.len, img1.code.len], img0.reloc_offs, false)
}
main() -> int = emit_oracle_x64_obj().len;"#,
    )?;
    let x64_mod =
        JitMod::compile_with_mode("oracle_x64_emit.zed", &x64_src, SyntaxMode::DotAssign)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let obj_i64 = x64_mod.call_vec(&mut ctx, "emit_oracle_x64_obj", &[], 0)?;
    let obj_bytes: Vec<u8> = obj_i64
        .into_iter()
        .map(u8::try_from)
        .collect::<Result<_, _>>()?;
    let tmp = TempDirGuard::new("x64_oracle")?;
    let p = tmp.path();
    let (obj_path, c_path, exe_path) = (p.join("fn0.o"), p.join("h.c"), p.join("h"));
    fs::write(&obj_path, &obj_bytes)?;
    fs::write(
        &c_path,
        "#include <stdint.h>\n#include <stdio.h>\nextern int64_t zed_fn0(int64_t a, int64_t b);\nextern int64_t zed_fn1(int64_t a, int64_t b);\nint main(void){printf(\"%lld %lld %lld %lld %lld\\n\",(long long)zed_fn0(10,7),(long long)zed_fn0(-15,4),(long long)zed_fn0(0,0),(long long)zed_fn1(-7,2),(long long)zed_fn1(-7,-2));return 0;}\n",
    )?;
    let cc = Command::new("/usr/bin/cc")
        .args(["-O2", "-no-pie"])
        .args([&c_path, &obj_path])
        .arg("-o")
        .arg(&exe_path)
        .output()?;
    assert!(
        cc.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&exe_path).output()?;
    assert!(run.status.success());
    let hw_vals: Vec<i64> = String::from_utf8(run.stdout)?
        .split_whitespace()
        .map(str::parse)
        .collect::<Result<_, _>>()?;
    assert_eq!(hw_vals, vec![44, -37, 0, -3, 3]);

    // 2. Cross-verify `zed-kernel`/JIT/AOT, `mlir_llvm.zed`, and `native_arm64.zed`!
    let ref_zed = "f(x: int, y: int) -> int = (x + y) * 3 - y;\nmain() -> int = f(10, 7) * 10000 + f(-15, 4) * 100 + f(0, 0);\n";
    assert_eq!(
        verify_four_way_and_elf_audit("r9_sp_ref_kernel", ref_zed)?,
        "int:436300"
    );
    let mlir_mod = JitMod::compile_with_mode(
        "mlir_llvm_oracle.zed",
        &read_zed_file("zed/backend/mlir_llvm.zed")?,
        SyntaxMode::DotAssign,
    )?;
    assert!(mlir_mod.call_int(&mut ctx, "mlir_llvm_self_check", &[], 0)? > 0);
    let arm_src = compose_files(
        &[LZ, "zed/backend/native_arm64.zed"],
        "main() -> int = arm64_self_check();",
    )?;
    let arm_mod = JitMod::compile_with_mode("arm64_oracle.zed", &arm_src, SyntaxMode::DotAssign)?;
    assert!(arm_mod.call_int(&mut ctx, "arm64_self_check", &[], 0)? > 0);

    // 3. Compare live host x86-64 trace + IEEE-754 `-0.0`/`NaN`/traps in `llvm_oracle.zed`.
    let lo_src = compose_files(
        &["zed/verify/self_proofs/llvm_oracle.zed"],
        r#"lo_eval_last_pair(ops: Vec(int), a0: Vec(int), a1: Vec(int), imm: Vec(int), params: Vec(int)) -> Vec(int) {
  tr = lo_eval_low_zir_trace(ops, a0, a1, imm, params);
  last = tr.val_lo.len - 1;
  [tr.val_lo[last] else #outOfBounds -> -1, tr.val_hi[last] else #outOfBounds -> -1]
}
lo_r2_hw_semantics_check() -> int {
  // Truncating signed div (-7)/2 == -3, (-7)/(-2) == 3; i64::MAX + 1 == i64::MIN wrapping + CmpEq + Div trap #102 + Div/2.
  t_d1 = lo_eval_low_zir_trace([1, 1, 5, 10], [0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [-7, 2]);
  t_d2 = lo_eval_low_zir_trace([1, 1, 5, 10], [0, 0, 0, 2], [0, 0, 1, 0], [0, 1, 0, 0], [-7, -2]);
  i64_min = -9223372036854775807 - 1;
  t_wrap = lo_eval_low_zir_trace([0, 0, 2, 0, 6, 10], [0, 0, 0, 0, 2, 4], [0, 0, 1, 0, 3, 0], [9223372036854775807, 1, 0, i64_min, 0, 0], []);
  t_ovf = lo_eval_low_zir_trace([0, 0, 2, 0, 5, 10], [0, 0, 0, 0, 2, 4], [0, 0, 1, 0, 3, 0], [9223372036854775807, 1, 0, -1, 0, 0], []);
  t_h2 = lo_eval_low_zir_trace([0, 0, 2, 0, 5, 10], [0, 0, 0, 0, 2, 4], [0, 0, 1, 0, 3, 0], [9223372036854775807, 1, 0, 2, 0, 0], []);
  if t_d1.status == 0 && (t_d1.val_lo[3] else #outOfBounds -> 0) == 4294967293 && (t_d1.val_hi[3] else #outOfBounds -> 0) == 4294967295
    && t_d2.status == 0 && (t_d2.val_lo[3] else #outOfBounds -> 0) == 3 && (t_d2.val_hi[3] else #outOfBounds -> 0) == 0
    && t_wrap.status == 0 && (t_wrap.val_lo[5] else #outOfBounds -> 0) == 1
    && t_ovf.status == 0 && t_ovf.exit_code == 102 && (t_ovf.fail_atoms[4] else #outOfBounds -> 0) == 102
    && t_h2.status == 0 && (t_h2.val_lo[5] else #outOfBounds -> 0) == 0 && (t_h2.val_hi[5] else #outOfBounds -> 0) == 3221225472
  then 5 else -1
}
lo_compare_status(
  pe: int, pk: Vec(int), pl: Vec(int), ph: Vec(int), pf: Vec(int),
  re: int, rk: Vec(int), rl: Vec(int), rh: Vec(int), rf: Vec(int), ed: Vec(int),
) -> int = lo_compare_traces(pe, pk, pl, ph, pf, re, rk, rl, rh, rf, ed).status;
main() -> int = lo_self_check();"#,
    )?;
    let lo_mod = JitMod::compile("llvm_oracle.zed", &lo_src)?;
    assert_eq!(
        lo_mod.call_int(&mut ctx, "lo_r2_hw_semantics_check", &[], 0)?,
        5
    );
    let ops_w = alloc_i64_pvec(&mut ctx, &[1, 1, 2, 0, 4, 3, 10])?;
    let a0_w = alloc_i64_pvec(&mut ctx, &[0, 0, 0, 0, 2, 4, 5])?;
    let a1_w = alloc_i64_pvec(&mut ctx, &[0, 0, 1, 0, 3, 1, 0])?;
    let imm_w = alloc_i64_pvec(&mut ctx, &[0, 1, 0, 3, 0, 0, 0])?;
    let p_neg = alloc_i64_pvec(&mut ctx, &[-15, 4])?;
    let lb_ev = ctx.heap.live_objects();
    let ev_pair = lo_mod.call_vec(
        &mut ctx,
        "lo_eval_last_pair",
        &[&ops_w, &a0_w, &a1_w, &imm_w, &p_neg],
        lb_ev,
    )?;
    assert_eq!(
        (ev_pair[0], ev_pair[1]),
        split_u64_to_u32_pair((-37_i64) as u64)
    );

    let pairs = [
        (0i64, split_u64_to_u32_pair(hw_vals[0] as u64), 0i64),
        (0, split_u64_to_u32_pair(hw_vals[1] as u64), 0),
        (0, split_u64_to_u32_pair(i64::MIN as u64), 0),
        (1, split_u64_to_u32_pair((-0.0_f64).to_bits()), 0),
        (1, split_u64_to_u32_pair((0.0_f64).to_bits()), 0),
        (1, split_u64_to_u32_pair(0x7FF8_0000_0000_0000_u64), 0),
        (1, split_u64_to_u32_pair(1_u64), 0),
        (2, (0, 0), 101),
        (2, (0, 0), 102),
    ];
    let ks: Vec<i64> = pairs.iter().map(|p| p.0).collect();
    let los: Vec<i64> = pairs.iter().map(|p| p.1.0).collect();
    let his: Vec<i64> = pairs.iter().map(|p| p.1.1).collect();
    let fas: Vec<i64> = pairs.iter().map(|p| p.2).collect();
    let k_w = alloc_i64_pvec(&mut ctx, &ks)?;
    let lo_w = alloc_i64_pvec(&mut ctx, &los)?;
    let hi_w = alloc_i64_pvec(&mut ctx, &his)?;
    let fa_w = alloc_i64_pvec(&mut ctx, &fas)?;
    let z_w = OwnedWord::int(0);
    let lb = ctx.heap.live_objects();
    let dig = lo_mod.call_vec(
        &mut ctx,
        "lo_trace_digest_blake3",
        &[&z_w, &k_w, &lo_w, &hi_w, &fa_w],
        lb,
    )?;
    let dig_w = alloc_i64_pvec(&mut ctx, &dig)?;
    let lb2 = ctx.heap.live_objects();
    assert_eq!(
        lo_mod.call_int(
            &mut ctx,
            "lo_compare_status",
            &[
                &z_w, &k_w, &lo_w, &hi_w, &fa_w, &z_w, &k_w, &lo_w, &hi_w, &fa_w, &dig_w
            ],
            lb2
        )?,
        0
    );
    release_all(
        &mut ctx,
        [
            ops_w, a0_w, a1_w, imm_w, p_neg, k_w, lo_w, hi_w, fa_w, dig_w,
        ],
    )
}

#[test]
fn r9_self_proofs_adversarial_tamper_suite_zero_false_accepts() -> TestRes {
    let composed = compose_all_self_proofs(
        r#"run_tamper_case(seed: int) -> int {
  empty_v: Vec(int) = [];
  re = [0, 0, 1, 1];
  rs = [0, 1, 0, 2];
  hdr = [127, 69, 76, 70, 2, 1, 1, 0];
  dyn_ok = [1, 5, 6];
  sym_ok_b = [109, 97, 105, 110];
  sym_ok_o = [0, 4];
  man = [123, 34, 118, 34, 58, 49, 125];
  mdig = rp_blake3_256(man);
  bad_dig = [0, 0, 0, 0, 0, 0, 0, 0];
    if seed == 1 {
        to_verify_trace_order_cert(2, 1, [0], [0], empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, 0, -1, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, 0, empty_v).status
    } else if seed == 2 {
        to_verify_trace_order_cert(1, 3, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, 0, -1, empty_v, empty_v, empty_v, empty_v, empty_v, empty_v, 0, empty_v).status
    } else if seed == 3 { to_verify_rank_edges(re, rs, [2], [1]) }
    else if seed == 4 { to_verify_rank_edges(re, rs, [99], [1]) }
    else if seed == 5 { to_verify_versioned_reads(re, rs, [0], [1], [2]) }
    else if seed == 6 { to_verify_disjoint_sets([0, 3], [2, 5, 5]) }
    else if seed == 7 { to_verify_hyperplanes([0, 2], [1, -1], [1], [1, 1]) }
    else if seed == 8 { to_verify_scoped_stream(0, [0, 1], [1, 0], [0, 0], [0, 0], [0, 0], [-1, -1], 2, [0, 1]) }
    else if seed == 9 { to_verify_scoped_stream(1, [0, 1, 2], [1, 2, 0], [1, 0, 2], [0, 1, 1], [1, 1, 0], [-1, 1, -1], 3, [0, 1, 2, 0, 1, 2]) }
    else if seed == 10 { to_verify_scoped_stream(1, [0], [1], [1], [0], [1], [0], 2, [0, 1, 0, 1]) }
    else if seed == 11 { ci_verify_scc_termination(2, [0, 1, 2], [1, 0], [0, 0], [5, 5]) }
    else if seed == 12 { ci_verify_scc_termination(2, [0, 1, 2], [1, 0], [0, 1], [5, 2]) }
    else if seed == 13 { ci_verify_rc_conservation(1, [0], [0], [1]) }
    else if seed == 14 { ci_verify_rc_conservation(1, [0, 2, 2], [0, 0, 0], [1, 0, 0]) }
    else if seed == 15 { ci_verify_rc_conservation(1, [0, 1, 4, 2, 2], [0, 0, 0, 0, 0], [1, 1, 0, 0, 0]) }
    else if seed == 16 { ci_verify_cryptosafe_ni(2, [1, 4], [0, 0], [0, 0], [0, 0], [1, 0], 0) }
    else if seed == 17 { ci_verify_cryptosafe_ni(3, [1, 0, 5], [0, 0, 0], [0, 0, 1], [0, 0, 0], [1, 0, 0], 0) }
    else if seed == 18 { ci_verify_cryptosafe_ni(3, [0, 1, 6], [0, 0, 0], [0, 0, 1], [0, 0, 0], [0, 1, 0], 0) }
    else if seed == 19 { ci_verify_cryptosafe_ni(2, [1, 8], [0, 0], [0, 0], [0, 0], [0, 0], 0) }
    else if seed == 20 { pr_verify_proof_bundle_replay(1, 1, 9, 9, [1, 2], [1, 1], [5, 6], [5, 6], [2, 2], [10], [10], [1], [1], [10]) }
    else if seed == 21 { pr_verify_proof_bundle_replay(1, 1, 9, 9, [1], [1], [5], [5], [0], [10], [10], [1], [1], [10]) }
    else if seed == 22 { pr_verify_proof_bundle_replay(1, 1, 9, 8, [1], [1], [5], [5], [2], [10], [10], [1], [1], [10]) }
    else if seed == 23 { rp_verify_release_pkg(hdr, dyn_ok, 0, 1048576, sym_ok_o, sym_ok_b, [0], empty_v, 0, 0, 0, 493, 4, man, mdig, mdig, mdig).status }
    else if seed == 24 { rp_verify_release_pkg(hdr, [1, 29], 0, 512000, sym_ok_o, sym_ok_b, [0], empty_v, 0, 0, 0, 493, 4, man, mdig, mdig, mdig).status }
    else if seed == 25 { rp_verify_release_pkg(hdr, dyn_ok, 0, 512000, sym_ok_o, sym_ok_b, [0, 10], [122, 101, 100, 95, 107, 101, 114, 110, 101, 108], 0, 0, 0, 493, 4, man, mdig, mdig, mdig).status }
    else if seed == 26 { rp_verify_release_pkg(hdr, dyn_ok, 0, 512000, sym_ok_o, sym_ok_b, [0], empty_v, 1700000000, 0, 0, 493, 4, man, mdig, mdig, mdig).status }
    else if seed == 27 { rp_verify_release_pkg(hdr, dyn_ok, 0, 512000, sym_ok_o, sym_ok_b, [0], empty_v, 0, 0, 0, 493, 4, man, mdig, mdig, bad_dig).status }
    else if seed == 28 { rp_verify_release_pkg(hdr, dyn_ok, 0, 512000, sym_ok_o, sym_ok_b, [0], empty_v, 0, 0, 0, 493, 4, man, bad_dig, mdig, mdig).status }
    else if seed == 29 { lo_compare_traces(0, [1], [0], [2147483648], [0], 0, [1], [0], [0], [0], empty_v).status }
    else if seed == 30 { lo_compare_traces(0, [0], [42], [0], [0], 0, [0], [43], [0], [0], empty_v).status }
    else if seed == 31 { lo_compare_traces(0, [2], [0], [0], [101], 0, [2], [0], [0], [102], empty_v).status }
    else if seed == 32 { lo_compare_traces(0, [0], [42], [0], [0], 0, [0], [42], [0], [0], bad_dig).status }
    else if seed == 33 { lo_eval_low_zir_trace([99, 10], [0, 0], [0, 0], [0, 0], empty_v).status }
    else if seed == 34 { lo_eval_low_zir_trace([0, 2, 10], [0, 0, 1], [0, 5, 0], [1, 0, 0], empty_v).status }
    else if seed == 35 { lo_eval_low_zir_trace([1, 10], [0, 0], [0, 0], [3, 0], [10]).status }
    else if seed == 36 { lo_eval_low_zir_trace([0, 0, 2], [0, 0, 0], [0, 0, 1], [1, 2, 0], empty_v).status }
    else if seed == 37 { rp_verify_container_header([207, 250, 237, 254, 12, 0, 0, 1], [1, 2147483676]) }
    else if seed == 38 { rp_o1_lookup_manifest_and_denylist([1, 2, 3, 4, 5, 6], [1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1], 5, 1, 1) }
    else if seed == 39 { rp_o1_lookup_manifest_and_denylist([-1, -1, -1, -1], [0, 0, 0, 0], [-1, -1, -1, -1], 3, 1, -1) }
    else {
        // Seed 40: 8-slot full non-empty denylist window must fail closed (-70), never bypass!
        rp_o1_lookup_manifest_and_denylist(
            [1, 1, 1, 1, 1, 1, 1, 1], [9, 9, 9, 9, 9, 9, 9, 9],
            [50, 51, 52, 53, 54, 55, 56, 57], 7, 1, 999
        )
    }
}
main() -> int = run_tamper_case(1);
"#,
    )?;
    let tamper_mod = JitMod::compile("r9_sp_tamper_suite.zed", &composed)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let expected: [i64; 40] = [
        -1, -3, -5, -4, -6, -7, -8, -13, -13, -12, -21, -22, -36, -33, -35, -41, -42, -43, -44,
        -64, -62, -63, -71, -72, -73, -74, -75, -76, -85, -83, -84, -86, -80, -80, -80, -80, -72,
        -70, -70, -70,
    ];
    let mut false_accepts = 0usize;
    for (idx, &exp_code) in expected.iter().enumerate() {
        let seed = (idx + 1) as i64;
        let arg = OwnedWord::int(seed);
        let got = tamper_mod.call_int(&mut ctx, "run_tamper_case", &[&arg], 0)?;
        if got >= 0 {
            false_accepts += 1;
        }
        assert_eq!(got, exp_code, "tamper seed {seed} wrong rejection code");
    }
    assert_eq!(false_accepts, 0, "tamper suite must have 0 false accepts");

    // Verify `O(1)` manifest & denylist lookup accepts clean hit and rejects miss / denylist leak.
    let (mut tbl_k, mut tbl_v, mut deny_k) = (vec![-1_i64; 64], vec![0_i64; 64], vec![-1_i64; 64]);
    let mslot = (((9001_i64 & 268_435_455) ^ 16_777_213)
        .wrapping_mul(1_000_003)
        .wrapping_add(14_695_981)
        & 63) as usize;
    let dslot = (((4040_i64 & 268_435_455) ^ 33_554_393)
        .wrapping_mul(1_000_003)
        .wrapping_add(21_990_232)
        & 63) as usize;
    (tbl_k[mslot], tbl_v[mslot], deny_k[dslot]) = (9001, 777, 4040);
    let tk_w = alloc_i64_pvec(&mut ctx, &tbl_k)?;
    let tv_w = alloc_i64_pvec(&mut ctx, &tbl_v)?;
    let dk_w = alloc_i64_pvec(&mut ctx, &deny_k)?;
    let (mask_w, mk_w, miss_w, clean_w, bad_w) = (
        OwnedWord::int(63),
        OwnedWord::int(9001),
        OwnedWord::int(9002),
        OwnedWord::int(1111),
        OwnedWord::int(4040),
    );
    let lb = ctx.heap.live_objects();
    for (mk_a, sym_a, exp) in [
        (&mk_w, &clean_w, 777),
        (&miss_w, &clean_w, -76),
        (&mk_w, &bad_w, -73),
    ] {
        assert_eq!(
            tamper_mod.call_int(
                &mut ctx,
                "rp_o1_lookup_manifest_and_denylist",
                &[&tk_w, &tv_w, &dk_w, &mask_w, mk_a, sym_a],
                lb
            )?,
            exp
        );
    }
    release_all(&mut ctx, [tk_w, tv_w, dk_w])
}
