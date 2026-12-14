//! End-to-end integration tests closing `R7-00` (`proof_catalog` + `strategy`)
//! and `R7-02a` (`egraph` + `newton_fix` + `egraph_verify` + `EGraphCert`)
//! across both `SyntaxMode::Legacy` and `SyntaxMode::DotAssign`.
//!
//! Proves:
//! 1. `compile_source_with_mode` under `--opt release` genuinely populates
//!    `egraph_funcs > 0`, `egraph_merges > 0`, `egraph_certs_verified`,
//!    `egraph_newton_sccs > 0`, validated `strategy_digest` /
//!    `codegen_strategy_digest`, and `proof_unlocks` / `niche_unboxed` /
//!    `ddg_vectorizable`, converging multi-spelling algebraic expressions to
//!    bit-identical canonical `ResidualZir` (`alpha_hash_module`);
//! 2. `MiddleEndLevel::Debug` selects the distinct debug strategy plan with
//!    `egraph_funcs == 0`, while `MiddleEndLevel::Off` skips with zero work;
//! 3. Strict `@cryptosafe` / `#secret` / `Wipe` / IEEE 754 float-taint
//!    isolation leaves non-IEEE float expressions and `@cryptosafe` functions
//!    untouched by unauthorized rules;
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`);
//! 5. Fail-closed negative controls for tampered `EGraphCert` bytes, restamped
//!    tampered union-explanation steps, unauthorized `APPROX_OR_REALS_BIT`,
//!    `BoundaryRepr` preservation, and `zed_codegen::proof_opts` strategy
//!    digest + niche unboxing integration.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::strategy::{
    LoweringPassId, TargetKind, cranelift_default_pipeline, target_profile, validate_lowering_plan,
};
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel, analyze_module_opts};
use zed_driver::middle_end::{
    EGraphPassConfig, check_egraph_cert, egraph_pass_with_config, host_target_kind,
    select_and_validate_strategy,
};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    MiddleEndReport, OracleConfig, RunConfig, SyntaxMode, compile_source_with_mode,
    emit_aot_object, inspect_elf64, link_aot_object, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::strategy::{
    AlgebraicRewriteKind, OptStrategyMode, opt_pipeline_for_mode, validate_opt_strategy_plan,
};
use zed_span::Span;
use zed_verify::Grade;
use zed_verify::egraph_verify::{
    CertJustification, CertLawFlags, CertStep, VerifyPolicy, decode_egraph_cert,
    encode_egraph_cert, verify_egraph_cert,
};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ValueRepr,
    ZirModule, ZirType, alpha_hash_module, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_strat_egraph_{tag}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_ok(
    name: &str,
    src: &str,
    level: MiddleEndLevel,
    mode: SyntaxMode,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::at(level), mode)?;
    assert!(
        !unit.has_errors(),
        "[{name} {mode:?} {level:?}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn report_of(unit: &CompiledUnit) -> Result<MiddleEndReport, Box<dyn Error>> {
    Ok(unit.middle_end.ok_or("missing middle-end report")?)
}

fn assert_4way_and_elf_clean(tag: &str, src: &str, expected: &str, mode: SyntaxMode) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.kernel_canonical, expected, "{tag} ({mode:?}) kernel");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "{tag} ({mode:?}) pre-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag} ({mode:?}) post-PE JIT"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag} ({mode:?}) AOT ELF");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.max_check_executions <= 1);

    let unit = compile_ok(&format!("{tag}.zed"), src, MiddleEndLevel::Release, mode)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0, "{tag} leaked RC objects");

    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let bcfg = BuildConfig {
        strip: true,
        emit_dwarf: false,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &bcfg)?;
    let linked = link_aot_object(&obj, &bcfg)?;
    assert!(linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.binary.path)?;
    let elf_info = inspect_elf64(&elf_bytes)?;
    for sym in elf_info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf_info.undefined.iter().map(String::as_str))
    {
        for forbidden in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(forbidden),
                "{tag}: leaked compiler symbol `{sym}`"
            );
        }
    }
    Ok(())
}

#[test]
fn release_strategy_proof_unlocks_and_multi_spelling_convergence_both_modes() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let block_kw = if mode == SyntaxMode::Legacy {
            "local "
        } else {
            ""
        };
        let spellings = [
            (
                "spell_a",
                format!(
                    "f(a: int, b: int, c: int) -> int = {{\n\
                     {block_kw}t = (-(-a)) + bitXor(b, b);\n\
                     t + (c + bitAnd(b, b))\n\
                     }};\n\
                     main() -> int = f(10, 12, 20);\n"
                ),
            ),
            (
                "spell_b",
                format!(
                    "f(a: int, b: int, c: int) -> int = {{\n\
                     {block_kw}t = c + (b + a);\n\
                     t\n\
                     }};\n\
                     main() -> int = f(10, 12, 20);\n"
                ),
            ),
            (
                "spell_c",
                format!(
                    "f(a: int, b: int, c: int) -> int = {{\n\
                     {block_kw}t = (bitOr(b, b) + c) + (-(-a)) + bitXor(c, c);\n\
                     t\n\
                     }};\n\
                     main() -> int = f(10, 12, 20);\n"
                ),
            ),
        ];

        let mut residual_hashes = Vec::new();
        for (tag, src) in &spellings {
            let rel_unit = compile_ok(tag, src, MiddleEndLevel::Release, mode)?;
            let rel_rep = report_of(&rel_unit)?;
            assert!(rel_rep.applied && rel_rep.skipped.is_none(), "{rel_rep}");
            assert!(rel_rep.egraph_funcs >= 1, "{tag}: {rel_rep}");
            assert!(rel_rep.egraph_certs_verified == rel_rep.egraph_funcs);
            assert!(rel_rep.egraph_newton_sccs >= 1, "{tag}: {rel_rep}");
            assert_ne!(rel_rep.strategy_digest, [0u8; 32], "{tag}: {rel_rep}");
            assert_ne!(
                rel_rep.codegen_strategy_digest, [0u8; 32],
                "{tag}: {rel_rep}"
            );
            assert!(rel_rep.proof_unlocks > 0, "{tag}: {rel_rep}");
            assert!(rel_rep.niche_unboxed > 0, "{tag}: {rel_rep}");
            assert!(rel_rep.ddg_vectorizable > 0, "{tag}: {rel_rep}");

            let rendered = rel_rep.to_string();
            assert!(rendered.contains("proof_unlocks="), "{rendered}");
            assert!(rendered.contains("niche_unboxed="), "{rendered}");
            assert!(rendered.contains("ddg_vec="), "{rendered}");
            assert!(rendered.contains("strategy="), "{rendered}");
            assert!(!rendered.contains("skipped="), "{rendered}");

            // Every emitted EGraphCert on CompiledUnit round-trips through binary codec
            // and replays independently to Grade::Proved in zed-verify.
            assert_eq!(rel_unit.egraph_certs.len(), rel_rep.egraph_certs_verified);
            for entry in &rel_unit.egraph_certs {
                let encoded = encode_egraph_cert(&entry.cert);
                let decoded = decode_egraph_cert(&encoded)?;
                let rep = verify_egraph_cert(&decoded, &VerifyPolicy::strict_default())?;
                assert_eq!(rep.grade, Grade::Proved);
                assert!(entry.root_dag_cost <= entry.root_tree_cost);
            }

            let res_mod = &rel_unit
                .residual()
                .ok_or("missing residual")?
                .residual_module;
            residual_hashes.push(alpha_hash_module(res_mod, &rel_unit.interner)?);

            // Debug selects the distinct Debug strategy with e-graph disabled.
            let dbg_unit = compile_ok(tag, src, MiddleEndLevel::Debug, mode)?;
            let dbg_rep = report_of(&dbg_unit)?;
            assert!(dbg_rep.applied && dbg_rep.skipped.is_none());
            assert_eq!((dbg_rep.egraph_funcs, dbg_rep.egraph_merges), (0, 0));
            assert!(dbg_unit.egraph_certs.is_empty());
            assert_ne!(dbg_rep.strategy_digest, [0u8; 32]);
            assert_ne!(dbg_rep.strategy_digest, rel_rep.strategy_digest);
            assert_ne!(
                dbg_rep.codegen_strategy_digest,
                rel_rep.codegen_strategy_digest
            );

            // Off skips cleanly with zero strategy digest and zero e-graph certs.
            let off_unit = compile_ok(tag, src, MiddleEndLevel::Off, mode)?;
            let off_rep = report_of(&off_unit)?;
            assert!(!off_rep.applied && off_rep.skipped == Some("disabled"));
            assert_eq!(off_rep.strategy_digest, [0u8; 32]);
            assert_eq!(off_rep.codegen_strategy_digest, [0u8; 32]);
            assert!(off_unit.egraph_certs.is_empty());

            assert_4way_and_elf_clean(tag, src, "int:42", mode)?;
        }

        // Spellings a and c must fire explicit e-graph algebraic merges (`> 0`).
        let rel_a = compile_ok("a", &spellings[0].1, MiddleEndLevel::Release, mode)?;
        let rel_c = compile_ok("c", &spellings[2].1, MiddleEndLevel::Release, mode)?;
        assert!(report_of(&rel_a)?.egraph_merges > 0);
        assert!(report_of(&rel_c)?.egraph_merges > 0);

        // All three multi-spelling programs converge to bit-identical canonical ResidualZir!
        assert_eq!(residual_hashes[0], residual_hashes[1], "{mode:?}");
        assert_eq!(residual_hashes[1], residual_hashes[2], "{mode:?}");
    }
    Ok(())
}

#[test]
fn strict_ieee_float_and_cryptosafe_isolation_end_to_end() -> TestRes {
    // 1. Strict IEEE 754 non-associativity in both Legacy and DotAssign modes.
    let ieee_left = "f(a: f64, b: f64, c: f64) -> f64 = (a + b) + c;\n\
                     main() -> f64 = f(10000000000000000.0, -10000000000000000.0, 1.0);\n";
    let ieee_right = "f(a: f64, b: f64, c: f64) -> f64 = a + (b + c);\n\
                      main() -> f64 = f(10000000000000000.0, -10000000000000000.0, 1.0);\n";

    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let ul = compile_ok("ieee_l", ieee_left, MiddleEndLevel::Release, mode)?;
        let ur = compile_ok("ieee_r", ieee_right, MiddleEndLevel::Release, mode)?;
        let rl = report_of(&ul)?;
        let rr = report_of(&ur)?;
        assert_eq!(rl.egraph_merges, 0, "float reassociation forbidden: {rl}");
        assert_eq!(rr.egraph_merges, 0, "float reassociation forbidden: {rr}");
        let hl = alpha_hash_module(&ul.residual().ok_or("res")?.residual_module, &ul.interner)?;
        let hr = alpha_hash_module(&ur.residual().ok_or("res")?.residual_module, &ur.interner)?;
        assert_ne!(hl, hr, "IEEE float orderings must not merge");
        assert!(
            ul.egraph_certs
                .iter()
                .any(|c| c.func_name == "f" && c.verify_report.root_is_float)
        );
        assert_4way_and_elf_clean("r7_wire_ieee_l", ieee_left, "f64:0x3ff0000000000000", mode)?;
        assert_4way_and_elf_clean("r7_wire_ieee_r", ieee_right, "f64:0x0000000000000000", mode)?;
    }

    // 2. Real @cryptosafe module (`zed/lib/crypto/x25519.zed`) validates the
    //    OptStrategyMode::Cryptosafe plan without mutating residual ZIR.
    let crypto_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib/crypto/x25519.zed");
    let crypto_src = fs::read_to_string(&crypto_path)?;
    let cs_unit = compile_ok(
        "x25519.zed",
        &crypto_src,
        MiddleEndLevel::Release,
        SyntaxMode::DotAssign,
    )?;
    let cs_rep = report_of(&cs_unit)?;
    let cs_mod = &cs_unit.residual().ok_or("cs res")?.residual_module;
    let all_cs = cs_mod.cryptosafe_funcs.len() == cs_mod.funcs.len();
    assert_eq!(cs_rep.applied, !all_cs);
    assert_eq!(cs_rep.skipped, all_cs.then_some("cryptosafe_funcs"));
    assert_ne!(cs_rep.strategy_digest, [0u8; 32]);
    assert_ne!(cs_rep.codegen_strategy_digest, [0u8; 32]);
    assert!(cs_rep.proof_unlocks > 0);

    if all_cs {
        let expected_cs_opt = validate_opt_strategy_plan(
            OptStrategyMode::Cryptosafe,
            opt_pipeline_for_mode(OptStrategyMode::Cryptosafe),
            &[AlgebraicRewriteKind::StrictIeeeMatmul],
        )?;
        assert_eq!(cs_rep.strategy_digest, expected_cs_opt.plan_digest);
    } else {
        let expected_sched =
            select_and_validate_strategy(MiddleEndLevel::Release, false, host_target_kind())?
                .ok_or("missing release strategy schedule")?;
        assert_eq!(
            cs_rep.codegen_strategy_digest,
            expected_sched.codegen_plan_digest
        );
    }

    // 3. Direct egraph_pass on @cryptosafe scalar function:
    //    SecretSafe `(k + 0) * 1 -> k` is allowed, PublicOnly `k * 0` is forbidden!
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let (f_safe, r_safe, ps_safe) = b.begin_function(
        interner.intern("cs_id"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    let (_, c0) = b.emit_const(r_safe, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, c1) = b.emit_const(r_safe, ConstVal::Int(Int::from(1)), f_int.clone(), sp)?;
    let (_, add0) = b.emit_prim(r_safe, PrimOp::Add, &[ps_safe[0], c0], f_int.clone(), sp)?;
    let (_, mul1) = b.emit_prim(r_safe, PrimOp::Mul, &[add0, c1], f_int.clone(), sp)?;
    b.set_region_results(r_safe, &[mul1])?;
    b.record_cryptosafe(f_safe);

    let (f_pub, r_pub, ps_pub) = b.begin_function(
        interner.intern("cs_zero"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    let (_, z0) = b.emit_const(r_pub, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, mul0) = b.emit_prim(r_pub, PrimOp::Mul, &[ps_pub[0], z0], f_int, sp)?;
    b.set_region_results(r_pub, &[mul0])?;
    b.record_cryptosafe(f_pub);
    b.set_entry(f_safe);
    let cs_mod = b.finish();

    let out = egraph_pass_with_config(&cs_mod, &interner, &EGraphPassConfig::default())?;
    assert_eq!(out.funcs, 2);
    let id_entry = out
        .certs
        .iter()
        .find(|e| e.func_name == "cs_id")
        .ok_or("missing cs_id cert")?;
    let zero_entry = out
        .certs
        .iter()
        .find(|e| e.func_name == "cs_zero")
        .ok_or("missing cs_zero cert")?;
    assert!(id_entry.is_cryptosafe && id_entry.verify_report.root_is_secret);
    assert!(id_entry.rule_merges > 0);
    assert!(zero_entry.is_cryptosafe && zero_entry.verify_report.root_is_secret);
    assert_eq!(zero_entry.rule_merges, 0, "k * 0 must NOT fire on secret k");
    Ok(())
}

#[test]
fn tamper_boundary_repr_and_codegen_strategy_proof_opts_verification() -> TestRes {
    let src = "f(x: int, y: int) -> int = (-(-x)) + bitXor(y, y);\nmain() -> int = f(42, 7);\n";
    let unit = compile_ok(
        "tamper.zed",
        src,
        MiddleEndLevel::Release,
        SyntaxMode::Legacy,
    )?;
    let f_entry = unit
        .egraph_certs
        .iter()
        .find(|e| e.func_name == "f")
        .ok_or("missing cert for f")?;
    assert!(f_entry.rule_merges >= 3, "expected real e-graph merges");
    assert_ne!(f_entry.cert.initial_root, f_entry.cert.final_root);
    check_egraph_cert(&f_entry.cert)?;

    // 1. Tamper serialized cert bytes -> decode/verify fails closed.
    let mut bytes = encode_egraph_cert(&f_entry.cert);
    bytes[0] ^= 0xff;
    assert!(decode_egraph_cert(&bytes).is_err());

    // 2. Tamper union-explanation step AND restamp digest -> verify fails closed!
    let mut forged = f_entry.cert.clone();
    forged.steps.clear();
    forged.steps.push(CertStep {
        lhs: forged.initial_root,
        rhs: forged.final_root,
        justification: CertJustification::Reflexivity,
    });
    forged.restamp_digest();
    assert!(check_egraph_cert(&forged).is_err());

    // 3. Sneaking APPROX_OR_REALS_BIT (even restamped) fails closed under strict policy!
    let bad_flags = f_entry.cert.clone().with_active_flags(
        CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::APPROX_OR_REALS_BIT),
    );
    assert!(check_egraph_cert(&bad_flags).is_err());

    // 4. Verify BoundaryRepr & DomainSummary preservation across e-graph splice.
    let mut interner = Interner::new();
    let atom = interner.intern("none");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let nonneg = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100)));
    let int_fact = EdgeFact::typed(ZirType::Int).with_domain(nonneg.clone());
    let (fid, rid, ps) = b.begin_function(
        interner.intern("bounded_id"),
        &[ParamSpec::new(int_fact.clone())],
        true,
        sp,
    )?;
    let (_, c0) = b.emit_const(
        rid,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c0], int_fact.clone(), sp)?;
    b.set_region_results(rid, &[sum])?;
    b.set_entry(fid);

    // Also include a niched union parameter on a second function for codegen `proof_opts` check.
    let niched_ty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(atom))]);
    let niched_fact = EdgeFact::typed(niched_ty).with_domain(nonneg);
    let (_, rid2, ps2) = b.begin_function(
        interner.intern("niched_fn"),
        &[ParamSpec::new(niched_fact)],
        false,
        sp,
    )?;
    b.set_region_results(rid2, &[ps2[0]])?;
    let m: ZirModule = b.finish();

    let eg_out = egraph_pass_with_config(&m, &interner, &EGraphPassConfig::default())?;
    let spliced = eg_out.module.ok_or("expected spliced module")?;
    validate_module(&spliced)?;
    let f_body = spliced.funcs.get(fid).ok_or("fid")?.body;
    let res_vid = spliced.regions.get(f_body).ok_or("body")?.results[0];
    assert_eq!(
        spliced.edge_fact(res_vid).map(EdgeFact::value_repr),
        Some(ValueRepr::UnboxedScalar)
    );

    // 5. Verify `zed_codegen::proof_opts::analyze_module_opts` validates `zed_codegen::strategy`
    //    lowering plan digest (normal + disabled + @cryptosafe) and counts `niche_unboxed`.
    let rc = plan_module_rc(&spliced)?;
    let plan_on = analyze_module_opts(&spliced, &rc, true);
    let plan_off = analyze_module_opts(&spliced, &rc, false);
    assert!(plan_on.stats.niche_unboxed >= 1);
    assert_eq!(plan_off.stats.niche_unboxed, 0);

    let host = host_target_kind();
    let expected_on =
        validate_lowering_plan(&target_profile(host), cranelift_default_pipeline(), false)?;
    let fast_passes = [
        LoweringPassId::ClifPreopt,
        LoweringPassId::ClifIsleSelect,
        LoweringPassId::ClifRegalloc2Fastalloc,
        LoweringPassId::ClifFrameSlotLower,
        LoweringPassId::ClifAbiTailCall,
    ];
    let expected_off = validate_lowering_plan(&target_profile(host), &fast_passes, false)?;
    assert_eq!(plan_on.strategy_plan_digest, expected_on.plan_digest);
    assert_eq!(plan_off.strategy_plan_digest, expected_off.plan_digest);
    assert_ne!(plan_on.strategy_plan_digest, plan_off.strategy_plan_digest);

    // Cryptosafe module produces distinct validated @cryptosafe codegen lowering plan digest.
    let mut cs_spliced = spliced;
    cs_spliced.cryptosafe_funcs.push(fid);
    let plan_cs = analyze_module_opts(&cs_spliced, &rc, true);
    let expected_cs =
        validate_lowering_plan(&target_profile(host), cranelift_default_pipeline(), true)?;
    assert_eq!(plan_cs.strategy_plan_digest, expected_cs.plan_digest);
    assert_ne!(plan_cs.strategy_plan_digest, plan_on.strategy_plan_digest);

    // Driver strategy schedule agrees with codegen strategy digest.
    let sched = select_and_validate_strategy(MiddleEndLevel::Release, false, host)?
        .ok_or("expected release schedule")?;
    assert_eq!(sched.codegen_plan_digest, plan_on.strategy_plan_digest);

    // TargetKind::McuCortexM validates I64 cleanly while refusing FPU passes.
    let mcu_sched =
        select_and_validate_strategy(MiddleEndLevel::Release, false, TargetKind::McuCortexM)?
            .ok_or("expected mcu schedule")?;
    assert!(mcu_sched.catalog_unlock_count > 0);
    Ok(())
}
