//! End-to-end Layer-4 Farkas & Omega/Presburger residual obligation discharge,
//! `zedc` CLI (`check`, `build`, `run`, `proof`, `test --replay-only`), 4-way
//! differential parity (`< 1 MB` stripped ELF, `0` compiler symbols,
//! `live_objects() == 0`), and fail-closed negative controls in both syntax modes.
#![forbid(unsafe_code)]

use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use zed_check::obligations::E_OBLIGATION_UNPROVED;
use zed_driver::{
    CompileConfig, DiagFormat, DischargedCert, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source_with_mode, extract_contradiction_problem, verify_differential_with_mode,
    verify_linear_certificate, verify_omega_certificate,
};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{Annot, AstArena, BinOp as AstOp, CallArg, Expr, Param, Type};
use zed_syntax::{SyntaxMode, parse_module_with_mode};
use zed_verify::{
    BinOp, BinderDomain, DischargeConfig, DischargeRequest, FarkasCert, FarkasConclusion,
    FarkasError, FarkasStep, LawContext, LinearIneq, LinearProblem, LinearWitness,
    ObligationBinder, OmegaWorkBudget, ProofExpr, ProofTerm, RungId, VarDomain, WitnessKind,
    discharge_obligation, encode_linear_witness, encode_proof_artifact_text,
    prove_omega_contradiction,
};

type TestResult = Result<(), Box<dyn Error>>;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SOURCE: &str = r#"
@require(x >= 1)
@require(y >= 1)
@ensure(2 * x + 3 * y >= 5)
@invariant(x + y + x >= 2 * x + y)
weighted(x: int, y: int) -> int = x + y;
main() -> int = weighted(17, 25);
"#;

fn integer_cut_source(mode: SyntaxMode) -> String {
    let local_kw = if mode == SyntaxMode::Legacy {
        "local "
    } else {
        ""
    };
    format!(
        r#"
@require(true)
@require(0 * x + 2 * (x + y) <= 5)
@ensure(x + y <= 2)
@ensure(x + y < 3)
@ensure((2 * (x + y) <= 5).implies(x + y <= 2))
cut_sum(x: int, y: int) -> int {{
    {local_kw}total = x + y;
    total
}}

@require(-x - y >= -2)
@ensure(x + y <= 2)
neg_cut(x: int, y: int) -> int = x + y;

@require(2 * x <= 4 && 2 * x >= 4)
@ensure(x == 2)
eq_cut(x: int) -> int = x;

@require(2 * (x + y) >= 5)
@ensure(x + y >= 3)
lower_cut(x: int, y: int) -> int = x + y;

@require(2 * (a + b) <= 5)
@ensure(a + b <= 2 && 0 * a + b * 1 + a <= 2)
with_default(a: int, b: int = 1) -> int = a + b;

@require(x >= 0)
@require(y >= 0)
@require(2 * (x + y) <= 4)
@ensure(x + y <= 2)
relay_cut(x: int, y: int) -> int = cut_sum(x:, y:);

main() -> int = @note cut_sum(1, 1) + relay_cut(1, 0) + cut_sum(y: 1, x: 1) + 1.cut_sum(1) + with_default(1) + neg_cut(1, 1) + eq_cut(2) + lower_cut(2, 1);
"#
    )
}

const FARKAS_CONTRADICTION_SOURCE: &str = r#"
@ensure(!(x >= 1 && y >= 1 && 2 * x + 3 * y <= 4))
@invariant(!(x >= 1 && y >= 1 && 2 * x + 3 * y <= 4))
farkas_neg_conj(x: int, y: int) -> int = x + y;

@ensure(x < 1 || y < 1 || 2 * x + 3 * y > 4)
farkas_disj(x: int, y: int) -> int = x + y;

@ensure((x >= 1 && y >= 1 && 2 * x + 3 * y <= 4).implies(false))
farkas_implies_false(x: int, y: int) -> int = x + y;

@ensure(!(2 * (x + y) <= 5 && x + y >= 3))
farkas_gomory_cut(x: int, y: int) -> int = x + y;

@require(x >= 1)
@require(y >= 1)
@ensure(!(2 * x + 3 * y <= 4))
farkas_from_requires(x: int, y: int) -> int = x + y;

@ensure(!(x >= 3 && y <= 1 && 2 * x - y <= 4))
farkas_sub_rows(x: int, y: int) -> int = x + y;

@ensure(!(x == y && x >= 2 && y <= 1))
farkas_eq_rows(x: int, y: int) -> int = x + y;

@ensure(x != y || -x + y <= 0)
farkas_eq_disj(x: int, y: int) -> int = x + y;

law cut_law(x: int, y: int) = 2 * (x + y) > 5 || x + y <= 2;

main() -> int = farkas_neg_conj(2, 3) + farkas_disj(1, 2) + farkas_implies_false(1, 1) + farkas_gomory_cut(2, 2) + farkas_from_requires(3, 4) + farkas_sub_rows(1, 0) + farkas_eq_rows(1, 0) + farkas_eq_disj(5, 6);
"#;

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r6-tactics-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zedc_bin() -> PathBuf {
    if let Some(p) = std::env::var_os("ZEDC_BIN") {
        return PathBuf::from(p);
    }
    if let Some(p) = std::env::var_os("CARGO_BIN_EXE_zedc") {
        return PathBuf::from(p);
    }
    if let Ok(exe) = std::env::current_exe() {
        for anc in exe.ancestors().skip(1).take(5) {
            for rel in ["zedc", "debug/zedc", "release/zedc"] {
                let c = anc.join(rel);
                if c.is_file() {
                    return c;
                }
            }
        }
    }
    if let Some(td) = std::env::var_os("CARGO_TARGET_DIR") {
        let base = PathBuf::from(td);
        for rel in ["debug/zedc", "release/zedc"] {
            let c = base.join(rel);
            if c.is_file() {
                return c;
            }
        }
    }
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in [
        "../../build/cargo/target/debug/zedc",
        "../../build/cargo/debug/zedc",
        "../../target/debug/zedc",
    ] {
        let candidate = manifest.join(rel);
        if candidate.is_file() {
            return candidate;
        }
    }
    manifest.join("../../build/cargo/debug/zedc")
}

fn cli(file: &Path, args: &[&str], mode: SyntaxMode) -> Result<Output, Box<dyn Error>> {
    let mut cmd = Command::new(zedc_bin());
    cmd.args(args).arg(file);
    if mode == SyntaxMode::DotAssign {
        cmd.arg("--dot-assign");
    }
    Ok(cmd.output()?)
}

fn cli_build(file: &Path, out: &Path, mode: SyntaxMode) -> Result<Output, Box<dyn Error>> {
    let mut cmd = Command::new(zedc_bin());
    cmd.args(["build", "--strip", "-o"]).arg(out).arg(file);
    if mode == SyntaxMode::DotAssign {
        cmd.arg("--dot-assign");
    }
    Ok(cmd.output()?)
}

fn layer2_has_unproved(src: &str, mode: SyntaxMode) -> bool {
    let mut symbols = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut symbols, mode);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut symbols);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &symbols, &prelude);
    let typed = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut symbols,
        Some(src),
    );
    typed
        .diags
        .as_slice()
        .iter()
        .any(|d| d.code.as_str() == E_OBLIGATION_UNPROVED)
}

fn assert_4way_parity(tag: &str, src: &str, mode: SyntaxMode, expected: &str) -> TestResult {
    let parity = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    for value in [
        &parity.kernel_canonical,
        &parity.jit_pre_pe_canonical,
        &parity.jit_post_pe_canonical,
        &parity.aot_canonical,
    ] {
        assert_eq!(value, expected);
    }
    assert!(
        parity.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        parity.aot_size_bytes
    );
    eprintln!(
        "{tag} {mode:?}: four backends {expected}, stripped ELF {} bytes",
        parity.aot_size_bytes
    );
    Ok(())
}

fn check_mode(mode: SyntaxMode) -> TestResult {
    assert!(!layer2_has_unproved(SOURCE, mode));
    let unit = compile_source_with_mode("weighted.zed", SOURCE, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(unit.staged.typed.contracts.obligations.len(), 2);
    assert_eq!(unit.proof_discharge.diagnostics_cleared, 0);
    assert_4way_parity("r6_weighted", SOURCE, mode, "int:42")?;

    let dir = Scratch::new(&format!("weighted-{mode:?}"))?;
    let file = dir.0.join("weighted.zed");
    fs::write(&file, SOURCE)?;
    let update = cli(&file, &["proof", "update"], mode)?;
    assert!(
        update.status.success(),
        "{}",
        String::from_utf8_lossy(&update.stderr)
    );
    let issued = fs::read_to_string(dir.0.join("zed.proof"))?;
    let x = unit.interner.get("x").ok_or("missing x parameter")?;
    let y = unit.interner.get("y").ok_or("missing y parameter")?;
    let product = |k, v| ProofExpr::binary(BinOp::Mul, ProofExpr::int_lit(k), ProofExpr::var(v));
    let goal = ProofExpr::binary(
        BinOp::Ge,
        ProofExpr::binary(BinOp::Add, product(2, x), product(3, y)),
        ProofExpr::int_lit(5),
    );
    let mut req = DischargeRequest::soundness(
        "weighted",
        [x, y]
            .map(|v| ObligationBinder::new(v, BinderDomain::Int))
            .to_vec(),
        goal,
    );
    req.premises = [x, y]
        .map(|v| ProofExpr::binary(BinOp::Ge, ProofExpr::var(v), ProofExpr::int_lit(1)))
        .to_vec();
    let verdict = discharge_obligation(&req, &DischargeConfig::default());
    assert_eq!(verdict.achieved_rung, Some(RungId::Rung2));
    let artifact = verdict
        .witness_artifact
        .ok_or("missing Omega certificate")?;
    let capped = DischargeConfig {
        omega_budget: OmegaWorkBudget::strict(0, 32, 64),
        ..Default::default()
    };
    assert!(
        discharge_obligation(&req, &capped)
            .witness_artifact
            .is_none()
    );
    assert_eq!(artifact.witnesses[0].kind, WitnessKind::ProofKernel);
    let text = encode_proof_artifact_text(&artifact);
    let witness = text
        .lines()
        .find(|s| s.starts_with("witness "))
        .ok_or("missing witness")?;
    assert!(
        issued.contains(witness),
        "source and ladder must issue the same certificate"
    );
    for args in [&["proof", "check"][..], &["test", "--replay-only"]] {
        let replay = cli(&file, args, mode)?;
        assert!(
            replay.status.success(),
            "{}",
            String::from_utf8_lossy(&replay.stderr)
        );
    }
    let mut damaged = witness.to_owned();
    let last = damaged.pop().ok_or("empty witness")?;
    damaged.push(if last == '0' { '1' } else { '0' });
    fs::write(dir.0.join("zed.proof"), issued.replace(witness, &damaged))?;
    assert!(
        !cli(&file, &["test", "--replay-only"], mode)?
            .status
            .success()
    );
    let bad = SOURCE.replace(">= 5", ">= 6");
    let unit = compile_source_with_mode("false.zed", &bad, CompileConfig::default(), mode)?;
    assert!(
        unit.render_diagnostics(DiagFormat::Plain)
            .contains("E_OBLIGATION_")
    );
    Ok(())
}

#[test]
fn checked_contracts_replay_and_execute_in_both_modes() -> TestResult {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        check_mode(mode)?;
    }
    Ok(())
}

#[test]
fn integer_cut_end_to_end_both_modes() -> TestResult {
    let laws = LawContext::new();
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let src = integer_cut_source(mode);
        assert!(
            layer2_has_unproved(&src, mode),
            "Layer 2 alone must leave integer-cut obligations residual in {mode:?}"
        );
        let unit =
            compile_source_with_mode("integer_cut.zed", &src, CompileConfig::default(), mode)?;
        assert!(
            !unit.has_errors(),
            "mode {mode:?} failed:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let pd = &unit.proof_discharge;
        assert!(pd.omega_proved >= 8, "expected >= 8 omega proofs: {pd:?}");
        assert!(
            pd.farkas_verified >= 8,
            "expected >= 8 verify_farkas checks: {pd:?}"
        );
        assert!(pd.relational_requires_verified >= 3, "{pd:?}");
        assert!(pd.diagnostics_cleared >= 6, "{pd:?}");
        assert_eq!(pd.residual_rejected, 0);
        for ob in &pd.certificates {
            if let DischargedCert::ProofKernel {
                proposition,
                proof_term,
                linear_witness,
                ..
            } = &ob.cert
            {
                let _ = verify_omega_certificate(&laws, proposition, proof_term)?;
                let _ = verify_linear_certificate(
                    linear_witness,
                    linear_witness.problem.goal.is_none(),
                )?;
            }
        }
        assert_4way_parity("r6_integer_cut", &src, mode, "int:16")?;
        if mode == SyntaxMode::Legacy {
            continue;
        }

        let dir = Scratch::new(&format!("cut-{mode:?}"))?;
        let file = dir.0.join("cut.zed");
        let bin = dir.0.join("cut_bin");
        fs::write(&file, &src)?;

        let chk = cli(&file, &["check"], mode)?;
        assert!(
            chk.status.success(),
            "zedc check failed: {}",
            String::from_utf8_lossy(&chk.stderr)
        );
        let run = cli(&file, &["run"], mode)?;
        assert!(
            run.status.success(),
            "zedc run failed: {}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "16");

        let bld = cli_build(&file, &bin, mode)?;
        assert!(
            bld.status.success(),
            "zedc build failed: {}",
            String::from_utf8_lossy(&bld.stderr)
        );
        let elf_len = fs::metadata(&bin)?.len();
        assert!(
            elf_len < MAX_STANDALONE_AOT_BYTES,
            "ELF too large: {elf_len}"
        );
        let exec = Command::new(&bin).output()?;
        assert!(exec.status.success());
        assert_eq!(String::from_utf8_lossy(&exec.stdout).trim(), "int:16");

        for args in [
            &["proof", "update"][..],
            &["proof", "check"],
            &["proof", "inspect"],
            &["test", "--replay-only"],
        ] {
            let out = cli(&file, args, mode)?;
            assert!(
                out.status.success(),
                "zedc {args:?} failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let proof_path = dir.0.join("zed.proof");
        let original = fs::read_to_string(&proof_path)?;
        let line = original
            .split("\\n")
            .find(|l| l.starts_with("witness proof_kernel "))
            .ok_or("missing proof_kernel witness line")?;
        let mut tampered = line.to_owned();
        let last = tampered.pop().ok_or("empty witness")?;
        tampered.push(if last == '0' { '1' } else { '0' });
        fs::write(&proof_path, original.replace(line, &tampered))?;
        assert!(!cli(&file, &["proof", "check"], mode)?.status.success());
        assert!(
            !cli(&file, &["test", "--replay-only"], mode)?
                .status
                .success()
        );
    }
    Ok(())
}

#[test]
fn farkas_contradiction_end_to_end_both_modes() -> TestResult {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        assert!(
            layer2_has_unproved(FARKAS_CONTRADICTION_SOURCE, mode),
            "Layer 2 alone must leave Farkas contradiction obligations residual in {mode:?}"
        );
        let unit = compile_source_with_mode(
            "farkas_contra.zed",
            FARKAS_CONTRADICTION_SOURCE,
            CompileConfig::default(),
            mode,
        )?;
        assert!(
            !unit.has_errors(),
            "mode {mode:?} failed:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let pd = &unit.proof_discharge;
        assert!(pd.farkas_verified >= 7, "{pd:?}");
        assert_eq!(pd.residual_rejected, 0);
        let contra_certs: Vec<_> = pd
            .certificates
            .iter()
            .filter_map(|ob| match &ob.cert {
                DischargedCert::FarkasContradiction {
                    linear_witness,
                    farkas_conclusion,
                    ..
                } => Some((linear_witness, *farkas_conclusion)),
                DischargedCert::ProofKernel { .. } => None,
            })
            .collect();
        assert!(
            contra_certs.len() >= 6,
            "expected >= 6 direct FarkasContradiction certs, got {}",
            contra_certs.len()
        );
        for (witness, conclusion) in contra_certs {
            assert_eq!(conclusion, FarkasConclusion::Infeasible);
            assert_eq!(
                verify_linear_certificate(witness, true)?,
                FarkasConclusion::Infeasible
            );
        }
        assert_4way_parity(
            "r6_farkas_contra",
            FARKAS_CONTRADICTION_SOURCE,
            mode,
            "int:34",
        )?;

        let dir = Scratch::new(&format!("farkas-{mode:?}"))?;
        let file = dir.0.join("farkas.zed");
        let bin = dir.0.join("farkas_bin");
        fs::write(&file, FARKAS_CONTRADICTION_SOURCE)?;

        assert!(cli(&file, &["check"], mode)?.status.success());
        let run = cli(&file, &["run"], mode)?;
        assert!(run.status.success());
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "34");
        let bld = cli_build(&file, &bin, mode)?;
        assert!(bld.status.success());
        assert!(fs::metadata(&bin)?.len() < MAX_STANDALONE_AOT_BYTES);
        assert_eq!(
            String::from_utf8_lossy(&Command::new(&bin).output()?.stdout).trim(),
            "int:34"
        );

        let upd = cli(&file, &["proof", "update"], mode)?;
        assert!(
            upd.status.success(),
            "{}",
            String::from_utf8_lossy(&upd.stderr)
        );
        let proof_path = dir.0.join("zed.proof");
        let proof_text = fs::read_to_string(&proof_path)?;
        let linear_line = proof_text
            .split("\\n")
            .find(|l| l.starts_with("witness linear_cert "))
            .ok_or("expected linear_cert witness in zed.proof")?;
        for args in [
            &["proof", "check"][..],
            &["proof", "inspect"],
            &["test", "--replay-only"],
        ] {
            let out = cli(&file, args, mode)?;
            assert!(
                out.status.success(),
                "zedc {args:?} failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        }

        // Tamper 1: corrupt one hex nibble in a LinearCert witness.
        let mut damaged = linear_line.to_owned();
        let last = damaged.pop().ok_or("empty line")?;
        damaged.push(if last == 'a' { 'b' } else { 'a' });
        fs::write(&proof_path, proof_text.replace(linear_line, &damaged))?;
        assert!(!cli(&file, &["proof", "check"], mode)?.status.success());

        // Tamper 2: swap in a valid LinearCert for a DIFFERENT trivial problem (0 <= -1).
        let dummy_prob = LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[], -1)],
            goal: None,
        };
        let zed_verify::OmegaVerdict::Proved {
            cert: dummy_cert, ..
        } = prove_omega_contradiction(
            &dummy_prob.premises,
            &dummy_prob.domains,
            OmegaWorkBudget::DEFAULT,
        )
        else {
            return Err("expected dummy contradiction proof".into());
        };
        let dummy_hex: String = encode_linear_witness(&LinearWitness {
            problem: dummy_prob,
            cert: dummy_cert,
        })
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
        let mut parts: Vec<&str> = linear_line.split_whitespace().collect();
        if let Some(last_col) = parts.last_mut() {
            *last_col = &dummy_hex;
        }
        let swapped = parts.join(" ");
        fs::write(&proof_path, proof_text.replace(linear_line, &swapped))?;
        assert!(!cli(&file, &["proof", "check"], mode)?.status.success());
    }
    Ok(())
}

#[test]
fn surface_syntax_variants_and_owners_discharge_cleanly() -> TestResult {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let local_kw = if mode == SyntaxMode::Legacy {
            "local "
        } else {
            ""
        };
        let src = format!(
            r#"
struct Boxed {{
    val: int[0..=10],
    law cut_field(a: int, b: int) = 2 * (a + b) > 5 || a + b <= 2,
}}

@require(2 * (a + b) <= 5)
@ensure(a + b <= 2)
Boxed.add_cut(a: int, b: int) -> int = this.val + a + b;

interface Bounded {{
    val: int[0..=10],
    law cut_iface(a: int, b: int) = !(a >= 1 && b >= 1 && 2 * a + 3 * b <= 4),
}}

@require(x >= 0)
@require(y >= 0)
@require(2 * (x + y) <= 5)
@ensure(x + y <= 2)
@ensure(x + y == y + x)
@ensure(x - y <= 2 - 2 * y + x)
@ensure(x < 0 || y < 0 || x + y >= 0)
wrap_expr(x: int, y: int) -> int = x + y;

@require(2 * (a + b) <= 5)
plus_cut(a: int, b: int) -> int = a + b;

@require(x >= 1)
@require(y >= 1)
@ensure(x + y > 1 && 2 * x + 3 * y >= 5)
@ensure(!(x <= 0 && y <= 0))
combined_ops(x: int, y: int) -> int {{
    {local_kw}ok = (x >= 1) &&& (y >= 1);
    if ok {{ plus_cut(1, 1) }} else {{ 0 }}
}}

main() -> int = wrap_expr(1, 1) + combined_ops(1, 1) + (1 ~plus_cut~ 1) + Boxed(val: 1).add_cut(1, 1);
"#
        );
        let unit = compile_source_with_mode("variants.zed", &src, CompileConfig::default(), mode)?;
        assert!(
            !unit.has_errors(),
            "mode {mode:?} errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        assert!(unit.proof_discharge.farkas_verified >= 6);
        assert_4way_parity("r6_variants", &src, mode, "int:9")?;
    }
    Ok(())
}

#[test]
fn negative_controls_fail_closed_both_modes() -> TestResult {
    let cases: &[(&str, &str)] = &[
        (
            "unprovable_integer_cut",
            r#"
@require(2 * (x + y) <= 5)
@ensure(x + y <= 1)
bad_cut(x: int, y: int) -> int = x + y;
main() -> int = bad_cut(1, 1);
"#,
        ),
        (
            "satisfiable_negated_conjunction",
            r#"
@ensure(!(x >= 1 && y >= 1 && 2 * x + 3 * y <= 5))
bad_contra(x: int, y: int) -> int = x + y;
main() -> int = bad_contra(1, 1);
"#,
        ),
        (
            "violated_constant_callsite",
            r#"
@require(2 * (x + y) <= 5)
@ensure(x + y <= 2)
cut_sum(x: int, y: int) -> int = x + y;
main() -> int = cut_sum(2, 2);
"#,
        ),
        (
            "violated_parametric_callsite",
            r#"
@require(2 * (x + y) <= 5)
@ensure(x + y <= 2)
cut_sum(x: int, y: int) -> int = x + y;
@require(2 * (a + b) <= 6)
bad_relay(a: int, b: int) -> int = cut_sum(a, b);
main() -> int = bad_relay(1, 1);
"#,
        ),
        (
            "unsatisfiable_relational_require",
            r#"
@require(x >= 1 && y >= 1 && 2 * x + 3 * y <= 4)
@ensure(x + y <= 0)
unsat_req(x: int, y: int) -> int = x + y;
main() -> int = 0;
"#,
        ),
        (
            "first_class_escape_rejected",
            r#"
@require(2 * (x + y) <= 5)
@ensure(x + y <= 2)
cut_sum(x: int, y: int) -> int = x + y;
main() -> int {
    __LOCAL__f = cut_sum;
    f(10, 10)
}
"#,
        ),
        (
            "shadowed_local_param_rejected",
            r#"
@require(2 * (x + y) <= 5)
@ensure(x + y <= 2)
cut_sum(x: int, y: int) -> int = x + y;
@require(2 * (x + y) <= 5)
bad_shadow(x: int, y: int) -> int {
    __LOCAL__x = 100;
    cut_sum(x, y)
}
main() -> int = bad_shadow(1, 1);
"#,
        ),
        (
            "nonlinear_product_rejected",
            r#"
@require(x * y <= 5)
@ensure(x + y <= 10)
nonlin(x: int, y: int) -> int = x + y;
main() -> int = nonlin(1, 1);
"#,
        ),
        (
            "zero_var_relational_require_rejected",
            r#"
@require(2 + 2 <= 5)
@ensure(x == x)
zero_var(x: int) -> int = x;
main() -> int = zero_var(1);
"#,
        ),
        (
            "float_param_require_rejected",
            r#"
@require(x + y <= 5)
@ensure(true)
float_fn(x: f64, y: f64) -> f64 = x + y;
main() -> int = 0;
"#,
        ),
        (
            "overloaded_first_class_escape_rejected",
            r#"
@require(2 * (x + y) <= 5)
ov(x: int, y: int) -> int = x + y;
ov(x: int) -> int = x;
main() -> int {
    __LOCAL__f = ov;
    0
}
"#,
        ),
        (
            "duplicate_named_arg_rejected",
            r#"
@require(2 * (x + y) <= 5)
cut_sum(x: int, y: int) -> int = x + y;
main() -> int = cut_sum(1, x: 1);
"#,
        ),
        (
            "ensure_false_unpremised_rejected",
            r#"
@ensure(false)
always_false(x: int) -> int = x;
main() -> int = always_false(1);
"#,
        ),
        (
            "nonlinear_ensure_mul_rejected",
            r#"
@ensure(x * y <= 5)
nonlin_ensure(x: int, y: int) -> int = x + y;
main() -> int = nonlin_ensure(1, 1);
"#,
        ),
        (
            "unsupported_div_op_rejected",
            r#"
@require(x div 2 <= 5)
@ensure(x div 2 <= 5)
div_op(x: int) -> int = x;
main() -> int = div_op(1);
"#,
        ),
        (
            "neq_require_rejected",
            r#"
@require(x != 1)
@ensure(x >= 0)
neq_req(x: int) -> int = x;
main() -> int = neq_req(2);
"#,
        ),
        (
            "disj_eq_not_convex_rejected",
            r#"
@ensure(x == 1 || y == 2)
disj_eq(x: int, y: int) -> int = x + y;
main() -> int = disj_eq(1, 2);
"#,
        ),
        (
            "float_param_ensure_no_int_vars_rejected",
            r#"
@ensure(x + y <= 5.0)
float_ensure(x: f64, y: f64) -> f64 = x + y;
main() -> int = 0;
"#,
        ),
        (
            "nonlinear_not_and_disj_rejected",
            r#"
@ensure(!(x * y <= 5))
@ensure(!(1 <= x * y))
@ensure(!(true))
@ensure(x * y <= 5 || x < 0)
@ensure(x < 0 || 1 <= x * y)
@ensure((x * y <= 5).implies(x <= 2))
nl_mix(x: int, y: int) -> int = x + y;
main() -> int = nl_mix(1, 2);
"#,
        ),
    ];

    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let local_kw = if mode == SyntaxMode::Legacy {
            "local "
        } else {
            ""
        };
        for &(name, template) in cases {
            let src = template.replace("__LOCAL__", local_kw);
            let unit = compile_source_with_mode(name, &src, CompileConfig::default(), mode)?;
            assert!(
                unit.has_errors(),
                "negative control `{name}` ({mode:?}) unexpectedly compiled!"
            );
            let rendered = unit.render_diagnostics(DiagFormat::Plain);
            assert!(
                rendered.contains(E_OBLIGATION_UNPROVED)
                    || rendered.contains("E_OBLIGATION_REFUTED"),
                "negative control `{name}` ({mode:?}) missing obligation error: {rendered}"
            );
        }
    }
    Ok(())
}

#[test]
fn forged_farkas_and_omega_certificates_fail_closed() -> TestResult {
    // 1. Forged Farkas certificate (wrong weights -> not a contradiction).
    let problem = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, -1)], -1),
            LinearIneq::from_pairs(&[(1, -1)], -1),
            LinearIneq::from_pairs(&[(0, 2), (1, 3)], 4),
        ],
        goal: None,
    };
    let forged = LinearWitness {
        problem: problem.clone(),
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::add_scaled(1.into(), 0, 1.into(), 1),
            ],
        },
    };
    assert!(matches!(
        verify_linear_certificate(&forged, true),
        Err(FarkasError::NotContradiction)
    ));

    // 2. Valid entailment certificate rejected when `require_infeasible == true`.
    let entail_prob = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(0, 1)], 2)],
        goal: Some(LinearIneq::from_pairs(&[(0, 1)], 2)),
    };
    let valid_entail = LinearWitness {
        problem: entail_prob,
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(1.into(), 0, 1.into(), 1),
            ],
        },
    };
    assert_eq!(
        verify_linear_certificate(&valid_entail, false)?,
        FarkasConclusion::EntailsGoal
    );
    assert!(matches!(
        verify_linear_certificate(&valid_entail, true),
        Err(FarkasError::NotContradiction)
    ));

    // 3. Forged / non-Domain ProofTerm rejected by `verify_omega_certificate`.
    let laws = LawContext::new();
    let eval_prop = ProofExpr::eq(ProofExpr::int_lit(1), ProofExpr::int_lit(1));
    let non_domain_term = ProofTerm::Eval {
        domains: Vec::new(),
        max_points: 16,
    };
    assert!(
        verify_omega_certificate(&laws, &eval_prop, &non_domain_term).is_err(),
        "non-Domain Eval ProofTerm must be rejected by verify_omega_certificate"
    );
    let false_prop = ProofExpr::le(ProofExpr::int_lit(5), ProofExpr::int_lit(2));
    assert!(
        verify_omega_certificate(
            &laws,
            &false_prop,
            &ProofTerm::Domain {
                var_map: vec![],
                problem: Box::new(problem),
                cert: forged.cert,
            }
        )
        .is_err(),
        "forged Domain FarkasCert must be rejected by verify_omega_certificate"
    );

    // 4. Direct `extract_contradiction_problem` negative controls via public API.
    let mut ast = AstArena::new();
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let x = interner.intern("x");
    let int_ty = ast.alloc_type(Type::Name(vec![interner.intern("int")]), sp);
    let param = Param {
        name: x,
        ty: Some(int_ty),
        default: None,
        span: sp,
    };
    let false_e = ast.alloc_expr(Expr::Bool(false), sp);
    assert!(extract_contradiction_problem(&ast, &interner, &[param], &[], false_e, None).is_none());
    let empty_req = Annot {
        name: interner.intern("require"),
        args: vec![],
        has_parens: true,
        span: sp,
    };
    assert!(
        extract_contradiction_problem(&ast, &interner, &[param], &[empty_req], false_e, None)
            .is_none()
    );
    let vx = ast.alloc_expr(Expr::Name(x), sp);
    let prod = ast.alloc_expr(
        Expr::Binary {
            op: AstOp::Mul,
            lhs: vx,
            rhs: vx,
        },
        sp,
    );
    let one = ast.alloc_expr(Expr::Int(interner.intern("1")), sp);
    let nonlin = ast.alloc_expr(
        Expr::Binary {
            op: AstOp::Le,
            lhs: prod,
            rhs: one,
        },
        sp,
    );
    let nl_req = Annot {
        name: interner.intern("require"),
        args: vec![CallArg {
            label: None,
            value: Some(nonlin),
            span: sp,
        }],
        has_parens: true,
        span: sp,
    };
    assert!(
        extract_contradiction_problem(&ast, &interner, &[param], &[nl_req], false_e, None)
            .is_none()
    );
    Ok(())
}
