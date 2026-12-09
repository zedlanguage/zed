//! Cold replay and four-backend execution of the same annotated source file.
#![forbid(unsafe_code)]

use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};
use zed_driver::{
    CompileConfig, DiagFormat, OracleConfig, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};
use zed_verify::{
    BinOp, BinderDomain, DischargeConfig, DischargeRequest, ObligationBinder, OmegaWorkBudget,
    ProofExpr, RungId, WitnessKind, discharge_obligation, encode_proof_artifact_text,
};

type TestResult = Result<(), Box<dyn Error>>;

const SOURCE: &str = r#"
@require(x >= 1)
@require(y >= 1)
@ensure(2 * x + 3 * y >= 5)
@invariant(x + y + x >= 2 * x + y)
weighted(x: int, y: int) -> int = x + y;
main() -> int = weighted(17, 25);
"#;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cli(file: &Path, args: &[&str], mode: SyntaxMode) -> Result<Output, Box<dyn Error>> {
    let bin = std::env::var_os("ZEDC_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../build/cargo/debug/zedc")
        });
    let mut cmd = Command::new(bin);
    cmd.args(args).arg(file);
    if mode == SyntaxMode::DotAssign {
        cmd.arg("--dot-assign");
    }
    Ok(cmd.output()?)
}

fn check_mode(mode: SyntaxMode) -> TestResult {
    let mut symbols = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), SOURCE, &mut symbols, mode);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut symbols);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &symbols, &prelude);
    let typed = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut symbols,
        Some(SOURCE),
    );
    assert!(!typed.has_errors(), "{:?}", typed.diags);
    let unit = compile_source_with_mode("weighted.zed", SOURCE, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(unit.staged.typed.contracts.obligations.len(), 2);
    let parity =
        verify_differential_with_mode("r6_weighted", SOURCE, &OracleConfig::default(), mode)?;
    for value in [
        parity.kernel_canonical,
        parity.jit_pre_pe_canonical,
        parity.jit_post_pe_canonical,
        parity.aot_canonical,
    ] {
        assert_eq!(value, "int:42");
    }
    assert!(parity.aot_size_bytes < 1_000_000);
    eprintln!(
        "{mode:?} four backends int:42, stripped ELF {} bytes",
        parity.aot_size_bytes
    );

    let temp =
        std::env::temp_dir().join(format!("zed-r6-weighted-{}-{mode:?}", std::process::id()));
    fs::create_dir(&temp)?;
    let dir = Scratch(temp);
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
