//! Contracts across the public CLI, serialized proof boundary and native backends.
#![forbid(unsafe_code)]

use serde_json::Value;
use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};
use zed_driver::{CompileConfig, OracleConfig, compile_source, verify_differential};

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const INC: &str =
    "@require(x >= 0)\n@ensure(x + 1 > 0)\ninc(x: int) -> int = x + 1;\nmain() -> int = inc(41);\n";

const CERTIFICATES: &str = include_str!("support/wire_witnesses.zed");

struct Fixture(PathBuf);
impl Fixture {
    fn new(label: &str) -> Result<Self> {
        let path =
            std::env::temp_dir().join(format!("zed-wire-contract-{label}-{}", std::process::id()));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }

    fn source(&self, src: &str) -> Result<()> {
        Ok(fs::write(self.0.join("main.zed"), src)?)
    }

    fn run(&self, args: &[&str], dot: bool) -> Result<Output> {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_zedc"));
        cmd.current_dir(&self.0).args(args);
        if dot {
            cmd.arg("--dot-assign");
        }
        Ok(cmd.arg("main.zed").output()?)
    }

    fn check(&self, args: &[&str], dot: bool, expected_error: Option<&str>) -> Result<()> {
        let out = self.run(args, dot)?;
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.success(),
            expected_error.is_none(),
            "{args:?}: {err}"
        );
        if let Some(code) = expected_error {
            assert!(err.contains(code), "{args:?}: {err}");
        }
        Ok(())
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn real_contracts_on_all_cli_entry_points() -> Result<()> {
    let f = Fixture::new("cli")?;
    for dot in [false, true] {
        f.source(INC)?;
        for args in [
            &["check"][..],
            &["build", "-o", "positive"],
            &["run"],
            &["proof", "update"],
            &["proof", "check"],
        ] {
            f.check(args, dot, None)?;
        }
        for (source, error) in [
            (
                "@cost(#unbounded) f(n: int) -> int = n; main() -> int = 0;",
                "E_COST_UNBOUNDED_CLAIM",
            ),
            (
                "@require(x >= 0) @ensure((x div 2) >= 0) f(x: int) -> int = x; main() -> int = 1;",
                "E_OBLIGATION_UNPROVED",
            ),
            (
                "@ensure(false)\nmain() -> int = 42;",
                "E_OBLIGATION_REFUTED",
            ),
            (
                "@ensure(false); main() -> int = 42;",
                "E_OBLIGATION_REFUTED",
            ),
            (
                "main() -> int { @require(x >= 0) f(x: int) -> int = x; f(-1) }",
                "E_TYPE_MISMATCH",
            ),
            (
                "@require(x >= 0) f(x: int = -1) -> int = x; main() -> int = f();",
                "E_TYPE_MISMATCH",
            ),
            (
                "@require(false)\nmain() -> int = 42;",
                "E_OBLIGATION_UNPROVED",
            ),
            (
                "@approx(absErr: 0)\nf(x: f64) -> f64 = x; main() -> int = 0;",
                "E_APPROX_ZERO_TOLERANCE",
            ),
            (
                "f(@erased secret: int) -> int = secret; main() -> int = f(1);",
                "E_ERASED_RUNTIME_READ",
            ),
        ] {
            f.source(source)?;
            for args in [
                &["check"][..],
                &["build", "-o", "negative"],
                &["run"],
                &["proof", "update"],
            ] {
                f.check(args, dot, Some(error))?;
            }
            assert!(!f.0.join("negative").exists());
        }
        f.source(&INC.replace("inc(41)", "inc(-1)"))?;
        f.check(&["check"], dot, Some("E_TYPE_MISMATCH"))?;
        f.source("f(@erased ghost: int, x: int) -> int = x; main() -> int = f(7, 42);")?;
        f.check(&["build", "-o", "clean-ghost"], dot, None)?;
    }
    assert!(
        compile_source(
            "bad",
            "@ensure(false)\nmain() -> int = 42;",
            CompileConfig::default()
        )?
        .has_errors()
    );
    Ok(())
}

#[test]
fn contracted_four_way_parity() -> Result<()> {
    let r = verify_differential("wire-contract-parity", INC, &OracleConfig::default())?;
    for value in [
        &r.kernel_canonical,
        &r.jit_pre_pe_canonical,
        &r.jit_post_pe_canonical,
        &r.aot_canonical,
    ] {
        assert_eq!(value, "int:42");
    }
    assert!(r.aot_size_bytes < 1_000_000);
    let fixture = Fixture::new("stripped")?;
    fixture.source(INC)?;
    fixture.check(&["build", "--strip", "-o", "contract.elf"], false, None)?;
    let elf = fs::read(fixture.0.join("contract.elf"))?;
    assert!(elf.len() < 1_000_000);
    let symbols = zed_codegen::ffi_call::extract_elf_symbol_records(&elf)?;
    for sym in symbols {
        assert!(
            !zed_codegen::COMPILER_SYMBOL_DENYLIST
                .iter()
                .any(|bad| sym.name.to_ascii_lowercase().contains(bad)),
            "{}",
            sym.name
        );
    }
    eprintln!(
        "compiler_symbols=0, live_objects=0, audited ELF {} bytes",
        elf.len()
    );
    eprintln!("four-way int:42, stripped ELF {} bytes", r.aot_size_bytes);
    Ok(())
}

fn reject(f: &Fixture, path: &Path, text: &str, expected: &str) -> Result<()> {
    fs::write(path, text)?;
    let out = f.run(&["proof", "check"], false)?;
    assert!(!out.status.success(), "accepted malformed proof");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr).trim_end(),
        format!("Error: {expected}")
    );
    Ok(())
}

#[test]
fn strict_schema_complete_subjects_and_independent_payload_replay() -> Result<()> {
    use zed_verify::{
        WitnessBlock, ZedProofArtifact, decode_proof_artifact_text, encode_proof_artifact_text,
    };
    let f = Fixture::new("proof")?;
    let source = format!("{INC}\n{}", CERTIFICATES);
    f.source(&source)?;
    f.check(&["proof", "update"], false, None)?;
    let path = f.0.join("zed.proof");
    let orig = fs::read_to_string(&path)?;
    let doc: Value = serde_json::from_str(&orig)?;
    let artifact = decode_proof_artifact_text(doc["bundle"].as_str().ok_or("missing bundle")?)?;
    for kind in [
        zed_verify::WitnessKind::ProofKernel,
        zed_verify::WitnessKind::CostCert,
        zed_verify::WitnessKind::TraceOrderCert,
        zed_verify::WitnessKind::FpTaylorCert,
    ] {
        assert!(
            artifact.witnesses.iter().any(|w| w.kind == kind),
            "{kind:?}"
        );
    }
    for (i, w) in artifact.witnesses.iter().enumerate() {
        let mut corrupted = artifact.clone();
        corrupted.witnesses[i].payload[0] ^= 1;
        let mut changed = doc.clone();
        changed["bundle"] = encode_proof_artifact_text(&corrupted).into();
        let digest = zed_verify::witness_block_digest(w.kind, &corrupted.witnesses[i].payload);
        let decode_first = w.kind == zed_verify::WitnessKind::FpTaylorCert;
        let expected = if decode_first {
            "bad certificate magic".to_owned()
        } else {
            format!(
                "witness block digest mismatch: expected {}, found {digest}",
                w.witness_digest
            )
        };
        reject(&f, &path, &changed.to_string(), &expected)?;
        // Recompute all attacker-controlled hashes. The sealed codec must still reject the data.
        let entries = artifact
            .subjects
            .iter()
            .map(|b| {
                let block = artifact
                    .witnesses
                    .iter()
                    .find(|a| a.witness_digest == b.witness_digest)
                    .unwrap();
                let new = if block == w {
                    WitnessBlock::new(w.kind, corrupted.witnesses[i].payload.clone())
                } else {
                    block.clone()
                };
                (b.subject_digest, b.cache_key.clone(), new)
            })
            .collect();
        let forged = ZedProofArtifact::build(artifact.kernel_version, entries)?;
        changed["bundle"] = encode_proof_artifact_text(&forged).into();
        let expected = if decode_first {
            "bad certificate magic".to_owned()
        } else {
            format!(
                "failed to decode {:?} witness {digest}: bad certificate magic",
                w.kind
            )
        };
        reject(&f, &path, &changed.to_string(), &expected)?;
    }
    for key in ["schema", "source_blake3", "zir_blake3", "bundle"] {
        let mut missing = doc.clone();
        missing.as_object_mut().unwrap().remove(key);
        let text = missing.to_string();
        reject(
            &f,
            &path,
            &text,
            &format!(
                "invalid proof artifact: missing field `{key}` at line 1 column {}",
                text.len()
            ),
        )?;
    }
    for (field, reason) in [
        ("schema", "unsupported proof schema"),
        ("source_blake3", "proof source digest mismatch"),
        ("zir_blake3", "proof ZIR digest mismatch"),
        (
            "bundle",
            "zed.proof text parse error on line 1: missing `zed.proof v1` header",
        ),
    ] {
        let mut changed = doc.clone();
        changed[field] = "invalid".into();
        reject(&f, &path, &changed.to_string(), reason)?;
    }
    let truncated = &orig[..orig.len() / 2];
    reject(
        &f,
        &path,
        truncated,
        &format!(
            "invalid proof artifact: EOF while parsing a string at line 1 column {}",
            truncated.len()
        ),
    )?;
    reject(
        &f,
        &path,
        &format!("{orig} /* {orig} */"),
        &format!(
            "invalid proof artifact: trailing characters at line 1 column {}",
            orig.len() + 2
        ),
    )?;
    let duplicate = format!(r#"{{"source_blake3":"bogus",{}"#, &orig[1..]);
    let col = duplicate.rfind(r#""source_blake3""#).unwrap() + r#""source_blake3""#.len();
    reject(
        &f,
        &path,
        &duplicate,
        &format!("invalid proof artifact: duplicate field `source_blake3` at line 1 column {col}"),
    )?;
    let mut extra = doc.clone();
    extra["comment"] = orig.clone().into();
    for source in [doc["source_blake3"].clone(), "bogus".into()] {
        extra["source_blake3"] = source;
        let text = extra.to_string();
        let col = text.find(r#""comment""#).unwrap() + r#""comment""#.len();
        reject(
            &f,
            &path,
            &text,
            &format!(
                "invalid proof artifact: unknown field `comment`, expected one of `schema`, `source_blake3`, `zir_blake3`, `bundle` at line 1 column {col}"
            ),
        )?;
    }
    fs::write(&path, orig)?;
    f.source(&format!("{source}\n"))?;
    reject(
        &f,
        &path,
        &fs::read_to_string(&path)?,
        "proof source digest mismatch",
    )
}

#[test]
fn preconditions_refine_calls_and_reject_unsupported_placements() -> Result<()> {
    let f = Fixture::new("require")?;
    for (predicate, good, bad) in [
        ("x > 2", 3, 2),
        ("x >= 2", 2, 1),
        ("x < 2", 1, 2),
        ("x <= 2", 2, 3),
        ("x == 2", 2, 1),
    ] {
        let prefix = format!("@require({predicate}) f(x: int) -> int = x; main() -> int = ");
        f.source(&format!("{prefix}f({good});"))?;
        f.check(&["check"], false, None)?;
        f.source(&format!("{prefix}f({bad});"))?;
        f.check(&["check"], false, Some("E_TYPE_MISMATCH"))?;
    }
    for src in [
        "@require(x > 1) @require(x < 1) f(x: int) -> int = x;",
        "@require(x != 1) f(x: int) -> int = x;",
        "@require(x > 0) f(x: f64) -> f64 = x;",
        "@require(0 < 1) f(x: int) -> int = x;",
        "@require(y > 1) f(x: int) -> int = x;",
        "@require(x > x) f(x: int) -> int = x;",
        "@require() f(x: int) -> int = x;",
        "@require(false);",
        "@approx(absErr: 1);",
        "@erased;",
        "@cost(O(1)) struct S { x: int }",
        "@require(true) struct S { x: int }",
        "f() -> int { @cost(#required); 0 }",
        "f() -> int = @require(false) 0;",
    ] {
        f.source(&format!("{src} main() -> int = 1;"))?;
        f.check(&["check"], false, Some("E_OBLIGATION_UNPROVED"))?;
    }
    f.source("@require(true) @ensure(true) main() -> int = 0;")?;
    f.check(&["check"], false, None)
}

#[test]
fn proof_rejects_validly_encoded_off_subject_evidence() -> Result<()> {
    use zed_verify::{
        ErrorBudget, WitnessBlock, WitnessKind, ZedProofArtifact, decode_fptaylor_cert,
        decode_proof_artifact_text, encode_fptaylor_cert, encode_proof_artifact_text,
    };
    let f = Fixture::new("bindings")?;
    f.source(&format!("{INC}{CERTIFICATES}"))?;
    f.check(&["proof", "update"], false, None)?;
    let path = f.0.join("zed.proof");
    let mut doc: Value = serde_json::from_slice(&fs::read(&path)?)?;
    let artifact = decode_proof_artifact_text(doc["bundle"].as_str().ok_or("missing bundle")?)?;
    let original: Vec<_> = artifact
        .subjects
        .iter()
        .map(|b| {
            let witness = artifact
                .witnesses
                .iter()
                .find(|w| w.witness_digest == b.witness_digest)
                .unwrap();
            (b.subject_digest, b.cache_key.clone(), witness.clone())
        })
        .collect();
    let mut check = |entries, reason| -> Result<()> {
        let changed = ZedProofArtifact::build(artifact.kernel_version, entries)?;
        doc["bundle"] = encode_proof_artifact_text(&changed).into();
        reject(&f, &path, &doc.to_string(), reason)
    };
    let mut changed = original.clone();
    changed.pop();
    check(changed, "proof subject count mismatch")?;
    let mut changed = original.clone();
    changed[0].1.interface_digests.push(zed_hash::Digest::ZERO);
    check(changed, "wrong proof subject")?;
    let mut changed = original.clone();
    let (_, _, witness) = changed
        .iter_mut()
        .find(|e| e.2.kind == WitnessKind::TraceOrderCert)
        .unwrap();
    *witness = WitnessBlock::new(WitnessKind::CostCert, witness.payload.clone());
    check(changed, "wrong certificate kind")?;
    let mut changed = original;
    let (_, _, witness) = changed
        .iter_mut()
        .find(|e| e.2.kind == WitnessKind::FpTaylorCert)
        .unwrap();
    let mut cert = decode_fptaylor_cert(&witness.payload)?;
    cert.budget = ErrorBudget::Rel(cert.total_abs_error.clone());
    *witness = WitnessBlock::new(WitnessKind::FpTaylorCert, encode_fptaylor_cert(&cert));
    check(changed, "numeric budget mismatch")
}

#[test]
fn proof_io_and_unrepresentable_contracts_report_errors() -> Result<()> {
    let f = Fixture::new("proof-io")?;
    f.source(INC)?;
    f.check(&["proof", "check"], false, Some("missing proof artifact"))?;
    f.check(&["proof", "inspect"], false, None)?;
    f.check(&["proof", "inspect", "--json"], false, None)?;
    f.check(
        &["proof", "update", "--proof-file", "."],
        false,
        Some("failed to write"),
    )?;
    f.check(&["proof", "update", "--json"], false, None)?;
    f.check(&["proof", "check", "--json"], false, None)?;
    let path = f.0.join("zed.proof");
    let cert = fs::read(&path)?;
    f.source("@associative sum(x: int, y: int) -> int = x + y; main() -> int = 1;")?;
    f.check(&["check"], false, None)?;
    f.check(&["proof", "update"], false, Some("no certificate lowering"))?;
    assert_eq!(fs::read(&path)?, cert);
    // Even fresh source and ZIR digests cannot authorize another program's proof.
    let info: Value =
        serde_json::from_slice(&f.run(&["proof", "inspect", "--json"], false)?.stdout)?;
    let mut forged: Value = serde_json::from_slice(&cert)?;
    for field in ["source_blake3", "zir_blake3"] {
        forged[field] = info[field].clone();
    }
    reject(
        &f,
        &path,
        &forged.to_string(),
        "no certificate lowering for sum::@associative",
    )?;
    f.source("@ensure(x*x == x*x) square(x: int) -> int = x*x; main() -> int = 1;")?;
    f.check(&["check"], false, None)?;
    f.check(
        &["proof", "update"],
        false,
        Some("non-linear goal cannot be certified"),
    )?;
    // Finite-domain enumeration has a kernel point budget.
    let params = (0..24)
        .map(|i| format!("b{i}: bool"))
        .collect::<Vec<_>>()
        .join(", ");
    f.source(&format!(
        "@ensure(true) f({params}) -> int = 1; main() -> int = 42;"
    ))?;
    f.check(&["check"], false, None)?;
    f.check(
        &["proof", "update"],
        false,
        Some("contract proof failed kernel discharge"),
    )?;
    assert_eq!(fs::read(&path)?, forged.to_string().into_bytes());
    f.source("@ensure(false) main() -> int = 0;")?;
    for mode in ["inspect", "check", "update"] {
        f.check(&["proof", mode], false, Some("E_OBLIGATION_REFUTED"))?;
    }
    Ok(())
}

#[test]
fn written_domains_target_requirements_and_member_laws() -> Result<()> {
    let f = Fixture::new("domains")?;
    for dot in [false, true] {
        for (domain, goal) in [
            ("int[-3..=10]", "x <= 10"),
            ("int[0..]", "x + 1 >= 1"),
            ("int[0..<10]", "x < 10"),
            ("int[1..=1]", "x == 1"),
        ] {
            f.source(&format!(
                "@ensure({goal}) f(x: {domain}) -> int = x; main() -> int = f(1);"
            ))?;
            for action in [&["check"][..], &["proof", "update"], &["proof", "check"]] {
                f.check(action, dot, None)?;
            }
        }
        f.source("@ensure(x < 10) f(x: int[0..=10]) -> int = x; main() -> int = f(10);")?;
        f.check(&["check"], dot, Some("E_OBLIGATION_UNPROVED"))?;
        f.source(
            "@require(@target(#gpu)) @ensure(x == x) f(x: int) -> int = x; main() -> int = f(1);",
        )?;
        for action in [&["check"][..], &["proof", "update"], &["proof", "check"]] {
            f.check(action, dot, None)?;
        }
        f.source("@ensure(x - x >= 0) f(x: f64) -> int = 0; main() -> int = 0;")?;
        f.check(&["check"], dot, Some("E_OBLIGATION_UNPROVED"))?;
        let members = "interface I { flag: bool, x: int, law refl() = x + 0 == x } struct S { x: int, law pos() = x >= 0 }";
        f.source(&format!("{members} main() -> int = S(x: 1).x;"))?;
        for action in [&["check"][..], &["proof", "update"], &["proof", "check"]] {
            f.check(action, dot, None)?;
        }
        f.source(&format!("{members} main() -> int = S(x: -1).x;"))?;
        f.check(&["check"], dot, Some("E_TYPE_MISMATCH"))?;
    }
    Ok(())
}

#[test]
fn early_return_inside_log_reports_call_location_escape() -> Result<()> {
    let f = Fixture::new("log-escape")?;
    for dot in [false, true] {
        f.source("main() -> int { @log if true { return 99; } else { 0; }; 42 }")?;
        f.check(&["check"], dot, Some("E_CALL_LOCATION_ESCAPE"))?;
    }
    Ok(())
}

#[test]
fn erased_arguments_follow_the_selected_callee_parameter() -> Result<()> {
    let f = Fixture::new("erased-arguments")?;
    for dot in [false, true] {
        f.source("f(@erased g: int, x: int) -> int = x; pass(@erased g: int) -> int = f(x: 42, g: g); main() -> int = pass(7);")?;
        f.check(&["check"], dot, None)?;
        f.source("f(@erased e: int, x: int) -> int = x; pass(@erased g: int) -> int = f(g, x: 42); main() -> int = pass(7);")?;
        f.check(&["check"], dot, None)?;
        f.source("f(x: int, @erased e: int) -> int = x; pass(@erased g: int) -> int = f(g, e: 42); main() -> int = pass(7);")?;
        f.check(&["check"], dot, Some("E_ERASED_RUNTIME_READ"))?;
    }
    Ok(())
}

#[test]
fn proof_uses_the_default_check_pin_policy() -> Result<()> {
    let f = Fixture::new("pin-policy")?;
    fs::write(f.0.join("zed.manifest"), "// package root\n")?;
    fs::write(f.0.join("helper.zed"), "value() -> int = 42;")?;
    f.source("import helper.{value}; main() -> int = value();")?;
    for dot in [false, true] {
        for action in [&["check"][..], &["proof", "update"], &["proof", "check"]] {
            f.check(action, dot, None)?;
        }
        f.check(&["check", "--verify-pins"], dot, Some("E_PIN_MISSING"))?;
    }
    Ok(())
}
