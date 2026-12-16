//! Anti-Cheating Formal Verification Baseline Gate integration and tamper self-tests
//! against the live `verify/lean/ZedVerify.lean` and `verify/lean/baseline.lock`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

#[path = "../../xtask/src/lean_gate_lex.rs"]
mod lean_gate_lex;

#[path = "../../xtask/src/lean_gate_sha256.rs"]
mod lean_gate_sha256;

#[expect(dead_code, reason = "integration test includes shared xtask module")]
#[path = "../../xtask/src/lean_gate.rs"]
mod lean_gate;

use lean_gate::{
    LEAN_LOCK_REL, LEAN_VERIFY_REL, check_lean_baseline_files, compute_lean_baseline,
    verify_lean_baseline,
};

fn repo_root() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.parent()
        .and_then(|p| p.parent())
        .map(std::path::Path::to_path_buf)
        .unwrap_or(dir)
}

#[test]
fn live_zed_verify_lean_matches_committed_baseline_lock() -> Result<(), Box<dyn std::error::Error>>
{
    let root = repo_root();
    let baseline = check_lean_baseline_files(&root).map_err(std::io::Error::other)?;
    assert!(
        baseline.theorem_count >= 150,
        "expected >= 150 theorems, got {}",
        baseline.theorem_count
    );
    assert_eq!(
        baseline.axiom_guard_count, baseline.theorem_count,
        "every theorem/lemma in ZedVerify.lean must carry an explicit `#print axioms` guard"
    );
    Ok(())
}

#[test]
fn tamper_self_tests_reject_every_proof_bypass_on_live_zed_verify()
-> Result<(), Box<dyn std::error::Error>> {
    let root = repo_root();
    let src = fs::read_to_string(root.join(LEAN_VERIFY_REL))?;
    let lock = fs::read_to_string(root.join(LEAN_LOCK_REL))?;

    // Baseline passes unmodified.
    assert!(verify_lean_baseline(&src, &lock).is_ok());

    let bypasses = [
        ("sorry", "\ntheorem injected_sorry : True := by sorry\n"),
        ("admit", "\ntheorem injected_admit : True := by admit\n"),
        ("axiom", "\naxiom injected_axiom : False\n"),
        ("unsafe", "\nunsafe def injected_unsafe : Nat := 0\n"),
        (
            "@[implemented_by",
            "\n@[implemented_by Nat.add]\ndef injected_impl (a b : Nat) : Nat := a + b\n",
        ),
        (
            "partial def",
            "\npartial def injected_partial (n : Nat) : Nat := injected_partial n\n",
        ),
        ("opaque", "\nopaque injected_opaque : Nat\n"),
        (
            "native_decide",
            "\ntheorem injected_native : 1 = 1 := by native_decide\n",
        ),
        (
            "Lean.ofReduceBool",
            "\ndef injected_reduce := Lean.ofReduceBool\n",
        ),
        (
            "Lean.trustCompiler",
            "\ndef injected_trust := Lean.trustCompiler\n",
        ),
        (
            "nested-comment-evasion",
            "\n/- outer /- inner -/ -/ sorry\n",
        ),
    ];

    for (label, snippet) in bypasses {
        let mutated = format!("{src}{snippet}");
        let err = match verify_lean_baseline(&mutated, &lock) {
            Ok(_) => return Err(format!("tamper {label} unexpectedly passed").into()),
            Err(e) => e,
        };
        assert!(
            err.contains("forbidden"),
            "tamper `{label}` must be rejected as forbidden, got: {err}"
        );
        assert!(
            compute_lean_baseline(&mutated).is_err(),
            "compute_lean_baseline must also fail closed on `{label}`"
        );
    }

    // Weakened theorem signature must fail baseline lock verification.
    let weakened = src.replacen("theorem mop_mul3_lea", "theorem mop_mul3_lea_weak", 1);
    assert_ne!(weakened, src, "target theorem must exist in ZedVerify.lean");
    let err = match verify_lean_baseline(&weakened, &lock) {
        Ok(_) => return Err("weakened unexpectedly passed".into()),
        Err(e) => e,
    };
    assert!(
        err.contains("mismatch") || err.contains("does not match"),
        "weakened theorem signature must fail lock check, got: {err}"
    );

    // Deleted `#print axioms` guard must fail baseline lock verification.
    let no_guard = src.replacen("#print axioms mop_mul3_lea", "", 1);
    assert_ne!(no_guard, src);
    let err = match verify_lean_baseline(&no_guard, &lock) {
        Ok(_) => return Err("no_guard unexpectedly passed".into()),
        Err(e) => e,
    };
    assert!(
        err.contains("mismatch"),
        "deleted #print axioms guard must fail lock check, got: {err}"
    );

    // `#guard_msgs` approving `sorryAx` must fail closed.
    let fake_guard = format!("{src}\n/--\ninfo: 'foo' depends on axioms: [propext, sorryAx]\n-/\n");
    let err = match verify_lean_baseline(&fake_guard, &lock) {
        Ok(_) => return Err("fake_guard unexpectedly passed".into()),
        Err(e) => e,
    };
    assert!(
        err.contains("sorryAx"),
        "guard_msgs approving sorryAx must fail closed, got: {err}"
    );
    Ok(())
}
