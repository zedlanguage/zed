//! Unit tests and tamper self-tests (negative controls) for [`crate::lean_gate`].

#![forbid(unsafe_code)]

use crate::lean_gate::{
    compute_lean_baseline, format_baseline_lock, scan_forbidden_constructs,
    strip_lean_comments_and_strings, verify_lean_baseline,
};
use crate::lean_gate_sha256::sha256_hex;

const CLEAN_SAMPLE: &str = r#"
-- line comment mentioning sorry and admit and axiom
/- nested comment /- inner sorry -/ still comment native_decide -/
def safeAdd (x y : Nat) : Nat := x + y

theorem safe_add_comm (x y : Nat) : safeAdd x y = safeAdd y x := by
  exact Nat.add_comm x y

/--
info: 'safe_add_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms safe_add_comm
"#;

#[test]
fn sha256_matches_nist_vectors() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn clean_sample_passes_and_locks_deterministically() {
    let base = compute_lean_baseline(CLEAN_SAMPLE).unwrap();
    assert_eq!(base.theorem_count, 1);
    assert_eq!(base.axiom_guard_count, 1);
    let lock = format_baseline_lock(&base);
    assert_eq!(verify_lean_baseline(CLEAN_SAMPLE, &lock).unwrap(), base);
}

#[test]
fn tamper_negative_controls_all_caught_fail_closed() {
    let base = compute_lean_baseline(CLEAN_SAMPLE).unwrap();
    let lock = format_baseline_lock(&base);

    let bypass_injections = [
        ("sorry", "\ntheorem bad : True := by sorry\n"),
        ("admit", "\ntheorem bad : True := by admit\n"),
        ("axiom", "\naxiom cheat : False\n"),
        ("unsafe", "\nunsafe def bad : Nat := 0\n"),
        (
            "@[implemented_by",
            "\n@[implemented_by safeAdd]\ndef bad (x y : Nat) : Nat := 0\n",
        ),
        ("@[extern", "\n@[extern \"c_fn\"]\ndef bad : Nat := 0\n"),
        (
            "partial def",
            "\npartial def loop (n : Nat) : Nat := loop n\n",
        ),
        ("opaque", "\nopaque hidden : Nat\n"),
        (
            "native_decide",
            "\ntheorem bad : 1 = 1 := by native_decide\n",
        ),
        ("Lean.ofReduceBool", "\ndef r := Lean.ofReduceBool\n"),
        ("Lean.trustCompiler", "\ndef r := Lean.trustCompiler\n"),
        (
            "nested-comment-evasion",
            "\n/- outer /- inner -/ -/ sorry\n",
        ),
    ];

    for (label, snippet) in bypass_injections {
        let mutated = format!("{CLEAN_SAMPLE}{snippet}");
        let err = verify_lean_baseline(&mutated, &lock).unwrap_err();
        assert!(
            err.contains("forbidden"),
            "tamper `{label}` must be rejected as forbidden, got: {err}"
        );
    }

    // Weakened theorem signature must fail baseline lock verification.
    let weakened = CLEAN_SAMPLE.replace("safeAdd x y = safeAdd y x", "safeAdd x y = safeAdd x y");
    assert!(verify_lean_baseline(&weakened, &lock).is_err());

    // Deleted `#print axioms` guard must fail baseline lock verification.
    let no_guard = CLEAN_SAMPLE.replace("#print axioms safe_add_comm", "");
    assert!(verify_lean_baseline(&no_guard, &lock).is_err());

    // Unterminated block comment and string literal must fail closed.
    assert!(strip_lean_comments_and_strings("/- unterminated").is_err());
    assert!(strip_lean_comments_and_strings("def s := \"unterminated").is_err());

    // String literal containing `sorry` is stripped without false positive.
    let with_str = format!("{CLEAN_SAMPLE}\ndef msg : String := \"sorry \\\"admit\\\"\"\n");
    let stripped = strip_lean_comments_and_strings(&with_str).unwrap();
    assert!(scan_forbidden_constructs(&stripped).is_empty());
}
