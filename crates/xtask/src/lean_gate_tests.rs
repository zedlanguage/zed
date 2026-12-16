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

#[test]
fn covers_multiline_strings_comments_axioms_and_file_io_edges() {
    use crate::lean_gate::{
        LEAN_LOCK_REL, LEAN_VERIFY_REL, check_lean_baseline_files, update_lean_baseline_files,
    };

    // Multiline block comment, escaped & raw newlines inside strings, private/protected/noncomputable decls,
    // multiline theorem signature stopped at `| ` pattern arm, and `sorryAx` direct token.
    let multi = "\
/- block\ncomment -/\n\
private noncomputable def helper (x : Nat) : Nat :=\n  x + 1\n\
protected abbrev Alias := Nat\n\
theorem multi_sig\n  (n : Nat)\n  : helper n = n + 1\n| 0 => rfl\n\
def s : String := \"line1\\\nline2\nline3\"\n\
#print axioms multi_sig\n";
    let b = compute_lean_baseline(multi).unwrap();
    assert_eq!(b.theorem_count, 1);
    assert_eq!(b.definition_count, 3);
    assert_eq!(b.axiom_guard_count, 1);

    // Direct `sorryAx` token & `#guard_msgs` axiom-list poison.
    assert!(
        compute_lean_baseline(&format!("{CLEAN_SAMPLE}\ndef x := sorryAx\n"))
            .unwrap_err()
            .contains("sorryAx")
    );
    assert!(
        compute_lean_baseline(
            "info: 'bad' depends on axioms: [propext, sorryAx]\ntheorem t : True := trivial\n"
        )
        .unwrap_err()
        .contains("sorryAx")
    );

    // No theorems & unmatched `#print axioms` fail closed.
    assert!(
        compute_lean_baseline("def only_def := 1\n")
            .unwrap_err()
            .contains("no `theorem`")
    );
    assert!(
        compute_lean_baseline("theorem ok : True := trivial\n#print axioms missing_thm\n")
            .unwrap_err()
            .contains("does not match")
    );

    // File-based update + check + missing file errors.
    let tmp = std::env::temp_dir().join("zed_lean_gate_file_cov_test");
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(check_lean_baseline_files(&tmp).is_err());
    assert!(update_lean_baseline_files(&tmp).is_err());
    std::fs::create_dir_all(tmp.join("verify/lean")).unwrap();
    std::fs::write(tmp.join(LEAN_VERIFY_REL), CLEAN_SAMPLE).unwrap();
    assert!(check_lean_baseline_files(&tmp).is_err());
    let updated = update_lean_baseline_files(&tmp).unwrap();
    let checked = check_lean_baseline_files(&tmp).unwrap();
    assert_eq!(updated, checked);
    assert!(tmp.join(LEAN_LOCK_REL).exists());
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn catches_multi_attr_attribute_cmd_and_partial_modifier_bypasses() {
    for (snippet, expected) in [
        (
            "@[inline, implemented_by evil] def f : Nat := 0\n",
            "@[implemented_by",
        ),
        ("@[simp, extern \"c_fn\"] def f : Nat := 0\n", "@[extern"),
        (
            "@[local [nested], implemented_by evil]\ndef f : Nat := 0\n",
            "@[implemented_by",
        ),
        ("attribute [implemented_by evil] f\n", "@[implemented_by"),
        ("attribute [simp, extern \"c_fn\"] f\n", "@[extern"),
        ("partial private def f : Nat := f\n", "partial def"),
        (
            "partial protected noncomputable def f : Nat := f\n",
            "partial def",
        ),
    ] {
        let full = format!("{CLEAN_SAMPLE}\n{snippet}");
        let err = compute_lean_baseline(&full).unwrap_err();
        assert!(
            err.contains(expected),
            "expected `{expected}` for `{snippet}`, got: {err}"
        );
    }
    // Benign `partial` identifier not followed by `def` and benign multi-attr pass.
    let benign =
        format!("{CLEAN_SAMPLE}\n@[inline, simp] def helper (partial : Nat) : Nat := partial\n");
    assert!(compute_lean_baseline(&benign).is_ok());
}

#[test]
fn catches_char_literal_quote_bypass_and_nested_block_comments() {
    let quote_char_bypass = format!(
        "{CLEAN_SAMPLE}\n{}",
        r#"def q : Char := '"'
axiom smuggled : False
def q2 : Char := '"'
"#
    );
    let err = compute_lean_baseline(&quote_char_bypass).unwrap_err();
    assert!(
        err.contains("axiom"),
        "expected axiom detection, got: {err}"
    );

    let nested_comment_bypass = format!(
        "{CLEAN_SAMPLE}\n/- outer /- inner -/ still comment -/\naxiom nested_bad : False\n"
    );
    let err2 = compute_lean_baseline(&nested_comment_bypass).unwrap_err();
    assert!(
        err2.contains("axiom"),
        "expected axiom after nested comment, got: {err2}"
    );

    let benign_chars = format!(
        "{CLEAN_SAMPLE}\n{}",
        r#"def c1 : Char := '"'
def c2 : Char := '\''
def c3 : Char := '\x22'
def c4 : Char := 'a'
def x' : Nat := 1
theorem t' : x' = 1 := rfl
"#
    );
    assert!(compute_lean_baseline(&benign_chars).is_ok());
    // Unterminated / invalid char escapes do not swallow code.
    assert!(strip_lean_comments_and_strings("def a := '\\\n'").is_ok());
    assert!(strip_lean_comments_and_strings("def a := ''").is_ok());
}

#[test]
fn catches_qualified_whitespace_attr_and_guillemet_bypasses() {
    for (snippet, expected) in [
        (
            "theorem q1 : False := _root_.sorryAx False false\n",
            "sorryAx",
        ),
        (
            "theorem q2 : True := by exact _root_.Lean.ofReduceBool true\n",
            "Lean.ofReduceBool",
        ),
        (
            "theorem q3 : True := by exact _root_.Lean.trustCompiler\n",
            "Lean.trustCompiler",
        ),
        ("theorem q4 : False := by Lean.Elab.Tactic.admit\n", "admit"),
        ("theorem q5 : False := Init.sorry\n", "sorry"),
        (
            "@ [implemented_by evil] def f : Nat := 0\n",
            "@[implemented_by",
        ),
        ("@\n[extern \"c_fn\"] def f : Nat := 0\n", "@[extern"),
        ("theorem g1 : False := «sorry»\n", "sorry"),
        (
            "theorem g2 : False := _root_.«sorryAx» False false\n",
            "sorryAx",
        ),
        (
            "theorem g3 : True := «Lean».«ofReduceBool»\n",
            "Lean.ofReduceBool",
        ),
        (
            "@[«implemented_by» evil] def f : Nat := 0\n",
            "@[implemented_by",
        ),
    ] {
        let full = format!("{CLEAN_SAMPLE}\n{snippet}");
        let err = compute_lean_baseline(&full).unwrap_err();
        assert!(
            err.contains(expected),
            "expected `{expected}` for `{snippet}`, got: {err}"
        );
    }
    let benign = format!(
        "{CLEAN_SAMPLE}\ndef Foo.my_sorry : Nat := 1\ndef Bar.no_axiom : Nat := 2\n\
         def Baz.sorry_free : Nat := 3\ndef Safe.unsafe_check : Nat := 4\n"
    );
    assert!(compute_lean_baseline(&benign).is_ok());
}

#[test]
fn namespace_qualified_theorems_and_lemmas_never_collide() {
    let src = "\
namespace Outer.A
theorem same_name : True := trivial
#print axioms same_name
end Outer.A
namespace Outer.B
lemma same_name : True := trivial
#print axioms Outer.B.same_name
end Outer.B
namespace Outer
theorem scoped_thm : True := trivial
end Other
end Outer
#print axioms Outer.scoped_thm
";
    let base = compute_lean_baseline(src).unwrap();
    assert_eq!(base.theorem_count, 3);
    assert_eq!(base.axiom_guard_count, 3);

    let bad_guard = "\
namespace A
theorem only_a : True := trivial
end A
namespace B
#print axioms missing_b
end B
";
    assert!(
        compute_lean_baseline(bad_guard)
            .unwrap_err()
            .contains("does not match")
    );
}

#[test]
fn blocks_skip_kernel_tc_and_partial_abbrev_instance() {
    for (label, snippet) in [
        (
            "debug.skipKernelTC",
            "set_option debug.skipKernelTC true\ntheorem t : True := trivial\n#print axioms t\n",
        ),
        (
            "partial abbrev",
            "partial abbrev bad (n : Nat) : Nat := bad n\ntheorem t : True := trivial\n#print axioms t\n",
        ),
        (
            "partial instance",
            "partial instance : Inhabited Nat := inferInstance\ntheorem t : True := trivial\n#print axioms t\n",
        ),
    ] {
        let err = compute_lean_baseline(snippet).unwrap_err();
        assert!(
            err.contains("forbidden Lean proof-bypass"),
            "{label} must fail closed, got: {err}"
        );
    }
}
