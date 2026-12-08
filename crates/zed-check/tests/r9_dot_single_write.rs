//! Integration tests for `R9-04` path-sensitive single-mutation-per-iteration
//! loop enforcement (`E_DUPLICATE_NEXT_STATE_ASSIGN`,
//! `W_REDUNDANT_SELF_NEXT_ASSIGN`, `design/03-05b §3.1–§3.4, §5.5`).

#![forbid(unsafe_code)]

use zed_check::{CheckConfig, TypedUnit, check_module_source_with_config};
use zed_diag::{DiagDoc, E_DUPLICATE_NEXT_STATE_ASSIGN, Severity, W_REDUNDANT_SELF_NEXT_ASSIGN};
use zed_intern::Interner;
use zed_span::FileId;

fn check_dot(src: &str) -> TypedUnit {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    typed
}

fn check_legacy(src: &str) -> TypedUnit {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    typed
}

fn diags_with_code<'a>(typed: &'a TypedUnit, code: &str) -> Vec<&'a DiagDoc> {
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == code)
        .collect()
}

fn assert_clean_single_write(src: &str) {
    let typed = check_dot(src);
    let dups = diags_with_code(&typed, E_DUPLICATE_NEXT_STATE_ASSIGN);
    let selfs = diags_with_code(&typed, W_REDUNDANT_SELF_NEXT_ASSIGN);
    assert!(
        dups.is_empty() && selfs.is_empty(),
        "expected no single-write diagnostics for:\n{src}\ngot dups={dups:?}\nselfs={selfs:?}"
    );
}

fn assert_dup_count(src: &str, expected: usize) -> Vec<DiagDoc> {
    let typed = check_dot(src);
    let dups: Vec<DiagDoc> = diags_with_code(&typed, E_DUPLICATE_NEXT_STATE_ASSIGN)
        .into_iter()
        .cloned()
        .collect();
    assert_eq!(
        dups.len(),
        expected,
        "expected {expected} E_DUPLICATE_NEXT_STATE_ASSIGN for:\n{src}\ngot all diags={:?}",
        typed.diags.as_slice()
    );
    for d in &dups {
        assert_eq!(d.severity, Severity::Error);
        assert!(!d.labels.is_empty());
        assert!(d.labels[0].primary);
        assert!(!d.labels[0].message.is_empty());
        assert!(!d.notes.is_empty());
        assert!(!d.derivation.is_empty());
    }
    dups
}

fn assert_self_warn_count(src: &str, expected: usize) -> Vec<DiagDoc> {
    let typed = check_dot(src);
    let warns: Vec<DiagDoc> = diags_with_code(&typed, W_REDUNDANT_SELF_NEXT_ASSIGN)
        .into_iter()
        .cloned()
        .collect();
    assert_eq!(
        warns.len(),
        expected,
        "expected {expected} W_REDUNDANT_SELF_NEXT_ASSIGN for:\n{src}\ngot all diags={:?}",
        typed.diags.as_slice()
    );
    for w in &warns {
        assert_eq!(w.severity, Severity::Warning);
        assert!(!w.labels.is_empty());
        assert!(w.labels[0].primary);
        assert!(!w.notes.is_empty());
        assert!(!w.repairs.is_empty());
    }
    warns
}

/// Rows 1–5 of the §3.3 acceptance matrix: sequential writes, branch-then-after,
/// and mutually exclusive `if`/`match` arms, plus verified repair application.
#[test]
fn matrix_rows_01_to_05() {
    // Row 1: sequential duplicate + verified repairs (x_step & remove).
    let row1 =
        "f(n: int) -> int = loop i { initial x = 0; while i < n; x' = x + 1; x' = x + 2; x };";
    let d1 = assert_dup_count(row1, 1);
    assert!(d1[0].labels.len() >= 2);
    assert!(d1[0].notes[0].contains("sequential"));
    assert!(d1[0].repairs.len() >= 2);
    let fixed1 = d1[0].repairs[1].apply(row1, FileId(0)).ok();
    assert!(fixed1.is_some());
    if let Some(repaired) = fixed1 {
        assert_clean_single_write(&repaired);
    }

    // Row 2: one-armed if + trailing write -> BranchThenAfter + verified `else { ... }` repair.
    let row2 = "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; }; x' = 2; x };";
    let d2 = assert_dup_count(row2, 1);
    assert!(d2[0].labels.len() >= 2);
    assert!(d2[0].notes[0].contains("branch"));
    assert!(!d2[0].repairs.is_empty());
    let else_fix = d2[0].repairs[0].apply(row2, FileId(0)).ok();
    assert!(else_fix.is_some());
    if let Some(repaired) = else_fix {
        assert!(repaired.contains("else { x' = 2; };"), "got: {repaired}");
        assert_clean_single_write(&repaired);
    }

    // Row 3: two-armed if + trailing write -> BranchThenAfter.
    let row3 = "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; } else { x' = 2; }; x' = 3; x };";
    let d3 = assert_dup_count(row3, 1);
    assert!(d3[0].notes[0].contains("branch"));
    assert!(!d3[0].repairs.is_empty());

    // Row 4: two-armed if without trailing write -> Accept.
    assert_clean_single_write(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; } else { x' = 2; }; x };",
    );

    // Row 5: multi-arm match -> Accept.
    assert_clean_single_write(
        "f(n: int, k: int) -> int = loop i { initial x = 0; while i < n; match k { 0 -> { x' = 1; }, 1 -> { x' = 2; }, _ -> { x' = 3; } }; x };",
    );
}

/// Rows 6–11 of the §3.3 acceptance matrix: dead-branch exclusion, break/return
/// disjointness, pre-exit conflicts, expression-valued if, and RHS-nested writes.
#[test]
fn matrix_rows_06_to_11() {
    // Row 6: dead branch excluded via DeadBranchTable.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; if false { x' = 1; }; x' = 2; x };",
    );
    // Static-true one-armed `if` makes implicit `else` dead:
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; if true { x' = 1; break; }; x' = 2; x };",
    );
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; if true { x' = 1; }; x' = 2; x };",
        1,
    );
    // Two-armed `if true` excludes dead `else` branch:
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; if true { x' = 1; } else { x' = 2; x' = 3; }; x };",
    );
    // Two-armed `if false` excludes dead `then` branch:
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; if false { x' = 1; x' = 2; } else { x' = 3; }; x };",
    );

    // Row 7: break arm does not fall through to trailing write.
    assert_clean_single_write(
        "f(n: int, bad: bool) -> int = loop i { initial x = 0; while i < n; if bad { x' = 1; break; }; x' = 2; x };",
    );

    // Row 8: duplicate write BEFORE break is still caught.
    let d8 = assert_dup_count(
        "f(n: int, bad: bool) -> int = loop i { initial x = 0; while i < n; if bad { x' = 1; x' = 2; break; }; x' = 3; x };",
        1,
    );
    assert!(d8[0].notes[0].contains("sequential"));

    // Row 9: write before exiting conditional flows into breaking arm.
    let d9 = assert_dup_count(
        "f(n: int, bad: bool) -> int = loop i { initial x = 0; while i < n; x' = 1; if bad { x' = 2; break; } else { return 0; }; x };",
        1,
    );
    assert!(d9[0].notes[0].contains("sequential"));

    // Row 10: expression-valued `if` writing `x'` then trailing `x' = b;`.
    let d10 = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; v = if c { x' = 1; 1 } else { 0 }; x' = v + 2; x };",
        1,
    );
    assert!(d10[0].notes[0].contains("branch"));

    // Row 11: RHS nested block writes `x'` inside `x' = { x' = 1; 2 };`.
    let row11 = "f(n: int) -> int = loop i { initial x = 0; while i < n; x' = { x' = 1; 2 }; x };";
    let d11 = assert_dup_count(row11, 1);
    assert!(d11[0].labels.len() >= 2);
    assert!(d11[0].notes[0].contains("right-hand side"));
    assert!(!d11[0].repairs.is_empty());
    let fixed11 = d11[0].repairs[1].apply(row11, FileId(0)).ok();
    assert!(fixed11.is_some());
    if let Some(repaired) = fixed11 {
        assert_clean_single_write(&repaired);
    }
}

/// Rows 12–15 of the §3.3 acceptance matrix: inner loops (isolated vs multi-trip)
/// and keyed injective `for` waves (alone vs followed by whole-variable write).
#[test]
fn matrix_rows_12_to_15() {
    // Row 12: inner loop owns `y`, isolated from outer `x`.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { initial y = 0; while j < n; y' = y + 1; y }; x' = x + 1; x };",
    );

    // Row 13: multi-trip inner loop writes outer `x'` -> InnerLoopMultiTrip.
    let d13 = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { while j < n; x' = x + 1; }; x };",
        1,
    );
    assert!(d13[0].labels.len() >= 2);
    assert!(d13[0].notes[0].contains("multi-trip inner loop"));

    // Row 14: injective keyed `for` wave -> single wave WrittenOnce on `grid`.
    assert_clean_single_write(
        "f(n: int, init: [int]) -> [int] = loop i { initial grid = init; while i < n; for j in 0..<4 { grid[j]*.relax(); }; grid };",
    );

    // Row 15: injective keyed `for` wave followed by whole `grid' = reset;` -> Conflict.
    let d15 = assert_dup_count(
        "f(n: int, init: [int], reset: [int]) -> [int] = loop i { initial grid = init; while i < n; for j in 0..<4 { grid[j]*.relax(); }; grid' = reset; grid };",
        1,
    );
    assert!(d15[0].labels.len() >= 2);
}

/// Rows 16–20 of the §3.3 acceptance matrix: automatic carry-forward, disjoint
/// match-arm subsets, redundant self-assign warning & repair, shadowed local,
/// and self-assign + duplicate write combination.
#[test]
fn matrix_rows_16_to_20() {
    // Row 16: partial branch one-armed `if` carries forward automatically (0 warnings).
    assert_clean_single_write(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = x + 1; }; x };",
    );

    // Row 17: disjoint subsets across match arms.
    assert_clean_single_write(
        "f(n: int, k: #a | #b) { r = loop step { initial .err = 0; initial .p = 0; initial .idx = 0; while step < n; match k { #a -> { err' = 1; idx' = idx + 1; }, #b -> { p' = p + 1; idx' = idx + 1; } }; }; r.err + r.p + r.idx }",
    );

    // Row 18: `x' = x;` and `x' = (x);` emit W_REDUNDANT_SELF_NEXT_ASSIGN + verified repair.
    let row18 = "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; } else { x' = x; }; x };";
    let w18 = assert_self_warn_count(row18, 1);
    let repaired18 = w18[0].repairs[0].apply(row18, FileId(0)).ok();
    assert!(repaired18.is_some());
    if let Some(fixed) = repaired18 {
        assert!(!fixed.contains("x' = x;"), "got: {fixed}");
        assert_clean_single_write(&fixed);
    }

    let row18_paren = "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; } else { x' = (x); }; x };";
    let _ = assert_self_warn_count(row18_paren, 1);

    // Row 19: inner local `x` shadows loop `x` -> NOT redundant, zero warnings.
    assert_clean_single_write(
        "compute(v: int) -> int = v + 1;\nf(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x = compute(i); x' = x; }; x };",
    );

    // Row 20: `x' = x; x' = a;` -> BOTH duplicate error AND self-assign warning.
    let row20 = "f(n: int) -> int = loop i { initial x = 0; while i < n; x' = x; x' = 1; x };";
    let _ = assert_dup_count(row20, 1);
    let _ = assert_self_warn_count(row20, 1);
}

/// Multi-target duplicates, primed pushes, unkeyed mutating calls, shadowed
/// mutating calls, triple-write dedup, and annotated/uninterned bindings.
#[test]
fn multi_target_push_mut_call_and_dedup() {
    // Multi-target same-statement duplicate `x', x' = (1, 2);` + wildcard repair.
    let mt = "f(n: int) -> int = loop i { initial x = 0; while i < n; x', x' = (1, 2); x };";
    let dm = assert_dup_count(mt, 1);
    assert!(!dm[0].repairs.is_empty());
    let fixed_mt = dm[0].repairs[0].apply(mt, FileId(0)).ok();
    assert!(fixed_mt.is_some());
    if let Some(repaired) = fixed_mt {
        assert!(repaired.contains("x', _ = (1, 2);"), "got: {repaired}");
        assert_clean_single_write(&repaired);
    }

    // Whole primed push `x' <- e;` sequential & nested RHS.
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; x' <- 1; x' <- 2; x };",
        1,
    );
    let dp_nested = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; x' <- { x' <- 1; 2 }; x };",
        1,
    );
    assert!(dp_nested[0].notes[0].contains("right-hand side"));

    // Unkeyed mutating method call `x*.bump(1)` sequential, mixed with `x' =`, and nested RHS.
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = x*.bump(1); _ = x*.bump(2); x };",
        1,
    );
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = x*.bump(1); x' = 2; x };",
        1,
    );
    let d_mut_nested = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = x*.bump({ x' = 1; 2 }); x };",
        1,
    );
    assert!(d_mut_nested[0].notes[0].contains("right-hand side"));

    // Shadowed local `x*.bump(1)` does not collide with outer loop `x' = 2;`.
    assert_clean_single_write(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x = 10; _ = x*.bump(1); }; x' = 2; x };",
    );

    // Three sequential writes emit exactly ONE E_DUPLICATE_NEXT_STATE_ASSIGN (no spam).
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; x' = 1; x' = 2; x' = 3; x };",
        1,
    );

    // Uninterned primed base name + annotated binding Decl::Bind inside loop.
    let _ = assert_dup_count(
        "f() = loop { fresh_unseen' <- 1; fresh_unseen' <- 2; until true; };",
        1,
    );
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; @checked x' = 1; @checked x' = 2; x };",
        1,
    );

    // Multi-target initial & typed initial self-assign detection.
    let _ = assert_self_warn_count(
        "f(n: int) -> int = loop i { initial x, y = (0, 1); while i < n; x' = x; y' = y + 1; x + y };",
        1,
    );
    let _ = assert_self_warn_count(
        "f(n: int) -> int = loop i { initial x: int = 0; while i < n; x' = x; x };",
        1,
    );

    // Unrelated `if` between two sequential writes keeps Sequential cause.
    let d_seq = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; initial y = 0; while i < n; x' = 1; if c { y' = 1; } else { y' = 2; }; x' = 2; x + y };",
        1,
    );
    assert!(d_seq[0].notes[0].contains("sequential"));
}

/// Short-circuit `&&` / `||`, parallel `&&&` / `|||`, `else #atom -> h`,
/// match guards, and unreachable match arms.
#[test]
fn short_circuit_else_and_match_guards() {
    // Short-circuit `&&` and `||`: live RHS joins with short-circuit skip path.
    let d_and = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; _ = c && { x' = 1; true }; x' = 2; x };",
        1,
    );
    assert!(d_and[0].notes[0].contains("branch"));

    let _ = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; _ = c || { x' = 1; false }; x' = 2; x };",
        1,
    );

    // Dead short-circuit RHS excluded via ShortCircuitPruned.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = false && { x' = 1; true }; x' = 2; x };",
    );
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = true || { x' = 1; false }; x' = 2; x };",
    );

    // Parallel `&&&` evaluates both operands sequentially.
    let _ = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; _ = { x' = 1; c } &&& { x' = 2; c }; x };",
        1,
    );

    // `else #err -> h`: live handler vs breaking handler vs infallible base (dead handler).
    let fallible = "risky(c: bool) -> int | #err = if c then 1 else #err;\n";
    let _ = assert_dup_count(
        &format!(
            "{fallible}f(n: int, c: bool) -> int = loop i {{ initial x = 0; while i < n; _ = risky(c) else #err -> {{ x' = 1; 0 }}; x' = 2; x }};"
        ),
        1,
    );
    assert_clean_single_write(&format!(
        "{fallible}f(n: int, c: bool) -> int = loop i {{ initial x = 0; while i < n; _ = risky(c) else #err -> {{ x' = 1; break; }}; x' = 2; x }};"
    ));
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = 1 else #err -> { x' = 1; 0 }; x' = 2; x };",
    );
    // Pure failure atom base: normal path cannot fall through, handler breaks -> Accept.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = #err else #err -> { x' = 1; break; }; x' = 2; x };",
    );

    // Match guard writing `x'` collides with arm body AND with subsequent arms!
    let _ = assert_dup_count(
        "f(n: int, k: int, c: bool) -> int = loop i { initial x = 0; while i < n; match k { 0 where { x' = 1; c } -> { x' = 2; }, _ -> {} }; x };",
        1,
    );
    let _ = assert_dup_count(
        "f(n: int, k: int, c: bool) -> int = loop i { initial x = 0; while i < n; match k { 0 where { x' = 1; c } -> {}, _ -> { x' = 2; } }; x };",
        1,
    );
    // Statically false guard marks arm body MatchArmUnreachable -> skipped!
    assert_clean_single_write(
        "f(n: int, k: int) -> int = loop i { initial x = 0; while i < n; match k { 0 where false -> { x' = 1; x' = 2; }, _ -> { x' = 3; } }; x };",
    );
    // Unreachable arm after wildcard skipped!
    assert_clean_single_write(
        "f(n: int, k: int) -> int = loop i { initial x = 0; while i < n; match k { _ -> { x' = 1; }, 0 -> { x' = 2; x' = 3; } }; x };",
    );
    // Breaking match arm does not collide with trailing write.
    assert_clean_single_write(
        "f(n: int, k: int) -> int = loop i { initial x = 0; while i < n; match k { 0 -> { x' = 1; break; }, _ -> {} }; x' = 2; x };",
    );
}

/// Inner `loop` and `for` trip-count edge cases: zero-trip, single-trip (with
/// inner break), multi-trip (with prior outer write), shadowed inner `initial x`,
/// initial RHS writing outer `x'`, nested 2D keyed `for`, and keyed push waves.
#[test]
fn inner_loop_and_for_edge_cases() {
    // Inner `loop` shadowing `initial x` is isolated from outer `x`.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { initial x = 10; while j < n; x' = x + 1; x }; x' = x + 1; x };",
    );

    // Zero-trip inner `loop` (`while j < 0;` and `while false;`) -> Accept.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { while j < 0; x' = 1; }; x' = 2; x };",
    );
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { while false; x' = 1; }; x' = 2; x };",
    );

    // Single-trip inner `loop` (`while j < 1;`): alone OK, followed by outer write Reject!
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { while j < 1; x' = 1; }; x };",
    );
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { while j < 1; x' = 1; }; x' = 2; x };",
        1,
    );
    // `break;` inside single-trip inner loop breaks inner loop ONLY, so outer `x' = 2;` still collides!
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { while j < 1; x' = 1; break; }; x' = 2; x };",
        1,
    );

    // Prior outer write + multi-trip inner loop -> secondary label on both earlier write & inner loop.
    let d_pre = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; x' = 1; _ = loop j { while j < n; x' = 2; }; x };",
        1,
    );
    assert!(d_pre[0].labels.len() >= 3);

    // Inner loop `initial` RHS writing outer `x'` + trailing `x' = 2;` -> Reject!
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { initial y = { x' = 1; 0 }; while j < 2; y' = y + 1; y }; x' = 2; x };",
        1,
    );

    // Zero-trip inner `for` (`0..<0`, `[]`, `where false`) -> Accept.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in 0..<0 { x' = 1; }; x' = 2; x };",
    );
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in [] { x' = 1; }; x' = 2; x };",
    );
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in 0..<4 where false { x' = 1; }; x' = 2; x };",
    );

    // Single-trip inner `for` (`0..<1`, `[7]`, `0..<1 where c`): alone OK, + trailing Reject!
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in 0..<1 { x' = 1; }; x };",
    );
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in 0..<1 { x' = 1; }; x' = 2; x };",
        1,
    );
    let _ = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; for j in 0..<1 where c { x' = 1; }; x' = 2; x };",
        1,
    );
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in [7] { x' = 1; }; x' = 2; x };",
        1,
    );

    // Multi-trip inner `for` with unkeyed whole write -> InnerLoopMultiTrip.
    let d_for = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in 0..<4 { x' = x + 1; }; x };",
        1,
    );
    assert!(d_for[0].notes[0].contains("multi-trip inner loop"));

    // Nested 2D keyed `for` wave (both multi-trip and single-trip inner `for`) -> Accept; + reset -> Reject!
    assert_clean_single_write(
        "f(n: int, init: [[int]]) -> [[int]] = loop i { initial grid = init; while i < n; for j in 0..<4 { for k in 0..<4 { grid[j][k]*.relax(); }; }; grid };",
    );
    assert_clean_single_write(
        "f(n: int, init: [[int]]) -> [[int]] = loop i { initial grid = init; while i < n; for j in 0..<4 { for k in 0..<1 { grid[j][k]*.relax(); }; }; grid };",
    );
    let _ = assert_dup_count(
        "f(n: int, init: [[int]], reset: [[int]]) -> [[int]] = loop i { initial grid = init; while i < n; for j in 0..<4 { for k in 0..<4 { grid[j][k]*.relax(); }; }; grid' = reset; grid };",
        1,
    );

    // Keyed push wave inside `for` (`arr'[j] <- j;`) -> Accept alone, Reject with trailing `arr' = ...;`.
    assert_clean_single_write(
        "f(n: int, init: [int]) -> [int] = loop i { initial arr = init; while i < n; for j in 0..<4 { arr'[j] <- j; }; arr };",
    );
    let _ = assert_dup_count(
        "f(n: int, init: [int], reset: [int]) -> [int] = loop i { initial arr = init; while i < n; for j in 0..<4 { arr'[j] <- j; }; arr' = reset; arr };",
        1,
    );
}

/// Loop discovery inside methods, lambdas, nested local functions, top-level
/// bindings, struct defaults, and indexed definitions (respecting callable barriers).
#[test]
fn discovery_across_all_decl_and_callable_sites() {
    // Method body + nested function + lambda inside loop (callable barrier isolates inner loop!).
    let src = r#"
struct Counter { val: int = loop i { initial x = 0; while i < 2; x' = x + 1; x' = x + 2; x } }
Counter.run(n: int) -> int = loop i {
    initial x = 0;
    while i < n;
    helper(m: int) -> int = loop k { initial x = 0; while k < m; x' = 1; x' = 2; x };
    cb = (m: int) -> loop k { initial x = 0; while k < m; x' = 1; x' = 2; x };
    x' = helper(1) + cb(1);
    x
};
TOP = loop i { initial a = 0; while i < 2; a' = 1; a' = 2; a };
"#;
    // 4 independent loops each have 1 duplicate: struct default, helper, cb lambda, TOP!
    // Outer `Counter.run` loop has only ONE write `x' = ...` (inner helper/cb isolated!).
    let _ = assert_dup_count(src, 4);
}

/// Deep nesting test: 5,000-deep nested `if` chain built directly in `AstArena`
/// (bypassing recursive-descent parser stack limits) plus a parsed nested `if`
/// chain, proving strictly iterative `O(1)` call stack in `single_write`.
#[test]
fn deep_nesting_5000_if_chain_no_stack_overflow() {
    use zed_check::{check_unit_with_config, standard_prelude_with_collections};
    use zed_resolve::resolve_unit;
    use zed_span::{BytePos, Span};
    use zed_syntax::ast::{
        AstArena, BindTarget, Decl, Expr, InitTarget, Param, Stmt, SyntaxMode, Type,
    };

    let build_and_check = |depth: usize, trailing_dup: bool| -> TypedUnit {
        let mut interner = Interner::new();
        let f_sym = interner.intern("f");
        let c_sym = interner.intern("c");
        let x_sym = interner.intern("x");
        let xp_sym = interner.intern("x'");
        let bool_sym = interner.intern("bool");
        let int_sym = interner.intern("int");
        let zero_sym = interner.intern("0");
        let one_sym = interner.intern("1");
        let two_sym = interner.intern("2");
        let three_sym = interner.intern("3");

        let mut ast = AstArena::new();
        ast.set_syntax_mode(SyntaxMode::DotAssign);
        let sp = |i: u32| Span::new(FileId(0), BytePos(i * 2), BytePos(i * 2 + 1));

        let bool_ty = ast.alloc_type(Type::Name(vec![bool_sym]), sp(1));
        let int_ty = ast.alloc_type(Type::Name(vec![int_sym]), sp(2));

        let v1 = ast.alloc_expr(Expr::Int(one_sym), sp(3));
        let leaf_then_stmt = ast.alloc_stmt(
            Stmt::Bind {
                local: true,
                targets: vec![BindTarget::Name(xp_sym)],
                ty: None,
                value: v1,
            },
            sp(4),
        );
        let mut cur = ast.alloc_expr(
            Expr::Block {
                stmts: vec![leaf_then_stmt],
                tail: None,
            },
            sp(5),
        );
        for d in 0..depth {
            let base = 20 + (d as u32) * 5;
            let cond = ast.alloc_expr(Expr::Name(c_sym), sp(base));
            let v2 = ast.alloc_expr(Expr::Int(two_sym), sp(base + 1));
            let es = ast.alloc_stmt(
                Stmt::Bind {
                    local: true,
                    targets: vec![BindTarget::Name(xp_sym)],
                    ty: None,
                    value: v2,
                },
                sp(base + 2),
            );
            let else_blk = ast.alloc_expr(
                Expr::Block {
                    stmts: vec![es],
                    tail: None,
                },
                sp(base + 3),
            );
            cur = ast.alloc_expr(
                Expr::If {
                    cond,
                    then_branch: cur,
                    else_branch: Some(else_blk),
                },
                sp(base + 4),
            );
        }
        let init_val = ast.alloc_expr(Expr::Int(zero_sym), sp(6));
        let init_stmt = ast.alloc_stmt(
            Stmt::Initial {
                target: InitTarget::Names(vec![x_sym]),
                value: init_val,
                carry_forward: false,
            },
            sp(7),
        );
        let if_stmt = ast.alloc_stmt(Stmt::Expr(cur), sp(8));
        let mut loop_stmts = vec![init_stmt, if_stmt];
        if trailing_dup {
            let v3 = ast.alloc_expr(Expr::Int(three_sym), sp(9));
            loop_stmts.push(ast.alloc_stmt(
                Stmt::Bind {
                    local: true,
                    targets: vec![BindTarget::Name(xp_sym)],
                    ty: None,
                    value: v3,
                },
                sp(9),
            ));
        }
        let tail_x = ast.alloc_expr(Expr::Name(x_sym), sp(10));
        let loop_body = ast.alloc_expr(
            Expr::Block {
                stmts: loop_stmts,
                tail: Some(tail_x),
            },
            sp(11),
        );
        let loop_expr = ast.alloc_expr(
            Expr::Loop {
                step_var: None,
                body: loop_body,
            },
            sp(12),
        );
        let fn_decl = ast.alloc_decl(
            Decl::Function {
                local: false,
                name: f_sym,
                params: vec![Param {
                    positional: false,
                    name: c_sym,
                    ty: Some(bool_ty),
                    default: None,
                    span: sp(13),
                }],
                ret_ty: Some(int_ty),
                body: loop_expr,
                tests: Vec::new(),
            },
            sp(14),
        );
        let top_decls = vec![fn_decl];
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&ast, &top_decls, &interner, &prelude);
        check_unit_with_config(
            &ast,
            &top_decls,
            &resolved,
            &mut interner,
            None,
            CheckConfig::DOT_ASSIGN,
        )
    };

    let clean = build_and_check(5_000, false);
    assert!(diags_with_code(&clean, E_DUPLICATE_NEXT_STATE_ASSIGN).is_empty());

    let bad = build_and_check(5_000, true);
    let dups = diags_with_code(&bad, E_DUPLICATE_NEXT_STATE_ASSIGN);
    assert_eq!(dups.len(), 1);
    assert!(dups[0].notes[0].contains("branch"));
}

/// Legacy mode (`CheckConfig::UNIFORM_BLOCKS`) must emit neither
/// `E_DUPLICATE_NEXT_STATE_ASSIGN` nor `W_REDUNDANT_SELF_NEXT_ASSIGN`.
#[test]
fn legacy_mode_emits_neither_diagnostic() {
    let src = "f(n: int, c: bool) = loop i { initial x = 0; while i < n; x' = x; x' = x + 1; };";
    let typed = check_legacy(src);
    assert!(diags_with_code(&typed, E_DUPLICATE_NEXT_STATE_ASSIGN).is_empty());
    assert!(diags_with_code(&typed, W_REDUNDANT_SELF_NEXT_ASSIGN).is_empty());
}

/// Edge control-flow paths: unreachable code after `break`, `break` inside
/// conditions/scrutinees/guards/RHS/iters, `@cryptosafe` dead-branch unpruning,
/// union-with-atom bool conditions, `IndexedDef`/`Decl::Push`/`Decl::Expr` inside
/// loops, mutating field/annotated/call receivers, and non-adjacent `if` repair.
#[test]
fn edge_break_unreachable_indexed_and_control_paths() {
    // Unreachable statements/decls/exprs after `break;` are skipped cleanly.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; x' = 1; break; x' = 2; @checked x' = 3; x };",
    );

    // `break;` inside `if` cond, `match` scrutinee, `match` guard, `else` base, `&&` LHS,
    // bind/push/mut RHS, inner loop `initial`, and `for` iter.
    assert_clean_single_write(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { if { break; } { x' = 1; }; }; if c { match { break; } { _ -> { x' = 1; } }; }; if c { _ = { break; } else #err -> 0; }; if c { _ = { break; } && { x' = 1; true }; }; if c { x' = { break; }; }; if c { x' <- { break; }; }; if c { _ = x*.bump({ break; }); }; if c { _ = loop j { initial y = { break; }; while j < 2; y' = y + 1; y }; }; if c { for j in { break; } { x' = 1; }; }; x' = 2; x };",
    );

    // `break;` inside a `match` guard prevents running that arm's body.
    assert_clean_single_write(
        "f(n: int, k: int) -> int = loop i { initial x = 0; while i < n; match k { 0 where { break; } -> { x' = 1; x' = 2; }, _ -> { x' = 3; } }; x };",
    );

    // `else` with diverging `never` base (`return 0;`) cannot fall through normally.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = { return 0; } else #err -> { x' = 1; break; }; x' = 2; x };",
    );

    // Condition that always fails with an atom prunes both `then` and `else`.
    assert_clean_single_write(
        "fail_b() -> #err = #err;\nf(n: int) -> int = loop i { initial x = 0; while i < n; if fail_b() { x' = 1; } else { x' = 2; }; x' = 3; x };",
    );

    // Fallible `true | #err` condition statically prunes implicit `else` (`is_type_pure_bool_lit`).
    let _ = assert_dup_count(
        "t_or_e(c: bool) -> true | #err = if c then true else #err;\nf(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if t_or_e(c) { x' = 1; }; x' = 2; x };",
        1,
    );
    // Fallible `bool | #err` does NOT statically prune implicit `else`.
    let _ = assert_dup_count(
        "b_or_e(c: bool) -> bool | #err = if c then c else #err;\nf(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if b_or_e(c) { x' = 1; }; x' = 2; x };",
        1,
    );

    // `@cryptosafe` keeps secret-conditioned `if` arms live (disables static pruning).
    let _ = assert_dup_count(
        "@cryptosafe\nf(n: int, s: bool) -> int = loop i { initial x = 0; while i < n; if s { x' = 1; }; x' = 2; x };",
        1,
    );
    let _ = assert_dup_count(
        "@cryptosafe\nf(n: int) -> int = loop i { initial x = 0; while i < n; if true { x' = 1; }; x' = 2; x };",
        1,
    );
    let _ = assert_dup_count(
        "@cryptosafe\nf(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { while false; x' = 1; }; x };",
        1,
    );

    // `Stmt::IndexedDef`, `Decl::IndexedDef`, `Decl::Push`, `Decl::Expr` inside a loop.
    let _ = assert_dup_count(
        "noop() -> int = 0;\nf(n: int) -> int = loop i { initial x = 0; while i < n; a[k in 0..<2] = { x' = 1; k } with a[-1] = 0; @checked b[k in 0..<2] = k with b[-1] = 0; @checked x' <- 2; @checked noop(); x };",
        1,
    );

    // Non-self `x' = y;`, initial-free `u*.bump`, untracked param `p*.bump`,
    // field/annotated/call receivers on `*.`.
    let _ = assert_dup_count(
        "struct Box { v: int }\nmk() -> Box = { v: 0 };\nf(n: int, p: Box) -> int = loop i { initial x = 0; initial y = 1; initial b = p; while i < n; x' = y; _ = p*.bump(1); _ = b.v*.bump(1); _ = (@checked b)*.bump(2); _ = mk()*.bump(1); x };",
        1,
    );
    let _ = assert_dup_count(
        "f() = loop { _ = u*.bump(1); _ = u*.bump(2); until true; };",
        1,
    );

    // Non-adjacent one-armed `if` + intervening stmt + trailing write: still catches BranchThenAfter.
    let d_gap = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; if c { x' = 1; }; tmp = 42; x' = tmp; x };",
        1,
    );
    assert!(d_gap[0].notes[0].contains("branch"));
    assert_eq!(d_gap[0].repairs.len(), 1);
}

/// Nested trip-count edge cases (multi-break single-trip, shadowed single-trip,
/// nested multi-trip, multi-gen `for`, keyed pushes) and remaining discovery sites
/// (param defaults, lambda defaults, `test` tables, top-level indexed/push, frame boundary).
#[test]
fn edge_nested_trip_counts_and_discovery_forms() {
    // Multiple `break;` sites inside single-trip inner loop merge into `break_join`.
    let _ = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; _ = loop j { while j < 1; if c { x' = 1; break; } else { x' = 2; break; }; }; x' = 3; x };",
        1,
    );

    // Single-trip inner loop shadowing typed `initial x: int = 0;` is isolated.
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { initial x: int = 0; while j < 1; x' = 1; x }; x' = 2; x };",
    );

    // Single-trip `for` with keyed write + trailing reset -> Reject!
    let _ = assert_dup_count(
        "f(n: int, init: [int], reset: [int]) -> [int] = loop i { initial grid = init; while i < n; for j in 0..<1 { grid[j]*.relax(); }; grid' = reset; grid };",
        1,
    );

    // Prior whole write followed by multi-trip `for` keyed wave -> Reject!
    let _ = assert_dup_count(
        "f(n: int, init: [int], reset: [int]) -> [int] = loop i { initial grid = init; while i < n; grid' = reset; for j in 0..<4 { grid[j]*.relax(); }; grid };",
        1,
    );

    // Keyed pushes directly in outer loop (piecewise) -> Accept; keyed mut inside multi-trip `loop` -> Reject!
    assert_clean_single_write(
        "f(n: int, init: [int]) -> [int] = loop i { initial arr = init; while i < n; arr'[0] <- 1; arr'[1] <- 2; arr };",
    );
    let _ = assert_dup_count(
        "f(n: int, init: [int]) -> [int] = loop i { initial grid = init; while i < n; _ = loop j { while j < n; grid[j]*.relax(); }; grid };",
        1,
    );

    // Nested multi-trip inner loop inside multi-trip inner loop + already-conflicted outer var.
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; _ = loop j { while j < n; _ = loop k { while k < n; x' = 1; }; }; x };",
        1,
    );
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; x' = 1; x' = 2; _ = loop j { while j < n; x' = 3; }; x };",
        1,
    );

    // Multi-generator `for` & guarded array `for` static trip counts.
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in 0..<1, k in [7] { x' = 1; }; x' = 2; x };",
        1,
    );
    assert_clean_single_write(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in 0..<n, k in 0..<0 { x' = 1; }; x' = 2; x };",
    );
    let _ = assert_dup_count(
        "f(n: int) -> int = loop i { initial x = 0; while i < n; for j in 0..<n, k in [1, 2] { x' = 1; }; x };",
        1,
    );
    let _ = assert_dup_count(
        "f(n: int, c: bool) -> int = loop i { initial x = 0; while i < n; for j in [7] where c { x' = 1; }; x' = 2; x };",
        1,
    );

    // Discovery across param defaults, lambda defaults, `test` rows, top-level IndexedDef/Push,
    // inner `Indexed`/`FrameBoundary` initials.
    let disc = r#"
with_def(a: int = loop i { initial x = 0; while i < 2; x' = 1; x' = 2; x }) -> int = a
test {
    loop i { initial x = 0; while i < 2; x' = 1; x' = 2; x } -> 2
}
lam_holder() = (a: int = loop i { initial x = 0; while i < 2; x' = 1; x' = 2; x }) -> a;
fam[k in 0..<2] = loop i { initial x = 0; while i < 2; x' = 1; x' = 2; x } with fam[-1] = 0;
out[0] <- loop i { initial x = 0; while i < 2; x' = 1; x' = 2; x };
fb(n: int) {
    w = loop i {
        initial w::frames[-1].x = 0;
        while i < n;
        _ = loop j {
            initial w2::frames[-1].z = 0;
            initial arr[0] = 0;
            initial mat[m in 0..<2] = 0;
            while j < 2;
            z' = z + 1;
            arr'[0] <- 1;
            mat'[0] <- 1;
        };
        x' = x + 1;
        x' = x + 2;
    };
    w.x
}
"#;
    let _ = assert_dup_count(disc, 6);
}

#[test]
fn single_write_env_delta_break_match_guard_and_multi_var_branches() {
    // SingleTrip inner `for` with non-empty & empty break snapshots (`snapshot_delta_since`).
    let break_dup = "\
f(n: int, c: bool, d: bool) -> int = loop i {
    initial x = 0;
    initial y = 0;
    while i < n;
    for j in [7] {
        if c { x' = x + 1; y' = y + 1; break; };
        if d { break; };
    };
    x' = x + 2;
    x + y
};";
    let _ = assert_dup_count(break_dup, 1);

    // Multi-variable branches exercising multi-key rollback/join & both-arms-diverging `live.is_empty()`.
    let multi_branch = "\
f(n: int, c: bool, d: bool) -> int = loop i {
    initial x = 0;
    initial y = 0;
    initial z = 0;
    while i < n;
    if c {
        x' = x + 1;
        y' = y + 1;
    } else {
        y' = y + 2;
        z' = z + 3;
    };
    if d {
        return x;
    } else {
        return y;
    };
    x' = x + 9;
    x + y + z
};";
    assert_clean_single_write(multi_branch);

    // Match with guarded arms writing overlapping & disjoint loop vars (`join_delta_pair`),
    // plus a guard that always returns and a dead arm.
    let match_guards = "\
f(n: int, k: int, c: bool) -> int = loop i {
    initial x = 0;
    initial y = 0;
    initial z = 0;
    while i < n;
    _ = match k {
        1 where { x' = x + 1; y' = y + 1; c } -> { z' = z + 1; 1 },
        2 where { y' = y + 2; z' = z + 2; c } -> { x' = x + 2; 2 },
        3 where { return 0; true } -> 3,
        _ -> { x' = x + 3; y' = y + 3; 4 },
    };
    x + y + z
};";
    let _ = assert_dup_count(match_guards, 3);

    // Non-diverging arm + diverging arm with multi-key writes (single-live-arm fast path).
    let one_live = "\
f(n: int, c: bool) -> int = loop i {
    initial x = 0;
    initial y = 0;
    while i < n;
    if c {
        x' = x + 1;
        y' = y + 1;
        return x;
    } else {
        x' = x + 2;
        y' = y + 2;
    };
    x' = x + 3;
    x + y
};";
    let _ = assert_dup_count(one_live, 1);

    // Dead match arm + unreachable match/else/short-circuit after `return` inside scrutinee/base/lhs
    // (exercises `control.rs` `!self.cur.is_reachable()` early returns).
    let dead_and_unreach = "\
may_fail(k: int) -> int | #err = if k == 0 { #err } else { k };
f(n: int, k: int) -> int = loop i {
    initial x = 0;
    while i < n;
    _ = match 1 {
        2 -> { x' = x + 1; 2 },
        _ -> { x' = x + 2; 1 },
    };
    _ = {
        _ = match { return x; 0 } { 1 -> 1, _ -> 2 };
        0
    };
    _ = {
        _ = { return x; may_fail(k) } else #err -> 0;
        0
    };
    _ = {
        _ = ({ return x; true } && { x' = x + 9; true });
        0
    };
    x
};";
    assert_clean_single_write(dead_and_unreach);
}
