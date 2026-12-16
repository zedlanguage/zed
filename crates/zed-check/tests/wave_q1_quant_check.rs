//! Wave Q1 semantic, type-checking, bidirectional lambda inference, narrowing,
//! `@cryptosafe` full-scan, and backward demand-cone effect-restriction tests
//! (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_diag::Severity;
use zed_intern::Interner;
use zed_span::FileId;

fn check_src(src: &str) -> (zed_syntax::ParseOutput, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (parsed, typed)
}

fn error_codes(typed: &zed_check::TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str())
        .collect()
}

fn all_codes(typed: &zed_check::TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn quantifiers_and_count_pred_all_forms_check_cleanly() {
    let src = r#"
test_quant(
    xs: [int],
    bs: [bool],
    m: Map(Utf8String, int),
    s: Set(int),
    b: Bytes,
    r: Range(int),
    t: Utf8String,
) -> (bool, bool, bool, bool, bool, bool, int, int) {
    local a0 = bs.any;
    local a1 = bs.all;
    local a2 = bs.none;
    local p1 = xs.any(v -> v > 0);
    local p2 = m.all((k, v) -> k.len > 0 && v >= 0);
    local p3 = s.none(v -> v < 0);
    local c1 = xs.count(v -> v > 0);
    local c2 = m.count((k, v) -> k.len == v);
    local _b1 = b.any(byte -> byte == 65);
    local _r1 = r.all(n -> n >= 0);
    local _t1 = t.none(ch -> ch == "x");
    (a0, a1, a2, p1, p2, p3, c1, c2)
}
"#;
    let (_, typed) = check_src(src);
    assert!(
        error_codes(&typed).is_empty(),
        "expected zero errors, got: {:?}",
        typed.diags.as_slice()
    );
}

#[test]
fn uniform_is_empty_and_non_empty_all_seven_carriers() {
    let src = r#"
test_emptiness(
    xs: [int],
    m: Map(Utf8String, int),
    s: Set(int),
    b: Bytes,
    r: Range(int),
    t: Utf8String,
    iv: IntervalSet,
) -> bool {
    local e1 = xs.isEmpty || xs.nonEmpty;
    local e2 = m.isEmpty || m.nonEmpty;
    local e3 = s.isEmpty || s.nonEmpty;
    local e4 = b.isEmpty || b.nonEmpty;
    local e5 = r.isEmpty || r.nonEmpty;
    local e6 = t.isEmpty || t.nonEmpty;
    local e7 = iv.isEmpty || iv.nonEmpty;
    e1 && e2 && e3 && e4 && e5 && e6 && e7
}
"#;
    let (_, typed) = check_src(src);
    assert!(
        error_codes(&typed).is_empty(),
        "expected zero errors, got: {:?}",
        typed.diags.as_slice()
    );
}

#[test]
fn array_bytes_membership_set_predicates_and_par_reduce() {
    let src = r#"
test_membership_and_reduce(
    xs: [int],
    b: Bytes,
    s1: Set(int),
    s2: Set(int),
    bs: [bool],
) -> (bool, bool, bool, bool, bool, bool, bool | #empty, bool | #empty) {
    local m1 = 42 in xs;
    local m2 = 99 not in xs;
    local m3 = xs.contains(42);
    local m4 = 65 in b;
    local m5 = 0 not in b;
    local m6 = b.contains(65);
    local sub = s1.isSubsetOf(s2);
    local dis = s1.isDisjoint(s2);
    local r1 = bs >< (&&&);
    local r2 = bs >< (|||);
    (m1 && m2, m3, m4 && m5, m6, sub, dis, r1, r2)
}
"#;
    let (_, typed) = check_src(src);
    assert!(
        error_codes(&typed).is_empty(),
        "expected zero errors, got: {:?}",
        typed.diags.as_slice()
    );
}

#[test]
fn count_pred_refines_return_interval_to_collection_len() {
    let src = r#"
test_count_bound(xs: [int; 4]) -> int[0..=4] {
    xs.count(v -> v > 0)
}
"#;
    let (_, typed) = check_src(src);
    assert!(
        error_codes(&typed).is_empty(),
        "expected refined int[0..=4] return type, got: {:?}",
        typed.diags.as_slice()
    );
}

#[test]
fn narrowing_any_non_empty_all_type_and_none_subtraction() {
    let src = r#"
test_narrow_non_empty(xs: [int]) -> int {
    if xs.any(v -> v > 0) {
        xs.first
    } else {
        0
    }
}

test_narrow_is_empty(xs: [int]) -> int {
    if xs.isEmpty {
        0
    } else {
        xs.last
    }
}

test_narrow_non_empty_prop(xs: [int]) -> int {
    if xs.nonEmpty {
        xs.first
    } else {
        0
    }
}

test_narrow_all_type(xs: [int | Utf8String]) -> [int] {
    if xs.all(v -> v is int) {
        xs
    } else {
        []
    }
}

test_narrow_none_subtract(xs: [int | #err]) -> [int] {
    if xs.none(v -> v is #err) {
        xs
    } else {
        []
    }
}
"#;
    let (_, typed) = check_src(src);
    assert!(
        error_codes(&typed).is_empty(),
        "expected narrowing to succeed with zero errors, got: {:?}",
        typed.diags.as_slice()
    );
}

#[test]
fn cryptosafe_secret_quantifier_marks_full_scan() {
    let src = r#"
@cryptosafe
check_secret(secret_arr: [int] with taint(#secret), target: int) -> (bool, bool) {
    a = secret_arr.any(v -> v == target);
    b = target in secret_arr;
    (a, b)
}
"#;
    let (_, typed) = check_src(src);
    assert!(
        !typed.effects.cryptosafe_full_scan_par_bools.is_empty(),
        "expected secret-dependent quantifiers/membership to be marked full_scan"
    );
    let codes = all_codes(&typed);
    assert!(
        codes.contains(&"N_CRYPTOSAFE_PAR_BOOL_FULL_SCAN"),
        "expected N_CRYPTOSAFE_PAR_BOOL_FULL_SCAN note, got: {codes:?}"
    );
}

#[test]
fn parallel_quantifier_rejects_external_write_unless_sequential() {
    let bad_src = r#"
@foreign(writesExternal: true)
writeLog: (int) -> int;

bad_quant(xs: [int]) -> bool {
    xs.any(v -> {
        _ = writeLog(v);
        v > 0
    })
}
"#;
    let (_, typed_bad) = check_src(bad_src);
    let errs = error_codes(&typed_bad);
    assert!(
        errs.contains(&"E_PAR_BOOL_WRITES_EXTERNAL"),
        "expected E_PAR_BOOL_WRITES_EXTERNAL, got: {errs:?}"
    );

    let ok_src = r#"
@foreign(writesExternal: true)
writeLog: (int) -> int;

ok_quant(xs: [int]) -> bool {
    @sequential xs.any(v -> {
        _ = writeLog(v);
        v > 0
    })
}
"#;
    let (_, typed_ok) = check_src(ok_src);
    let ok_errs = error_codes(&typed_ok);
    assert!(
        !ok_errs.contains(&"E_PAR_BOOL_WRITES_EXTERNAL"),
        "expected @sequential to allow external write in quantifier, got: {ok_errs:?}"
    );
}

#[test]
fn diagnostics_for_invalid_quantifier_usage() {
    let bad1 = r#"
bad_zero_arg(xs: [int]) -> bool {
    xs.any
}
"#;
    let (_, t1) = check_src(bad1);
    assert!(
        !error_codes(&t1).is_empty(),
        "non-bool 0-arg .any must error"
    );

    let bad2 = r#"
bad_pred_ret(xs: [int]) -> bool {
    xs.all(v -> v + 1)
}
"#;
    let (_, t2) = check_src(bad2);
    assert!(
        !error_codes(&t2).is_empty(),
        "non-bool predicate return must error"
    );

    let bad3 = r#"
bad_pred_not_fn(xs: [int]) -> bool {
    xs.none(42)
}
"#;
    let (_, t3) = check_src(bad3);
    assert!(
        !error_codes(&t3).is_empty(),
        "non-function predicate must error"
    );
}
