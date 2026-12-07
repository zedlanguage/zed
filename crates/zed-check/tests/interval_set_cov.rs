//! Direct unit-coverage suite for `zed-check::interval_set` and
//! `zed-check::interval_set_elab` (constructors, methods, `is` / `match`
//! lowering, diagnostics, and ZIR/kernel elaboration).

#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_intern::Interner;
use zed_span::FileId;

#[test]
fn interval_set_check_constructors_methods_and_elab_coverage() {
    let src = r#"
type AtomTag = #ok | #bad;

f(x: int, a: AtomTag) -> (bool, int, int, bool) = {
    local s0 = IntervalSet.empty();
    local s1 = IntervalSet();
    local s2 = IntervalSet.fromRange(0..=10);
    local s3 = s0.union(s1).union(s2);
    local is_ok = a is #ok;
    local m = match x {
        ((0..=5) | ((10..=15) | 20)) -> 1,
        ((90..=95) | (100..)) -> 2,
        _ -> 0,
    };
    local len = 0;
    (is_ok, s3.len() + len + m, s3.interval_count(), s3.is_empty())
};

main() -> (bool, int, int, bool) = f(12, #ok);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    assert!(typed.diags.is_empty(), "check: {:?}", typed.diags);

    let zir = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(zir.is_ok(), "zir: {zir:?}");
    let kern = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(kern.is_ok(), "kernel: {kern:?}");
}

#[test]
fn interval_set_check_error_diagnostics_and_bubble_paths() {
    let bad_from_range = r#"
main() -> IntervalSet = IntervalSet.fromRange(true);
"#;
    let mut interner = Interner::new();
    let (_, _, typed) = check_module_source(FileId(0), bad_from_range, &mut interner);
    assert!(
        !typed.diags.is_empty(),
        "expected diagnostic for IntervalSet.fromRange(true)"
    );

    let bad_arg_ctor = r#"
main() -> IntervalSet = IntervalSet(true);
"#;
    let (_, _, typed2) = check_module_source(FileId(0), bad_arg_ctor, &mut interner);
    assert!(
        !typed2.diags.is_empty(),
        "expected diagnostic for IntervalSet(true)"
    );

    let bad_method = r#"
main(s: IntervalSet) -> IntervalSet = s.union(true);
"#;
    let (_, _, typed3) = check_module_source(FileId(0), bad_method, &mut interner);
    assert!(
        !typed3.diags.is_empty(),
        "expected diagnostic for s.union(true)"
    );

    let bad_arities = r#"
f(s: IntervalSet) -> (IntervalSet, bool, IntervalSet) = (
    IntervalSet.fromRange(1, 2, 3),
    s.contains(1, 2),
    s.union(1, 2),
);
"#;
    let (_, _, typed_ar) = check_module_source(FileId(0), bad_arities, &mut interner);
    assert!(
        typed_ar.diags.len() >= 3,
        "expected 3 arity diags, got {:?}",
        typed_ar.diags
    );

    let bubble_src = r#"
f(x: int | #err, y: int | #bad) -> (bool | #err, #err, IntervalSet | #err) | #bad = {
    local s = IntervalSet(0..=5);
    local _ = (0..=5).union(y);
    local pure_err = #err in s;
    local from_err = IntervalSet.fromRange(#err);
    (x in s, pure_err, from_err)
};
main() -> (bool | #err, #err, IntervalSet | #err) | #bad = f(#err, 1);
"#;
    let (_, _, typed4) = check_module_source(FileId(0), bubble_src, &mut interner);
    assert!(typed4.diags.is_empty(), "bubble: {:?}", typed4.diags);

    let float_or_pat = r#"
f(x: f64 | int) -> int = match x {
    ((0.5..=1.5) | 2) -> 1,
    _ -> 0,
};
main() -> int = f(2);
"#;
    let (p5, r5, t5) = check_module_source(FileId(0), float_or_pat, &mut interner);
    assert!(p5.errors.is_empty() && r5.errors.is_empty() && !t5.diags.is_empty());

    let mixed_or_pat = r#"
f(x: int | #err) -> int = match x {
    (2 | #err) -> 1,
    _ -> 0,
};
main() -> int = f(2);
"#;
    let (p6, r6, t6) = check_module_source(FileId(0), mixed_or_pat, &mut interner);
    assert!(p6.errors.is_empty(), "p6: {:?}", p6.errors);
    assert!(r6.errors.is_empty(), "r6: {:?}", r6.errors);
    assert!(t6.diags.is_empty(), "t6: {:?}", t6.diags);
    let _ = lower_unit_to_zir(&p6.arena, &p6.top_decls, &r6, &t6, &interner);
}

#[test]
fn elab_coll_shift_and_int_is_coverage() {
    let src = r#"
is_lit(x: int) -> bool = x is 42;
match_is_lit(x: int) -> int = match x {
    (v is 99999999999999999999) -> v,
    (w is 42) -> w,
    _ -> 0,
};
do_shr(x: int) -> int = shr(x, 2);
map_pair(p: (int, int)) -> Map(int, int) = Map(p);
seq_ops(s: [int], b: bool) -> ([int], int, int) = {
    local c = s.concat(Seq(3));
    local r = c.rangeSummary(0, 2);
    local u = (if b { Seq(1, 2) } else { #err }).rangeSummary(0, 2) else #err -> 0;
    (c, r, u)
};
main() -> (bool, int, int, Map(int, int), ([int], int, int)) = (
    is_lit(42),
    match_is_lit(42),
    do_shr(16),
    map_pair((1, 2)),
    seq_ops(Seq(1, 2), true),
);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    assert!(typed.diags.is_empty(), "check: {:?}", typed.diags);
    let zir = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(zir.is_ok(), "zir: {zir:?}");
    let kern = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(kern.is_ok(), "kernel: {kern:?}");
}

#[test]
fn interval_set_ctor_method_and_or_pat_edges() {
    let src = r#"
f(x: int) -> (bool, bool, int, int) = {
    local s_arr = IntervalSet([0..=5, 10]);
    local s_var = IntervalSet(0..=5, 10);
    local s_two = IntervalSet.fromRange(1, 5);
    local s_int = s_arr.intersect(s_two);
    local s_dif = s_var.diff(s_int);
    local s_rng = (0..=5).diff(1..=2);
    local m = match x {
        ((0..<10) | 20) -> 1,
        _ -> 0,
    };
    (s_dif.contains(0), x not in s_rng, s_dif.count(), m)
};
main() -> (bool, bool, int, int) = f(5);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    assert!(typed.diags.is_empty(), "check: {:?}", typed.diags);
    assert!(
        lower_unit_to_zir(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner
        )
        .is_ok()
    );
    for bad in [
        "main() -> IntervalSet = IntervalSet.unknown();",
        "main() -> IntervalSet = IntervalSet.empty(1);",
        "main() -> bool = \"x\" in IntervalSet.empty();",
        "main() -> IntervalSet = IntervalSet.empty().bogus();",
        "main() -> IntervalSet = (0..).union(1..=5);",
    ] {
        let (_, _, t) = check_module_source(FileId(0), bad, &mut interner);
        assert!(!t.diags.is_empty(), "expected diag for: {bad}");
    }
}
