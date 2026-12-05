//! Comprehensive `R2-02` `exhaust` integration tests covering exhaustiveness,
//! concrete missing-case witnesses, verified closed repair menus, unreachable
//! arms & or-alternatives, `L2.7b` binder consistency & guarded overlap,
//! discriminated union narrowing, record/struct/range/is patterns, and ZIR +
//! `KernelOracle` differential execution.

use zed_check::diag::{
    E_DUPLICATE_FIELD, E_GUARDED_OR_PAT_OVERLAP, E_INVALID_RANGE, E_MATCH_GUARD_NOT_BOOL,
    E_NON_EXHAUSTIVE_MATCH, E_OR_PAT_BINDING_MISMATCH, E_UNKNOWN_FIELD, E_UNREACHABLE_MATCH_ARM,
};
use zed_check::{check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;

fn check(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_p, _r, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

fn codes(typed: &zed_check::TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn non_exhaustive_witnesses_and_verified_repairs_recheck_cleanly() {
    // 1. Finite atom union missing `#blue` and `#green` -> repair option 0 adds both missing arms,
    //    repair option 1 adds `_ -> 0`; BOTH re-check with zero errors!
    let src_atoms = r#"
type Color = #red | #green | #blue;
code(c: Color) -> int = match c {
    #red -> 1,
};
"#;
    let (_i, t) = check(src_atoms);
    assert_eq!(codes(&t), vec![E_NON_EXHAUSTIVE_MATCH]);
    let diag = &t.diags.as_slice()[0];
    assert!(
        diag.headline.contains("#blue"),
        "headline: {}",
        diag.headline
    );
    assert!(
        diag.headline.contains("#green"),
        "headline: {}",
        diag.headline
    );
    assert!(
        diag.repairs.len() >= 2,
        "expected missing-arms + wildcard repairs"
    );
    for repair in &diag.repairs {
        let patched = repair
            .apply(src_atoms, FileId(0))
            .expect("repair must apply cleanly");
        let (_i2, t2) = check(&patched);
        assert!(
            !t2.has_errors(),
            "patched source should typecheck cleanly:\n{patched}\ndiags: {:?}",
            t2.diags.as_slice()
        );
    }

    // 2. Integer range missing `5` (`int[0..=10]` covered by `0..=4` and `6..=10`).
    let src_int = r#"
bucket(n: int[0..=10]) -> int = match n {
    (0..=4) -> 1,
    (6..=10) -> 2
};
"#;
    let (_i, ti) = check(src_int);
    assert_eq!(codes(&ti), vec![E_NON_EXHAUSTIVE_MATCH]);
    let d_int = &ti.diags.as_slice()[0];
    assert!(
        d_int.headline.contains("`5`"),
        "headline: {}",
        d_int.headline
    );
    for repair in &d_int.repairs {
        let patched = repair
            .apply(src_int, FileId(0))
            .expect("range repair applies");
        let (_i2, t2) = check(&patched);
        assert!(!t2.has_errors(), "patched range failed:\n{patched}");
    }

    // 3. Record pattern `{ x: (0..=9) }` alone is non-exhaustive with witness outside `0..=9`.
    let src_rec = r#"
check_rec(r: { x: int }) -> int = match r {
    { x: (0..=9) } -> 1,
};
"#;
    let (_i, tr) = check(src_rec);
    assert_eq!(codes(&tr), vec![E_NON_EXHAUSTIVE_MATCH]);
    let d_rec = &tr.diags.as_slice()[0];
    assert!(
        d_rec.headline.contains("x:"),
        "headline: {}",
        d_rec.headline
    );
    let patched = d_rec
        .repairs
        .last()
        .unwrap()
        .apply(src_rec, FileId(0))
        .unwrap();
    let (_i2, t2) = check(&patched);
    assert!(
        !t2.has_errors(),
        "wildcard repair on record failed:\n{patched}"
    );

    // 4. Tuple `(bool, bool)` missing `(false, true)` and `(true, false)`.
    let src_tup = r#"
diag(p: (bool, bool)) -> int = match p {
    (true, true) -> 1,
    (false, false) -> 2,
};
"#;
    let (_i, tt) = check(src_tup);
    assert_eq!(codes(&tt), vec![E_NON_EXHAUSTIVE_MATCH]);
    assert!(
        tt.diags.as_slice()[0].headline.contains("(false, true)")
            || tt.diags.as_slice()[0].headline.contains("(true, false)"),
        "headline: {}",
        tt.diags.as_slice()[0].headline
    );

    // 5. String literal arms NEVER falsely exhaust `Utf8String`, and empty `match` on `never` is exhaustive.
    let src_str = r#"
yn(s: Utf8String) -> int = match s {
    "yes" -> 1,
    "no" -> 2,
};
"#;
    let (_i, ts) = check(src_str);
    assert_eq!(codes(&ts), vec![E_NON_EXHAUSTIVE_MATCH]);
    let src_never = "absurd(x: never) -> int = match x {};\n";
    let (_i, tn) = check(src_never);
    assert!(
        !tn.has_errors(),
        "match on never should be exhaustive: {:?}",
        tn.diags.as_slice()
    );
}

#[test]
fn unreachable_arms_covering_labels_and_delete_repairs() {
    // 1. Arm after wildcard `_` rejected with covering arm label and verified delete repair.
    let src = r#"
f(x: int) -> int = match x {
    0 -> 1,
    _ -> 2,
    5 -> 3,
};
"#;
    let (_i, t) = check(src);
    assert_eq!(codes(&t), vec![E_UNREACHABLE_MATCH_ARM]);
    let diag = &t.diags.as_slice()[0];
    assert!(
        diag.headline.contains("arm #2"),
        "headline: {}",
        diag.headline
    );
    assert!(!diag.repairs.is_empty());
    let patched = diag.repairs[0]
        .apply(src, FileId(0))
        .expect("delete arm repair applies");
    let (_i2, t2) = check(&patched);
    assert!(
        !t2.has_errors(),
        "after deleting unreachable arm:\n{patched}"
    );

    // 2. Covered by union of earlier arms (`true` + `false` cover `_`).
    let src_union = r#"
b(x: bool) -> int = match x {
    true -> 1,
    false -> 2,
    _ -> 3,
};
"#;
    let (_i, tu) = check(src_union);
    assert_eq!(codes(&tu), vec![E_UNREACHABLE_MATCH_ARM]);
    let h = &tu.diags.as_slice()[0].headline;
    assert!(
        h.contains("arm #1") && h.contains("arm #2"),
        "headline: {h}"
    );

    // 3. Duplicate string literal arm detected as unreachable.
    let src_dup_str = r#"
g(s: Utf8String) -> int = match s {
    "ok" -> 1,
    "ok" -> 2,
    _ -> 3,
};
"#;
    let (_i, tds) = check(src_dup_str);
    assert_eq!(codes(&tds), vec![E_UNREACHABLE_MATCH_ARM]);

    // 4. Conservative `where` guard: guarded earlier arm does NOT make following identical pattern unreachable,
    //    and non-bool guard emits `E_MATCH_GUARD_NOT_BOOL`.
    let src_guard_ok = r#"
safe_div(n: int) -> int = match n {
    x where x > 0 -> 100 / x,
    x -> 0,
};
"#;
    let (_i, tgo) = check(src_guard_ok);
    assert!(
        !tgo.has_errors(),
        "guard should narrow x > 0 and leave x reachable: {:?}",
        tgo.diags.as_slice()
    );

    let src_bad_guard = r#"
bad(n: int) -> int = match n {
    x where x + 1 -> x,
    _ -> 0,
};
"#;
    let (_i, tbg) = check(src_bad_guard);
    assert_eq!(codes(&tbg), vec![E_MATCH_GUARD_NOT_BOOL]);
}

#[test]
fn l2_7b_or_patterns_binders_reachability_and_guarded_overlap() {
    // 1. Binder mismatch across or-alternatives.
    let src_mismatch = r#"
f(v: #ok(int) | #err(Utf8String)) -> int = match v {
    (#ok(x) | #err(y)) -> 0,
};
"#;
    let (_i, tm) = check(src_mismatch);
    let cs = codes(&tm);
    assert!(cs.contains(&E_OR_PAT_BINDING_MISMATCH), "codes: {cs:?}");

    // 2. Consistent binder across `((n is int) | (n is f64))` gets union type `int | f64`.
    let src_union_bind = r#"
id_num(v: int | f64) -> int | f64 = match v {
    ((n is int) | (n is f64)) -> n,
};
"#;
    let (_i, tub) = check(src_union_bind);
    assert!(
        !tub.has_errors(),
        "or-pattern union binder failed: {:?}",
        tub.diags.as_slice()
    );

    // 3. Unreachable alternative inside top-level `(#a | #a)` and after earlier arm `#a -> 0, (#a | #b) -> 1`.
    let src_dup_alt = r#"
type AB = #a | #b;
f(x: AB) -> int = match x {
    (#a | #a) -> 1,
    #b -> 2,
};
"#;
    let (_i, tda) = check(src_dup_alt);
    assert_eq!(codes(&tda), vec![E_UNREACHABLE_MATCH_ARM]);

    let src_earlier = r#"
type AB = #a | #b;
f(x: AB) -> int = match x {
    #a -> 0,
    (#a | #b) -> 1,
};
"#;
    let (_i, te) = check(src_earlier);
    assert_eq!(codes(&te), vec![E_UNREACHABLE_MATCH_ARM]);

    // 4. Maranget nested per-alternative reachability: `(#a, #a) -> 1, ((#a | #b), #a) -> 2, _ -> 3`.
    let src_maranget = r#"
type AB = #a | #b;
f(p: (AB, AB)) -> int = match p {
    (#a, #a) -> 1,
    ((#a | #b), #a) -> 2,
    _ -> 3,
};
"#;
    let (_i, tmar) = check(src_maranget);
    assert_eq!(codes(&tmar), vec![E_UNREACHABLE_MATCH_ARM]);

    // 5. Guarded or-pattern with binders and overlapping alternatives -> rejected with witness + split repair!
    let src_overlap = r#"
pick(p: (int, int)) -> int = match p {
    ((x, _) | (_, x)) where x > 0 -> x,
    _ -> 0,
};
"#;
    let (_i, tov) = check(src_overlap);
    assert!(
        codes(&tov).contains(&E_GUARDED_OR_PAT_OVERLAP),
        "expected E_GUARDED_OR_PAT_OVERLAP, got: {:?}",
        tov.diags.as_slice()
    );
    let ov_diag = tov
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_GUARDED_OR_PAT_OVERLAP)
        .unwrap();
    assert!(
        ov_diag.headline.contains("(0, 0)"),
        "headline: {}",
        ov_diag.headline
    );
    assert!(!ov_diag.repairs.is_empty(), "expected split-arms repair");
    let patched = ov_diag.repairs[0]
        .apply(src_overlap, FileId(0))
        .expect("split repair applies");
    let (_i2, t2) = check(&patched);
    assert!(
        !t2.has_errors(),
        "split guarded arms must recheck cleanly:\n{patched}\ndiags: {:?}",
        t2.diags.as_slice()
    );

    // 6. Guarded or-pattern WITHOUT binders MAY overlap (`((#a | #b), x) where x > 0 -> x`).
    let src_no_binder_guard = r#"
type AB = #a | #b;
f(p: (AB, int)) -> int = match p {
    ((#a | #b), x) where x > 0 -> x,
    _ -> 0,
};
"#;
    let (_i, tnb) = check(src_no_binder_guard);
    assert!(
        !tnb.has_errors(),
        "binder-free or under guard is allowed: {:?}",
        tnb.diags.as_slice()
    );
}

#[test]
fn discriminated_union_narrowing_struct_patterns_and_errors() {
    // 1. Discriminated record union, struct ctor pattern, and scrutinee var narrowing!
    let src_ok = r#"
struct Circle { tag: #circle, r: int }
struct Rect { tag: #rect, w: int, h: int }
type Shape = Circle | Rect;

area(s: Shape) -> int = match s {
    Circle(tag: #circle, r:) -> r * r,
    Rect(tag: #rect, w:, h:) -> w * h,
};

unwrap_or_zero(v: int | #none) -> int = match v {
    (n is int) -> n + v,
    #none -> 0,
};

pair_tag(p: (#num, int) | (#flag, bool)) -> int = match p {
    (#num, x) -> x + 1,
    (#flag, b) -> if b { 1 } else { 0 },
};
"#;
    let (_i, t) = check(src_ok);
    assert!(
        !t.has_errors(),
        "discriminated union narrowing failed: {:?}",
        t.diags.as_slice()
    );

    // 2. Struct pattern unknown field + duplicate field + inverted range pattern errors.
    let src_err = r#"
struct Point { x: int, y: int }
bad_field(p: Point) -> int = match p {
    Point(x:, z: a) -> x + a,
};
bad_dup(p: Point) -> int = match p {
    { x: a, x: b } -> a + b,
};
bad_range(n: int) -> int = match n {
    (10..=5) -> 1,
    _ -> 0,
};
"#;
    let (_i, te) = check(src_err);
    let cs = codes(&te);
    assert!(cs.contains(&E_UNKNOWN_FIELD), "codes: {cs:?}");
    assert!(cs.contains(&E_DUPLICATE_FIELD), "codes: {cs:?}");
    assert!(cs.contains(&E_INVALID_RANGE), "codes: {cs:?}");
}

#[test]
fn end_to_end_zir_and_kernel_differential_for_r2_patterns() {
    let src = r#"
struct Circle { tag: #circle, r: int }
struct Rect { tag: #rect, w: int, h: int }
type Shape = Circle | Rect;

area(s: Shape) -> int = match s {
    Circle(tag: #circle, r:) -> r * r,
    Rect(tag: #rect, w:, h:) -> w * h,
};

classify_range(n: int) -> int = match n {
    (0..=9) -> 1,
    (10..<20) -> 2,
    (20..) -> 3,
    _ -> -1,
};

or_bind(v: #a(int) | #b(int)) -> int = match v {
    (#a(x) | #b(x)) -> x + 10,
};

nested_or_tuple(p: (#x | #y, int)) -> int = match p {
    ((#x | #y), v) -> v * 2,
};

is_union(v: int | #none) -> int = match v {
    (n is int) -> {
        local f = (k: int) -> n + k;
        f(1)
    },
    (is #none) -> 0,
};

record_shorthand_capture(r: { a: int, b: int }) -> int = match r {
    { a:, b: y } -> {
        local g = (z: int) -> a + y + z;
        g(3)
    },
};

main() -> int = {
    local a1 = area(Circle(tag: #circle, r: 4));
    local a2 = area(Rect(tag: #rect, w: 3, h: 5));
    local r1 = classify_range(-5) + classify_range(5) + classify_range(15) + classify_range(25);
    local o1 = or_bind(#a(7)) + or_bind(#b(8));
    local t1 = nested_or_tuple((#y, 6));
    local i1 = is_union(9) + is_union(#none);
    local c1 = record_shorthand_capture({ a: 2, b: 4 });
    // a1=16, a2=15, r1=(-1+1+2+3=5), o1=(17+18=35), t1=12, i1=(10+0=10), c1=9 => 102
    a1 + a2 + r1 + o1 + t1 + i1 + c1
};
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors: {:?}", t.diags.as_slice());
    let mut i2 = Interner::new();
    let (_p, _r, _t, unit) = elaborate_module_source(FileId(0), src, &mut i2)
        .expect("R2 match patterns must typecheck, lower to ZIR, validate RC, and lower to kernel");
    let res = unit
        .kernel
        .eval_entry(&mut i2)
        .expect("kernel execution must succeed");
    assert_eq!(res, Some(Value::Int(Int::from(102))));
}
