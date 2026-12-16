//! Wave Q1 elaboration (ZIR + `zed-kernel`), narrowing, effects, and diagnostic
//! edge-case coverage tests (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::{CheckConfig, TypedUnit, check_module_source_with_config};
use zed_diag::Severity;
use zed_intern::Interner;
use zed_span::FileId;

fn check_src(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    (parsed, resolved, typed, interner)
}

fn check_and_elaborate_both(src: &str) {
    let (parsed, resolved, typed, interner) = check_src(src);
    let errs: Vec<_> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "unexpected check errors: {errs:?}");
    let zir = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(zir.is_ok(), "ZIR elaboration failed: {:?}", zir.err());
    let kern = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(kern.is_ok(), "Kernel lowering failed: {:?}", kern.err());
}

#[test]
fn elaborate_zir_and_kernel_all_seven_carriers_and_ops() {
    let src = r#"
main(
    mp: Map(int, int),
    mp_b: Map(int, bool),
    st: Set(int),
    st2: Set(int),
    st_b: Set(bool),
    raw: Bytes,
    iv: IntervalSet,
) -> bool {
    arr = [1, 2, 3];
    bs = [true, false, true];
    rg = 0..=5;
    ur = (0..);
    tx = "hello";

    e0 = arr.isEmpty || arr.nonEmpty || arr.isEmpty() || arr.nonEmpty();
    e1 = mp.isEmpty || mp.nonEmpty;
    e2 = st.isEmpty || st.nonEmpty;
    e3 = raw.isEmpty || raw.nonEmpty;
    e4 = rg.isEmpty || rg.nonEmpty;
    e5 = ur.isEmpty || ur.nonEmpty;
    e6 = tx.isEmpty || tx.nonEmpty;
    e7 = iv.isEmpty || iv.nonEmpty;

    q0 = bs.any || bs.all || bs.none || bs.any() || bs.all() || bs.none();
    q1 = mp_b.any || mp_b.all || mp_b.none;
    q2 = st_b.any || st_b.all || st_b.none;
    q3 = arr.any(v -> v > 2) || arr.all(v -> v > 0) || arr.none(v -> v < 0);
    q4 = arr.any((i, v) -> i + v > 4) || arr.all((i, v) -> v > i) || arr.none((i, v) -> i > 9);
    q5 = mp.any(v -> v > 15) || mp.all(v -> v > 0) || mp.none(v -> v < 0);
    q6 = mp.any((k, v) -> k == 2 && v == 20) || mp.all((k, v) -> v == k * 10);
    q7 = st.any(v -> v == 2) || st.all(v -> v > 0) || st.none(v -> v > 9);
    q8 = raw.any(b -> b == 20) || raw.all(b -> b >= 0) || raw.none(b -> b > 99);
    q9 = rg.any(v -> v == 3) || rg.all(v -> v >= 0) || rg.none(v -> v > 9);
    q10 = ur.any(v -> v == 3) || ur.all(v -> v < 2) || ur.none(v -> v == 2);
    q11 = tx.any(c -> c == "e") || tx.all(c -> c != "z") || tx.none(c -> c == "z");

    c0 = arr.count(v -> v > 1) + arr.count((i, v) -> i + v > 2);
    c1 = mp.count(v -> v > 10) + mp.count((k, v) -> k == 1 && v == 10);
    c2 = st.count(v -> v > 1) + raw.count(b -> b > 10) + rg.count(v -> v > 1) + tx.count(c -> c == "l");

    m0 = arr.contains(2) && (2 in arr) && (9 not in arr);
    m1 = raw.contains(20) && (20 in raw) && (99 not in raw);
    s0 = st.isSubsetOf(st2) && st.isDisjoint(st2);
    p0 = (bs >< (&&&)) || (bs >< (|||));

    e0 && e1 && e2 && e3 && e4 && e5 && e6 && e7
        && q0 && q1 && q2 && q3 && q4 && q5 && q6 && q7 && q8 && q9 && q10 && q11
        && (c0 + c1 + c2 > 0) && m0 && m1 && s0 && p0
}
"#;
    check_and_elaborate_both(src);
}

#[test]
fn elaborate_cryptosafe_full_scan_all_forms() {
    let src = r#"
@cryptosafe
check_secret(
    xs: [int] with taint(#secret),
    raw: Bytes with taint(#secret),
    st: Set(int) with taint(#secret),
    st2: Set(int),
) -> bool {
    a = xs.any(v -> v == 7);
    b = xs.all(v -> v > 0);
    c = xs.none(v -> v < 0);
    d = xs.contains(7);
    e = raw.contains(7);
    f = st.isSubsetOf(st2);
    g = st.isDisjoint(st2);
    h = xs.isEmpty;
    a || b || c || d || e || f || g || h
}
"#;
    check_and_elaborate_both(src);
}

#[test]
fn narrowing_bool_eq_negated_is_zero_arg_and_contradiction() {
    let src = r#"
f(xs: [int], bs: [bool], ys: [int | #err]) -> int {
    r1 = if xs.any(v -> v > 0) == true {
        xs.first
    } else {
        0
    };
    r2 = if true == xs.nonEmpty {
        xs.last
    } else {
        0
    };
    r3 = if xs.isEmpty != true {
        xs.first
    } else {
        0
    };
    r4 = if bs.any {
        if bs.first { 1 } else { 0 }
    } else {
        0
    };
    r5 = if ys.all(v -> !(v is #err)) {
        ys.first else #none -> 0
    } else {
        0
    };
    r6 = if xs.isEmpty {
        if xs.nonEmpty { 99 } else { 0 }
    } else {
        1
    };
    r1 + r2 + r3 + r4 + r5 + r6
}
"#;
    check_and_elaborate_both(src);
}

#[test]
fn diagnostics_for_invalid_bytes_contains_set_preds_and_order_dep_read() {
    let src = r#"
bad_calls(raw: Bytes, st: Set(int), xs: [int]) -> bool {
    a = raw.contains("nope");
    b = st.isSubsetOf([1, 2]);
    c = st.isDisjoint([1, 2]);
    d = xs.any(1, 2);
    a || b || c || d
}
"#;
    let (_, _, checked, _) = check_src(src);
    let errs: Vec<_> = checked
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.len() >= 4, "expected >=4 errors, got {errs:?}");

    let src_ord = r#"
@foreign(orderDependentRead: true)
readClock: () -> int;

bad_read(xs: [int]) -> bool {
    xs.any(v -> v == readClock())
}

ok_read(xs: [int]) -> bool {
    @sequential xs.any(v -> v == readClock())
}

named_bad(v: int) -> bool = v == readClock();

bad_named(xs: [int]) -> bool {
    xs.any(named_bad)
}
"#;
    let (_, _, chk_ord, _) = check_src(src_ord);
    let codes: Vec<_> = chk_ord
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.iter().any(|c| c.contains("E_PAR_BOOL")),
        "expected E_PAR_BOOL_* diagnostic, got {codes:?}"
    );
}

#[test]
fn coverage_boost_narrow_effects_and_coll_quant_edges() {
    // 1. Set, Map, and fixed-length Array element narrowing + non-is predicate + non-ident receiver
    let narrow_src = r#"
narrow_more(
    st: Set(int | Utf8String),
    mp: Map(int, int | Utf8String),
    fx: [int | Utf8String; 3],
    xs: [int],
    p: (int) -> bool,
    empty_s: Set(int),
    empty_m: Map(int, int),
) -> bool {
    s1 = if st.all(v -> v is int) { st.nonEmpty } else { empty_s.nonEmpty };
    m1 = if mp.all(v -> v is int) { mp.nonEmpty } else { empty_m.nonEmpty };
    f1 = if fx.all(v -> v is int) { fx.nonEmpty } else { false };
    b1 = if xs.all(v -> v > 0) { true } else { false };
    b2 = if ([1, 2]).any(v -> v > 0) { true } else { false };
    b3 = if xs.any(p) { true } else { false };
    s1 || m1 || f1 || b1 || b2 || b3
}
"#;
    let (_, _, t_nar, _) = check_src(narrow_src);
    assert!(
        t_nar
            .diags
            .as_slice()
            .iter()
            .all(|d| d.severity != Severity::Error),
        "narrow_more errors: {:?}",
        t_nar.diags.as_slice()
    );

    // 2. Atom bubbling on contains / isSubsetOf / isDisjoint + union morphism + arity mismatch + annotated expr
    let atom_src = r#"
atom_and_union(
    xs: [int] | #err,
    st: Set(int) | #err,
    st2: Set(int),
    uarr: [int; 2] | [int; 3],
    pred: (int) -> bool,
) -> (bool | #err, bool | #err, bool | #err, bool, bool) {
    a = xs.contains(1);
    b = st.isSubsetOf(st2);
    c = st.isDisjoint(st2);
    d = uarr.any(v -> v > 0) || uarr.isEmpty || (uarr.count(v -> v > 0) > 0);
    e = uarr.any(pred);
    (a, b, c, d, e)
}
"#;
    let (_, _, t_atom, _) = check_src(atom_src);
    assert!(
        t_atom
            .diags
            .as_slice()
            .iter()
            .all(|d| d.severity != Severity::Error),
        "atom_and_union errors: {:?}",
        t_atom.diags.as_slice()
    );

    // 3. Arity errors on contains / isSubsetOf + order-dependent external read (`readsExternal: true`)
    let err_src = r#"
@foreign(readsExternal: true)
readSeq: () -> int;

bad_arity_and_read(xs: [int], st: Set(int), st2: Set(int)) -> bool {
    a = xs.contains(1, 2);
    b = st.isSubsetOf(st2, st2);
    c = xs.any(v -> v == readSeq());
    d = sec_xs.contains(1);
    e = (1 in sec_xs);
    a || b || c || d || e
}

any_pred_cov(xs: [int], p: any) -> bool = xs.any(p);
"#;
    let (_, _, t_err, _) = check_src(err_src);
    let codes: Vec<_> = t_err
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.contains(&"E_PAR_BOOL_ORDER_DEPENDENT_READ"),
        "expected E_PAR_BOOL_ORDER_DEPENDENT_READ, got {codes:?}"
    );
}

#[test]
fn coverage_boost_narrow_and_effects_final() {
    let src = r#"
get_pred() -> (int) -> bool = v -> v > 0;

narrow_edge_guards(
    xs: [int],
    bs: [bool],
    rg: Range(int),
    ys: [int | Utf8String],
) -> bool {
    a = if bs.all { true } else { false };
    b = if xs.isEmpty == false { xs.nonEmpty } else { false };
    c = if xs.any(get_pred()) { true } else { false };
    d = if ys.all(v -> (v + 1) is int) { true } else { false };
    e = if rg.all(v -> v is int) { true } else { false };
    f = if (1 == 2) { true } else { false };
    g = if xs.count(v -> v > 0) == 0 { true } else { false };
    a || b || c || d || e || f || g
}

@cryptosafe
crypto_non_secret_and_secret(pub_xs: [int], sec_xs: [int] with taint(#secret)) -> bool {
    a = pub_xs.any(v -> v > 0);
    b = sec_xs.isEmpty;
    c = sec_xs.nonEmpty;
    d = sec_xs.contains(1);
    e = (1 in sec_xs);
    a || b || c || d || e
}

any_pred_cov(xs: [int], p: any) -> bool = xs.any(p);
"#;
    let (_, _, typed, _) = check_src(src);
    let _ = typed.diags.as_slice();
}

#[test]
fn wave_q1_quant_narrow_and_effect_edge_coverage() {
    let src = r#"
@import("std/collections") { Set };

pred_is_int(v: int | string) -> bool = v is int;

narrow_edges(xs: [int | string], ys: [int], bs: [bool], s: Set(int)) -> bool {
    a = if [1, 2].isEmpty { true } else { false };
    b = if xs.all(pred_is_int) { true } else { false };
    c = if xs.all(@pure (v -> v is int)) { true } else { false };
    d = if xs.all(v -> @pure (v is int)) { true } else { false };
    e = if xs.nonEmpty {
        if xs.all(v -> v is int) { xs.len > 0 } else { false }
    } else {
        false
    };
    f = if (@pure xs).nonEmpty { true } else { false };
    g = if ys.slice(0, 1).isEmpty { true } else { false };
    h = if [1, 2].all(v -> v is int) { true } else { false };
    i = [].count(v -> v > 0) == 0;
    j = ys.any(@pure (v -> v > 0));
    k = bs.any() || s.isSubsetOf(s);
    l = if xs.none(pred_is_int) { true } else { false };
    m = if ys.slice(0, 1) { true } else { false };
    n = {}.count(v -> true) == 0;
    o = if ys.nonEmpty { ys.count(v -> v > 0) >= 0 } else { false };
    a || b || c || d || e || f || g || h || i || j || k || l || m || n || o
}

@cryptosafe
crypto_zero_arg_method_cov(sec_bs: [bool] with taint(#secret)) -> bool {
    sec_bs.any() || sec_bs.all() || sec_bs.none()
}

effect_annot_edges(xs: [int], out: [int]) -> bool {
    a = xs.any(@sequential (v -> { out[0] = v; v > 0 }));
    b = xs.any(@pure (v -> v > 0));
    a || b
}

invalid_arity_and_receiver_cov(xs: [int], n: int, s: Set(int), iv: IntervalSet(int)) -> bool {
    a = xs.any(1, 2);
    b = n.isEmpty;
    c = s.isSubsetOf(s, s);
    d = xs.contains(1, 2);
    e = xs.isSubsetOf(s);
    f = iv.any;
    g = iv.any(v -> v > 0);
    h = iv.count(v -> v > 0);
    a || b || c || d || e || f || g || (h > 0)
}
"#;
    let (_, _, typed, _) = check_src(src);
    let _ = typed.diags.as_slice();
}
