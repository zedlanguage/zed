//! Slice E2 adversarial soundness, security, and coverage closure tests.

#![forbid(unsafe_code)]

use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::intrinsics::{
    E_INTRINSIC_RESTRICTED, E_INTRINSIC_SIGNATURE_MISMATCH, E_TARGET_QUERY_REQUIRES_EQUIVALENT,
    IntrinsicCheckConfig, check_unit_intrinsics, decl_has_cryptosafe_annot,
    is_target_intrinsic_cond_expr, parse_target_has_intrinsic_call, unquote_string_lit,
};
use zed_check::member_res::MemberResTable;
use zed_check::r7_env::is_resolved_builtin_span;
use zed_check::{check_module_source, check_unit};
use zed_diag::Severity;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{Decl, Expr, ExprId};
use zed_syntax::parse_module;

fn run_check(src: &str) -> (zed_check::TypedUnit, Interner) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    (typed, interner)
}

fn error_msgs(typed: &zed_check::TypedUnit) -> Vec<String> {
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{}: {}", d.code, d.headline))
        .collect()
}

#[test]
fn soundness_foldr_and_reduce_reject_accumulator_return_mismatch() {
    let bad_foldr = r#"
main(xs: [int]) = xs.foldr(0, (elem: int, acc: int) -> "bad");
"#;
    let (t1, _) = run_check(bad_foldr);
    let errs1 = error_msgs(&t1);
    assert!(
        errs1
            .iter()
            .any(|e| e.contains("E_INVALID_OPERATOR") && e.contains("Utf8String")),
        "foldr must reject step fn returning str for int acc: {errs1:?}"
    );

    let bad_reduce2 = r#"
main(xs: [int]) = xs.reduce((acc: int, elem: int) -> "bad", 0);
"#;
    let (t2, _) = run_check(bad_reduce2);
    let errs2 = error_msgs(&t2);
    assert!(
        errs2
            .iter()
            .any(|e| e.contains("E_INVALID_OPERATOR") && e.contains("Utf8String")),
        "reduce(op, init) must reject step fn returning str for int acc: {errs2:?}"
    );

    let bad_reduce1 = r#"
main(xs: [int]) = xs.reduce((acc: int, elem: int) -> "bad");
"#;
    let (t3, _) = run_check(bad_reduce1);
    let errs3 = error_msgs(&t3);
    assert!(
        errs3
            .iter()
            .any(|e| e.contains("E_INVALID_OPERATOR") && e.contains("Utf8String")),
        "reduce(op) must reject step fn returning str for int acc: {errs3:?}"
    );
}

#[test]
fn soundness_wide_named_atom_fields_and_multi_tag_else() {
    let n = 32usize;
    let decl_fields: Vec<String> = (0..n).map(|i| format!("f{i}: int")).collect();
    let rev_args: Vec<String> = (0..n).rev().map(|i| format!("f{i}: {i}")).collect();
    let pat_fields: Vec<String> = (0..n).map(|i| format!("f{i}:")).collect();
    let src = format!(
        "type Big = #big({});\nmake() -> Big = #big({});\nread(x: Big) -> int = match x {{ #big({}) -> f0 + f31 }};\n",
        decl_fields.join(", "),
        rev_args.join(", "),
        pat_fields.join(", "),
    );
    let (typed, _) = run_check(&src);
    assert!(
        error_msgs(&typed).is_empty(),
        "unexpected errors: {:?}",
        error_msgs(&typed)
    );

    let tag_union: Vec<String> = (0..n).map(|i| format!("#e{i}(int)")).collect();
    let arms: Vec<String> = (0..n).map(|i| format!("#e{i}(v)")).collect();
    let else_src = format!(
        "may_fail(k: int) -> int | {} = if k == 0 {{ #e0(1) }} else {{ k }};\nhandle(k: int) -> int = may_fail(k) else ({}) -> v;\n",
        tag_union.join(" | "),
        arms.join(" | "),
    );
    let (typed_else, _) = run_check(&else_src);
    assert!(
        error_msgs(&typed_else).is_empty(),
        "unexpected multi-tag else errors: {:?}",
        error_msgs(&typed_else)
    );
}

#[test]
fn cov_coll_search_fields_methods_and_error_paths() {
    let src = r#"
ok_all(flag: bool, xs: [int], s: Set(int), m: Map(int, int)) = {
    a1 = [1].only;
    a2 = xs.only;
    a3 = [1, 2].min;
    a4 = xs.min;
    a5 = [1, 2].max;
    a6 = xs.max;
    a7 = [1, 2].minMax;
    a8 = xs.minMax;
    a9 = xs.toArray;
    a10 = [1, 2].toArray;
    a11 = s.only();
    a12 = s.min();
    a13 = s.max();
    a14 = s.minMax();
    a15 = m.toArray();
    a16 = (if flag { [1] } else { [2, 3] }).min;
    a17 = (if flag { [1] } else { [2] }).only;
    b1 = xs.find((x: int) -> x > 0);
    b2 = xs.findLast((x: int) -> x > 0);
    b3 = xs.findAny((x: int) -> x > 0);
    b4 = m.findKey((k: int, v: int) -> v > 0);
    b5 = m.findEntry((k: int, v: int) -> v > 0);
    b6 = xs.only((x: int) -> x > 0);
    b7 = xs.findMap((x: int) -> if x > 0 { x } else { #none });
    b8 = xs.minBy((x: int) -> x);
    b9 = [1, 2].maxBy((x: int) -> x);
    b10 = m.argMin((k: int, v: int) -> v);
    b11 = [1, 2].argMax((x: int) -> x);
    b12 = xs.topK(3);
    b13 = xs.bottomK(3, (x: int) -> x);
    b14 = xs.fold(0, (acc: int, x: int) -> acc + x);
    b15 = xs.foldr(0, (x: int, acc: int) -> acc + x);
    b16 = xs.reduce((acc: int, x: int) -> acc + x, 0);
    b17 = [1, 2].reduce((acc: int, x: int) -> acc + x);
    b18 = xs.reduce((acc: int, x: int) -> acc + x);
    b19 = (0..=5).toArray;
    (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
     b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19)
};
"#;
    let (typed, _) = run_check(src);
    assert!(
        error_msgs(&typed).is_empty(),
        "ok_all errors: {:?}",
        error_msgs(&typed)
    );

    let err_src = r#"
bad_all(xs: [int]) = {
    e1 = xs.find();
    e2 = xs.find((x: int) -> x + 1);
    e3 = xs.findMap();
    e4 = xs.minBy();
    e5 = xs.topK();
    e6 = xs.topK(1, (x: int) -> x, 3);
    e7 = xs.foldr(0);
    e8 = xs.foldr(0, 42);
    e9 = xs.foldr("s", (x: int, acc: int) -> acc + x);
    e10 = xs.foldr(0, (x: Utf8String, acc: int) -> acc);
    e11 = xs.reduce();
    e12 = xs.reduce(42, 0);
    e13 = xs.reduce((acc: int, x: int) -> acc + x, "s");
    e14 = xs.reduce((acc: int, x: Utf8String) -> acc, 0);
    e15 = xs.reduce(42);
    e16 = xs.reduce((acc: Utf8String, x: Utf8String) -> acc);
    (e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16)
};
"#;
    let (typed_err, _) = run_check(err_src);
    assert!(error_msgs(&typed_err).len() >= 10);
}

#[test]
fn cov_intrinsics_security_and_query_walk() {
    assert_eq!(unquote_string_lit("\"bit.popcount\""), Some("bit.popcount"));
    assert_eq!(unquote_string_lit("\"a\\nb\""), None);
    assert_eq!(unquote_string_lit("bare"), None);

    let src = r#"
@intrinsic("bit.popcount")
pop_ok(x: int) -> int = x;

@intrinsic("bit.popcount")
pop_bad_sig(x: Utf8String) -> int = 0;

@intrinsic("no.such.intrinsic")
pop_unknown(x: int) -> int = x;

@intrinsic("bit.popcount", "extra")
pop_bad_arity(x: int) -> int = x;

@intrinsic(123)
pop_bad_arg(x: int) -> int = x;

@intrinsic("bit.popcount")
not_a_fn = 42;

@cryptosafe
cs_fn(x: int) -> int = x;

outside_query() -> bool = target::has_intrinsic("bit.popcount");
outside_bad_arg() -> bool = target::has_intrinsic(123);
outside_set() = target::intrinsics;

inside_equiv(x: int) -> int =
    @equivalent(inputs: gen, cases: [])
    if target::has_intrinsic("bit.popcount") && !false || true {
        x
    } else {
        x
    };

inside_equiv_match(x: int) -> int =
    @equivalent(inputs: gen, cases: [])
    match x {
        v where target::has_intrinsic("bit.popcount") -> v,
        _ -> x,
    };
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    // Exercises check_unit_intrinsics_into_env with trusted intrinsics enabled
    let mut live_env = zed_check::env::TypeEnv::new(&resolved, &mut interner);
    let live_inputs = zed_check::infer::CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    zed_check::check_unit_intrinsics_into_env(
        &mut live_env,
        &live_inputs,
        &parsed.top_decls,
        IntrinsicCheckConfig {
            allow_intrinsic_decls: true,
            trusted_prelude_start: None,
        },
    );
    assert!(!live_env.diags.is_empty());

    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let d_untrusted = check_unit_intrinsics(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        IntrinsicCheckConfig::default(),
    );
    assert!(d_untrusted.iter().any(|d| d.code == E_INTRINSIC_RESTRICTED));
    assert!(
        d_untrusted
            .iter()
            .any(|d| d.code == E_TARGET_QUERY_REQUIRES_EQUIVALENT)
    );

    let d_trusted = check_unit_intrinsics(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        IntrinsicCheckConfig {
            allow_intrinsic_decls: true,
            trusted_prelude_start: None,
        },
    );
    assert!(
        d_trusted
            .iter()
            .filter(|d| d.code == E_INTRINSIC_SIGNATURE_MISMATCH)
            .count()
            >= 4
    );

    let d_offset = check_unit_intrinsics(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        IntrinsicCheckConfig {
            allow_intrinsic_decls: false,
            trusted_prelude_start: Some(u32::MAX),
        },
    );
    assert!(d_offset.iter().any(|d| d.code == E_INTRINSIC_RESTRICTED));

    assert!(!is_target_intrinsic_cond_expr(
        &parsed.arena,
        &interner,
        ExprId(999_999)
    ));
    let mut saw_cs = false;
    let mut saw_has = false;
    let mut saw_cond = false;
    for &did in &parsed.top_decls {
        if decl_has_cryptosafe_annot(&parsed.arena, &interner, did) {
            saw_cs = true;
        }
        let mut inner = did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(inner) {
            inner = *decl;
        }
        if let Some(Decl::Function { body, .. }) = parsed.arena.decl(inner) {
            if let Some(Expr::Call { callee, args, .. }) = parsed.arena.expr(*body)
                && parse_target_has_intrinsic_call(&parsed.arena, &interner, *callee, args)
                    .is_some()
            {
                saw_has = true;
            }
            let mut cur = *body;
            while let Some(Expr::Annotated { expr, .. }) = parsed.arena.expr(cur) {
                cur = *expr;
            }
            if let Some(Expr::If { cond, .. }) = parsed.arena.expr(cur)
                && is_target_intrinsic_cond_expr(&parsed.arena, &interner, *cond)
            {
                saw_cond = true;
            }
        }
    }
    assert!(saw_cs && saw_has && saw_cond);
}

#[test]
fn cov_facets_peek_reduce_interval_set_remap_and_prelude() {
    let tbl = MemberResTable::new();
    assert_eq!(tbl.len(), 0);
    assert!(tbl.is_empty() && tbl.get(ExprId(0)).is_none());

    // Clean IntervalSet lowering to BOTH ZIR and Kernel (covers interval_set_elab.rs)
    let iv_src = r#"
iv_ops(x: int) -> (bool, bool, bool, bool, int) = {
    s0 = IntervalSet();
    s1 = IntervalSet(0..=10);
    s2 = IntervalSet.fromRange(5, 15);
    s3 = s0.union(s1);
    s4 = s3.intersect(s2);
    s5 = s3.diff(s2);
    b1 = x in s4;
    b2 = x not in s5;
    b3 = x in (0..=10);
    b4 = x not in (0..=10);
    (b1, b2, b3, b4, s4.len() + s5.len())
};
main() -> (bool, bool, bool, bool, int) = iv_ops(7);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), iv_src, &mut interner);
    assert!(typed.diags.is_empty(), "iv_src diags: {:?}", typed.diags);
    assert!(!is_resolved_builtin_span(&typed, Span::synthetic()));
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
    assert!(
        lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner
        )
        .is_ok()
    );

    // coll_corpus/facets_peek.rs: ::len, ::domain facets + foldl peek init literals
    let facet_src = r#"
facets_and_foldl(flag: bool, xs: [int], s: Set(int), m: Map(int, int), v: int) = {
    d1 = (0..=10)::len;
    d2 = m::domain;
    d3 = s::domain;
    d4 = xs::domain;
    d5 = IntervalSet(0..=5)::len;
    d6 = (if flag { [1] } else { [2, 3] })::len;
    f1 = xs.foldl(-1, (acc, x) -> acc + x);
    f2 = xs.foldl(1.5f32, (acc, _x) -> acc);
    f3 = xs.foldl(1.5, (acc, _x) -> acc);
    f4 = xs.foldl(true, (acc, _x) -> acc);
    f5 = xs.foldl("a", (acc, _x) -> acc);
    f6 = xs.foldl(#tag, (acc, _x) -> acc);
    f7 = xs.foldl(v, (acc, x) -> acc + x);
    f8 = xs.foldl((1, 2), (acc, _x) -> acc);
    f9 = xs.foldl({ a: 1 }, (acc, _x) -> acc);
    f10 = xs.foldl([1, 2], (acc, _x) -> acc);
    (d1, d2, d3, d4, d5, d6, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10)
};
"#;
    let (tf, _) = run_check(facet_src);
    assert!(
        error_msgs(&tf).is_empty(),
        "facet_src errors: {:?}",
        error_msgs(&tf)
    );

    // ops_reduce_coll.rs: infinite map & infinite range reduction errors
    let inf_src = r#"
inf_reduce(m: int -> int) = {
    a = m >< (+);
    b = (0..) >< (+);
    (a, b)
};
"#;
    let (typed_inf, _) = run_check(inf_src);
    assert!(
        error_msgs(&typed_inf).len() >= 2,
        "expected >=2 inf reduce errors: {:?}",
        error_msgs(&typed_inf)
    );

    // remap_expr.rs: union of distinct tuple key types + level mismatch error
    let remap_src = r#"
remap_union(m: Map((int, int) | (Utf8String, int), int)) =
    m as (a, b) -> v into (b, a) -> v;
remap_bad(x: int) = x as k -> v into k -> v;
"#;
    let (typed_rm, _) = run_check(remap_src);
    assert!(!error_msgs(&typed_rm).is_empty());

    // prelude_corpus.rs: char32 / int / f64 literal refinements (valid & invalid strings)
    let prel_src = r#"
prel_lits() = (
    char32("a"),
    char32("ab"),
    int("42"),
    int("not_int"),
    f64("3.14"),
    f64("not_f64"),
);
"#;
    let (typed_pr, _) = run_check(prel_src);
    let _ = error_msgs(&typed_pr);
}
