//! Phase C audit regression tests for `zed-check`:
//! - `a5_else_wildcard_union_catch.md`: fail-closed `E_INVALID_ELSE_PAT` when
//!   `else _ ->` would intercept stored tagged-union variants or 100% of a
//!   payload-carrying atom union, with verified `#outOfBounds`/`#notFound`/`#none` repairs.
//! - `a7.md` Finding 2: reordered named arguments in indirect and IIFE calls
//!   across `taint`, `erased`, and `obligations` (`Legacy` and `DotAssign`).
//! - Deep iterative `block_plan::expr_always_returns` without stack overflow.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::diag::E_INVALID_ELSE_PAT;
use zed_check::erased::check_unit_erased;
use zed_check::obligations::{CheckBuildPolicy, check_unit_obligations};
use zed_check::taint::E_TAINT_PARAM_VIOLATION;
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(
    src: &str,
    mode: SyntaxMode,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "parse errors ({mode:?}): {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    (parsed, resolved, typed, interner)
}

#[test]
fn a5_else_wildcard_rejects_stored_tagged_union_interception_with_repairs() -> TestRes {
    let bad_cases = [
        (
            "array_union_index",
            "type MyUnion = #foo(int) | #bar(int);\n\
             f(arr: [MyUnion], i: int) -> MyUnion = arr[i] else _ -> #foo(0);\n",
            Some("#outOfBounds"),
        ),
        (
            "array_mixed_int_atom",
            "f(arr: [int | #foo(int)], i: int) -> int | #foo(int) = arr[i] else _ -> 0;\n",
            Some("#outOfBounds"),
        ),
        (
            "map_get_union",
            "type MyUnion = #foo(int) | #bar(int);\n\
             f(m: Map(int, MyUnion), k: int) -> MyUnion = m.get(k) else _ -> #foo(0);\n",
            Some("#notFound"),
        ),
        (
            "array_first_union",
            "type MyUnion = #foo(int) | #bar(int);\n\
             f(arr: [MyUnion]) -> MyUnion = arr.first else _ -> #foo(0);\n",
            Some("#none"),
        ),
        (
            "bound_var_payload_union",
            "type MyUnion = #foo(int) | #bar(int);\n\
             f(arr: [MyUnion], i: int) -> MyUnion { x = arr[i]; x else _ -> #foo(0) }\n",
            None,
        ),
    ];

    for (label, src, want_repair) in bad_cases {
        let (_, _, typed, _) = check_src(src, SyntaxMode::DotAssign);
        let diag = typed
            .diags
            .as_slice()
            .iter()
            .find(|d| d.code == E_INVALID_ELSE_PAT);
        let Some(d) = diag else {
            return Err(format!(
                "{label}: expected {E_INVALID_ELSE_PAT}, got {:?}",
                typed.diags.as_slice()
            )
            .into());
        };
        if let Some(expected_rep) = want_repair {
            assert!(
                d.repairs
                    .iter()
                    .any(|r| r.edits.iter().any(|e| e.replacement == expected_rep)),
                "{label}: expected repair `{expected_rep}` in {:?}",
                d.repairs
            );
        }
    }

    // Explicit `else #outOfBounds ->` on `[MyUnion]` checks cleanly in both modes!
    let ok_src = "type MyUnion = #foo(int) | #bar(int);\n\
                  f(arr: [MyUnion], i: int) -> MyUnion = arr[i] else #outOfBounds -> #foo(0);\n";
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let (_, _, typed, _) = check_src(ok_src, mode);
        assert!(
            !typed.has_errors(),
            "explicit #outOfBounds failed in {mode:?}: {:?}",
            typed.diags.as_slice()
        );
    }
    Ok(())
}

#[test]
fn a7_taint_reordered_named_indirect_and_iife_calls() -> TestRes {
    // 1. Indirect callback `cb: (x: Utf8String, y: Utf8String) -> Utf8String` called as
    //    `cb(y: u, x: "clean")` where actual target is `sink_second(a, b with taint(#clean))`
    //    MUST detect taint reaching slot 1 (`b`).
    let bad_indirect = r#"
sink_second(a: Utf8String, b: Utf8String with taint(#clean)) -> Utf8String = b;
apply(cb: (x: Utf8String, y: Utf8String) -> Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String =
    cb(y: u, x: "clean");
bad(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(sink_second, u);
"#;
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let (_, _, typed, _) = check_src(bad_indirect, mode);
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_TAINT_PARAM_VIOLATION),
            "{mode:?}: expected {E_TAINT_PARAM_VIOLATION} on reordered indirect `cb(y: u, x: \"clean\")`, got {:?}",
            typed.diags.as_slice()
        );
    }

    // 2. Same reordered call passed `sink_first(a with taint(#clean), b)` MUST be clean
    //    because `"clean"` binds to slot 0 (`a`) and `u` binds to unconstrained slot 1 (`b`).
    let ok_indirect = r#"
sink_first(a: Utf8String with taint(#clean), b: Utf8String) -> Utf8String = a;
apply(cb: (x: Utf8String, y: Utf8String) -> Utf8String, u: Utf8String with taint(#untrusted)) -> Utf8String =
    cb(y: u, x: "clean");
ok(u: Utf8String with taint(#untrusted)) -> Utf8String = apply(sink_first, u);
"#;
    let (_, _, typed_ok, _) = check_src(ok_indirect, SyntaxMode::DotAssign);
    assert!(
        !typed_ok.has_errors(),
        "reordered indirect call to sink_first must be clean, got {:?}",
        typed_ok.diags.as_slice()
    );

    // 3. Reordered IIFE lambda: `(b: u, a: "clean")` clean vs `(b: "clean", a: u)` rejected.
    let iife_ok = r#"
ok(u: Utf8String with taint(#untrusted)) -> Utf8String =
    ((a: Utf8String with taint(#clean), b: Utf8String) -> a)(b: u, a: "clean");
"#;
    let (_, _, t1, _) = check_src(iife_ok, SyntaxMode::DotAssign);
    assert!(!t1.has_errors(), "reordered IIFE ok failed: {:?}", t1.diags);

    let iife_bad = r#"
bad(u: Utf8String with taint(#untrusted)) -> Utf8String =
    ((a: Utf8String with taint(#clean), b: Utf8String) -> a)(b: "clean", a: u);
"#;
    let (_, _, t2, _) = check_src(iife_bad, SyntaxMode::DotAssign);
    assert!(
        t2.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TAINT_PARAM_VIOLATION),
        "reordered IIFE bad must reject untrusted passed to clean slot `a`, got {:?}",
        t2.diags.as_slice()
    );
    Ok(())
}

#[test]
fn a7_erased_and_obligations_reordered_named_iife_calls() -> TestRes {
    // @erased: `b` is @erased, `a` is live.
    // Reordered `(b: e, a: 1)` is valid; `(b: 1, a: e)` MUST fail closed!
    let erased_ok = "f(@erased e: int) -> int = ((a: int, @erased b: int) -> a)(b: e, a: 1);\n";
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), erased_ok, &mut i1, SyntaxMode::DotAssign);
    assert!(p1.errors.is_empty());
    let rep1 = check_unit_erased(&p1.arena, &p1.top_decls, &i1);
    assert!(
        rep1.refusals.is_empty(),
        "reordered @erased IIFE `(b: e, a: 1)` must pass, got {:?}",
        rep1.refusals
    );

    let erased_bad = "f(@erased e: int) -> int = ((a: int, @erased b: int) -> a)(b: 1, a: e);\n";
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(0), erased_bad, &mut i2, SyntaxMode::DotAssign);
    assert!(p2.errors.is_empty());
    let rep2 = check_unit_erased(&p2.arena, &p2.top_decls, &i2);
    assert!(
        !rep2.refusals.is_empty(),
        "reordered @erased IIFE `(b: 1, a: e)` must fail closed on erased read in live slot `a`"
    );

    // callLocation obligations with IIFE defaults + named arguments:
    // `((a = callLocation, b = callLocation) -> { log(b); a })(a: "ok")` binds `a = "ok"` and
    // leaves `b = callLocation` (only passed to `log(b)` -> VALID!).
    // Passing `(b: "ok")` leaves `a = callLocation` which escapes as return value -> MUST FAIL!
    let loc_ok = "f() -> Utf8String = ((a: Utf8String = callLocation, b: Utf8String = callLocation) -> { log(b); a })(a: \"ok\");\n";
    let mut i3 = Interner::new();
    let p3 = parse_module_with_mode(FileId(0), loc_ok, &mut i3, SyntaxMode::DotAssign);
    assert!(p3.errors.is_empty());
    let ob3 = check_unit_obligations(
        &p3.arena,
        &p3.top_decls,
        &i3,
        Some(loc_ok),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        ob3.call_location_violations.is_empty(),
        "named IIFE `(a: \"ok\")` suppressing `a = callLocation` must pass, got {:?}",
        ob3.call_location_violations
    );

    let loc_bad = "f() -> Utf8String = ((a: Utf8String = callLocation, b: Utf8String = callLocation) -> { log(b); a })(b: \"ok\");\n";
    let mut i4 = Interner::new();
    let p4 = parse_module_with_mode(FileId(0), loc_bad, &mut i4, SyntaxMode::DotAssign);
    assert!(p4.errors.is_empty());
    let ob4 = check_unit_obligations(
        &p4.arena,
        &p4.top_decls,
        &i4,
        Some(loc_bad),
        CheckBuildPolicy::DEFAULT,
    );
    assert!(
        !ob4.call_location_violations.is_empty(),
        "named IIFE `(b: \"ok\")` leaving `a = callLocation` to escape must fail closed"
    );
    Ok(())
}

#[test]
fn deep_nested_blocks_check_iteratively_without_stack_overflow() -> TestRes {
    // 180 nested blocks (within parser MAX_NESTING=384, with statement semicolons so `{ ... }`
    // parses as Block, not Set) ending in a diverging `if` exercise strictly iterative `expr_always_returns`.
    let depth = 180;
    let mut src = String::from("f(c: bool) -> int ");
    for _ in 0..depth {
        src.push_str("{ _ = 0; ");
    }
    src.push_str("if c { return 1; } else { return 2; }");
    for _ in 0..depth {
        src.push_str(" }");
    }
    src.push('\n');
    let (_, _, typed, _) = check_src(&src, SyntaxMode::DotAssign);
    assert!(!typed.has_errors(), "deep block errors: {:?}", typed.diags);

    // Wide union receiver on overloaded UFCS method with arguments exercises
    // `ufcs_buckets/overload_defaults.rs::match_ufcs_sig_by_recv` non-narrowed fallback!
    let union_ufcs = r#"
type A = #a;
type B = #b;
type C = #c;
type D = #d;
type E = #e;
A.step(x: int) -> int = x + 1;
B.step(x: int) -> int = x + 2;
C.step(x: int) -> int = x + 3;
D.step(x: int) -> int = x + 4;
E.step(x: int) -> int = x + 5;
A.same(x: int) -> int = x;
B.same(x: int) -> int = x;
run_wide(v: A | B | C | D | E) -> int = v.step(10);
run_ambig(v: A | B) -> int = v.same(1);
"#;
    let (_, _, t_ufcs, _) = check_src(union_ufcs, SyntaxMode::DotAssign);
    let _ = t_ufcs.diags.len();

    // Keypath origin checks across struct fields, annotated expressions, calls, and remaps.
    let kp_src = r#"
struct Outer { inner: Inner }
struct Inner { x: int, y: int }
use_kp(o: Outer, m: [int]) -> int = {
    a = o.inner.x;
    b = (@pure o.inner).y;
    c = (m[0] else #outOfBounds -> 0);
    a + b + c
};
"#;
    let (_, _, t_kp, _) = check_src(kp_src, SyntaxMode::DotAssign);
    assert!(!t_kp.has_errors(), "{:?}", t_kp.diags);

    // Cover `narrow_union.rs` `.first()`/`Set(MyUnion)` + `overload_defaults.rs` ambiguous match.
    let extra_narrow = r#"
type MyUnion = #foo(int) | #bar(int);
f_first(xs: [MyUnion]) -> MyUnion = xs.first() else _ -> #foo(0);
f_set(s: Set(MyUnion)) -> MyUnion = s.first() else _ -> #foo(0);
type X = #x;
type Y = #y;
type XY = X | Y;
X.dup(k: int) -> int = k + 1;
XY.dup(k: int) -> int = k + 2;
call_ambig() -> int = (#x).dup(5);
"#;
    let (_, _, t_en, _) = check_src(extra_narrow, SyntaxMode::DotAssign);
    assert!(
        t_en.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_INVALID_ELSE_PAT),
        "expected E_INVALID_ELSE_PAT on xs.first()/s.first() else _"
    );

    // Cover `facet_wire.rs` (`pmu_open` + `check_typed_unit_facets_with_taint(..., Some(&TaintConfig))`),
    // `overload_defaults.rs::record_trailing_arity`, `keypath_check.rs`, `schema_check.rs`, and `register.rs`.
    let facet_pmu =
        "f(x: int with taint(#untrusted)) -> int | #pmuUnavailable = { _ = x; pmu_open() };\n";
    let (p_pmu, r_pmu, mut t_pmu, mut i_pmu) = check_src(facet_pmu, SyntaxMode::DotAssign);
    let custom_cfg = zed_check::taint::TaintConfig::standard();
    zed_check::facet_wire::check_typed_unit_facets_with_taint(
        &mut t_pmu,
        &p_pmu.arena,
        &p_pmu.top_decls,
        &r_pmu,
        &mut i_pmu,
        Some(&custom_cfg),
    );
    assert!(!t_pmu.has_errors(), "{:?}", t_pmu.diags);

    let trailing_def = r#"
add_opt(x: int, y: int = 1) -> int = x + y;
add_opt(x: Utf8String) -> Utf8String = x;
use_val() -> (int) -> int = add_opt;
"#;
    let (_, _, t_td, _) = check_src(trailing_def, SyntaxMode::DotAssign);
    assert!(!t_td.has_errors(), "{:?}", t_td.diags);

    let kp_cov = r#"
struct Inner { x: int }
struct Nested { inner: Inner }
mk() -> Inner = Inner(x: 2);
f(n: Nested, xs: [int], m: Map(int, int), c: bool) -> int = {
    o1 = (n.inner.x)::origin;
    o2 = (@pure n.inner.x)::origin;
    o3 = (mk())::origin;
    o4 = (xs.rekey(i -> i + 1))::origin;
    o5 = (if c { 1 } else { 2 })::origin;
    o6 = (m as k -> v into id: k -> score: v)::origin;
    o7 = (42 as k -> v into id: k -> score: v)::origin;
    o8 = (xs[0])::origin;
    o9 = c::origin;
    o10 = (42)::origin;
    k1 = (@pure n.inner.x)::keypath;
    k2 = (xs[0])::keypath;
    labeled = m as k -> v into id: k -> score: v;
    ns_lbl = labeled::names;
    ns_m = m::names;
    ns = (42)::names;
    u_ori = if c { o1 } else { #none };
    _ = u_ori == o1;
    fake_ori = { __zed_origin: #origin, extra: 1 };
    _ = fake_ori == fake_ori;
    _ = (1 == 2, o1 == o2, o1.show, o1.keypath, o1.bad);
    _ = (match 1 { _ -> 0 }, match o1 { _ -> 0 });
    _ = (xs::keypaths, (0..)::keypaths, (42)::keypaths, xs::unknownFacet, unbound_sym::names);
    _ = (o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, k1, k2, ns_lbl, ns_m, ns);
    0
};
"#;
    let (_, _, t_kp2, _) = check_src(kp_cov, SyntaxMode::DotAssign);
    let _ = t_kp2.diags.len();

    // 66 nested blocks bound to a local hit `keypath_check::lookup_known_level_names` loop-exit `None`.
    let mut deep_lvl = String::from("f() -> int { x = ");
    for _ in 0..66 {
        deep_lvl.push_str("{ _ = 0; ");
    }
    deep_lvl.push('1');
    for _ in 0..66 {
        deep_lvl.push_str(" }");
    }
    deep_lvl.push_str("; x }\n");
    let (_, _, t_dl, _) = check_src(&deep_lvl, SyntaxMode::DotAssign);
    assert!(!t_dl.has_errors(), "deep_lvl: {:?}", t_dl.diags);

    // Cover `user_grammar_wire/register.rs` error paths (malformed PEG syntax, verify err, dup capture,
    // optional `?`, binary BytesLit / Bool / F64 scalar field inference) and
    // `persist_store_wire/schema_check.rs` (custom file codec, top-level Decl::Bind open, bad v2,
    // invalid v2 schema without PK, bad migration plan, dynamic args, call-expr store, unknown store, if-no-else).
    let bad_gram_syn = "struct BadSyn grammar { a: bytes(999) }\n";
    let (_, _, t_bsyn, _) = check_src(bad_gram_syn, SyntaxMode::DotAssign);
    assert!(t_bsyn.has_errors());

    let bad_gram_ver = "struct BadG grammar { a: UnknownRule }\n";
    let (_, _, t_bg, _) = check_src(bad_gram_ver, SyntaxMode::DotAssign);
    assert!(t_bg.has_errors());

    let opt_gram = "type Dig = Utf8String matching grammar { digit+ };\n\
                    struct OptG grammar { a: Dig? b: (\"x\" | \"y\") }\n";
    let (_, _, t_og, _) = check_src(opt_gram, SyntaxMode::DotAssign);
    assert!(!t_og.has_errors(), "opt_gram: {:?}", t_og.diags);

    let bin_gram =
        "struct BinCap grammar { mag: bytes(1, 2) flg: bool val: f64 with endian(#big) }\n";
    let (_, _, t_bin, _) = check_src(bin_gram, SyntaxMode::DotAssign);
    assert!(!t_bin.has_errors(), "bin_gram: {:?}", t_bin.diags);

    let bad_store = r#"
@pure
g_annot = 1;
cfg = {} with store(file("data/x.zdb", custom));
bad_facet = {} with store(file());
g_store = store_open("v1:g:file:transactional:id=i64!pk", ":memory:") else _ -> -1;
mk_store() -> int = store_open("v1:g:file:transactional:id=i64!pk", ":memory:") else _ -> -1;
f(v2_dyn: Utf8String, plan_dyn: Utf8String, unk_s: int, c: bool) -> int = {
    if c { return 1; };
    if c { _ = 1; } else { _ = 2; };
    struct LocalS { k: int }
    _ = store_open("not_valid_schema", ":memory:");
    s = store_open("v1:t:file:transactional:id=i64!pk,v=i64", ":memory:") else _ -> -1;
    _ = store_migrate(s, "bad_v2", "");
    _ = store_migrate(s, "v2:t:file:transactional:v=i64", "");
    _ = store_migrate(s, "v2:t:file:transactional:id=i64!pk,v=i64", "unknown_step");
    _ = store_migrate(s, v2_dyn, "");
    _ = store_migrate(s, "v2:t:file:transactional:id=i64!pk,v=i64", plan_dyn);
    _ = store_migrate(mk_store(), "v2:t:file:transactional:id=i64!pk,v=i64", "");
    _ = store_migrate(1 + 2, "v2:t:file:transactional:id=i64!pk,v=i64", "");
    _ = store_migrate(unk_s, "v2:t:file:transactional:id=i64!pk,v=i64", "");
    0
};
"#;
    let (_, _, t_bs, _) = check_src(bad_store, SyntaxMode::DotAssign);
    assert!(t_bs.has_errors());
    // Legacy block-local decl + push statement covers `Stmt::Decl` & `_ => {}` in `push_expr_children_for_store`.
    let leg_store = "cfg = {} with store(file(\"data/y.zdb\", cbor));\nf(p: int) -> int = { local y = 1; p <- y; y };\n";
    let (_, _, t_ls, _) = check_src(leg_store, SyntaxMode::Legacy);
    let _ = t_ls.diags.len();
    Ok(())
}
