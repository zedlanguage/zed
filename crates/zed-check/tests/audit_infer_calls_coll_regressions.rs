//! Adversarial soundness regressions for core type inference, calls/overloads,
//! closures, local methods, and collection/constant-map checking.

#![forbid(unsafe_code)]

use zed_check::check_module_source;
use zed_intern::Interner;
use zed_span::FileId;

fn check_ok(src: &str) {
    let mut interner = Interner::new();
    let (_p, _r, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        !typed.has_errors(),
        "expected 0 errors, got: {:?}",
        typed.diags
    );
}

fn check_err_contains(src: &str, needle: &str) {
    let mut interner = Interner::new();
    let (_p, _r, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        typed.has_errors(),
        "expected diagnostic containing `{needle}`, got 0 errors"
    );
    let hit = typed.diags.as_slice().iter().any(|d| {
        d.headline.contains(needle) || d.code == needle || format!("{d:?}").contains(needle)
    });
    assert!(
        hit,
        "expected diagnostic containing `{needle}`, got: {:?}",
        typed.diags
    );
}

#[test]
fn foldl_rejects_step_return_incompatible_with_accumulator_param() {
    let bad = r#"
bad_fold(xs: [int]) -> int | Utf8String =
    xs.foldl(0, (acc: int, x: int) -> "oops");
"#;
    check_err_contains(
        bad,
        "`foldl` step return type does not match accumulator parameter type",
    );
}

#[test]
fn foldl_rejects_unhandled_atom_returned_to_non_atom_accumulator() {
    let bad = r#"
bad_atom_fold(xs: [int]) -> int | #err =
    xs.foldl(0, (acc: int, x: int) -> if x == 0 then #err else acc + x);
"#;
    check_err_contains(
        bad,
        "`foldl` step return type does not match accumulator parameter type",
    );
}

#[test]
fn foldl_accepts_matching_accumulator_and_atom_aware_step() {
    let ok = r#"
good_sum(xs: [int]) -> int =
    xs.foldl(0, (acc: int, x: int) -> acc + x);
good_inferred(xs: [int]) -> int =
    xs.foldl(0, (acc, x) -> acc + x);
good_atom_aware(xs: [int]) -> int | #err =
    xs.foldl(0, (acc: int | #err, x: int) -> match acc {
        #err -> #err,
        n -> if x == 0 then #err else n + x,
    });
"#;
    check_ok(ok);
}

#[test]
fn local_method_preserves_param_where_refinement_in_body() {
    let ok = r#"
type CleanLine = (s: Utf8String where !s.contains("\n"));

use_local_method() -> int {
    struct Box { v: int };
    Box.check_line(x: CleanLine) -> CleanLine = x;
    1
}
"#;
    check_ok(ok);
}

#[test]
fn local_method_enforces_arrow_param_name_shape_on_default() {
    let bad = r#"
sub(a: int, b: int) -> int = a - b;

use_local_method_bad_default() -> int {
    struct Box { v: int };
    Box.apply(op: (b: int, a: int) -> int = sub) -> int = op(b: 1, a: 2);
    1
}
"#;
    check_err_contains(bad, "E_PARAM_NAME_OVERLAP_MISMATCH");
}

#[test]
fn const_map_unescapes_string_keys_for_exact_lookup() {
    let ok = r#"
lookup_triple_quote() -> 42 {
    m = { "hi" -> 42 };
    m["""hi"""]
}
lookup_escaped() -> 7 {
    m = { "a\nb" -> 7 };
    m["a\nb"]
}
lookup_method_get() -> 99 {
    m = Map(("key", 99));
    m.get("""key""")
}
lookup_after_set_and_remove() -> (10, #notFound) {
    m0 = { "a" -> 1 };
    m1 = m0.set("""a""", 10);
    m2 = m1.remove("a");
    (m1["a"], m2["""a"""])
}
"#;
    check_ok(ok);
}

#[test]
fn duplicate_map_literal_keys_catch_unescaped_strings_and_bigints() {
    let dup_str = r#"
dup_s() -> Utf8String ->? int = { "hi" -> 1, """hi""" -> 2 };
"#;
    check_err_contains(dup_str, "E_DUP_MAP_KEY");

    let dup_annot = r#"
dup_a() -> int ->? int = { 1 -> 10, (@checked 1) -> 20 };
"#;
    check_err_contains(dup_annot, "E_DUP_MAP_KEY");

    let dup_bigint = r#"
dup_big() -> int ->? int = {
    170141183460469231731687303715884105728 -> 1,
    170141183460469231731687303715884105728 -> 2,
};
"#;
    check_err_contains(dup_bigint, "E_DUP_MAP_KEY");
}

#[test]
fn nested_intersection_of_arrows_resolves_all_arms() {
    let ok = r#"
type PairFn = (int -> int) & (Utf8String -> Utf8String);
type TripleFn = PairFn & (bool -> bool);

use_triple(f: TripleFn) -> (int, Utf8String, bool) = (f(1), f("a"), f(true));
"#;
    check_ok(ok);
}

#[test]
fn contravariant_closure_param_mismatch_rejected() {
    let bad = r#"
apply_any_int(f: int -> int) -> int = f(42);
bad_call() -> int = apply_any_int((x: int[0..=10]) -> x);
"#;
    check_err_contains(bad, "E_TYPE_MISMATCH");
}

#[test]
fn duplicate_named_args_and_missing_required_args_rejected() {
    let dup_named = r#"
add2(a: int, b: int) -> int = a + b;
bad() -> int = add2(a: 1, a: 2);
"#;
    check_err_contains(dup_named, "E_DUPLICATE_ARG");

    let missing_req = r#"
req_and_def(a: int, b: int = 1) -> int = a + b;
bad() -> int = req_and_def(b: 2);
"#;
    check_err_contains(missing_req, "missing");
}

#[test]
fn empty_collection_polymorphism_and_failure_atom_synthesis() {
    let ok = r#"
empty_arr() -> [int] = [];
empty_map() -> int ->? Utf8String = {};
empty_set() -> Set(int) = {};
oob_check(xs: [int]) -> int | #outOfBounds = xs[0];
not_found_check(m: int ->? Utf8String, k: int) -> Utf8String | #notFound = m[k];
div_check(a: int, b: int) -> int | #divByZero = a div b;
"#;
    check_ok(ok);
}

#[test]
fn corpus_coll_fields_concat_foldl_flatmap_and_slice_codepoints_paths() {
    let ok = r#"
use_fields(xs: [int], fs: [f64], rs: [rat], ss: [Utf8String]) -> (int, f64, rat, int | #none, int | #none, Utf8String) {
    a = xs.sum;
    b = fs.sum();
    c = rs.sum;
    d = xs.first;
    e = xs.last();
    j = ss.concat(",");
    (a, b, c, d, e, j)
}
use_flatmap_and_slice(xs: [int], ys: [int | #e], s: Utf8String) -> ([int], [int] | #e, [never] | #e, Utf8String, Utf8String) {
    a = xs.flatMap((x: int) -> [x, x]);
    b = ys.flatMap((x: int) -> [x]);
    c = xs.flatMap((x: int) -> #e);
    d = s.sliceCodePoints(0, 2);
    e = s.sliceCodePoints(0..<2);
    (a, b, c, d, e)
}
"#;
    check_ok(ok);

    check_err_contains("bad_sum(ss: [Utf8String]) -> int = ss.sum;\n", "numeric");
    check_err_contains(
        "bad_join(xs: [int]) -> Utf8String = xs.concat(\",\");\n",
        "Utf8String",
    );
    check_err_contains("bad_fold_arity(xs: [int]) -> int = xs.foldl(0);\n", "foldl");
    check_err_contains(
        "bad_fold_init(xs: [int]) -> Utf8String = xs.foldl(0, (acc: Utf8String, x: int) -> acc);\n",
        "initial value",
    );
    check_err_contains(
        "bad_fold_elem(xs: [int]) -> int = xs.foldl(0, (acc: int, x: Utf8String) -> acc);\n",
        "callback element parameter",
    );
    check_err_contains(
        "bad_fold_cb(xs: [int]) -> int = xs.foldl(0, 42);\n",
        "2-argument",
    );
    check_err_contains(
        "bad_fm_arity(xs: [int]) -> [int] = xs.flatMap();\n",
        "flatMap",
    );
    check_err_contains(
        "bad_fm_ret(xs: [int]) -> [int] = xs.flatMap((x: int) -> x + 1);\n",
        "must return a collection",
    );
    check_err_contains(
        "bad_fm_cb(xs: [int]) -> [int] = xs.flatMap(42);\n",
        "1-argument callback",
    );
    check_err_contains(
        "bad_slice_range(s: Utf8String) -> Utf8String = s.sliceCodePoints(\"bad\");\n",
        "finite integer range",
    );
    check_err_contains(
        "bad_slice_arity(s: Utf8String) -> Utf8String = s.sliceCodePoints();\n",
        "sliceCodePoints",
    );
    check_err_contains(
        "bad_slice_recv(n: int) -> Utf8String = n.sliceCodePoints(0, 1);\n",
        "sliceCodePoints",
    );
}

#[test]
fn local_fn_typed_hole_and_const_map_singleton_int_key_paths() {
    let hole_src = r#"
outer() -> int {
    helper(x: int) -> ? = x + 1;
    helper(1)
}
"#;
    let mut interner = Interner::new();
    let (_p, _r, typed) = check_module_source(FileId(0), hole_src, &mut interner);
    assert!(
        !typed.typed_holes.is_empty()
            || typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.headline.contains("hole")),
        "expected typed hole record, got: {:?}",
        typed.diags
    );

    let ok_map = r#"
lookup_singleton_int_set() -> 10 {
    m = { 1 -> 10, 2 -> 20 };
    k: int[1..=1] = 1;
    m[k]
}
lookup_non_const_and_pair_call(x: int) -> (int | #notFound, int | #notFound) {
    m = { x -> 10 };
    m2 = Map(Pair(1, 2));
    (m[1], m2[1])
}
"#;
    let mut interner2 = Interner::new();
    let (_p2, _r2, _t2) = check_module_source(FileId(0), ok_map, &mut interner2);

    let ok_singleton = r#"
lookup_singleton_int() -> 10 {
    m = { 1 -> 10, 2 -> 20 };
    k: 1 = 1;
    m[k]
}
"#;
    check_ok(ok_singleton);
}

#[test]
fn const_map_non_exact_domain_and_membership_narrowing() {
    let ok = r#"
non_exact_lookup(dyn_k: Utf8String, open_r: { a: 1, .. }) -> (int | #notFound, 1, bool) {
    m0 = { "a" -> 1 };
    m1 = { "a" -> 1, dyn_k -> 2 };
    rm = { { a: 1 } -> 9 };
    has_open = if open_r in rm then true else false;
    (m1["b"], m0.get("a"), has_open)
}
tuple_var_key() -> 42 {
    tm = { (1, 2) -> 42 };
    k: (1, 2) = (1, 2);
    tm[k]
}
membership_narrow_unreachable() -> int {
    m = { 1 -> 10 };
    a = if 2 in m then 0 else 1;
    b = if 1 not in m then 0 else 2;
    a + b
}
"#;
    check_ok(ok);
}
