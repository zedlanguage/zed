//! Resolution and export-hash tests for default-local / dot-exposed blocks (`R9-04`).

#![forbid(unsafe_code)]

use zed_intern::StringInterner;
use zed_resolve::{PreludeConfig, ResolveError, compute_export_summaries, resolve_unit};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

fn resolve_dot(src: &str) -> (StringInterner, zed_resolve::ResolvedUnit) {
    let mut interner = StringInterner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors on `{src}`: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (interner, resolved)
}

fn unused_names(interner: &StringInterner, res: &zed_resolve::ResolvedUnit) -> Vec<String> {
    res.errors
        .iter()
        .filter_map(|e| match e {
            ResolveError::UnusedBinding { name, .. } => {
                Some(interner.resolve(*name).unwrap_or("?").to_owned())
            }
            _ => None,
        })
        .collect()
}

fn dup_names(interner: &StringInterner, res: &zed_resolve::ResolvedUnit) -> Vec<String> {
    res.errors
        .iter()
        .filter_map(|e| match e {
            ResolveError::DuplicateDef { name, .. } => {
                Some(interner.resolve(*name).unwrap_or("?").to_owned())
            }
            _ => None,
        })
        .collect()
}

#[test]
fn dot_exposed_and_primed_bindings_exempt_while_bare_locals_checked() {
    let ok_src = r#"
pair() -> (int, int) = (1, 2);
mk() = {
    a = 10;
    .x = a;
    .y: int = a + 1;
    .p, q = pair();
    (.r, .s) = pair();
    .(t, u) = pair();
    { a: .f1, b: f2 } = { a: q, b: 3 };
    .{ v, w } = { v: f2, w: 4 };
    .dp[i in 0..<3] = i;
    .loop_out = loop k {
        initial .acc = 0;
        initial hidden = 1;
        initial .ta: int = 0;
        initial tb: int = 2;
        while k < 3;
        tmp = hidden + tb;
        acc' = acc + tmp;
        hidden' = hidden + 1;
        ta' = ta + 1;
        tb' = tb + 1;
    };
    @checked .ann_x = 9;
    @checked .ann_dp[j in 0..<2] = j;
};
local helper(n: int) -> int = n + 1;
struct Boxed {
    local secret: int,
    pub_val: int,
}
main() -> int {
    r = mk();
    b = Boxed(secret: 1, pub_val: helper(r.x));
    b.pub_val
}
"#;
    let (interner, res) = resolve_dot(ok_src);
    assert!(
        res.errors.is_empty(),
        "expected zero resolve errors, got: {:?}",
        res.errors
    );
    assert!(unused_names(&interner, &res).is_empty());
}

#[test]
fn unused_bare_locals_nested_decls_initials_and_indexed_defs_reported() {
    let src = r#"
pair() -> (int, int) = (1, 2);
main() -> int {
    dead_var = 1;
    .a, dead_second = pair();
    { f1: .k, f2: dead_rec } = { f1: 1, f2: 2 };
    dead_dp[i in 0..<3] = i;
    @checked dead_ann = 5;
    @checked dead_ann_dp[i in 0..<2] = i;
    dead_fn(z: int) -> int = z + 1;
    type DeadTy = int;
    _ = loop k {
        initial dead_init = 0;
        initial dead_typed: int = 0;
        while k < 2;
        k
    };
    _ = a + k;
    0
}
"#;
    let (interner, res) = resolve_dot(src);
    let mut names = unused_names(&interner, &res);
    names.sort();
    for expected in [
        "dead_var",
        "dead_second",
        "dead_rec",
        "dead_dp",
        "dead_ann",
        "dead_ann_dp",
        "dead_fn",
        "DeadTy",
        "dead_init",
        "dead_typed",
    ] {
        assert!(
            names.iter().any(|n| n == expected),
            "expected UnusedBinding for `{expected}`, got: {names:?}"
        );
    }
    assert!(
        !names.iter().any(|n| n == "a" || n == "k"),
        "exposed bindings must never emit UnusedBinding: {names:?}"
    );
}

#[test]
fn duplicate_def_across_bare_and_exposed_and_ack_push_binding() {
    let dup_src = r#"
f() = {
    x = 1;
    .x = 2;
};
g() = {
    .y = 1;
    y = 2;
};
"#;
    let (interner, res) = resolve_dot(dup_src);
    let dups = dup_names(&interner, &res);
    assert!(dups.contains(&"x".to_owned()), "expected dup x: {dups:?}");
    assert!(dups.contains(&"y".to_owned()), "expected dup y: {dups:?}");

    let ack_src = r#"
send_it(p: int) = {
    ack_used = p <- 1;
    ack_unused = p <- 2;
    .ack_exp = p <- 3;
    @checked .ann_ack = p <- 4;
    _ = ack_used;
};
"#;
    let (interner2, res2) = resolve_dot(ack_src);
    let unused2 = unused_names(&interner2, &res2);
    assert_eq!(unused2, vec!["ack_unused".to_owned()]);
}

#[test]
fn export_hash_distinguishes_dot_exposure_and_record_destructuring() {
    let hash_of = |src: &str| {
        let mut interner = StringInterner::new();
        let p = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        assert!(p.errors.is_empty(), "{:?}", p.errors);
        let sums = compute_export_summaries(&p.arena, &p.top_decls, &interner);
        sums[0].digest
    };
    let h_a = hash_of("f() = { .a = 1; };\n");
    let h_b = hash_of("f() = { .b = 1; };\n");
    let h_loc = hash_of("f() = { a = 1; a };\n");
    let h_tup = hash_of("f(p: (int, int)) = { .a, b = p; .c = b; };\n");
    let h_tup_both = hash_of("f(p: (int, int)) = { .a, .b = p; .c = b; };\n");
    let h_tup_whole = hash_of("f(p: (int, int)) = { .(a, b) = p; };\n");
    let h_rec_a = hash_of("f(r: { a: int, b: int }) = { .{ a, b } = r; };\n");
    let h_rec_sel = hash_of("f(r: { a: int, b: int }) = { { .a, b } = r; .c = b; };\n");
    let h_ack = hash_of("f(p: int) = { .ack = p <- 1; };\n");
    let h_ack2 = hash_of("f(p: int) = { .ack2 = p <- 1; };\n");
    assert_ne!(h_a, h_b);
    assert_ne!(h_a, h_loc);
    assert_ne!(h_tup, h_tup_both);
    assert_ne!(h_tup_both, h_tup_whole);
    assert_ne!(h_rec_a, h_rec_sel);
    assert_ne!(h_ack, h_ack2);
}
