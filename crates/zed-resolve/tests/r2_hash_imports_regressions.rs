//! Soundness regression tests for `R2-03` collision-free `@hash` structural
//! digests, multi-hop/recursive local helper alpha-invariance, exhaustive nested
//! import extraction, and indexed batch pin upserts.

use zed_intern::StringInterner;
use zed_resolve::{
    PinFile, PinKind, compute_unit_export_address, extract_all_imports_from_ast, format_dotted_path,
};
use zed_span::FileId;
use zed_syntax::parse_module;

fn hash_src(src: &str) -> zed_hash::Digest {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors for `{src}`: {:?}",
        parsed.errors
    );
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

#[test]
fn export_hash_distinguishes_all_ast_variants_and_normalizes_local_scc_chains() {
    // Every pair below MUST produce distinct digests (zero tag or field collisions).
    let distinct_pairs: &[(&str, &str, &str)] = &[
        ("array_vs_not", "type T = [int];\n", "type T = !int;\n"),
        (
            "tuple_vs_inter",
            "type T = (int, int);\n",
            "type T = int & int;\n",
        ),
        (
            "tuple_vs_union",
            "type T = (int, int);\n",
            "type T = int | int;\n",
        ),
        (
            "inter_vs_union",
            "type T = int & int;\n",
            "type T = int | int;\n",
        ),
        (
            "diff_vs_union",
            "type T = int \\ int;\n",
            "type T = int | int;\n",
        ),
        (
            "pat_tuple_vs_or",
            "f(x: int) -> int = match x { (a, b) -> 1, _ -> 0 };\n",
            "f(x: int) -> int = match x { (a | b) -> 1, _ -> 0 };\n",
        ),
        (
            "pat_int_lit",
            "f(x: int) -> int = match x { 0 -> 1, _ -> 2 };\n",
            "f(x: int) -> int = match x { 999 -> 1, _ -> 2 };\n",
        ),
        (
            "pat_int_sign",
            "f(x: int) -> int = match x { 1 -> 1, _ -> 2 };\n",
            "f(x: int) -> int = match x { -1 -> 1, _ -> 2 };\n",
        ),
        (
            "pat_bool_lit",
            "f(x: bool) -> int = match x { true -> 1, _ -> 2 };\n",
            "f(x: bool) -> int = match x { false -> 1, _ -> 2 };\n",
        ),
        (
            "pat_str_lit",
            "f(x: str) -> int = match x { \"a\" -> 1, _ -> 2 };\n",
            "f(x: str) -> int = match x { \"b\" -> 1, _ -> 2 };\n",
        ),
        (
            "pat_float_lit",
            "f(x: f64) -> int = match x { 1.5 -> 1, _ -> 2 };\n",
            "f(x: f64) -> int = match x { 2.5 -> 1, _ -> 2 };\n",
        ),
        (
            "pat_range_kind",
            "f(x: int) -> int = match x { (0..=10) -> 1, _ -> 2 };\n",
            "f(x: int) -> int = match x { (0..<10) -> 1, _ -> 2 };\n",
        ),
        (
            "ty_range_kind",
            "type T = int[0..=10];\n",
            "type T = int[0..<10];\n",
        ),
        (
            "ty_range_bounds",
            "type T = int[0..];\n",
            "type T = int[_..=0];\n",
        ),
        (
            "expr_is_negated",
            "f(x: int) -> bool = x is int;\n",
            "f(x: int) -> bool = x is not int;\n",
        ),
        (
            "expr_range_kind",
            "f() -> int = 0..=10;\n",
            "f() -> int = 0..<10;\n",
        ),
        (
            "expr_range_end",
            "f() -> int = 0..=10;\n",
            "f() -> int = 0..;\n",
        ),
        (
            "arrow_partial",
            "type F = (a: int) -> int;\n",
            "type F = (a: int) ->? int;\n",
        ),
        (
            "arrow_param_name",
            "type F = (a: int) -> int;\n",
            "type F = (b: int) -> int;\n",
        ),
        (
            "record_pun_vs_lit",
            "f(x: int) -> int = { x: };\n",
            "f(x: int) -> int = { x: 1 };\n",
        ),
        (
            "call_pun_vs_lit",
            "f(x: int) -> int = g(x:);\n",
            "f(x: int) -> int = g(x: 1);\n",
        ),
        (
            "atom_apply_ty",
            "type A = #ok(int);\n",
            "type A = #ok(bool);\n",
        ),
        ("lit_types", "type A = 1;\n", "type A = 2;\n"),
        ("lit_rat_ty", "type A = 0.5r;\n", "type A = -1r;\n"),
        ("lit_float_ty", "type A = 1.5;\n", "type A = 2.5;\n"),
        ("lit_bool_ty", "type A = true;\n", "type A = false;\n"),
        ("lit_str_ty", "type A = \"a\";\n", "type A = \"b\";\n"),
        ("any_atom_vs_infer", "type A = #_;\n", "type A = _;\n"),
        (
            "named_type_arg",
            "type A = Box(T: int);\n",
            "type A = Box(U: int);\n",
        ),
        (
            "pat_rat_lit",
            "f(x: rat) -> int = match x { 0.5r -> 1, _ -> 2 };\n",
            "f(x: rat) -> int = match x { -1r -> 1, _ -> 2 };\n",
        ),
    ];
    for &(label, a, b) in distinct_pairs {
        assert_ne!(
            hash_src(a),
            hash_src(b),
            "export hash collision on case `{label}`:\n  A: {a}\n  B: {b}"
        );
    }

    // Multi-hop local helper chain (`leaf -> mid -> top -> pub api`): rename invariant!
    let chain_a = r#"
local step_one(x: int) -> int = x + 7;
local step_two(x: int) -> int = step_one(x) * 2;
local step_three(x: int) -> int = step_two(x) - 1;
api(n: int) -> int = step_three(n);
"#;
    let chain_b = r#"
api(n: int) -> int = renamed_c(n);
local renamed_c(q: int) -> int = renamed_b(q) - 1;
local renamed_a(p: int) -> int = p + 7;
local renamed_b(r: int) -> int = renamed_a(r) * 2;
"#;
    let chain_changed = r#"
local step_one(x: int) -> int = x + 8;
local step_two(x: int) -> int = step_one(x) * 2;
local step_three(x: int) -> int = step_two(x) - 1;
api(n: int) -> int = step_three(n);
"#;
    assert_eq!(hash_src(chain_a), hash_src(chain_b));
    assert_ne!(hash_src(chain_a), hash_src(chain_changed));

    // Mutually recursive local SCC (`even <-> odd`): rename AND declaration-order invariant!
    let scc_a = r#"
local is_even(n: int) -> bool = if n == 0 { true } else { is_odd(n - 1) };
local is_odd(n: int) -> bool = if n == 0 { false } else { is_even(n - 1) };
check(x: int) -> bool = is_even(x);
"#;
    let scc_b = r#"
local q_fn(m: int) -> bool = if m == 0 { false } else { p_fn(m - 1) };
local p_fn(k: int) -> bool = if k == 0 { true } else { q_fn(k - 1) };
check(x: int) -> bool = p_fn(x);
"#;
    let scc_changed = r#"
local is_even(n: int) -> bool = if n == 0 { true } else { is_odd(n - 1) };
local is_odd(n: int) -> bool = if n == 0 { true } else { is_even(n - 1) };
check(x: int) -> bool = is_even(x);
"#;
    assert_eq!(hash_src(scc_a), hash_src(scc_b));
    assert_ne!(hash_src(scc_a), hash_src(scc_changed));

    // Isomorphic mutual SCC + local overload group: rename + reorder invariant!
    let iso_a = r#"
local p1(n: int) -> int = if n == 0 { 1 } else { p2(n - 1) };
local p2(n: int) -> int = if n == 0 { 1 } else { p1(n - 1) };
local ov(x: int) -> int = x + 1;
local ov(x: f64) -> int = 2;
pub_go(k: int) -> int = p1(k) + ov(k);
"#;
    let iso_b = r#"
local q2(n: int) -> int = if n == 0 { 1 } else { q1(n - 1) };
local q1(n: int) -> int = if n == 0 { 1 } else { q2(n - 1) };
local mv(x: f64) -> int = 2;
local mv(x: int) -> int = x + 1;
pub_go(k: int) -> int = q1(k) + mv(k);
"#;
    assert_eq!(hash_src(iso_a), hash_src(iso_b));

    // Comprehensive local-helper expression/stmt/struct coverage for SCC ref collection (A3-26):
    let rich_a = r#"
local base_v = 10;
local struct LBox { x: int = base_v }
@pure
local helper_rich(a: int = base_v, b: int = 1) -> int {
    local sub(z: int) -> int = z + base_v;
    base_v.out <- a;
    r = { a:, y: sub(b) } with { y = -a };
    m = (a ~sub~ b) + r.y + r?.y + r::size + ([a, b])[0] + (a, b)[0];
    f = (k: int = base_v) -> k + m;
    e = (match a { n where n > base_v -> f(n), _ -> 0 }) else #err -> base_v;
    lp = for i in 0..=base_v where i > 0 { f(k:) };
    return e + lp + b.show(a:);
}
pub_entry(x: int) -> int = helper_rich(x);
"#;
    let rich_b = r#"
local renamed_v = 10;
local struct RBox { x: int = renamed_v }
@pure
local renamed_rich(a: int = renamed_v, b: int = 1) -> int {
    local inner(w: int) -> int = w + renamed_v;
    renamed_v.out <- a;
    rec = { a:, y: inner(b) } with { y = -a };
    mid = (a ~inner~ b) + rec.y + rec?.y + rec::size + ([a, b])[0] + (a, b)[0];
    lam = (k: int = renamed_v) -> k + mid;
    res = (match a { n where n > renamed_v -> lam(n), _ -> 0 }) else #err -> renamed_v;
    acc = for idx in 0..=renamed_v where idx > 0 { lam(k:) };
    return res + acc + b.show(a:);
}
pub_entry(x: int) -> int = renamed_rich(x);
"#;
    let rich_changed = rich_b.replace("local renamed_v = 10;", "local renamed_v = 11;");
    assert_ne!(hash_src(rich_a), zed_hash::Digest::ZERO);
    assert_eq!(hash_src(rich_a), hash_src(rich_b));
    assert_ne!(hash_src(rich_a), hash_src(&rich_changed));

    // Malformed pattern exercises `Pat::Error` in export hashing without panicking.
    let mut bad_i = StringInterner::new();
    let bad_p = parse_module(
        FileId(0),
        "f(x: int) -> int = match x { ) -> 1 };\n",
        &mut bad_i,
    );
    let _ = compute_unit_export_address(&bad_p.arena, &bad_p.top_decls, &bad_i);
}

#[test]
fn extracts_nested_imports_across_all_expr_subtrees_and_indexes_pin_batches() {
    let mut interner = StringInterner::new();
    let src = r#"
import top_a;
struct S {
    f: int = { import in_struct_def; in_struct_def.v }
}
go(p: int = { import in_param_def; in_param_def.v }) -> int {
    a = 1 + { import in_bin; in_bin.v };
    b = fn_call({ import in_call; in_call.v });
    c = ({ import in_recv; in_recv.v }).m({ import in_marg; in_marg.v });
    d = { k: { import in_rec; in_rec.v } } with { k = { import in_with; in_with.v } };
    e = ([{ import in_arr; in_arr.v }])[{ import in_idx; in_idx.v }];
    r = ({ import in_rng_s; in_rng_s.v })..=({ import in_rng_e; in_rng_e.v });
    open_r = if true { 0.. };
    pun_r = { a: };
    pun_c = fn_call(a:);
    i = ({ import in_is; in_is.v }) is int;
    x = ({ import in_inf_l; in_inf_l.v }) ~op~ ({ import in_inf_r; in_inf_r.v });
    m = match a { n where ({ import in_guard; in_guard.ok }) -> n, _ -> 0 };
    el = ({ import in_else_e; in_else_e.v }) else #err -> ({ import in_else_a; in_else_a.v });
    lam = (q: int = { import in_lam_d; in_lam_d.v }) -> ({ import in_lam_b; in_lam_b.v });
    lp = for it in ({ import in_for_iter; in_for_iter.xs }) where ({ import in_for_g; in_for_g.ok }) {
        ({ import in_for_body; in_for_body.v })
    };
    return a + b + c + d.k + e + r + x + m + el + lam(1) + lp + p;
}
checked(x: int) -> int { return x; } test {
    ({ import in_test_in; in_test_in.v }) -> ({ import in_test_out; in_test_out.v }),
}
"#;
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let specs = extract_all_imports_from_ast(&parsed.arena, &parsed.top_decls);
    let found: Vec<String> = specs
        .iter()
        .map(|s| format_dotted_path(&s.path, &interner))
        .collect();
    assert_eq!(
        found,
        vec![
            "top_a",
            "in_struct_def",
            "in_param_def",
            "in_bin",
            "in_call",
            "in_recv",
            "in_marg",
            "in_rec",
            "in_with",
            "in_arr",
            "in_idx",
            "in_rng_s",
            "in_rng_e",
            "in_is",
            "in_inf_l",
            "in_inf_r",
            "in_guard",
            "in_else_e",
            "in_else_a",
            "in_lam_d",
            "in_lam_b",
            "in_for_iter",
            "in_for_g",
            "in_for_body",
            "in_test_in",
            "in_test_out",
        ]
    );
    // Exercise `Stmt::Error` and invalid `DeclId` guard paths in `imports_walk`.
    let bad_stmt = parse_module(FileId(1), "g() -> int { = ; return 1; }\n", &mut interner);
    let _ = extract_all_imports_from_ast(&bad_stmt.arena, &bad_stmt.top_decls);
    assert!(
        extract_all_imports_from_ast(
            &zed_syntax::ast::AstArena::new(),
            &[zed_syntax::ast::DeclId(999)],
        )
        .is_empty()
    );

    // Exercise `PinFile::upsert_many` and `PinIndex` lookup/contains.
    let mut pf = PinFile::new();
    let d1 = zed_hash::Hasher::hash_str(zed_hash::Domain::Module, "one");
    let d2 = zed_hash::Hasher::hash_str(zed_hash::Domain::Module, "two");
    let d1_new = zed_hash::Hasher::hash_str(zed_hash::Domain::Module, "one_updated");
    pf.upsert_many(vec![
        (PinKind::Unit, "z.mod".to_owned(), d2),
        (PinKind::Unit, "a.mod".to_owned(), d1),
        (PinKind::Unit, "a.mod".to_owned(), d1_new),
    ]);
    assert_eq!(pf.entries.len(), 2);
    assert_eq!(pf.entries[0].key, "a.mod");
    assert_eq!(pf.entries[0].digest, d1_new);
    let idx = pf.index();
    assert!(idx.contains(&PinKind::Unit, "a.mod"));
    assert_eq!(idx.get(&PinKind::Unit, "z.mod").map(|e| e.digest), Some(d2));
    assert!(!idx.contains(&PinKind::Bytes, "a.mod"));
}

#[test]
fn string_interp_export_hash_imports_grants_and_unused_local_tracking() {
    // 1. Alpha-invariance under local-binder & local single-param renaming inside `${...}` holes,
    //    and sensitivity to literal text, hole expressions, public param names, and local helpers.
    let base_a = "\
local Utf8String(n: int) -> Utf8String = if n == 0 { \"z\" } else { \"n\" };
local wrap(n: int) -> Utf8String = \"w=${n}\";
pub_fmt(x: int, label: Utf8String) -> Utf8String = {
    tmp = label;
    \"item ${tmp}=${wrap(x)}\"
};
";
    let base_b = "\
local Utf8String(k: int) -> Utf8String = if k == 0 { \"z\" } else { \"n\" };
local fmt_inner(m: int) -> Utf8String = \"w=${m}\";
pub_fmt(x: int, label: Utf8String) -> Utf8String = {
    cur = label;
    \"item ${cur}=${fmt_inner(x)}\"
};
";
    let diff_pub_param = base_a
        .replace("x: int", "v: int")
        .replace("wrap(x)", "wrap(v)");
    let diff_lit = base_a.replace("item ", "row ");
    let diff_hole = base_a.replace("${wrap(x)}", "${wrap(x + 1)}");
    let diff_helper = base_a.replace("\"z\"", "\"zero\"");
    assert_eq!(hash_src(base_a), hash_src(base_b));
    assert_ne!(hash_src(base_a), hash_src(&diff_pub_param));
    assert_ne!(hash_src(base_a), hash_src(&diff_lit));
    assert_ne!(hash_src(base_a), hash_src(&diff_hole));
    assert_ne!(hash_src(base_a), hash_src(&diff_helper));

    // 2. Local `Utf8String` helper used solely via interpolation produces zero unused warnings.
    let mut interner = StringInterner::new();
    let prelude = zed_resolve::PreludeConfig::standard(&mut interner);
    let parsed = parse_module(FileId(0), base_a, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "local Utf8String used by interpolation must not trigger errors/unused warnings: {:?}",
        resolved.errors
    );

    // 3. Nested `import` extraction walks inside `${...}` holes.
    let imp_src = "f() -> Utf8String = \"hi ${{ import in_interp; in_interp.name }}\";\n";
    let imp_parsed = parse_module(FileId(1), imp_src, &mut interner);
    assert!(imp_parsed.errors.is_empty(), "{:?}", imp_parsed.errors);
    let specs = extract_all_imports_from_ast(&imp_parsed.arena, &imp_parsed.top_decls);
    let paths: Vec<String> = specs
        .iter()
        .map(|s| format_dotted_path(&s.path, &interner))
        .collect();
    assert_eq!(paths, vec!["in_interp"]);

    // 4. Capability grant scanning visits `${...}` holes inside string interpolation.
    let mut g_int = StringInterner::new();
    let g_src = "run() -> Utf8String = \"ts=${now()}\";\n";
    let g_parsed = parse_module(FileId(2), g_src, &mut g_int);
    assert!(g_parsed.errors.is_empty(), "{:?}", g_parsed.errors);
    let caps =
        zed_resolve::scan_unit_direct_capabilities(&g_parsed.arena, &g_parsed.top_decls, &g_int);
    assert!(
        caps.iter().any(|(d, u)| d == "run"
            && u.capability == zed_resolve::Capability::Port("Clock".to_owned())),
        "expected clock capability detected inside interpolation hole: {caps:?}"
    );

    // 5. Export hash of a unit/decl containing `${...}` is strictly invariant to whether
    //    `Utf8String` happens to be interned by an unrelated declaration.
    let solo_src = "f(x) = \"hi ${x}\";\n";
    let with_unrelated = "f(x) = \"hi ${x}\";\ng(y: Utf8String) = y;\n";
    let mut i_fresh = StringInterner::new();
    let p_solo = parse_module(FileId(3), solo_src, &mut i_fresh);
    assert!(p_solo.errors.is_empty(), "{:?}", p_solo.errors);
    assert!(i_fresh.get("Utf8String").is_none());
    let s_solo = zed_resolve::compute_export_summaries(&p_solo.arena, &p_solo.top_decls, &i_fresh);

    let mut i_other = StringInterner::new();
    let p_both = parse_module(FileId(4), with_unrelated, &mut i_other);
    assert!(p_both.errors.is_empty(), "{:?}", p_both.errors);
    assert!(i_other.get("Utf8String").is_some());
    let s_both = zed_resolve::compute_export_summaries(&p_both.arena, &p_both.top_decls, &i_other);

    let f_solo = s_solo.iter().find(|e| e.name == "f").map(|e| e.digest);
    let f_both = s_both.iter().find(|e| e.name == "f").map(|e| e.digest);
    assert!(f_solo.is_some());
    assert_eq!(f_solo, f_both);
}
