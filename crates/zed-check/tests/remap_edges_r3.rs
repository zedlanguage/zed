//! Edge-case, negative-path, literal-inverse, tupled `as`/`into`, and
//! exhaustive `lower_cert_to_zir` coverage tests for `remap-check`,
//! `group-check`, and `remap-zir` (`R3-02a`).

use std::error::Error;

use zed_check::{
    LevelNameSource, TypeEnv, check_as_into_source, check_module_source, infer_nested_morphism,
    lower_as_into_to_zir_and_kernel, parse_as_into_clause, peel_morphism_levels,
    propagate_level_names, type_empty_level_filter,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_zir::{EmptyLevelPolicy, RemapMoveKind};

type TestRes = Result<(), Box<dyn Error>>;

fn int_v(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn fam_of(pairs: Vec<(Value, Value)>) -> Value {
    Value::Family(pairs.into_iter().collect())
}

#[test]
fn remap_edge_arities_literal_const_types_affine_guarantee_and_atom_bubbling() -> TestRes {
    let mut interner = Interner::new();
    // Positive edge cases: method syntax `.inverse()`/`.image()`, identity `.rekey(k -> k)`,
    // 2-arg key lambda, 1-arg val lambda in `reindex`, Set `.where`, empty array & fixed array
    // affine guarantee, literal maps with bool/string/atom/unit/tuple/neg-int values,
    // dynamic `.inverse` fallback, and 1-arg `discardTopDown`.
    let ok_src = r#"
@unique(id, 42)
struct Item {
    id: int,
}

ok_edges(m: Map(int, int), s: Set(int), nested: Map(int, Map(int, int | #err)), x: int) -> int = {
    local r_id = m.rekey(k -> k);
    local r_2 = m.rekey((k, v) -> k + 1);
    local r_3 = reindex(m, k -> k + 2, v -> v * 2);
    local arr_aff = [10, 20].rekey(k -> 2 * k + 1);
    local empty_r = [].rekey(k -> k);
    local inv_u = Map((1, ()), (2, true), (3, "hi"), (4, #tag), (5, -7), (6, (1, false))).inverse;
    local inv_m = Map((1, 10), (2, 20)).inverse();
    local img_m = m.image();
    local inv_dyn = Map((1, x)).inverse else #collision -> Map();
    local pair = (1, 10);
    local inv_p = Map(pair).inverse else #collision -> Map();
    local s_filt = s.where(v -> v > 0);
    local td1 = discardTopDown(nested, v -> v is not #err);
    local w_div = m.where(v -> (10 / v) > 0);
    local w_div_v = (w_div[1] else #notFound -> 0) else #divByZero -> 0;
    local m_atom = (if x > 0 { m } else { #oops }).image else #oops -> Set();
    _ = (r_id, r_2, r_3, arr_aff, empty_r, inv_u, inv_m, img_m, inv_dyn, inv_p, s_filt, td1, w_div, w_div_v, m_atom);
    0
};
"#;
    let (_, res, typed) = check_module_source(FileId(0), ok_src, &mut interner);
    assert!(res.errors.is_empty(), "resolve errs: {:?}", res.errors);
    assert!(
        !typed.has_errors(),
        "unexpected type errs: {:?}",
        typed.diags.as_slice()
    );

    // Exercise literal collision across unit/bool/string/atom/tuple values (`ConstLit::to_witness_val`).
    let lit_cols = r#"
c_unit() = Map((1, ()), (2, ())).inverse;
c_bool() = Map((1, true), (2, true)).inverse;
c_str() = Map((1, "a"), (2, "a")).inverse;
c_atom() = Map((1, #x), (2, #x)).inverse;
c_tup() = Map((1, (1, 2)), (2, (1, 2))).inverse;
"#;
    let (_, _, ty_cols) = check_module_source(FileId(0), lit_cols, &mut interner);
    let col_diags = ty_cols.diags.as_slice();
    assert_eq!(
        col_diags.len(),
        5,
        "expected exactly 5 literal collision diagnostics, got: {col_diags:?}"
    );
    let mut col_spans: Vec<(u32, u32)> = col_diags
        .iter()
        .map(|d| {
            assert_eq!(d.code, "E_REMAP_COLLISION", "unexpected code: {d:?}");
            let sp = d.labels.first().map(|l| l.span);
            assert!(
                sp.is_some_and(|s| s.start < s.end),
                "non-empty primary span required: {d:?}"
            );
            sp.map_or((0, 0), |s| (s.start.0, s.end.0))
        })
        .collect();
    col_spans.sort_unstable();
    col_spans.dedup();
    assert_eq!(
        col_spans.len(),
        5,
        "each literal collision must point to its own distinct site"
    );

    // Positive edge cases that previously lived inside the bundled negative block.
    let edge_ok_src = r#"
@unique(id:)
struct PunAttr { id: int }
ok_misc(v: Vec(int)) = {
    local j = classes([]);
    local k = classes(#err);
    local n = v.rekey(k -> k + 1);
    local g_single = [10, 20].group(x -> 0);
    _ = (j, k, n, g_single);
    0
};
"#;
    let (_, _, ty_edge_ok) = check_module_source(FileId(0), edge_ok_src, &mut interner);
    assert!(
        !ty_edge_ok.has_errors(),
        "positive edge cases must check cleanly: {:?}",
        ty_edge_ok.diags.as_slice()
    );

    // Isolated negative edge cases: every single case asserts its exact diagnostic
    // code and a non-empty span pointing into the failing expression.
    let bad_cases: [(&str, &str, &str); 12] = [
        (
            "rekey_zero_args",
            "f(m: Map(int, int)) = m.rekey();",
            "E_ARITY_MISMATCH",
        ),
        (
            "rekey_punned_fn",
            "f(m: Map(int, int)) = { local g = (k: int) -> k + 1; m.rekey(g:) };",
            "E_REMAP_UNPROVED_INJECTIVE",
        ),
        (
            "rekey_non_fn_arg",
            "f(m: Map(int, int)) = m.rekey(42);",
            "E_INVALID_OPERATOR",
        ),
        (
            "rekey_unannotated_named_fn",
            "plain_fn(k: int) -> int = k + 1;\nf(m: Map(int, int)) = m.rekey(plain_fn);",
            "E_REMAP_UNPROVED_INJECTIVE",
        ),
        (
            "group_zero_args",
            "f(m: Map(int, int)) = m.group();",
            "E_ARITY_MISMATCH",
        ),
        (
            "where_zero_args",
            "f(m: Map(int, int)) = m.where();",
            "E_ARITY_MISMATCH",
        ),
        (
            "map_zero_args",
            "f(m: Map(int, int)) = m.map();",
            "E_ARITY_MISMATCH",
        ),
        ("classes_zero_args", "f() = classes();", "E_ARITY_MISMATCH"),
        (
            "classes_non_pair_elems",
            "f() = classes([1, 2]);",
            "E_INVALID_OPERATOR",
        ),
        (
            "classes_triple_elems",
            "f() = classes([(1, 2, 3)]);",
            "E_INVALID_OPERATOR",
        ),
        ("reindex_zero_args", "f() = reindex();", "E_NOT_CALLABLE"),
        (
            "non_finite_range_rekey",
            "f() = (0..).rekey(k -> k + 1);",
            "E_NON_FINITE_OP",
        ),
    ];
    for (label, src, expected_code) in bad_cases {
        let (_, _, ty_case) = check_module_source(FileId(0), src, &mut interner);
        let hit = ty_case
            .diags
            .as_slice()
            .iter()
            .find(|d| d.code == expected_code);
        assert!(
            hit.is_some(),
            "case `{label}` expected `{expected_code}`, got: {:?}",
            ty_case.diags.as_slice()
        );
        if let Some(d) = hit {
            let sp = d.labels.first().map(|l| l.span);
            assert!(
                sp.is_some_and(|s| s.start < s.end && (s.end.0 as usize) <= src.len()),
                "case `{label}` emitted invalid primary span {sp:?}"
            );
        }
    }

    // `type_empty_level_filter` on scalar and flat map, plus `propagate_level_names` with `Explicit("_")`.
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    assert_eq!(
        type_empty_level_filter(&mut env, int_ty, EmptyLevelPolicy::PreserveEmpty, false),
        int_ty
    );
    let flat_m = env.arena.map(int_ty, int_ty);
    let _ = type_empty_level_filter(&mut env, flat_m, EmptyLevelPolicy::DropExplicit, false);
    let (peeled, _) = peel_morphism_levels(&mut env.arena, int_ty, 2);
    assert!(peeled.is_empty());
    // Exercise dynamic `.inverse` fallback variants (dynamic key, empty Map, non-Map call, non-2-tuple,
    // non-Name callee, user-shadowed Map), `@unique` on non-struct, `@unique(..., #transactional)`
    // refusing omitted `#collision`, union-guarantee affine rekey, and `check_truncate_conservation`.
    let dyn_inv_src = r#"
@unique(id)
not_a_struct() -> int = 0;

@unique(email, #transactional)
struct Account { email: String }

must_fail_no_collision(accts: Set(Account)) -> Map(String, Account) =
    accts.rekey(a -> a.email);

get_m() -> Map(int, int) = Map((1, 10));
dyn_invs(x: int) -> int = {
    local p = (1, 10);
    local a = Map((x, 1)).inverse else #collision -> Map();
    local b = Map().inverse;
    local c = get_m().inverse else #collision -> Map();
    local d = Map(p:).inverse else #collision -> Map();
    local e = Map(1).inverse else #collision -> Map();
    local f = ((y: int) -> Map((1, y)))(1).inverse else #collision -> Map();
    local g = Map((1, 2, 3)).inverse else #collision -> Map();
    local h = Map((1, 10), (2, 20)).rekey(k -> 2 * k + 1);
    _ = (a, b, c, d, e, f, g, h);
    0
};
"#;
    let (_, _, ty_dyn) = check_module_source(FileId(0), dyn_inv_src, &mut interner);
    assert!(ty_dyn.has_errors());

    let shadow_map_src = r#"
Map(m: Map(int, int)) -> Map(int, int) = m;
shadow_inv(m: Map(int, int)) -> Map(int, int) | #collision = Map(m).inverse;
"#;
    let (_, _, ty_shadow) = check_module_source(FileId(0), shadow_map_src, &mut interner);
    assert!(!ty_shadow.has_errors(), "{:?}", ty_shadow.diags.as_slice());

    let iv_2_5 = env.arena.int_interval(zed_domains::Interval::closed(
        zed_domains::Bound::Finite(Int::from(2)),
        zed_domains::Bound::Finite(Int::from(5)),
    ));
    let _ = zed_check::check_truncate_conservation(
        &mut env,
        &interner,
        None,
        int_ty,
        iv_2_5,
        false,
        zed_span::Span::synthetic(),
    );

    assert_eq!(
        propagate_level_names(&[LevelNameSource::Explicit("_".to_string())]),
        vec!["_"]
    );
    Ok(())
}

#[test]
fn tupled_as_into_multi_level_reducers_and_parse_error_paths() -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let (int_ty, never, str_ty, bool_ty) = (
        env.arena.int_ty,
        env.arena.never,
        env.arena.str_ty,
        env.arena.bool_ty,
    );

    // 1. Tupled input & output on `Map((int, int), int)`.
    let pair_ty = env.arena.tuple([int_ty, int_ty]);
    let tup_map = env.arena.map(pair_ty, int_ty);
    let ck_tup = check_as_into_source(
        FileId(0),
        "m as (r, c) -> v into (c, r) -> v",
        tup_map,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_tup.diags.is_empty(), "{:?}", ck_tup.diags);
    assert_eq!(ck_tup.move_kind, RemapMoveKind::Repack);

    // 2. Tupled input on nested `Map(int, Map(int, int))` + 1-key identity `m as k -> v into k -> v + 1`.
    let mat2 = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let ck_nested_tup = check_as_into_source(
        FileId(0),
        "m as (r, c) -> v into c -> r -> v",
        mat2,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_nested_tup.diags.is_empty());

    let flat = infer_nested_morphism(&mut env.arena, &[(never, int_ty)], int_ty, true);
    let ck_id = check_as_into_source(
        FileId(0),
        "m as k -> v into k -> v + 1",
        flat,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_id.diags.is_empty());
    let elab_id = lower_as_into_to_zir_and_kernel(&ck_id, &env.arena, &mut interner)?;
    assert_eq!(
        elab_id.eval_on(fam_of(vec![(int_v(1), int_v(10))]), &mut interner)?,
        fam_of(vec![(int_v(1), int_v(11))])
    );

    // 3. 3-level nested map reduced into 2-level with `*`, `++`, `and`, `or`, plus 2-level unreduced drop.
    let cube_int = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let ck_mul = check_as_into_source(
        FileId(0),
        "m as a -> b -> c -> v into a -> b -> v >< (*)",
        cube_int,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_mul.diags.is_empty(), "{:?}", ck_mul.diags);
    let elab_mul = lower_as_into_to_zir_and_kernel(&ck_mul, &env.arena, &mut interner)?;
    let cube_val = fam_of(vec![(
        int_v(1),
        fam_of(vec![(
            int_v(2),
            fam_of(vec![(int_v(3), int_v(4)), (int_v(4), int_v(5))]),
        )]),
    )]);
    assert_eq!(
        elab_mul.eval_on(cube_val, &mut interner)?,
        fam_of(vec![(int_v(1), fam_of(vec![(int_v(2), int_v(20))]))])
    );

    // Exercise `++`, `and`, `or` reducers on 2-level maps and multi-level unreduced truncate.
    let mat_str = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        str_ty,
        true,
    );
    let ck_cat = check_as_into_source(
        FileId(0),
        "m as i -> j -> v into i -> v >< (++)",
        mat_str,
        &mut env,
        &mut interner,
    )?;
    let _ = lower_as_into_to_zir_and_kernel(&ck_cat, &env.arena, &mut interner)?;

    let mat_bool = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        bool_ty,
        true,
    );
    let ck_and = check_as_into_source(
        FileId(0),
        "m as i -> j -> v into i -> v >< (&&)",
        mat_bool,
        &mut env,
        &mut interner,
    )?;
    let _ = lower_as_into_to_zir_and_kernel(&ck_and, &env.arena, &mut interner)?;
    let ck_or = check_as_into_source(
        FileId(0),
        "m as i -> j -> v into i -> v >< (||)",
        mat_bool,
        &mut env,
        &mut interner,
    )?;
    let _ = lower_as_into_to_zir_and_kernel(&ck_or, &env.arena, &mut interner)?;

    let ck_drop2 = check_as_into_source(
        FileId(0),
        "m as a -> b -> c -> v into a -> v",
        cube_int,
        &mut env,
        &mut interner,
    )?;
    assert!(!ck_drop2.diags.is_empty());

    // Rejected non-injective repack and widen.
    let ck_bad_repack = check_as_into_source(
        FileId(0),
        "m as k -> v into k * k -> v",
        flat,
        &mut env,
        &mut interner,
    )?;
    assert!(!ck_bad_repack.diags.is_empty());
    let ck_bad_widen = check_as_into_source(
        FileId(0),
        "m as k -> v into k * k -> k * k -> v",
        flat,
        &mut env,
        &mut interner,
    )?;
    assert!(!ck_bad_widen.diags.is_empty());

    // Nested parens/brackets, split-outer-parens `(k + 1) + (k + 2)`, empty binder, and lex error in `group_parse.rs`.
    let ck_paren = check_as_into_source(
        FileId(0),
        "m as k -> v into (k + 1) + (k + 2) -> [v, k]",
        flat,
        &mut env,
        &mut interner,
    )?;
    assert!(!ck_paren.level_names.is_empty());

    // `lower_as_into_to_zir_and_kernel` when `cert` is `None`, plus 1-key reduced & unsupported reducer refusal.
    let mut ck_no_cert = ck_id.clone();
    ck_no_cert.cert = None;
    let _ = lower_as_into_to_zir_and_kernel(&ck_no_cert, &env.arena, &mut interner)?;
    let mut ck_1k_red = ck_id;
    ck_1k_red.move_kind = RemapMoveKind::Truncate { reduced: true };
    ck_1k_red.clause.reduced_op = Some("+".to_string());
    let _ = lower_as_into_to_zir_and_kernel(&ck_1k_red, &env.arena, &mut interner)?;
    ck_1k_red.clause.reduced_op = Some("custom".to_string());
    assert!(matches!(
        lower_as_into_to_zir_and_kernel(&ck_1k_red, &env.arena, &mut interner),
        Err(zed_check::ElabError::UnsupportedExpr { .. })
    ));

    // Parse & arity error paths for `group_parse.rs` and `group_as_into.rs`.
    for ok_clause in [
        "m as k -> v into (k + 1) -> v",
        "m as k -> v into a::b -> v",
        "m as k -> v into a b: k -> v",
        "m as k -> v into :k -> v",
        "m as k -> v into a-b: k -> v",
    ] {
        let parsed_ok = parse_as_into_clause(FileId(0), ok_clause, &mut interner)?;
        assert_eq!(parsed_ok.into_keys.len(), 1);
        assert!(parsed_ok.into_keys[0].label.is_none());
    }
    for bad in [
        "m as  into k -> v",
        "m as  -> v into k -> v",
        "m as k into k -> v",
        "m as k -> v into k",
        "m as 123 -> v into k -> v",
        "m as (k) -> v into k -> v",
        "m as (a, 123) -> v into a -> v",
        "m as k -> v into (k -> v",
        "m as ` -> v into k -> v",
    ] {
        assert!(
            parse_as_into_clause(FileId(0), bad, &mut interner).is_err(),
            "expected err for `{bad}`"
        );
    }
    assert!(
        check_as_into_source(
            FileId(0),
            "m as (a, b) -> v into a -> v",
            int_ty,
            &mut env,
            &mut interner
        )
        .is_err()
    );
    assert!(
        check_as_into_source(
            FileId(0),
            "m as (a, b, c) -> v into a -> v",
            tup_map,
            &mut env,
            &mut interner
        )
        .is_err()
    );
    assert!(
        check_as_into_source(
            FileId(0),
            "m as a -> b -> v into a -> v",
            flat,
            &mut env,
            &mut interner
        )
        .is_err()
    );
    assert!(
        check_as_into_source(
            FileId(0),
            "m as k -> v into k + -> v",
            flat,
            &mut env,
            &mut interner
        )
        .is_err()
    );
    assert_eq!(
        propagate_level_names(&[LevelNameSource::Explicit("_".to_string())]),
        vec!["_"]
    );
    Ok(())
}
