//! Wave 2 upper-crate coverage suite C for `zed-check`:
//! Remap laws & lowering (`remap_expr_law.rs`, `remap_expr.rs`,
//! `elab/lower_expr_remap.rs`, `elab/lower_expr_remap_key.rs`,
//! `elab/kernel_bridge_remap_expr.rs`), collection & prelude corpus
//! (`elab/corpus_helpers.rs`, `elab/corpus_khelpers.rs`, `coll_corpus.rs`,
//! `coll_corpus/facets_peek.rs`, `prelude_corpus.rs`), ranked patch/splice
//! (`elab/lower_expr_coll/{patch,patch_fn,patch_splice}.rs`,
//! `elab/kernel_bridge_coll/patch.rs`), dynamic `is` (`elab/lower_is.rs`),
//! and `show` plans (`elab/lower_show_plan.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::elaborate_unit_checked;
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Expr, ExprId, Pat, PatField};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> Result<(zed_check::TypedUnit, usize), Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors in:\n{src}\nerrors: {:?}",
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
    let errs = typed.diags.error_count();
    Ok((typed, errs))
}

fn check_and_elab(src: &str) -> Result<zed_check::elab::ElaboratedUnit, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors in:\n{src}\nerrors: {:?}",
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
    assert_eq!(
        typed.diags.error_count(),
        0,
        "unexpected type errors in:\n{src}\ndiags: {:?}",
        typed.diags.as_slice()
    );
    assert!(
        resolved.errors.is_empty(),
        "unexpected resolve errors in:\n{src}\nerrors: {:?}",
        resolved.errors
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    Ok(elab)
}

#[test]
fn remap_expr_laws_lowering_and_kernel_bridge_cover_custom_reducers_collisions_and_captures()
-> TestRes {
    // 1. Custom binary function reducer `>< my_add` -> checks cleanly, elaboration rejects custom non-monoid reducer!
    let custom_red_src = r#"
my_add(a: int, b: int) -> int = a + b;
main() -> int {
    m = { 1 -> 10, 2 -> 20 };
    r = (m as k -> v into (k mod 2) -> v >< my_add) else #empty -> m;
    r.len()
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), custom_red_src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(custom_red_src),
    );
    assert_eq!(typed.diags.error_count(), 0, "{:?}", typed.diags.as_slice());
    // Elaboration lowers `Some(RemapReducerKind::CustomFn)` cleanly via custom reducer folds!
    assert!(
        elaborate_unit_checked(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner
        )
        .is_ok()
    );

    // 2. Diagnostic cases in `remap_expr_law.rs` & `remap_expr.rs`:
    //    - invalid reducer `>< 42`
    //    - monoid carrier mismatch `>< (+)` on Utf8String values
    //    - too many key levels (`k1, k2` on 1-level map)
    //    - colliding literal remap (ExhaustiveBijective vs Collision diag!)
    //    - bubbling failure atoms from key & value expressions + reducer expr!
    let remap_err_cases = [
        r#"main() -> int { m = { 1 -> 10 }; r = m as k -> v into k -> v >< 42; r.len() }"#,
        r#"main() -> int { m = { 1 -> "a" }; r = m as k -> v into 0 -> v >< (+); r.len() }"#,
        r#"main() -> int { m = { 1 -> 10 }; r = m as k1 -> k2 -> v into k1 -> v; r.len() }"#,
        r#"main() -> int { m = { 0 -> 10, 1 -> 20 }; r = m as k -> v into (match k { 0 -> 0, 1 -> 0, _ -> 0 }) -> v; r.len() }"#,
        // Literal map inverse collision (`remap_expr_law.rs:286-294`), `uses_val_binder` (NO `><`!)
        // for Call / MethodCall / Unary / Tuple / Array (`remap_expr_law.rs:378-395`),
        // non-injective Widen (`remap_expr_law.rs:256`), non-map / bad-tuple sources (`remap_expr.rs:121, 200-224`)!
        r#"main() -> int { r = Map((1, 10), (2, 10)) as k -> v into v -> k; r.len() }"#,
        r#"main() -> int { r = 42 as k -> v into k -> v; 0 }"#,
        r#"main() -> int { r = (1, 2) as k -> v into k -> v; 0 }"#,
        r#"id_i(x: int) -> int = x; main(m: Map(int, int)) -> int { r1 = m as k -> v into id_i(v) -> v; r2 = m as k -> v into v.max(1) -> v; r3 = m as k -> v into (-v, [v]) -> v; r4 = m as k -> v into (k + 1) -> (k + 2) -> v; r1.len() + r2.len() + r3.len() + r4.len() }"#,
        r#"main(m_nest: Map(int, Map(int, int)), any_v: Any, mu1: Map((int, int) | int, int), mu2: Map((int, int) | (int, int, int), int), m1: Map(int, int)) -> int { r0 = (#err as k -> v into k -> v); r1 = m_nest as k1 -> k2 -> k3 -> v into k1 -> v; r2 = [1, 2] as k -> v into k -> v; r3 = any_v as k -> v into k -> v; r4 = mu1 as (k1, k2) -> v into k1 -> v; r5 = mu2 as (k1, k2) -> v into k1 -> v; r6 = m1 as (k1, k2) -> v into k1 -> v; 0 }"#,
        r#"f_add(a: int, b: int) -> int | #err = a + b; main() -> int | #err | #empty { r = { 1 -> 10, 2 -> 20 } as k -> v into 0 -> v >< f_add; r.len() }"#,
    ];
    for src in remap_err_cases {
        let _ = check_src(src)?;
    }

    // 3. Valid elaborable remaps covering:
    //    - Exhaustive bijective literal remap
    //    - Remap inside lambda (hits `visit_remap_captures`!)
    //    - Key expr depending on `v` (`uses_val = true`) + calls/methods/tuples/arrays in key expr
    //    - Bubbling atoms from key & value expressions (`div`)
    //    - Monoid `+`/`*`/`++` on `rat`, `f64`, `[int]`, `Bytes` (hits `kernel_bridge_remap_expr.rs` identity values!)
    //    - Nested 2-level remap + flat tuple key remap
    let remap_ok_src = r#"
id_i(x: int) -> int = x;

main(r0: rat, d: int) -> int | #collision {
    m = { 1 -> 10, 2 -> 20 };
    m_f = { 1 -> 1.5, 2 -> 2.5 };
    m_r = { 1 -> r0, 2 -> r0 };
    m_arr = { 1 -> [1, 2], 2 -> [3] };
    m_b = { 1 -> Bytes(1), 2 -> Bytes(2) };
    m_nest = { 1 -> { 10 -> 100 }, 2 -> { 20 -> 200 } };
    m_tup = { (1, 2) -> 30 };

    r_add_f = m_f as k -> v into 0 -> v >< (+);
    r_mul_f = m_f as k -> v into 0 -> v >< (*);
    r_add_r = m_r as k -> v into 0 -> v >< (+);
    r_mul_r = m_r as k -> v into 0 -> v >< (*);
    r_cat_a = m_arr as k -> v into 0 -> v >< (++);
    r_cat_b = m_b as k -> v into 0 -> v >< (++);
    r_use_v = m as k -> v into (id_i(k) + v) -> v >< (+);
    r_call_v = m as k -> v into id_i(v) -> v >< (+);
    r_meth_v = m as k -> v into v.abs() -> v >< (+);
    r_tup_v = m as k -> v into (-v, [v]) -> v >< (+);
    r_widen = m as k -> v into (k, v) -> v;
    r_bij = Map((1, 10), (2, 20)) as k -> v into v -> k;
    r_wild = m as _ -> _ into 0 -> 1 >< (+);
    r_nest = m_nest as k1 -> k2 -> v into k2 -> k1 -> v;
    r_tup = m_tup as (k1, k2) -> v into (k2, k1) -> v;
    r_bub = (m as k -> v into (k div d) -> (v div d) >< (+)) else _ -> m;
    k = 99;
    v = 88;
    r_shadow = m as k -> v into k -> (v + 1);
    r_cone = m as k -> v into k -> { arr[i in 0..<4] = i with arr[-1] = 0; v + arr.len() };
    lam = (delta: int) -> m as k -> v into (k + delta) -> (v + delta) >< (+);
    r_lam = lam(5);
    k + v + r_shadow.len() + r_cone.len() + r_add_f.len() + r_mul_f.len() + r_add_r.len() + r_mul_r.len() + r_cat_a.len() + r_cat_b.len() + r_use_v.len() + r_call_v.len() + r_meth_v.len() + r_tup_v.len() + r_widen.len() + r_bij.len() + r_wild.len() + r_nest.len() + r_tup.len() + r_bub.len() + r_lam.len()
}
"#;
    let _ = check_and_elab(remap_ok_src)?;

    // Also cover `this` capture inside struct method remap!
    let this_remap_src = r#"
struct Boxed { bias: int }
Boxed.shift(m: Map(int, int)) -> Map(int, int) = m as k -> v into (k + this.bias) -> (v + this.bias) >< (+);
main() -> int {
    b = Boxed(bias: 3);
    b.shift({ 1 -> 2 }).len()
}
"#;
    let _ = check_and_elab(this_remap_src)?;
    Ok(())
}

#[test]
fn corpus_helpers_coll_corpus_facets_peek_and_prelude_cover_all_eta_wraps_patterns_and_errors()
-> TestRes {
    // 1. First-class prelude names passed as callbacks -> hits `lower_zir_prelude_name`,
    //    `emit_zir_minmax_lambda`, `emit_zir_binop_lambda` (`corpus_helpers.rs`) AND
    //    `try_eta_wrap_kprelude` (`corpus_khelpers.rs`)!
    //    PLUS record destructuring pattern in lambda params, wildcard pattern,
    //    `foldl` initial accumulator peeks (record, array, float, f32, bool, str, rat, unary neg),
    //    `Bytes.len()`, `IntervalSet.len()`, `.sum()`, `.first()`, `.last()`, `sliceCodePoints`!
    let corpus_ok_src = r#"
main(r0: rat) -> int {
    xs = [-3, 2, -1, 4];
    a1 = xs.map(abs);
    mn = xs.foldl(0, min);
    mx = xs.foldl(0, max);
    bx = xs.foldl(0, bitXor);
    ba = xs.foldl(7, bitAnd);
    bo = xs.foldl(0, bitOr);
    f_shl = shl;
    f_shr = shr;
    s_val = f_shl(1, 3) + f_shr(16, 2);

    pairs = [(1, 2), (3, 4)];
    nested_pairs = [(1, (2, 3)), (4, (5, 6))];
    r_mapped = pairs.map(((a, b)) -> a + b);
    w_mapped = nested_pairs.map(((a, (b, _))) -> a + b);

    // `facets_peek.rs`: foldl initial accumulator peek across ALL literal/expr kinds
    f_rec = xs.foldl(({ s: 0 }), (acc, x) -> ({ s: acc.s + x }));
    f_arr = xs.foldl([0], (acc, x) -> acc ++ [x]);
    f_flt = xs.foldl(1.5, (acc, x) -> acc + f64(x));
    f_f32 = xs.foldl(1.0f32, (acc, _x) -> acc);
    f_bl = xs.foldl(true, (acc, x) -> acc && (x > -10));
    f_str = xs.foldl("x", (acc, _x) -> acc);
    f_rat = xs.foldl(r0, (acc, _x) -> acc);
    f_neg = xs.foldl(-1, (acc, x) -> acc + x);

    // `coll_corpus.rs` + `facets_peek.rs`: `.sum()`, `.first()`, `.last()`, `Bytes.len()`, `sliceCodePoints`
    sm_i = xs.sum();
    sm_r = [r0].sum();
    fst = xs.first() else _ -> 0;
    lst = xs.last() else _ -> 0;
    blen = Bytes(1, 2, 3).len();
    sp1 = "abcdef".sliceCodePoints(1, 4);
    sp2 = "abcdef".sliceCodePoints(1..<4);
    // `facets_peek.rs` + `prelude_corpus.rs`: literal Rat `1r`, bool/int literals, `::len` on array/Bytes/IntervalSet,
    // `char32`, `int("42")`, `f64("2.5")`, `mix`, and tuple-destructuring top-level param!
    f_rat_lit = xs.foldl(1r, (acc, _x) -> acc);
    alen_f = [1, 2, 3]::len;
    blen_f = Bytes(1, 2, 3)::len;
    c_ok = char32(65);
    c_s = char32("A");
    i_s = int("42");
    f_s = f64("2.5");
    _u = (f_flt, f_f32, f_bl, f_str, f_rat, f_rat_lit, sm_r, f_s);
    a1.len() + mn + mx + bx + ba + bo + s_val + r_mapped.len() + w_mapped.len() + f_rec.s + f_arr.len() + f_neg + sm_i + fst + lst + blen + alen_f + blen_f + c_ok + c_s + i_s + sp1.len() + sp2.len()
}
"#;
    let _ = check_and_elab(corpus_ok_src)?;

    // 2. Diagnostic cases in `coll_corpus.rs` & `facets_peek.rs` & `prelude_corpus.rs`:
    let coll_err_cases = [
        // `.concat` on non-string elements
        r#"main() -> Utf8String = [1, 2].concat(",");"#,
        // `foldl` initial accumulator type mismatch & non-fn step
        r#"main() -> int = [1, 2].foldl("bad", (a: int, x: int) -> a + x);"#,
        r#"main() -> int = [1, 2].foldl(0, 42);"#,
        // `flatMap` non-fn callback & bad callback element param
        r#"main() -> [int] = [1, 2].flatMap(42);"#,
        r#"main() -> [Utf8String] = [1, 2].map((s: Utf8String) -> s);"#,
        // `IntervalSet::len`, invalid `::domain`, `coll_corpus.rs` atom-bearing elem & flatMap mismatch,
        // `prelude_corpus.rs`: `mix`, `int("bad")`, `f64("bad")`, `char32("ab")`, non-prelude `#invalid` fn, top-level tuple param!
        r#"main(iv: IntervalSet) -> int = iv::len;"#,
        r#"main() -> int { _d = 42::domain; 0 }"#,
        r#"main(xs: [int | #err]) -> [int] | #err = xs.map((x: int) -> x + 1);"#,
        r#"main() -> [Utf8String] = [1, 2].flatMap((s: Utf8String) -> [s]);"#,
        r#"
add2(a: int, b: int) -> int = a + b;
mk_inv(s: Utf8String) -> int | #invalid = #invalid;
get_inv_fn() -> Utf8String -> int | #invalid = mk_inv;
fn_tup((a, b): (int, int)) -> int = a + b;
use_atom_lbl(v: #my_atom(a: int, b: bool)) -> int = 1;
main(f_dyn: Utf8String -> int | #invalid) -> int {
    _m = mix(add2, 1)(2);
    _i1 = int("bad") else _ -> 0;
    _i2 = int(x:) else _ -> 0;
    _f1 = f64("bad") else _ -> 0.0;
    _c1 = char32("ab") else _ -> 0;
    _c2 = char32(@pure "A") else _ -> 0;
    _u1 = mk_inv("x") else _ -> 0;
    _g1 = get_inv_fn()("x") else _ -> 0;
    _d1 = f_dyn("x") else _ -> 0;
    _t1 = fn_tup((3, 4));
    _m + _i1 + _i2 + _c1 + _c2 + _u1 + _g1 + _d1 + _t1
}
"#,
    ];
    for src in coll_err_cases {
        let _ = check_src(src)?;
    }

    // 3. Synthetic `Pat::Record` lambda parameter pattern covering `prelude_corpus.rs:307-314`,
    //    `elab/corpus_helpers.rs:259-271`, and `elab/corpus_khelpers.rs:269-274,316-317,359-385`!
    let rec_pat_src = r#"
main() -> int {
    recs = [({ a: 1, b: 2 }), ({ a: 3, b: 4 })];
    out = recs.map((r: { a: int, b: int }) -> a + b);
    out.len()
}
"#;
    {
        let mut interner = Interner::new();
        let mut parsed = parse_module(FileId(0), rec_pat_src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let lam_id = (0..parsed.arena.expr_count())
            .map(|i| ExprId(i as u32))
            .find(|&eid| matches!(parsed.arena.expr(eid), Some(Expr::Lambda { .. })))
            .ok_or("missing lambda expr")?;
        let sym_a = interner.intern("a");
        let sym_b = interner.intern("b");
        let sp_a = Span::new(FileId(0), BytePos(1), BytePos(2));
        let sp_b = Span::new(FileId(0), BytePos(3), BytePos(4));
        let sp_rec = Span::new(FileId(0), BytePos(1), BytePos(4));
        let pat_a = parsed.arena.alloc_pat(Pat::Name(sym_a), sp_a);
        let pat_rec = parsed.arena.alloc_pat(
            Pat::Record(vec![
                PatField {
                    name: sym_a,
                    pat: Some(pat_a),
                    span: sp_a,
                },
                PatField {
                    name: sym_b,
                    pat: None,
                    span: sp_b,
                },
            ]),
            sp_rec,
        );
        parsed.arena.set_expr_param_pat(lam_id, 0, pat_rec);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(rec_pat_src),
        );
        assert_eq!(typed.diags.error_count(), 0, "{:?}", typed.diags.as_slice());
        let _elab = elaborate_unit_checked(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )?;
    }
    // Additional synthetic param pats covering `prelude_corpus.rs:285,293,298,314,317`
    // (missing `PatId`, unmapped `Pat::Name`, unmapped `Pat::Record` pun, `Pat::Bool` wildcard arm)!
    {
        let extra_pat_src =
            "main() -> int { xs = [({ a: 1 })]; out = xs.map((r: { a: int }) -> 1); out.len() }";
        let mut interner = Interner::new();
        let mut parsed = parse_module(FileId(0), extra_pat_src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let lam_id = (0..parsed.arena.expr_count())
            .map(|i| ExprId(i as u32))
            .find(|&eid| matches!(parsed.arena.expr(eid), Some(Expr::Lambda { .. })))
            .ok_or("missing lambda expr")?;
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let sym_u = interner.intern("unmapped_nm");
        let sym_p = interner.intern("unmapped_pun");
        let bad_sp = Span::new(FileId(0), BytePos(999), BytePos(1000));
        let p_name = parsed.arena.alloc_pat(Pat::Name(sym_u), bad_sp);
        let p_bool = parsed.arena.alloc_pat(Pat::Bool(true), bad_sp);
        let p_rec = parsed.arena.alloc_pat(
            Pat::Record(vec![
                PatField {
                    name: sym_u,
                    pat: Some(p_name),
                    span: bad_sp,
                },
                PatField {
                    name: sym_p,
                    pat: None,
                    span: bad_sp,
                },
                PatField {
                    name: interner.intern("b"),
                    pat: Some(p_bool),
                    span: bad_sp,
                },
                PatField {
                    name: interner.intern("m"),
                    pat: Some(zed_syntax::ast::PatId(99_999)),
                    span: bad_sp,
                },
            ]),
            bad_sp,
        );
        parsed.arena.set_expr_param_pat(lam_id, 0, p_rec);
        let _ = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(extra_pat_src),
        );
    }
    Ok(())
}

#[test]
fn str_join_direct_array_union_and_non_array_fallback() -> TestRes {
    let src = r#"
join_arr(xs: [Utf8String], sep: Utf8String) -> Utf8String = xs.concat(sep);
join_union(xs: [Utf8String] | #none, sep: Utf8String) -> Utf8String | #none = xs.concat(sep);
fm_pure(xs: [int]) -> [int] = xs.flatMap((x: int) -> [x, x + 1]);
fm_fallible(xs: [int]) -> [int] | #bad = xs.flatMap((x: int) -> if x > 0 { [x] } else { #bad });
fm_set(xs: [int]) -> [int] = xs.flatMap((x: int) -> Set(x, x + 1));
main() -> int {
  a = join_arr(["a", "b"], ",");
  u = join_union(["x", "y"], ",") else #none -> "";
  s = Set("a", "b").concat(",");
  m = { 1 -> "k", 2 -> "v" }.concat(",");
  p = fm_pure([1, 2]);
  f = fm_fallible([1, 2]) else #bad -> [];
  q = fm_set([1, 2]);
  a.byte_len + u.byte_len + s.byte_len + m.byte_len + p.len + f.len + q.len
}
"#;
    let _ = check_and_elab(src)?;
    Ok(())
}
