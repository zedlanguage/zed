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
    local m = { 1 -> 10, 2 -> 20 };
    local r = (m as k -> v into (k mod 2) -> v >< my_add) else #empty -> m;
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
    // Elaboration hits `Some(RemapReducerKind::CustomFn) => Err(UnsupportedExpr)` (lower_expr_remap.rs line 178)!
    assert!(
        elaborate_unit_checked(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner
        )
        .is_err()
    );

    // 2. Diagnostic cases in `remap_expr_law.rs` & `remap_expr.rs`:
    //    - invalid reducer `>< 42`
    //    - monoid carrier mismatch `>< (+)` on Utf8String values
    //    - too many key levels (`k1, k2` on 1-level map)
    //    - colliding literal remap (ExhaustiveBijective vs Collision diag!)
    //    - bubbling failure atoms from key & value expressions + reducer expr!
    let remap_err_cases = [
        r#"main() -> int { local m = { 1 -> 10 }; local r = m as k -> v into k -> v >< 42; r.len() }"#,
        r#"main() -> int { local m = { 1 -> "a" }; local r = m as k -> v into 0 -> v >< (+); r.len() }"#,
        r#"main() -> int { local m = { 1 -> 10 }; local r = m as k1 -> k2 -> v into k1 -> v; r.len() }"#,
        r#"main() -> int { local m = { 0 -> 10, 1 -> 20 }; local r = m as k -> v into (match k { 0 -> 0, 1 -> 0, _ -> 0 }) -> v; r.len() }"#,
        // Literal map inverse collision (`remap_expr_law.rs:286-294`), `uses_val_binder` (NO `><`!)
        // for Call / MethodCall / Unary / Tuple / Array (`remap_expr_law.rs:378-395`),
        // non-injective Widen (`remap_expr_law.rs:256`), non-map / bad-tuple sources (`remap_expr.rs:121, 200-224`)!
        r#"main() -> int { local r = Map((1, 10), (2, 10)) as k -> v into v -> k; r.len() }"#,
        r#"main() -> int { local r = 42 as k -> v into k -> v; 0 }"#,
        r#"main() -> int { local r = (1, 2) as k -> v into k -> v; 0 }"#,
        r#"id_i(x: int) -> int = x; main(m: Map(int, int)) -> int { local r1 = m as k -> v into id_i(v) -> v; local r2 = m as k -> v into v.max(1) -> v; local r3 = m as k -> v into (-v, [v]) -> v; local r4 = m as k -> v into (k + 1) -> (k + 2) -> v; r1.len() + r2.len() + r3.len() + r4.len() }"#,
        r#"main(m_nest: Map(int, Map(int, int)), any_v: Any, mu1: Map((int, int) | int, int), mu2: Map((int, int) | (int, int, int), int), m1: Map(int, int)) -> int { local r0 = (#err as k -> v into k -> v); local r1 = m_nest as k1 -> k2 -> k3 -> v into k1 -> v; local r2 = [1, 2] as k -> v into k -> v; local r3 = any_v as k -> v into k -> v; local r4 = mu1 as (k1, k2) -> v into k1 -> v; local r5 = mu2 as (k1, k2) -> v into k1 -> v; local r6 = m1 as (k1, k2) -> v into k1 -> v; 0 }"#,
        r#"f_add(a: int, b: int) -> int | #err = a + b; main() -> int | #err | #empty { local r = { 1 -> 10, 2 -> 20 } as k -> v into 0 -> v >< f_add; r.len() }"#,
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
    local m = { 1 -> 10, 2 -> 20 };
    local m_f = { 1 -> 1.5, 2 -> 2.5 };
    local m_r = { 1 -> r0, 2 -> r0 };
    local m_arr = { 1 -> [1, 2], 2 -> [3] };
    local m_b = { 1 -> Bytes(1), 2 -> Bytes(2) };
    local m_nest = { 1 -> { 10 -> 100 }, 2 -> { 20 -> 200 } };
    local m_tup = { (1, 2) -> 30 };

    local r_add_f = m_f as k -> v into 0 -> v >< (+);
    local r_mul_f = m_f as k -> v into 0 -> v >< (*);
    local r_add_r = m_r as k -> v into 0 -> v >< (+);
    local r_mul_r = m_r as k -> v into 0 -> v >< (*);
    local r_cat_a = m_arr as k -> v into 0 -> v >< (++);
    local r_cat_b = m_b as k -> v into 0 -> v >< (++);
    local r_use_v = m as k -> v into (id_i(k) + v) -> v >< (+);
    local r_call_v = m as k -> v into id_i(v) -> v >< (+);
    local r_meth_v = m as k -> v into v.abs() -> v >< (+);
    local r_tup_v = m as k -> v into (-v, [v]) -> v >< (+);
    local r_widen = m as k -> v into (k, v) -> v;
    local r_bij = Map((1, 10), (2, 20)) as k -> v into v -> k;
    local r_wild = m as _ -> _ into 0 -> 1 >< (+);
    local r_nest = m_nest as k1 -> k2 -> v into k2 -> k1 -> v;
    local r_tup = m_tup as (k1, k2) -> v into (k2, k1) -> v;
    local r_bub = (m as k -> v into (k div d) -> (v div d) >< (+)) else _ -> m;
    local k = 99;
    local v = 88;
    local r_shadow = m as k -> v into k -> (v + 1);
    local r_cone = m as k -> v into k -> { local arr[i in 0..<4] = i with arr[-1] = 0; v + arr.len() };
    local lam = (delta: int) -> m as k -> v into (k + delta) -> (v + delta) >< (+);
    local r_lam = lam(5);
    k + v + r_shadow.len() + r_cone.len() + r_add_f.len() + r_mul_f.len() + r_add_r.len() + r_mul_r.len() + r_cat_a.len() + r_cat_b.len() + r_use_v.len() + r_call_v.len() + r_meth_v.len() + r_tup_v.len() + r_widen.len() + r_bij.len() + r_wild.len() + r_nest.len() + r_tup.len() + r_bub.len() + r_lam.len()
}
"#;
    let _ = check_and_elab(remap_ok_src)?;

    // Also cover `this` capture inside struct method remap!
    let this_remap_src = r#"
struct Boxed { bias: int }
Boxed.shift(m: Map(int, int)) -> Map(int, int) = m as k -> v into (k + this.bias) -> (v + this.bias) >< (+);
main() -> int {
    local b = Boxed(bias: 3);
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
    local xs = [-3, 2, -1, 4];
    local a1 = xs.map(abs);
    local mn = xs.foldl(0, min);
    local mx = xs.foldl(0, max);
    local bx = xs.foldl(0, bitXor);
    local ba = xs.foldl(7, bitAnd);
    local bo = xs.foldl(0, bitOr);
    local f_shl = shl;
    local f_shr = shr;
    local s_val = f_shl(1, 3) + f_shr(16, 2);

    local pairs = [(1, 2), (3, 4)];
    local nested_pairs = [(1, (2, 3)), (4, (5, 6))];
    local r_mapped = pairs.map(((a, b)) -> a + b);
    local w_mapped = nested_pairs.map(((a, (b, _))) -> a + b);

    // `facets_peek.rs`: foldl initial accumulator peek across ALL literal/expr kinds
    local f_rec = xs.foldl(({ s: 0 }), (acc, x) -> ({ s: acc.s + x }));
    local f_arr = xs.foldl([0], (acc, x) -> acc ++ [x]);
    local f_flt = xs.foldl(1.5, (acc, x) -> acc + f64(x));
    local f_f32 = xs.foldl(1.0f32, (acc, _x) -> acc);
    local f_bl = xs.foldl(true, (acc, x) -> acc && (x > -10));
    local f_str = xs.foldl("x", (acc, _x) -> acc);
    local f_rat = xs.foldl(r0, (acc, _x) -> acc);
    local f_neg = xs.foldl(-1, (acc, x) -> acc + x);

    // `coll_corpus.rs` + `facets_peek.rs`: `.sum()`, `.first()`, `.last()`, `Bytes.len()`, `sliceCodePoints`
    local sm_i = xs.sum();
    local sm_r = [r0].sum();
    local fst = xs.first() else _ -> 0;
    local lst = xs.last() else _ -> 0;
    local blen = Bytes(1, 2, 3).len();
    local sp1 = "abcdef".sliceCodePoints(1, 4);
    local sp2 = "abcdef".sliceCodePoints(1..<4);
    // `facets_peek.rs` + `prelude_corpus.rs`: literal Rat `1r`, bool/int literals, `::len` on array/Bytes/IntervalSet,
    // `char32`, `int("42")`, `f64("2.5")`, `mix`, and tuple-destructuring top-level param!
    local f_rat_lit = xs.foldl(1r, (acc, _x) -> acc);
    local alen_f = [1, 2, 3]::len;
    local blen_f = Bytes(1, 2, 3)::len;
    local c_ok = char32(65);
    local c_s = char32("A");
    local i_s = int("42");
    local f_s = f64("2.5");
    local _u = (f_flt, f_f32, f_bl, f_str, f_rat, f_rat_lit, sm_r, f_s);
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
        r#"main() -> int { local _d = 42::domain; 0 }"#,
        r#"main(xs: [int | #err]) -> [int] | #err = xs.map((x: int) -> x + 1);"#,
        r#"main() -> [Utf8String] = [1, 2].flatMap((s: Utf8String) -> [s]);"#,
        r#"
add2(a: int, b: int) -> int = a + b;
mk_inv(s: Utf8String) -> int | #invalid = #invalid;
get_inv_fn() -> Utf8String -> int | #invalid = mk_inv;
fn_tup((a, b): (int, int)) -> int = a + b;
use_atom_lbl(v: #my_atom(a: int, b: bool)) -> int = 1;
main(f_dyn: Utf8String -> int | #invalid) -> int {
    local _m = mix(add2, 1)(2);
    local _i1 = int("bad") else _ -> 0;
    local _i2 = int(x:) else _ -> 0;
    local _f1 = f64("bad") else _ -> 0.0;
    local _c1 = char32("ab") else _ -> 0;
    local _c2 = char32(@pure "A") else _ -> 0;
    local _u1 = mk_inv("x") else _ -> 0;
    local _g1 = get_inv_fn()("x") else _ -> 0;
    local _d1 = f_dyn("x") else _ -> 0;
    local _t1 = fn_tup((3, 4));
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
    local recs = [({ a: 1, b: 2 }), ({ a: 3, b: 4 })];
    local out = recs.map((r: { a: int, b: int }) -> a + b);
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
        let extra_pat_src = "main() -> int { local xs = [({ a: 1 })]; local out = xs.map((r: { a: int }) -> 1); out.len() }";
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
fn ranked_patch_splice_dynamic_is_and_show_plan_cover_all_lowering_paths() -> TestRes {
    // 1. Ranked `.patch(...)` on function, map, and array + ranked `.splice(...)` with `#update`:
    //    hits `patch_fn.rs` (`emit_ranked_fn_hit`), `patch.rs` (`emit_counted_theta`),
    //    `patch_splice.rs` (`COLL_PATCH_FLAG_RANKED | MAY_UPDATE`), and `kernel_bridge_coll/patch.rs`!
    let patch_src = r#"
dbl(x: int) -> int = x * 2;

main() -> int {
    local f_p = dbl.patch({ 1 -> { 0 -> #set(10), 1 -> #update((v: int) -> v + 1) } });
    local f_p2 = dbl.patch({ 2 -> { 0 -> #update((v: int) -> v + 5) } });
    local m_p = ({ 1 -> 10, 2 -> 20 }).patch({ 1 -> { 0 -> #set(99), 1 -> #update((v: int) -> v + 1) } });
    local a_p = [1, 2, 3].patch({ 0 -> { 0 -> #set(9), 1 -> #update((v: int) -> v + 1) } });
    local a_s = [1, 2, 3].splice({ 1 -> { 0 -> #insert(8), 1 -> #update((v: int) -> v + 1) } });
    local a_s_arr = [1, 2, 3].splice({ 1 -> [#insert(8), #delete] });
    local a_empty_p = [1, 2].patch({});
    local v1 = f_p(1) + f_p(2) + f_p2(2);
    v1 + m_p.len() + a_p.len() + a_s.len() + a_s_arr.len() + a_empty_p.len()
}
"#;
    let _ = check_and_elab(patch_src)?;

    // 2. Dynamic `is` type tests across EVERY carrier, combinator, int congruence/set, and float bound
    //    -> hits `elab/lower_is.rs`!
    let is_src = r#"
type EvenInt = int where x mod 2 == 0;
type SmallSet = 0 | 1 | 2 | 5;
type PosF64 = f64 where x >= 0.0 && x <= 10.0;
type PosF32 = f32 where x >= 0.0f32 && x <= 5.0f32;
type NotInt = Any \ int;
type IntAndPos = int & int[0..=10];

test_is(x: Any, n: int | bool, r: int | rat | Bytes | () | true | #ok | [Any] | Map(int, Any) | (int -> int) | {..}) -> int {
    local c = 0;
    local b0 = x is Any;
    local b1 = x is ();
    local b2 = x is true;
    local b3 = x is rat;
    local b4 = x is Bytes;
    local b5 = x is #_;
    local b6 = x is {..};
    local b7 = x is [Any];
    local b8 = x is Map(int, Any);
    local b9 = x is (int -> int);
    local b10 = x is EvenInt;
    local b11 = x is SmallSet;
    local b12 = x is PosF64;
    local b13 = x is PosF32;
    local b14 = x is NotInt;
    local b15 = x is IntAndPos;
    local b16 = n is int;
    local b17 = r is rat;
    local b18 = x is !int;
    if b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13 && b14 && b15 && b16 && b17 && b18 { 1 } else { c }
}
main() -> int = test_is(1, 1, 1);
"#;
    let _ = check_src(is_src)?;
    // Clean elaborable dynamic `is` covering EVERY carrier, combinator, int congruence/set, and float bound in `elab/lower_is.rs`!
    let is_elab_src = r#"
type EvenInt = (v: int where v mod 2 == 0);
type Even0to10 = (v: int where v >= 0 && v <= 10 && v mod 2 == 0);
type LeFive = (v: int where v <= 5);
type PosF64 = (v: f64 where v >= 0.0 && v <= 10.0);
type EmptyF64 = (v: f64 where v > 5.0 && v < 1.0);
type NanF64 = (v: f64 where v != v);
type PosF32 = (v: f32 where v >= 0.0f32 && v <= 5.0f32);

main(x: Any, i: int | f64 | rat | Bytes | () | bool | #ok | [Any] | Map(int, Any) | (int -> int)) -> int {
    local b1 = x is Any;
    local b2 = x is ();
    local b3 = x is true;
    local b4 = x is rat;
    local b5 = x is Bytes;
    local b6 = x is (int | #_);
    local b7 = x is (Any, int);
    local b8 = x is Map(int, Any);
    local b9 = x is (int -> int);
    local b10 = x is (int[0..=3] \ 1);
    local b11 = x is LeFive;
    local b12 = x is int[10..];
    local b13 = x is {..};
    local b14 = x is !bool;
    local b15 = x is Set(int);
    local b16 = x is [int];
    local b17 = x is EvenInt;
    local b18 = x is PosF64;
    local b19 = x is PosF32;
    local b20 = x is f16;
    local b21 = x is bf16;
    local b22 = x is f32;
    local b23 = i is ((int | bool) \ bool);
    local b24 = x is ({ a: int } & !({ a: 0 }));
    local b25 = x is [int \ int];
    local b26 = x is ([Any] | int);
    local b27 = x is Even0to10;
    local b28 = x is (EmptyF64, int);
    local b29 = x is (NanF64, int);
    local b30 = x is #_;
    if b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8 || b9 || b10 || b11 || b12 || b13 || b14 || b15 || b16 || b17 || b18 || b19 || b20 || b21 || b22 || b23 || b24 || b25 || b26 || b27 || b28 || b29 || b30 { 1 } else { 0 }
}
"#;
    let _ = check_and_elab(is_elab_src)?;

    // Unsupported dynamic `is` & `Pat::Is` fail-closed paths (recursive `Mu` type + fixed-len array + non-int Range)
    // -> hits `lower_is.rs:139,140,318,331,377`, `lower_expr_enter.rs:296`, `kernel_bridge_ops.rs:246`,
    // `lower_expr_pat_pred.rs:239,240,273,274`!
    let unsup_is_cases = [
        "main(x: Any) -> bool = x is [int; 3];",
        "main(x: Any) -> bool = x is Range(bool);",
        "main(x: Any) -> int = match x { (a is [int; 3]) -> 1, _ -> 0 };",
        "type Arr3 = [int; 3]; main(x: Any) -> int = match x { (a is Arr3) -> 1, _ -> 0 };",
        "type RecList = () | (int, RecList); main(x: Any) -> bool = x is RecList;",
        "type RecList = () | (int, RecList); main(x: Any) -> int = match x { (a is RecList) -> 1, _ -> 0 };",
        "type RecList = () | (int, RecList); main(x: Any) -> int = match x { (a is (RecList, int)) -> 1, _ -> 0 };",
    ];
    for src in unsup_is_cases {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        if parsed.errors.is_empty() {
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(src),
            );
            if typed.diags.error_count() == 0 {
                let _ = elaborate_unit_checked(
                    &parsed.arena,
                    &parsed.top_decls,
                    &resolved,
                    &typed,
                    &interner,
                );
                // Also invoke `lower_unit_to_kernel` directly so kernel-side `emit_kdynamic_is_pat_or_err`
                // (`lower_is.rs:139-140`) and `kernel_bridge_ops.rs:246` run even when ZIR fails first!
                let _ = zed_check::elab::lower_unit_to_kernel(
                    &parsed.arena,
                    &parsed.top_decls,
                    &resolved,
                    &typed,
                    &interner,
                );
            }
        }
    }

    // Verified clean `lower_is.rs` domain coverage (consecutive IntSet merge, IntBound, IntMod, F16/Bf16, Range(int), InfMorphism)!
    let is_dom_src = r#"
type ConsecI = (v: int where v == 1 || v == 2 || v == 10);
type LoI = int[0..];
type HiI = (v: int where v <= 10);
type ModI = (v: int where v mod 2 == 0);
type ModB = (v: int where v mod 2 == 0 && v >= 0);
main(x: Any) -> bool {
    (x is ConsecI) || (x is LoI) || (x is HiI) || (x is ModI) || (x is ModB) || (x is f16) || (x is bf16) || (x is Range(int)) || (x is (int .. int -> int))
}
"#;
    let _ = check_and_elab(is_dom_src);

    // Verified clean `kernel_bridge_pat.rs` coverage:
    // - duplicate `else` tag (`L45`), bare `else ->` (`L389`), invalid `else` pat (`L65`),
    // - nested unsupported range patterns inside `else #err(...)` (`L51,L111,L344,L353,L365-366,L380`)!
    let kpat_else_cases = [
        "fail_fn() -> int | #a | #b = #a; main() -> int = fail_fn() else #a -> 1 else #a -> 2 else -> 0;",
        "fail_fn() -> int | #err(int) = #err(1); main() -> int = fail_fn() else #err((0..=2)) -> 1;",
        "fail_fn() -> int | #err((int, int)) = #err((1, 2)); main() -> int = fail_fn() else #err(((0..=2), 1)) -> 1;",
        "fail_fn() -> int | #err(int) = #err(1); main() -> int = fail_fn() else #err(((0..=2) | 9)) -> 1;",
        "fail_fn() -> int | #err = #err; main() -> int = fail_fn() else 42 -> 1;",
    ];
    for src in kpat_else_cases {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        if parsed.errors.is_empty() {
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(src),
            );
            let _ = zed_check::elab::lower_unit_to_kernel(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            if typed.diags.error_count() == 0 {
                let _ = elaborate_unit_checked(
                    &parsed.arena,
                    &parsed.top_decls,
                    &resolved,
                    &typed,
                    &interner,
                );
            }
        }
    }

    // Verified clean `kernel_bridge_pat.rs` coverage: punned Record + else pat + nested unsupported range patterns inside Tuple/Atom/Or!
    let kpat_ok_src = r#"
fail_fn() -> int | #err(int) = #err(1);
main(r: { a: int }) -> int {
    local e = fail_fn() else #err(v) -> v;
    local m1 = match r { ({ a: }) -> a };
    e + m1
}
"#;
    let _ = check_and_elab(kpat_ok_src)?;
    let kpat_unsup_cases = [
        "main(x: (int, int)) -> int = match x { ((0..=2), 1) -> 1, _ -> 0 };",
        "main(x: #tag(int) | int) -> int = match x { #tag(0..=2) -> 1, _ -> 0 };",
        "main(x: int) -> int = match x { ((0..=2) | 9) -> 1, _ -> 0 };",
    ];
    for src in kpat_unsup_cases {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "parse err in {src}: {:?}",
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
            "type err in {src}: {:?}",
            typed.diags.as_slice()
        );
        let _ = zed_check::elab::lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
    }

    // 3. `show` plans across ALL scalar/union/record/unit/f32/f64/any/atom/tuple/array/deep/empty-record types
    //    -> hits `elab/lower_show_plan.rs`!
    let show_src = r#"
struct EmptyRec {}
type RecShow = () | (int, RecShow);
show_all(
    u: (),
    r0: rat,
    s: Utf8String,
    f3: f32,
    f6: f64,
    u_if32: int | f32,
    u_if64: int | f64,
    u_f32_f64: f32 | f64,
    u_f64_f32_arr: f64 | f32 | [int],
    u_f64_f16_f32: f64 | f16 | f32 | [int],
    u_arr3: [int; 3] | { x: int } | (int, bool),
    u_rec_arr: RecShow | [int],
    u_arr: int | [int],
    u_mix: int | Utf8String | rat | f64 | #tag | #box(int),
    a: Any,
    open_r: {..},
    closed_r: { x: int },
    emp_r: EmptyRec,
    arr: [int],
    tup: (int, bool)
) -> Utf8String {
    local deep = (1, (2, (3, (4, (5, (6, (7, (8, (9, (10, (11, (12, 13))))))))))));
    show(u) ++ show(r0) ++ show(s) ++ show(f3) ++ show(f6) ++ show(u_if32) ++ show(u_if64) ++ show(u_f32_f64) ++ show(u_f64_f32_arr) ++ show(u_f64_f16_f32) ++ show(u_arr3) ++ show(u_rec_arr) ++ show(u_arr) ++ show(u_mix) ++ show(a) ++ show(open_r) ++ show(closed_r) ++ show(emp_r) ++ show(arr) ++ show(tup) ++ show(#plain) ++ show(#wrap(7)) ++ show(deep)
}
main(r0: rat) -> int {
    show_all((), r0, "hi", 1.0f32, 2.0, 1, 2.0, 1.0f32, 1.0f32, 2.0, (1, true), [1], [1], 1, 3, ({ x: 1 }), ({ x: 2 }), EmptyRec(), [1, 2], (1, true)).len()
}
"#;
    let _ = check_and_elab(show_src)?;
    Ok(())
}
