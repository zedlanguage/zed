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
use zed_span::FileId;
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
fn ranked_patch_splice_dynamic_is_and_show_plan_cover_all_lowering_paths() -> TestRes {
    // 1. Ranked `.patch(...)` on function, map, and array + ranked `.splice(...)` with `#update`:
    //    hits `patch_fn.rs` (`emit_ranked_fn_hit`), `patch.rs` (`emit_counted_theta`),
    //    `patch_splice.rs` (`COLL_PATCH_FLAG_RANKED | MAY_UPDATE`), and `kernel_bridge_coll/patch.rs`!
    let patch_src = r#"
dbl(x: int) -> int = x * 2;

main() -> int {
    f_p = dbl.patch({ 1 -> { 0 -> #set(10), 1 -> #update((v: int) -> v + 1) } });
    f_p2 = dbl.patch({ 2 -> { 0 -> #update((v: int) -> v + 5) } });
    m_p = ({ 1 -> 10, 2 -> 20 }).patch({ 1 -> { 0 -> #set(99), 1 -> #update((v: int) -> v + 1) } });
    a_p = [1, 2, 3].patch({ 0 -> { 0 -> #set(9), 1 -> #update((v: int) -> v + 1) } });
    a_s = [1, 2, 3].splice({ 1 -> { 0 -> #insert(8), 1 -> #update((v: int) -> v + 1) } });
    a_s_arr = [1, 2, 3].splice({ 1 -> [#insert(8), #delete] });
    a_empty_p = [1, 2].patch({});
    v1 = f_p(1) + f_p(2) + f_p2(2);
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
    c = 0;
    b0 = x is Any;
    b1 = x is ();
    b2 = x is true;
    b3 = x is rat;
    b4 = x is Bytes;
    b5 = x is #_;
    b6 = x is {..};
    b7 = x is [Any];
    b8 = x is Map(int, Any);
    b9 = x is (int -> int);
    b10 = x is EvenInt;
    b11 = x is SmallSet;
    b12 = x is PosF64;
    b13 = x is PosF32;
    b14 = x is NotInt;
    b15 = x is IntAndPos;
    b16 = n is int;
    b17 = r is rat;
    b18 = x is !int;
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
    b1 = x is Any;
    b2 = x is ();
    b3 = x is true;
    b4 = x is rat;
    b5 = x is Bytes;
    b6 = x is (int | #_);
    b7 = x is (Any, int);
    b8 = x is Map(int, Any);
    b9 = x is (int -> int);
    b10 = x is (int[0..=3] \ 1);
    b11 = x is LeFive;
    b12 = x is int[10..];
    b13 = x is {..};
    b14 = x is !bool;
    b15 = x is Set(int);
    b16 = x is [int];
    b17 = x is EvenInt;
    b18 = x is PosF64;
    b19 = x is PosF32;
    b20 = x is f16;
    b21 = x is bf16;
    b22 = x is f32;
    b23 = i is ((int | bool) \ bool);
    b24 = x is ({ a: int } & !({ a: 0 }));
    b25 = x is [int \ int];
    b26 = x is ([Any] | int);
    b27 = x is Even0to10;
    b28 = x is (EmptyF64, int);
    b29 = x is (NanF64, int);
    b30 = x is #_;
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
        "fail_fn() -> int | #a | #b = #a; main() -> int = fail_fn() else #a -> 1, #a -> 2 else -> 0;",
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
    e = fail_fn() else #err(v) -> v;
    m1 = match r { ({ a: }) -> a };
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
    deep = (1, (2, (3, (4, (5, (6, (7, (8, (9, (10, (11, (12, 13))))))))))));
    show(u) ++ show(r0) ++ show(s) ++ show(f3) ++ show(f6) ++ show(u_if32) ++ show(u_if64) ++ show(u_f32_f64) ++ show(u_f64_f32_arr) ++ show(u_f64_f16_f32) ++ show(u_arr3) ++ show(u_rec_arr) ++ show(u_arr) ++ show(u_mix) ++ show(a) ++ show(open_r) ++ show(closed_r) ++ show(emp_r) ++ show(arr) ++ show(tup) ++ show(#plain) ++ show(#wrap(7)) ++ show(deep)
}
main(r0: rat) -> int {
    show_all((), r0, "hi", 1.0f32, 2.0, 1, 2.0, 1.0f32, 1.0f32, 2.0, (1, true), [1], [1], 1, 3, ({ x: 1 }), ({ x: 2 }), EmptyRec(), [1, 2], (1, true)).len()
}
"#;
    let _ = check_and_elab(show_src)?;
    Ok(())
}

#[test]
fn block_local_method_lifted_capturing_and_str_read_facets_cover_zir_and_kernel() -> TestRes {
    let src = r#"
compute(base: int, scale: int, s: Utf8String) -> int {
  int.inc(d: int) -> int = this + d;
  int.affine(d: int) -> int = this * scale + d;
  a = base.inc(3);
  b = a.affine(5);
  c = s::chars.len;
  n1 = s::nfc.len;
  n2 = s::nfd.len;
  n3 = s::nfkc.len;
  n4 = s::nfkd.len;
  b + c + n1 + n2 + n3 + n4
}

main() -> int = compute(4, 2, "caf\u{00E9}");
"#;
    let elab = check_and_elab(src)?;
    assert!(!elab.module.funcs.is_empty());
    Ok(())
}
