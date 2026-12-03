//! Canonical type printing (`TyDoc`, `format_type`, `format_type_diff`),
//! minimal-parentheses precedence, and arena-order independence tests.

use zed_domains::{
    Bound, Congruence, FiniteSet, FloatInterval16, FloatInterval32, FloatInterval64,
    FloatIntervalBf16, Interval,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_types::{
    Carrier, TyDoc, TypeArena, TypeId, TypeNode, build_ty_doc, format_type, format_type_diff,
};

#[test]
fn formats_every_type_node_and_precedence_combination() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();

    assert_eq!(arena.format_type(arena.never, &interner), "never");
    assert_eq!(arena.format_type(arena.any, &interner), "_");
    assert_eq!(arena.format_type(arena.unit, &interner), "()");
    assert_eq!(arena.format_type(arena.bool_ty, &interner), "bool");
    assert_eq!(arena.format_type(arena.bool_true, &interner), "true");
    assert_eq!(arena.format_type(arena.bool_false, &interner), "false");
    assert_eq!(arena.format_type(arena.int_ty, &interner), "int");
    assert_eq!(arena.format_type(arena.rat_ty, &interner), "rat");
    assert_eq!(arena.format_type(arena.f16_ty, &interner), "f16");
    assert_eq!(arena.format_type(arena.bf16_ty, &interner), "bf16");
    assert_eq!(arena.format_type(arena.f32_ty, &interner), "f32");
    assert_eq!(arena.format_type(arena.f64_ty, &interner), "f64");
    assert_eq!(arena.format_type(arena.str_ty, &interner), "Utf8String");
    assert_eq!(arena.format_type(arena.bytes_ty, &interner), "Bytes");
    assert_eq!(arena.format_type(arena.any_atom, &interner), "#_");
    assert_eq!(arena.format_type(TypeId(9999), &interner), "<invalid-type>");

    // Refined integer intervals, singletons, finite sets, and congruences.
    let byte = arena.int_interval(Interval::from_i64(0, 255));
    let lo_only = arena.int_interval(Interval::at_least(Int::zero()));
    let hi_only = arena.int_interval(Interval::closed(Bound::NegInf, Bound::Finite(Int::from(5))));
    let five = arena.int_singleton(Int::from(5));
    let fset = arena.int_set(FiniteSet::from_elements([
        Int::from(0),
        Int::from(2),
        Int::from(4),
    ]));
    let even = arena.int_congruence(Congruence::new(Int::from(2), Int::zero()));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let even_0_10 = arena.inter([even, r0_10]);
    assert_eq!(format_type(&arena, &interner, byte), "int[0..=255]");
    assert_eq!(format_type(&arena, &interner, lo_only), "int[0..]");
    assert_eq!(format_type(&arena, &interner, hi_only), "int[..=5]");
    assert_eq!(format_type(&arena, &interner, five), "5");
    assert_eq!(format_type(&arena, &interner, fset), "{0, 2, 4}");
    assert_eq!(format_type(&arena, &interner, even), "int[x mod 2 == 0]");
    assert_eq!(
        format_type(&arena, &interner, even_0_10),
        "int[0..=10, x mod 2 == 0]"
    );

    // Refined float intervals across f16/bf16/f32/f64.
    let f64_unit = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(1.0),
        false,
    ));
    let f64_non_nan = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(f64::NEG_INFINITY),
        CanonF64::new(f64::INFINITY),
        false,
    ));
    let f64_lo_inf = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(f64::NEG_INFINITY),
        CanonF64::new(1.0),
        false,
    ));
    let f64_hi_inf = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(f64::INFINITY),
        false,
    ));
    let f64_nan = arena.f64_interval(FloatInterval64::nan_only());
    let f64_unit_nan = arena.f64_interval(FloatInterval64::closed(
        CanonF64::new(0.0),
        CanonF64::new(1.0),
        true,
    ));
    let f32_iv = arena.f32_interval(FloatInterval32::closed(
        CanonF32::new(-0.0),
        CanonF32::new(2.5),
        false,
    ));
    let f16_iv = arena.f16_interval(FloatInterval16::closed(
        CanonF16::from_f64(0.0),
        CanonF16::from_f64(1.0),
        false,
    ));
    let bf16_iv = arena.bf16_interval(FloatIntervalBf16::closed(
        CanonBf16::from_f64(0.0),
        CanonBf16::from_f64(1.0),
        false,
    ));
    assert_eq!(format_type(&arena, &interner, f64_unit), "f64[0.0..=1.0]");
    assert_eq!(format_type(&arena, &interner, f64_non_nan), "f64[_..]");
    assert_eq!(format_type(&arena, &interner, f64_lo_inf), "f64[..=1.0]");
    assert_eq!(format_type(&arena, &interner, f64_hi_inf), "f64[0.0..]");
    assert_eq!(format_type(&arena, &interner, f64_nan), "f64 \\ f64[_..]");
    assert_eq!(
        format_type(&arena, &interner, f64_unit_nan),
        "f64[0.0..=1.0] | (f64 \\ f64[_..])"
    );
    let not_f64_nan = arena.neg(f64_nan);
    assert_eq!(
        format_type(&arena, &interner, not_f64_nan),
        "!(f64 \\ f64[_..])"
    );
    assert_eq!(format_type(&arena, &interner, f32_iv), "f32[-0.0..=2.5]");
    assert_eq!(format_type(&arena, &interner, f16_iv), "f16[0.0..=1.0]");
    assert_eq!(format_type(&arena, &interner, bf16_iv), "bf16[0.0..=1.0]");

    // Atoms, tuples, arrays, sets, arrows, morphisms, and minimal parens.
    let div0 = interner.intern("divByZero");
    let err = interner.intern("err");
    let a_div0 = arena.atom(div0);
    let p_err = arena.atom_payload(err, arena.int_ty);
    let p_any = arena.atom_any_payload(err);
    assert_eq!(format_type(&arena, &interner, a_div0), "#divByZero");
    assert_eq!(format_type(&arena, &interner, p_err), "#err(int)");
    assert_eq!(format_type(&arena, &interner, p_any), "#err(..)");

    let t1 = arena.tuple([arena.int_ty]);
    let t2 = arena.tuple([arena.int_ty, arena.bool_ty]);
    let arr = arena.array(arena.int_ty);
    let set = arena.set(arena.str_ty);
    let fn2 = arena.func([arena.int_ty, arena.bool_ty], arena.int_ty);
    let fn_tup = arena.func([t2], arena.int_ty);
    let m_tot = arena.morphism(arena.str_ty, arena.int_ty, false);
    let m_part = arena.morphism(arena.str_ty, arena.int_ty, true);
    let m_nested = arena.morphism(fn2, arena.int_ty, false);
    assert_eq!(format_type(&arena, &interner, t1), "(int,)");
    assert_eq!(format_type(&arena, &interner, t2), "(int, bool)");
    assert_eq!(format_type(&arena, &interner, arr), "[int]");
    assert_eq!(format_type(&arena, &interner, set), "Set(Utf8String)");
    assert_eq!(format_type(&arena, &interner, fn2), "(int, bool) -> int");
    assert_eq!(
        format_type(&arena, &interner, fn_tup),
        "((int, bool)) -> int"
    );
    assert_eq!(
        format_type(&arena, &interner, m_tot),
        "Utf8String .. Utf8String -> int"
    );
    assert_eq!(format_type(&arena, &interner, m_part), "Utf8String ->? int");
    assert_eq!(
        format_type(&arena, &interner, m_nested),
        "((int, bool) -> int) .. ((int, bool) -> int) -> int"
    );

    // Precedence: `!`, `&`, `|`, `\`, chaining `A \ B \ C`, parenthesizing `(A | B) \ C`.
    let u_ib = arena.union([arena.int_ty, arena.bool_ty]);
    let not_u = arena.neg(u_ib);
    let not_a = arena.neg(a_div0);
    let diff_u = arena.diff(u_ib, five);
    let diff_int_5 = arena.diff(arena.int_ty, five);
    let diff_chain = arena.diff(diff_int_5, byte);
    let diff_in_union = arena.union([diff_u, a_div0]);
    let fn2_byte = arena.func([arena.int_ty, arena.bool_ty], byte);
    let inter_fn = arena.inter([fn2, fn2_byte]);
    assert_eq!(format_type(&arena, &interner, not_u), "!(bool | int)");
    assert_eq!(format_type(&arena, &interner, not_a), "!#divByZero");
    assert_eq!(format_type(&arena, &interner, diff_u), "(bool | int) \\ 5");
    assert_eq!(
        format_type(&arena, &interner, diff_chain),
        "int \\ 5 \\ int[0..=255]"
    );
    assert_eq!(
        format_type(&arena, &interner, diff_in_union),
        "((bool | int) \\ 5) | #divByZero"
    );
    assert_eq!(
        format_type(&arena, &interner, inter_fn),
        "((int, bool) -> int) & ((int, bool) -> int[0..=255])"
    );

    // Direct TyDoc API check.
    let int_or_div0 = arena.union([arena.int_ty, a_div0]);
    let doc = build_ty_doc(&arena, &interner, int_or_div0);
    assert_eq!(doc, arena.ty_doc(int_or_div0, &interner));
    assert_eq!(doc.render(), "int | #divByZero");
    assert_eq!(
        TyDoc::Paren(Box::new(TyDoc::Text("int".to_owned()))).render(),
        "(int)"
    );
}

#[test]
fn canonical_printing_is_completely_independent_of_allocation_order() {
    // Arena A interns symbols and types in one order; Arena B in the exact reverse order.
    let mut int_a = Interner::new();
    let mut arena_a = TypeArena::new();
    let za = int_a.intern("zeta");
    let aa = int_a.intern("alpha");
    let ma = int_a.intern("mid");
    let t_a = {
        let r2 = arena_a.int_interval(Interval::from_i64(10, 20));
        let r1 = arena_a.int_interval(Interval::from_i64(0, 5));
        let f2 = arena_a.f64_interval(FloatInterval64::closed(
            CanonF64::new(5.0),
            CanonF64::new(6.0),
            false,
        ));
        let f1 = arena_a.f64_interval(FloatInterval64::closed(
            CanonF64::new(1.0),
            CanonF64::new(2.0),
            false,
        ));
        let az = arena_a.atom(za);
        let a_al = arena_a.atom(aa);
        let pm = arena_a.atom_payload(ma, arena_a.int_ty);
        let pz = arena_a.atom_payload(za, arena_a.bool_ty);
        arena_a.union([pz, az, f2, r2, arena_a.str_ty, a_al, f1, r1, pm])
    };

    let mut int_b = Interner::new();
    let mut arena_b = TypeArena::new();
    let ab = int_b.intern("alpha");
    let mb = int_b.intern("mid");
    let zb = int_b.intern("zeta");
    let t_b = {
        let r1 = arena_b.int_interval(Interval::from_i64(0, 5));
        let r2 = arena_b.int_interval(Interval::from_i64(10, 20));
        let f1 = arena_b.f64_interval(FloatInterval64::closed(
            CanonF64::new(1.0),
            CanonF64::new(2.0),
            false,
        ));
        let f2 = arena_b.f64_interval(FloatInterval64::closed(
            CanonF64::new(5.0),
            CanonF64::new(6.0),
            false,
        ));
        let a_al = arena_b.atom(ab);
        let az = arena_b.atom(zb);
        let pm = arena_b.atom_payload(mb, arena_b.int_ty);
        let pz = arena_b.atom_payload(zb, arena_b.bool_ty);
        arena_b.union([r1, r2, f1, f2, arena_b.str_ty, a_al, az, pm, pz])
    };

    let s_a = format_type(&arena_a, &int_a, t_a);
    let s_b = format_type(&arena_b, &int_b, t_b);
    assert_eq!(s_a, s_b);
    assert_eq!(
        s_a,
        "int[0..=5] | int[10..=20] | f64[1.0..=2.0] | f64[5.0..=6.0] | Utf8String | #alpha | #zeta | #mid(int) | #zeta(bool)"
    );
}

#[test]
fn type_diff_doc_summarizes_pass_mismatch_and_refusal() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
    let err = arena.atom(interner.intern("err"));

    // 1. Satisfied subtype.
    let ok_diff = format_type_diff(&arena, &interner, r0_10, r0_5);
    assert_eq!(ok_diff.verdict, Ok(true));
    assert!(ok_diff.extra_carriers.is_empty());
    assert!(ok_diff.summary().contains("satisfies"));

    // 2. Refinement mismatch (same carrier).
    let ref_diff = format_type_diff(&arena, &interner, r0_5, r0_10);
    assert_eq!(ref_diff.verdict, Ok(false));
    assert!(ref_diff.extra_carriers.is_empty());
    assert!(ref_diff.summary().contains("refinement or member mismatch"));

    // 3. Carrier mismatch (extra `#err` atom carrier).
    let with_err = arena.union([r0_5, err]);
    let car_diff = format_type_diff(&arena, &interner, r0_10, with_err);
    assert_eq!(car_diff.verdict, Ok(false));
    assert_eq!(car_diff.extra_carriers, vec![Carrier::Atom]);
    assert!(car_diff.summary().contains("incompatible carriers: atom"));

    // 4. Structural refusal summary.
    let f1 = arena.func([arena.int_ty], arena.int_ty);
    let f2 = arena.func([arena.bool_ty], arena.bool_ty);
    let f3 = arena.func([arena.int_ty], r0_5);
    let f4 = arena.func([arena.bool_ty], arena.bool_true);
    let u_a = arena.union([f1, f2]);
    let u_b = arena.union([f3, f4]);
    let cross = arena.inter([u_a, u_b]);
    let ref_summary = format_type_diff(&arena, &interner, arena.never, cross);
    assert!(ref_summary.verdict.is_err());
    assert!(ref_summary.summary().contains("could not verify"));
    // Also exercise raw `TypeNode::Int` formatting through `intern`.
    let raw_empty = arena.intern(TypeNode::Never);
    assert_eq!(format_type(&arena, &interner, raw_empty), "never");
}
