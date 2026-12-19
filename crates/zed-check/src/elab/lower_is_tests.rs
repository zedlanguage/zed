//! Unit tests covering dynamic type-test spec compilation edge cases in [`super`].

use zed_domains::{Congruence, FiniteSet, FloatInterval, IntDomain, Interval};
use zed_intern::{Interner, SymId};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::{ExprId, PatId};
use zed_syntax::parse_module;
use zed_types::{FloatDomain, RecordField, RecordType, TypeArena, TypeId, TypeNode};
use zed_zir::{TypeTestCarrier, TypeTestNode};

use crate::elab::elaborate_unit_checked;
use crate::{check_unit, standard_prelude_with_collections};

use super::{build_type_test_spec, classify_dynamic_is_expr, classify_dynamic_is_pat};

#[test]
fn build_type_test_spec_covers_all_domains_and_edge_cases() {
    let mut arena = TypeArena::new();

    // Out-of-bounds TypeId -> None.
    assert!(build_type_test_spec(&arena, TypeId(999_999), false).is_none());

    // Primitive & carrier forms (including `negated: true`).
    for (ty, expected) in [
        (arena.never, TypeTestCarrier::Never),
        (arena.any, TypeTestCarrier::Any),
        (arena.unit, TypeTestCarrier::Unit),
        (arena.bool_ty, TypeTestCarrier::Bool),
        (arena.int_ty, TypeTestCarrier::Int),
        (arena.rat_ty, TypeTestCarrier::Rat),
        (arena.str_ty, TypeTestCarrier::Utf8String),
        (arena.bytes_ty, TypeTestCarrier::Bytes),
        (arena.any_atom, TypeTestCarrier::AnyAtom),
    ] {
        let spec = build_type_test_spec(&arena, ty, false).expect("carrier spec");
        assert_eq!(
            spec.nodes[spec.root as usize],
            TypeTestNode::Carrier(expected)
        );
    }
    assert!(build_type_test_spec(&arena, arena.bool_true, true).is_some());
    let bare_atom = arena.atom(SymId(10));
    assert!(build_type_test_spec(&arena, bare_atom, false).is_some());

    // Compound types: AtomPayload, Tuple, Record (open-empty & keyed), Array, Range, Set, Morphism, Fn.
    let payload_atom = arena.atom_payload(SymId(11), arena.int_ty);
    let tup = arena.tuple([arena.int_ty, arena.bool_ty]);
    let open_empty_rec = arena.intern(TypeNode::Record(RecordType {
        fields: Box::new([]),
        open: true,
    }));
    let keyed_rec = arena.intern(TypeNode::Record(RecordType {
        fields: Box::new([RecordField {
            name: SymId(12),
            ty: arena.int_ty,
        }]),
        open: false,
    }));
    let any_arr = arena.array(arena.any);
    let int_arr = arena.array(arena.int_ty);
    let fixed_arr = arena.intern(TypeNode::Array {
        elem: arena.int_ty,
        len: Some(IntDomain::singleton(Int::from(3i64))),
    });
    let int_range = arena.intern(TypeNode::Range {
        elem: arena.int_ty,
        finite: true,
    });
    let any_range = arena.intern(TypeNode::Range {
        elem: arena.any,
        finite: false,
    });
    let bad_range = arena.intern(TypeNode::Range {
        elem: arena.bool_ty,
        finite: true,
    });
    let set_ty = arena.intern(TypeNode::Set(arena.int_ty));
    let map_ty = arena.intern(TypeNode::Morphism {
        guarantee: arena.never,
        permission: arena.int_ty,
        val: arena.bool_ty,
        finite: true,
    });
    let inf_morph = arena.intern(TypeNode::Morphism {
        guarantee: arena.never,
        permission: arena.int_ty,
        val: arena.bool_ty,
        finite: false,
    });
    let bimap_ty = arena.intern(TypeNode::BiMap {
        key: arena.int_ty,
        val: arena.bool_ty,
        total: true,
    });
    let fn_ty = arena.func([arena.int_ty], arena.bool_ty);
    for ok_ty in [
        payload_atom,
        tup,
        open_empty_rec,
        keyed_rec,
        any_arr,
        int_arr,
        int_range,
        any_range,
        set_ty,
        map_ty,
        bimap_ty,
        inf_morph,
        fn_ty,
    ] {
        assert!(build_type_test_spec(&arena, ok_ty, false).is_some());
    }
    assert!(build_type_test_spec(&arena, fixed_arr, false).is_none());
    assert!(build_type_test_spec(&arena, bad_range, false).is_none());

    // Set combinators: Union, Inter, Neg, Diff.
    let u_ty = arena.intern(TypeNode::Union(Box::new([arena.int_ty, arena.bool_ty])));
    let i_ty = arena.intern(TypeNode::Inter(Box::new([arena.int_ty, arena.any])));
    let n_ty = arena.intern(TypeNode::Neg(arena.int_ty));
    let d_ty = arena.intern(TypeNode::Diff(arena.any, arena.bool_ty));
    for comb_ty in [u_ty, i_ty, n_ty, d_ty] {
        assert!(build_type_test_spec(&arena, comb_ty, false).is_some());
    }

    // Finite integer sets (contiguous + disjoint) and integer interval/congruence combinations.
    let contig_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_elements([
            Int::from(1i64),
            Int::from(2i64),
            Int::from(3i64),
            Int::from(7i64),
        ])),
    )
    .expect("contig dom");
    let contig_ty = arena.intern(TypeNode::Int(contig_dom));
    let contig_spec = build_type_test_spec(&arena, contig_ty, false).expect("contig int set");
    assert_eq!(
        contig_spec.nodes[contig_spec.root as usize],
        TypeTestNode::IntSet(vec![(1, 3), (7, 7)])
    );

    let lo_only = arena.intern(TypeNode::Int(
        IntDomain::reduce(Interval::at_least(Int::from(0i64)), Congruence::top(), None)
            .expect("lo_only"),
    ));
    let hi_only = arena.intern(TypeNode::Int(
        IntDomain::reduce(Interval::at_most(Int::from(10i64)), Congruence::top(), None)
            .expect("hi_only"),
    ));
    let cong_only = arena.intern(TypeNode::Int(
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(2i64), Int::from(1i64)),
            None,
        )
        .expect("cong_only"),
    ));
    let iv_and_cong = arena.intern(TypeNode::Int(
        IntDomain::reduce(
            Interval::at_least(Int::from(0i64)),
            Congruence::new(Int::from(2i64), Int::from(0i64)),
            None,
        )
        .expect("iv_and_cong"),
    ));
    for int_ty in [lo_only, hi_only, cong_only, iv_and_cong] {
        assert!(build_type_test_spec(&arena, int_ty, false).is_some());
    }

    // Finite integer set / interval / congruence exceeding i64 range -> None.
    let huge = Int::from(i128::from(i64::MAX) + 10);
    let huge_set_ty = arena.intern(TypeNode::Int(IntDomain::singleton(huge.clone())));
    assert!(build_type_test_spec(&arena, huge_set_ty, false).is_none());
    let huge_lo_dom =
        IntDomain::reduce(Interval::at_least(huge.clone()), Congruence::top(), None).expect("lo");
    let huge_lo_ty = arena.intern(TypeNode::Int(huge_lo_dom));
    assert!(build_type_test_spec(&arena, huge_lo_ty, false).is_none());
    let huge_hi_dom =
        IntDomain::reduce(Interval::at_most(huge.clone()), Congruence::top(), None).expect("hi");
    let huge_hi_ty = arena.intern(TypeNode::Int(huge_hi_dom));
    assert!(build_type_test_spec(&arena, huge_hi_ty, false).is_none());
    let huge_mod_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::new(huge.clone(), Int::from(1i64)),
        None,
    )
    .expect("huge mod");
    let huge_mod_ty = arena.intern(TypeNode::Int(huge_mod_dom));
    assert!(build_type_test_spec(&arena, huge_mod_ty, false).is_none());
    let huge_res_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::new(Int::from(i128::from(i64::MAX) + 100), huge),
        None,
    )
    .expect("huge res");
    let huge_res_ty = arena.intern(TypeNode::Int(huge_res_dom));
    assert!(build_type_test_spec(&arena, huge_res_ty, false).is_none());

    // Float intervals: empty -> Never; NaN-only (`bounds() == None`) -> FloatBound;
    // bounded (`Some((lo, hi))` non-top) -> FloatBound; plus F16/Bf16/F32/F64 top carriers.
    let f64_empty = arena.float(FloatDomain::F64(FloatInterval::<CanonF64>::empty()));
    let empty_spec = build_type_test_spec(&arena, f64_empty, false).expect("empty float");
    assert_eq!(
        empty_spec.nodes[empty_spec.root as usize],
        TypeTestNode::Carrier(TypeTestCarrier::Never)
    );
    let f64_nan = arena.float(FloatDomain::F64(FloatInterval::<CanonF64>::nan_only()));
    let nan_spec = build_type_test_spec(&arena, f64_nan, false).expect("nan float");
    assert!(matches!(
        nan_spec.nodes[nan_spec.root as usize],
        TypeTestNode::FloatBound { may_nan: true, .. }
    ));
    let f64_bounded = arena.float(FloatDomain::F64(FloatInterval::<CanonF64>::closed(
        CanonF64::new(0.0),
        CanonF64::new(1.0),
        false,
    )));
    assert!(matches!(
        build_type_test_spec(&arena, f64_bounded, false)
            .expect("bounded f64")
            .nodes[0],
        TypeTestNode::FloatBound { may_nan: false, .. }
    ));
    let f16_ty = arena.float(FloatDomain::F16(FloatInterval::<CanonF16>::top()));
    let bf16_ty = arena.float(FloatDomain::Bf16(FloatInterval::<CanonBf16>::top()));
    let f32_ty = arena.float(FloatDomain::F32(FloatInterval::<CanonF32>::top()));
    let f64_top = arena.float(FloatDomain::F64(FloatInterval::<CanonF64>::top()));
    for fty in [f16_ty, bf16_ty, f32_ty, f64_top] {
        assert!(build_type_test_spec(&arena, fty, false).is_some());
    }

    // Unsupported Mu type -> None.
    let mu_ty = arena.intern(TypeNode::Mu {
        name: Some(SymId(1)),
        body: arena.int_ty,
    });
    assert!(build_type_test_spec(&arena, mu_ty, false).is_none());
}

#[test]
fn finish_is_negated_atom_and_missing_classifications() {
    let src = "\
        f(x: int | #bad) -> bool = x is not #bad;\n\
        main() -> bool = f(1);\n\
    ";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert!(!typed.has_errors());
    let _ = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("elaborate negated atom is");
    assert!(classify_dynamic_is_expr(&typed, ExprId(999_999), false).is_none());
    assert!(classify_dynamic_is_pat(&typed, PatId(999_999)).is_none());
}
