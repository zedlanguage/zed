//! Phase C audit regression tests for `zed-types` covering:
//! - Deduplication of effective congruences in `int_set_cong` (`ty-quant-intset` F6).
//! - Iterative zero-stack-overflow `classify_lookup` over deep `Diff` chains.
//! - Iterative zero-stack-overflow `Display` for deeply nested `FacetArg`.
//! - Deterministic `record_with_fields` handling of duplicate field updates.
//! - Non-shadowing binder numbering and restoration in `format_type` for nested single `Mu`.

use std::fmt::{self, Write as _};

use zed_domains::{Congruence, IntDomain, Interval};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_types::int_set::int_diff_is_empty;
use zed_types::{
    FacetArg, LookupOutcome, MissAtomKind, TypeArena, TypeRefusalKind, classify_lookup,
    format_type, is_empty, record_field_type, record_with_fields,
};

fn cong_dom(iv: Interval, m: i64, r: i64) -> IntDomain {
    let opt = IntDomain::reduce(iv, Congruence::new(Int::from(m), Int::from(r)), None);
    assert!(opt.is_some(), "expected non-empty congruence domain");
    opt.unwrap_or_else(IntDomain::top)
}

#[test]
fn int_diff_deduplicates_colliding_effective_congruences_unbounded_bounded_and_sweep() {
    // Unbounded: pos = [0 mod 6], neg = [0 mod 4, 0 mod 12, 0 mod 9].
    // Meeting with (0 mod 6) yields [0 mod 12, 0 mod 12, 0 mod 18].
    // True combined density = 1/2 + 1/3 = 5/6 < 1 (e.g., 6 is uncovered),
    // whereas un-deduplicated density summed 1/2 + 1/2 + 1/3 = 4/3 >= 1 -> false refusal!
    let pos = [cong_dom(Interval::top(), 6, 0)];
    let neg = [
        cong_dom(Interval::top(), 4, 0),
        cong_dom(Interval::top(), 12, 0),
        cong_dom(Interval::top(), 9, 0),
    ];
    assert_eq!(int_diff_is_empty(&pos, &neg), Ok(false));

    // Bounded equivalent: pos = [0..=100, 0 mod 6] (17 values),
    // neg = [0 mod 4, 0 mod 12, 0 mod 9] -> unique hits = 9 (0 mod 12) + 6 (0 mod 18) = 15 < 17.
    let pos_b = [cong_dom(Interval::from_i64(0, 100), 6, 0)];
    assert_eq!(int_diff_is_empty(&pos_b, &neg), Ok(false));

    // Partial sweep-line segment deduplication: segment [0..=100] combines full `0 mod 12`
    // and partial `0..=50 & 0 mod 4` (which also meets `0 mod 6` to `0 mod 12`).
    let neg_partial = [
        cong_dom(Interval::from_i64(0, 50), 4, 0),
        cong_dom(Interval::from_i64(0, 100), 12, 0),
        cong_dom(Interval::from_i64(0, 100), 9, 0),
    ];
    assert_eq!(int_diff_is_empty(&pos_b, &neg_partial), Ok(false));

    // Negative control: genuine non-dividing coprime system with unique density >= 1 still refuses.
    let all = [IntDomain::top()];
    let dense = [
        cong_dom(Interval::top(), 2, 0),
        cong_dom(Interval::top(), 3, 0),
        cong_dom(Interval::top(), 3, 1),
    ];
    let err = int_diff_is_empty(&all, &dense).expect_err("must refuse dense coprime cover");
    assert_eq!(err.kind, TypeRefusalKind::CoprimeCongruenceCover);
}

#[test]
fn classify_lookup_handles_deep_diff_chain_iteratively_without_stack_overflow() {
    let mut arena = TypeArena::new();
    let base = arena.array(arena.int_ty);
    let mut ty = base;
    for i in 1..=15_000i64 {
        // Subtract non-empty length singletons starting at 1 so `narrow_array_with_negations`
        // does not collapse them (lo == 0 is not contained in `i`), preserving a 15,000-deep
        // `TypeNode::Diff` chain that previously overflowed the native call stack.
        let excluded = arena.array_len(arena.int_ty, IntDomain::singleton(Int::from(i)));
        ty = arena.diff(ty, excluded);
    }
    let idx = arena.int_singleton(Int::zero());
    assert_eq!(
        classify_lookup(&mut arena, ty, idx),
        LookupOutcome::Fallible {
            val: arena.int_ty,
            miss: MissAtomKind::OutOfBounds,
        }
    );
}

#[test]
fn facet_arg_display_handles_deep_nesting_iteratively() {
    let mut arg = FacetArg::Int(7);
    for i in 0..4_000 {
        if i % 2 == 0 {
            arg = FacetArg::List(vec![arg, FacetArg::Bool(true)]);
        } else {
            arg = FacetArg::Named(vec![
                ("k".to_owned(), arg),
                ("m".to_owned(), FacetArg::Unit),
            ]);
        }
    }
    let rendered = arg.to_string();
    assert!(rendered.contains("7"));
    assert!(rendered.starts_with("(k: ["));
    assert!(rendered.ends_with(", m: ())"));
}

#[test]
fn record_with_fields_is_deterministic_on_duplicate_keys() {
    let mut arena = TypeArena::new();
    let x = SymId(1);
    let y = SymId(2);
    let rec = arena.record([(x, arena.int_ty), (y, arena.bool_ty)]);
    let one = arena.int_singleton(Int::one());
    let two = arena.int_singleton(Int::from(2));
    // Stable sort keeps the first entry for duplicate field keys deterministically.
    let bt = arena.bool_true;
    let updated_opt = record_with_fields(&mut arena, rec, &[(y, bt), (x, one), (x, two)]);
    assert!(updated_opt.is_some());
    if let Some(updated) = updated_opt {
        assert_eq!(record_field_type(&mut arena, updated, x), Some(one));
        assert_eq!(record_field_type(&mut arena, updated, y), Some(bt));
    }
}

#[test]
fn format_type_nested_single_mu_shared_hint_numbers_and_restores_siblings() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sym_x = interner.intern("X");
    let nil = arena.atom(interner.intern("nil"));
    let tag = interner.intern("c");

    // Inner: `mu X. #nil | #c((X, outer))` referencing both inner MuVar(0) and outer MuVar(1).
    let v0 = arena.mu_var(0);
    let v1 = arena.mu_var(1);
    let pair = arena.tuple([v0, v1]);
    let inner_cons = arena.atom_payload(tag, pair);
    let inner_body = arena.union([nil, inner_cons]);
    let inner_res = arena.mu(Some(sym_x), inner_body);
    assert!(inner_res.is_ok());
    let Ok(inner_mu) = inner_res else {
        return;
    };
    let outer_cons = arena.atom_payload(tag, inner_mu);
    let outer_body = arena.union([nil, outer_cons]);
    let outer_res = arena.mu(Some(sym_x), outer_body);
    assert!(outer_res.is_ok());
    let Ok(outer_mu) = outer_res else {
        return;
    };

    // Sibling tuple `(outer_mu, outer_mu)` must restore suffix counters so both
    // sides print identically as `mu X. ... mu X_1. ...`.
    let tup = arena.tuple([outer_mu, outer_mu]);
    let rendered = format_type(&arena, &interner, tup);
    let single = format_type(&arena, &interner, outer_mu);
    assert!(single.contains("mu X."));
    assert!(single.contains("mu X_1."));
    assert_eq!(rendered, format!("({single}, {single})"));
}

struct FailAfter(usize);
impl fmt::Write for FailAfter {
    fn write_str(&mut self, _s: &str) -> fmt::Result {
        if self.0 == 0 {
            Err(fmt::Error)
        } else {
            self.0 -= 1;
            Ok(())
        }
    }
}

#[test]
fn phase_c_cov_facet_display_err_empty_fn_disjoint_and_ap_moduli() {
    // 1. Exercise `?` error propagation across all `Display for FacetArg` variants.
    let arg = FacetArg::Named(vec![
        ("u".to_owned(), FacetArg::Unit),
        ("b".to_owned(), FacetArg::Bool(true)),
        ("i".to_owned(), FacetArg::Int(7)),
        ("a".to_owned(), FacetArg::Atom("ok".to_owned())),
        ("s".to_owned(), FacetArg::Str("hi".to_owned())),
        ("e".to_owned(), FacetArg::LatticeElem(2)),
        (
            "xs".to_owned(),
            FacetArg::List(vec![FacetArg::Int(1), FacetArg::Int(2)]),
        ),
    ]);
    for budget in 0..32 {
        let _ = write!(FailAfter(budget), "{arg}");
    }

    // 2. Exercise `empty_fn_multi` `step_check_disjoint` fast carrier-disjoint skip (`line 442`):
    //    p3 & p4 overlap on `bool` so `state.has_overlap = true`, while `neg` only activates
    //    `[p0(0..=5), p1(6..=10), p2(str)]`, failing `(0,1)` overlap and fast-skipping `(0,2)`/`(1,2)`.
    let mut arena = TypeArena::new();
    let i05 = arena.int_domain(cong_dom(Interval::from_i64(0, 5), 1, 0));
    let i610 = arena.int_domain(cong_dom(Interval::from_i64(6, 10), 1, 0));
    let i010 = arena.int_domain(cong_dom(Interval::from_i64(0, 10), 1, 0));
    let ib = arena.union([arena.int_ty, arena.bool_ty]);
    let p_fn0 = arena.func(vec![i05], ib);
    let p_fn1 = arena.func(vec![i610], ib);
    let p_fn2 = arena.func(vec![arena.str_ty], ib);
    let p_fn2b = arena.func(vec![arena.bytes_ty], ib);
    let p_fn3 = arena.func(vec![arena.bool_ty], ib);
    let p_fn4 = arena.func(vec![arena.bool_true], arena.bool_ty);
    let p_inter = arena.inter([p_fn0, p_fn1, p_fn2, p_fn2b, p_fn3, p_fn4]);
    let neg_dom = arena.union([i010, arena.str_ty, arena.bytes_ty]);
    let n_fn = arena.func(vec![neg_dom], arena.int_ty);
    let diff = arena.diff(p_inter, n_fn);
    assert_eq!(is_empty(&arena, diff), Ok(false));

    // 3. Exercise `int_set_cover` bounded sweep expiration (`lines 407-420`), AP i128 fast path,
    //    and BigInt fallback via finite singleton sets.
    let pos_sweep = [
        IntDomain::singleton(Int::from(5)),
        IntDomain::singleton(Int::from(11)),
        IntDomain::singleton(Int::from(20)),
    ];
    let neg_sweep = [
        cong_dom(Interval::from_i64(0, 10), 5, 0),
        cong_dom(Interval::from_i64(0, 12), 5, 0),
        cong_dom(Interval::from_i64(10, 15), 1, 0),
        cong_dom(Interval::from_i64(18, 25), 2, 0),
    ];
    assert_eq!(int_diff_is_empty(&pos_sweep, &neg_sweep), Ok(true));
    let pos_ap: Vec<IntDomain> = (0..60)
        .map(|i| IntDomain::singleton(Int::from(i * 2)))
        .collect();
    let neg_ap_i128 = [
        cong_dom(Interval::top(), 10_007, 0),
        cong_dom(Interval::top(), 10_009, 0),
        cong_dom(Interval::top(), 10_009, 2),
        cong_dom(Interval::top(), 10_006, 1),
    ];
    assert_eq!(int_diff_is_empty(&pos_ap, &neg_ap_i128), Ok(false));
    let neg_ap_huge_lcm = [
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::pow2(70), Int::zero()),
            None,
        )
        .unwrap_or_else(IntDomain::top),
        cong_dom(Interval::top(), 10_007, 0),
    ];
    assert_eq!(int_diff_is_empty(&pos_ap, &neg_ap_huge_lcm), Ok(false));
    let neg_ap_full = [
        cong_dom(Interval::top(), 10_007, 0),
        cong_dom(Interval::top(), 2, 0),
    ];
    assert_eq!(int_diff_is_empty(&pos_ap, &neg_ap_full), Ok(true));

    // BigInt AP (> i64::MAX): hits `filter_ap_bigint_mod` both `work <= alive` and `else` paths!
    let big = Int::from(i64::MAX).mul(&Int::from(4));
    let pos_big: Vec<IntDomain> = (0..12)
        .map(|i| IntDomain::singleton(big.add(&Int::from(i * 2))))
        .collect();
    let m_big = Int::from(i64::MAX).add(&Int::from(5));
    let neg_big = [
        IntDomain::reduce(
            Interval::top(),
            Congruence::new(m_big.clone(), Int::zero()),
            None,
        )
        .unwrap_or_else(IntDomain::top),
        cong_dom(Interval::top(), 5, 0),
        cong_dom(Interval::top(), 5, 1),
        cong_dom(Interval::top(), 5, 2),
        cong_dom(Interval::top(), 5, 3),
    ];
    assert_eq!(int_diff_is_empty(&pos_big, &neg_big), Ok(false));
}
