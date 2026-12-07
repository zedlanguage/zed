//! Regression tests for computed record lookup `p[k]` in `coll_lookup.rs`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_types::{LookupOutcome, MissAtomKind, TypeArena, classify_lookup};

#[test]
fn record_computed_lookup_returns_field_union_or_any() {
    let mut interner = Interner::new();
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let c_sym = interner.intern("c");
    let mut arena = TypeArena::new();

    let rec = arena.record([(a_sym, arena.int_ty), (b_sym, arena.str_ty)]);
    let ka = arena.atom(a_sym);
    let kb = arena.atom(b_sym);
    let kc = arena.atom(c_sym);
    let kab = arena.union([ka, kb]);
    let int_or_str = arena.union([arena.int_ty, arena.str_ty]);
    let any_atom = arena.any_atom;
    let any_ty = arena.any;
    let any_struct = arena.any_struct;

    assert_eq!(
        classify_lookup(&mut arena, rec, ka),
        LookupOutcome::Total(arena.int_ty)
    );
    assert_eq!(
        classify_lookup(&mut arena, rec, kab),
        LookupOutcome::Total(int_or_str)
    );
    assert_eq!(
        classify_lookup(&mut arena, rec, kc),
        LookupOutcome::Total(any_ty)
    );
    assert_eq!(
        classify_lookup(&mut arena, rec, any_atom),
        LookupOutcome::Total(any_ty)
    );
    assert_eq!(
        classify_lookup(&mut arena, any_struct, ka),
        LookupOutcome::Total(any_ty)
    );
}

#[test]
fn closed_record_computed_lookup_distinguishes_total_fallible_and_always_miss() {
    let mut interner = Interner::new();
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let c_sym = interner.intern("c");
    let mut arena = TypeArena::new();

    let closed = arena.closed_record([(a_sym, arena.int_ty), (b_sym, arena.str_ty)]);
    let empty_closed = arena.closed_record([]);
    let ka = arena.atom(a_sym);
    let kb = arena.atom(b_sym);
    let kc = arena.atom(c_sym);
    let kab = arena.union([ka, kb]);
    let kac = arena.union([ka, kc]);
    let int_or_str = arena.union([arena.int_ty, arena.str_ty]);
    let any_atom = arena.any_atom;

    assert_eq!(
        classify_lookup(&mut arena, empty_closed, ka),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut arena, closed, ka),
        LookupOutcome::Total(arena.int_ty)
    );
    assert_eq!(
        classify_lookup(&mut arena, closed, kab),
        LookupOutcome::Total(int_or_str)
    );
    assert_eq!(
        classify_lookup(&mut arena, closed, kc),
        LookupOutcome::AlwaysMiss
    );
    assert_eq!(
        classify_lookup(&mut arena, closed, kac),
        LookupOutcome::Fallible {
            val: arena.int_ty,
            miss: MissAtomKind::NotFound,
        }
    );
    assert_eq!(
        classify_lookup(&mut arena, closed, any_atom),
        LookupOutcome::Fallible {
            val: int_or_str,
            miss: MissAtomKind::NotFound,
        }
    );

    let only_a = arena.closed_record([(a_sym, arena.int_ty)]);
    let only_b = arena.closed_record([(b_sym, arena.str_ty)]);
    let union_closed = arena.union([only_a, only_b]);
    assert_eq!(
        classify_lookup(&mut arena, union_closed, ka),
        LookupOutcome::Fallible {
            val: arena.int_ty,
            miss: MissAtomKind::NotFound,
        }
    );
}
