//! Correctness tests for indexed `ConjDiff` coinductive subsumption over
//! mutually recursive cycle groups.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_types::{SubtypeChecker, TypeArena};

fn build_two_cycles(
    m: usize,
    same_base: bool,
) -> Result<(TypeArena, zed_types::TypeId), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let e_ty = arena.atom(interner.intern("e"));
    let f_ty = if same_base {
        e_ty
    } else {
        arena.atom(interner.intern("f"))
    };
    let s = interner.intern("s");
    let mut defs_a = Vec::with_capacity(m);
    let mut defs_b = Vec::with_capacity(m);
    for i in 0..m {
        let next = arena.mu_var(((i + 1) % m) as u32);
        let step = arena.atom_payload(s, next);
        defs_a.push((None, arena.union([e_ty, step])));
        defs_b.push((None, arena.union([f_ty, step])));
    }
    let a = arena.mu_group(&defs_a)?;
    let b = arena.mu_group(&defs_b)?;
    let q = arena.inter([a[0], b[0]]);
    Ok((arena, q))
}

#[test]
fn two_group_disjoint_cycles_empty_and_overlapping_nonempty()
-> Result<(), Box<dyn std::error::Error>> {
    let (arena_disjoint, q_disjoint) = build_two_cycles(64, false)?;
    let mut c1 = SubtypeChecker::new(&arena_disjoint);
    assert!(c1.is_empty(q_disjoint)?);

    let (arena_same, q_same) = build_two_cycles(64, true)?;
    let mut c2 = SubtypeChecker::new(&arena_same);
    assert!(!c2.is_empty(q_same)?);
    Ok(())
}
