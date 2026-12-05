//! Hardware-PMU `1x -> 8x` scaling benchmarks and a differential correctness
//! regression for `R5C-B1` (residual of `R4-05`): wildcard tuple-slot
//! loose-atom checks memoize every node of the slot element types, so `N`
//! distinct slot elements that share one `N`-arm union below a `Diff` or
//! `Inter` node scale linearly (`<= 9.0x` instead of `44.59x` / `43.54x`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_check::{has_explicit_loose_atoms, tuple_slot_has_loose_atoms};
use zed_intern::SymId;
use zed_types::{TypeArena, TypeId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

/// Arena, union of all pairs, and the slot-1 element of every pair.
type Fixture = (TypeArena, TypeId, Vec<TypeId>);

fn sym(base: usize, i: usize) -> SymId {
    SymId(u32::try_from(base + i).unwrap_or(u32::MAX))
}

/// Builds `n` pairs `(#k_i, slot_i)` where `slot_i = wrap(shared, i)`.
fn build_pairs(
    mut a: TypeArena,
    shared: TypeId,
    n: usize,
    wrap: fn(&mut TypeArena, TypeId, TypeId) -> TypeId,
) -> Fixture {
    let mut slots = Vec::with_capacity(n);
    let pairs: Vec<TypeId> = (0..n)
        .map(|i| {
            let key = a.atom(sym(50_000, i));
            let payload = a.atom_payload(sym(60_000, i), a.int_ty);
            let slot = wrap(&mut a, shared, payload);
            slots.push(slot);
            a.tuple([key, slot])
        })
        .collect();
    let root = a.union(pairs);
    (a, root, slots)
}

fn atom_union(a: &mut TypeArena, n: usize) -> TypeId {
    let errs: Vec<TypeId> = (0..n).map(|i| a.atom(sym(1000, i))).collect();
    a.union(errs)
}

/// Slot 1 of pair `i` is `ErrU \ #p_i(int)`: `n` distinct `Diff` ids over one union.
fn build_diff(n: usize) -> Fixture {
    let mut a = TypeArena::new();
    let u = atom_union(&mut a, n);
    build_pairs(a, u, n, |a, u, p| a.diff(u, p))
}

/// Slot 1 of pair `i` is `ErrU & !#p_i(int)`: `n` distinct `Inter` ids over one union.
fn build_inter(n: usize) -> Fixture {
    let mut a = TypeArena::new();
    let u = atom_union(&mut a, n);
    build_pairs(a, u, n, |a, u, p| {
        let not_p = a.neg(p);
        a.inter([u, not_p])
    })
}

/// Slot 1 of pair `i` is `U \ #p_i(int)` where `U` has `n` non-atom arms and
/// one atom arm, so finding the atom by scanning `U` anew costs `O(n)` per pair.
fn build_sparse(n: usize) -> Fixture {
    let mut a = TypeArena::new();
    let mut arms: Vec<TypeId> = (0..n)
        .map(|i| {
            let tag = a.atom(sym(1000, i));
            a.tuple([tag, a.int_ty])
        })
        .collect();
    arms.insert(n / 2, a.atom(sym(900, 0)));
    let u = a.union(arms);
    build_pairs(a, u, n, |a, u, p| a.diff(u, p))
}

fn assert_linear(report: &ScalingReport) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn check_slot_scaling(name: &'static str, build: fn(usize) -> Fixture) -> BenchRes {
    let report = check_scaling(name, 32, 3, build, |(arena, root, _)| {
        black_box(tuple_slot_has_loose_atoms(
            black_box(arena),
            black_box(*root),
            2,
            1,
        ))
    })?;
    assert_linear(&report)?;
    Ok(())
}

#[test]
fn r5c_b1_shared_union_below_diff_scales_linearly_32_to_256() -> BenchRes {
    let (arena, root, _) = build_diff(16);
    assert!(tuple_slot_has_loose_atoms(&arena, root, 2, 1));
    check_slot_scaling("r5c_b1_wild_shared_union_below_diff", build_diff)
}

#[test]
fn r5c_b1_shared_union_below_inter_scales_linearly_32_to_256() -> BenchRes {
    let (arena, root, _) = build_inter(16);
    assert!(tuple_slot_has_loose_atoms(&arena, root, 2, 1));
    check_slot_scaling("r5c_b1_wild_shared_union_below_inter", build_inter)
}

#[test]
fn r5c_b1_shared_sparse_union_below_diff_scales_linearly_32_to_256() -> BenchRes {
    let (arena, root, _) = build_sparse(16);
    assert!(tuple_slot_has_loose_atoms(&arena, root, 2, 1));
    check_slot_scaling("r5c_b1_wild_shared_sparse_union_below_diff", build_sparse)
}

/// Negative control: the same `Diff` fixture, checked one slot element at a
/// time without a shared memo, is quadratic and must be rejected.
#[test]
fn r5c_b1_unmemoized_per_element_walk_is_rejected() {
    let quad = check_scaling(
        "r5c_b1_unmemoized_neg_ctrl",
        32,
        3,
        build_diff,
        |(arena, _, slots)| {
            let hits = slots
                .iter()
                .filter(|&&s| has_explicit_loose_atoms(black_box(arena), s))
                .count();
            black_box(hits)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "unmemoized control must exceed the work limit: {quad:?}"
    );
}

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, m: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.0 >> 33).unwrap_or(0) % m
    }
}

fn random_type(a: &mut TypeArena, pool: &[TypeId], rng: &mut Lcg) -> TypeId {
    let mut pick = || pool[rng.below(pool.len())];
    let (x, y, z) = (pick(), pick(), pick());
    match rng.below(9) {
        0 => a.union([x, y]),
        1 => a.union([x, y, z]),
        2 => a.inter([x, y]),
        3 => a.diff(x, y),
        4 => a.neg(x),
        5 => a.tuple([x, y]),
        6 => a.atom_payload(sym(7000, rng.below(3)), x),
        7 => {
            let var = a.mu_var(0);
            let rec = a.array(var);
            let body = a.union([x, rec]);
            a.mu(None, body).unwrap_or(x)
        }
        _ => a.array(x),
    }
}

/// The memoized slot walk must agree with `has_explicit_loose_atoms` on every
/// element, both one tuple at a time and across one shared traversal.
#[test]
fn r5c_b1_memoized_slot_walk_matches_reference_on_random_types() {
    let (mut total, mut trues) = (0usize, 0usize);
    for seed in 0..300u64 {
        let mut a = TypeArena::new();
        let mut rng = Lcg(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut pool = vec![
            a.int_ty,
            a.bool_ty,
            a.str_ty,
            a.any,
            a.any_atom,
            a.never,
            a.atom(SymId(9001)),
            a.atom(SymId(9002)),
        ];
        for _ in 0..40 {
            let e = random_type(&mut a, &pool, &mut rng);
            pool.push(e);
            let tup = a.tuple([a.int_ty, e]);
            let want = has_explicit_loose_atoms(&a, e);
            assert_eq!(
                tuple_slot_has_loose_atoms(&a, tup, 2, 1),
                want,
                "seed {seed} element {e:?}"
            );
            total += 1;
            trues += usize::from(want);
        }
        // Every prefix of the pool as one union of pairs: later elements reuse
        // memo entries (hit and hit-free) settled by earlier ones.
        for cut in [8, 16, 32, pool.len()] {
            let elems = &pool[pool.len() - cut..];
            let want = elems.iter().any(|&e| has_explicit_loose_atoms(&a, e));
            let tuples: Vec<TypeId> = elems.iter().map(|&e| a.tuple([a.int_ty, e])).collect();
            let all = a.union(tuples);
            assert_eq!(
                tuple_slot_has_loose_atoms(&a, all, 2, 1),
                want,
                "seed {seed} cut {cut}"
            );
        }
    }
    assert!(
        trues > total / 10 && trues < total - total / 10,
        "degenerate sample: {trues} of {total}"
    );
}
