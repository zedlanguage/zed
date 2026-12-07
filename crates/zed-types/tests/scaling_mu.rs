//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R4-02a/mu-types`
//! (`RetiredInstructions` + `CountingAllocator` heap bytes, `<= 9.0x` preferred,
//! `< 10.5x` hard cap, zero setup/teardown noise inside measured closures, plus
//! an explicit quadratic negative control proving `zed-benchkit` catches
//! superlinear regressions).

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_domains::Interval;
use zed_intern::Interner;
use zed_types::{
    SubtypeChecker, TypeArena, format_type, has_negative_recursive_occurrence, is_fold_eligible,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_linear_scaling(report: &ScalingReport, min_work_ratio: f64) {
    eprintln!(
        "[PMU] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    let bytes_ok = report.assert_bytes(BytesExpectation::MustAllocate);
    assert!(
        bytes_ok.is_ok(),
        "{} failed MustAllocate: {bytes_ok:?}",
        report.name
    );
    let work_ok = report.assert_work(WorkExpectation::Linear {
        min_ratio: min_work_ratio,
    });
    assert!(
        work_ok.is_ok(),
        "{} failed Linear work lower bound: {work_ok:?}",
        report.name
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x (small={}, large={})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.work_small,
        report.work_large
    );
    assert!(
        report.bytes_ratio.is_some(),
        "{} MustAllocate guarantees bytes_ratio",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x (small={}, large={})",
            report.name,
            br,
            PREFERRED_RATIO,
            report.bytes_small,
            report.bytes_large
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn r4_02a_mu_types_pmu_scaling_suite() {
    // 1. N-variant recursive tagged AST enum coinductive subtyping:
    //    `mu X. #nil | #v0(int[0..=5], X) | ... | #vN(int[0..=5], X)`
    //    `<: mu Y. #nil | #v0(int, Y) | ... | #vN(int, Y)`.
    let enum_rep = check_scaling(
        "mu_wide_tagged_enum_subtyping",
        128,
        5,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let nil = arena.atom(interner.intern("nil"));
            let x0 = arena.mu_var(0);
            let small_int = arena.int_interval(Interval::from_i64(0, 5));
            let mut sub_arms = Vec::with_capacity(n + 1);
            let mut sup_arms = Vec::with_capacity(n + 1);
            sub_arms.push(nil);
            sup_arms.push(nil);
            for i in 0..n {
                let tag = interner.intern(&format!("v{i}"));
                let p_sub = arena.tuple([small_int, x0]);
                let p_sup = arena.tuple([arena.int_ty, x0]);
                sub_arms.push(arena.atom_payload(tag, p_sub));
                sup_arms.push(arena.atom_payload(tag, p_sup));
            }
            let sub_body = arena.union(sub_arms);
            let sup_body = arena.union(sup_arms);
            let sub_mu = arena.mu(None, sub_body).unwrap();
            let sup_mu = arena.mu(None, sup_body).unwrap();
            (arena, sub_mu, sup_mu)
        },
        |(arena, sub_mu, sup_mu)| {
            let mut checker = SubtypeChecker::new(arena);
            let sub_ok = checker.is_subtype(*sub_mu, *sup_mu).unwrap();
            let empty = checker.is_empty(*sub_mu).unwrap();
            assert!(sub_ok && !empty);
            black_box((sub_ok, empty))
        },
    )
    .unwrap();
    assert_linear_scaling(&enum_rep, 4.0);

    // 2. N-field recursive structural record coinductive subtyping:
    //    `mu X. { f0: int[0..=5], ..., fN: int[0..=5], next: X | #none }`
    //    `<: mu Y. { f0: int, ..., fN: int, next: Y | #none }`.
    let rec_rep = check_scaling(
        "mu_wide_record_subtyping",
        128,
        5,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let none = arena.atom(interner.intern("none"));
            let next_sym = interner.intern("next");
            let x0 = arena.mu_var(0);
            let opt_x = arena.union([x0, none]);
            let small_int = arena.int_interval(Interval::from_i64(0, 5));
            let mut sub_fields = Vec::with_capacity(n + 1);
            let mut sup_fields = Vec::with_capacity(n + 1);
            sub_fields.push((next_sym, opt_x));
            sup_fields.push((next_sym, opt_x));
            for i in 0..n {
                let f = interner.intern(&format!("f{i}"));
                sub_fields.push((f, small_int));
                sup_fields.push((f, arena.int_ty));
            }
            let sub_body = arena.record(sub_fields);
            let sup_body = arena.record(sup_fields);
            let sub_mu = arena.mu(None, sub_body).unwrap();
            let sup_mu = arena.mu(None, sup_body).unwrap();
            (arena, sub_mu, sup_mu)
        },
        |(arena, sub_mu, sup_mu)| {
            let mut checker = SubtypeChecker::new(arena);
            let sub_ok = checker.is_subtype(*sub_mu, *sup_mu).unwrap();
            let empty = checker.is_empty(*sub_mu).unwrap();
            assert!(sub_ok && !empty);
            black_box((sub_ok, empty))
        },
    )
    .unwrap();
    assert_linear_scaling(&rec_rep, 4.0);

    // 3. N-node DAG of recursive definitions lowered via `mu_group` + formatted via `TyDoc`.
    let group_rep = check_scaling_fresh(
        "mu_group_dag_lowering_and_format",
        128,
        5,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let nil_ty = arena.atom(interner.intern("nil"));
            let cons = interner.intern("cons");
            let mut defs = Vec::with_capacity(n);
            for i in 0..n {
                let sym = interner.intern(&format!("L{i}"));
                let self_var = arena.mu_var(i as u32);
                let payload = if i == 0 {
                    arena.tuple([arena.int_ty, self_var])
                } else {
                    let prev_var = arena.mu_var((i - 1) as u32);
                    arena.tuple([prev_var, self_var])
                };
                let c = arena.atom_payload(cons, payload);
                let body = arena.union([nil_ty, c]);
                defs.push((Some(sym), body));
            }
            (interner, arena, defs)
        },
        |(interner, mut arena, defs)| {
            let out = arena.mu_group(&defs).unwrap();
            let last_str = format_type(&arena, &interner, *out.last().unwrap());
            (interner, arena, defs, out, last_str)
        },
    )
    .unwrap();
    assert_linear_scaling(&group_rep, 4.0);

    // 4. Single m-node mutually recursive sparse cycle (`m = 64 -> 512`) lowered
    //    via `mu_group` and formatted via `TyDoc` in `O(m log m)` work & bytes.
    let cycle_lower_rep = check_scaling_fresh(
        "mu_group_sparse_cycle_lowering_and_format",
        64,
        5,
        |m| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let nil_ty = arena.atom(interner.intern("nil"));
            let mut defs = Vec::with_capacity(m);
            for i in 0..m {
                let name = interner.intern(&format!("C{i}"));
                let tag = interner.intern(&format!("c{i}"));
                let next_var = arena.mu_var(((i + 1) % m) as u32);
                let pair = arena.tuple([arena.int_ty, next_var]);
                let step = arena.atom_payload(tag, pair);
                let body = arena.union([nil_ty, step]);
                defs.push((Some(name), body));
            }
            (interner, arena, defs)
        },
        |(interner, mut arena, defs)| {
            let out = arena.mu_group(&defs).unwrap();
            let formatted = format_type(&arena, &interner, out[0]);
            (interner, arena, defs, out, formatted)
        },
    )
    .unwrap();
    assert_linear_scaling(&cycle_lower_rep, 4.0);

    // 5. Coinductive subtyping & emptiness traversing all `m` states of a single
    //    mutually recursive sparse cycle (`m = 64 -> 512`) against `List(int)`.
    let cycle_sub_rep = check_scaling(
        "mu_group_sparse_cycle_subtyping_and_emptiness",
        64,
        5,
        |m| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let nil_ty = arena.atom(interner.intern("nil"));
            let cons = interner.intern("cons");
            let x0 = arena.mu_var(0);
            let list_pair = arena.tuple([arena.int_ty, x0]);
            let list_cons = arena.atom_payload(cons, list_pair);
            let list_body = arena.union([nil_ty, list_cons]);
            let list_ty = arena.mu(Some(interner.intern("List")), list_body).unwrap();
            let mut defs = Vec::with_capacity(m);
            for i in 0..m {
                let next_var = arena.mu_var(((i + 1) % m) as u32);
                let pair = arena.tuple([arena.int_ty, next_var]);
                let step = arena.atom_payload(cons, pair);
                let body = if i == 0 {
                    arena.union([nil_ty, step])
                } else {
                    step
                };
                defs.push((None, body));
            }
            let cycle = arena.mu_group(&defs).unwrap();
            (arena, cycle[0], list_ty)
        },
        |(arena, cycle_head, list_ty)| {
            let mut checker = SubtypeChecker::new(arena);
            let sub_ok = checker.is_subtype(*cycle_head, *list_ty).unwrap();
            let empty = checker.is_empty(*cycle_head).unwrap();
            assert!(sub_ok && !empty);
            black_box((sub_ok, empty))
        },
    )
    .unwrap();
    assert_linear_scaling(&cycle_sub_rep, 4.0);

    // 6. Negative-occurrence + `.fold`-eligibility analysis across N-variant recursive AST.
    let analysis_rep = check_scaling(
        "mu_negative_occurrence_and_fold_analysis",
        256,
        5,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let x0 = arena.mu_var(0);
            let mut arms = Vec::with_capacity(n + 1);
            arms.push(arena.atom(interner.intern("leaf")));
            for i in 0..n {
                let tag = interner.intern(&format!("k{i}"));
                let p = arena.tuple([arena.int_ty, x0]);
                arms.push(arena.atom_payload(tag, p));
            }
            let body = arena.union(arms);
            let ast_mu = arena.mu(None, body).unwrap();
            (arena, ast_mu)
        },
        |(arena, ast_mu)| {
            let neg = has_negative_recursive_occurrence(arena, *ast_mu);
            let fold = is_fold_eligible(arena, *ast_mu);
            assert!(!neg && fold);
            black_box((neg, fold))
        },
    )
    .unwrap();
    assert_linear_scaling(&analysis_rep, 4.0);

    // 6b. Sparse `128 -> 1_024`-member mutual `mu_group` where EVERY member carries the
    //     identical display hint `Some(sym_a)`: `print_mu` must format in `O(N)` work & bytes
    //     (`<= 9.0x`, NOT `O(N^2)` linear suffix probing).
    let repeated_hint_rep = check_scaling(
        "mu_group_repeated_hint_print_128_to_1024",
        128,
        5,
        |m| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let sym_a = interner.intern("A");
            let nil_ty = arena.atom(interner.intern("nil"));
            let mut defs = Vec::with_capacity(m);
            for i in 0..m {
                let tag = interner.intern(&format!("t{i}"));
                let next_var = arena.mu_var(((i + 1) % m) as u32);
                let step = arena.atom_payload(tag, next_var);
                let body = if i == 0 {
                    arena.union([nil_ty, step])
                } else {
                    step
                };
                defs.push((Some(sym_a), body));
            }
            let out = arena.mu_group(&defs).unwrap();
            (interner, arena, out[0])
        },
        |(interner, arena, root)| {
            let formatted = format_type(arena, interner, *root);
            assert!(formatted.starts_with("mu A. "));
            black_box(formatted)
        },
    )
    .unwrap();
    assert_linear_scaling(&repeated_hint_rep, 4.0);

    // 6c. Two-group `ConjDiff` coinduction (`m = 64 -> 512`) proving indexed
    //     active hypothesis lookup scales linearly (not `O(m^2)`).
    let two_group_rep = check_scaling(
        "mu_two_group_conj_diff_coinduction",
        64,
        5,
        |m| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let e_ty = arena.atom(interner.intern("e"));
            let f_ty = arena.atom(interner.intern("f"));
            let s = interner.intern("s");
            let mut defs_a = Vec::with_capacity(m);
            let mut defs_b = Vec::with_capacity(m);
            for i in 0..m {
                let next = arena.mu_var(((i + 1) % m) as u32);
                let step = arena.atom_payload(s, next);
                defs_a.push((None, arena.union([e_ty, step])));
                defs_b.push((None, arena.union([f_ty, step])));
            }
            let Ok(a) = arena.mu_group(&defs_a) else {
                assert!(arena.mu_group(&defs_a).is_ok());
                return (arena, e_ty);
            };
            let Ok(b) = arena.mu_group(&defs_b) else {
                assert!(arena.mu_group(&defs_b).is_ok());
                return (arena, f_ty);
            };
            let q = arena.inter([a[0], b[0]]);
            (arena, q)
        },
        |(arena, q)| {
            let mut checker = SubtypeChecker::new(black_box(arena));
            let empty = checker.is_empty(black_box(*q));
            assert_eq!(empty, Ok(true));
            black_box(empty)
        },
    );
    assert!(
        two_group_rep.is_ok(),
        "two-group coinduction scaling failed: {two_group_rep:?}"
    );
    if let Ok(rep) = two_group_rep {
        assert_linear_scaling(&rep, 4.0);
    }

    // 7. Explicit quadratic negative control proving `zed-benchkit` catches superlinear blowup.
    let neg_res = check_scaling(
        "mu_negative_control_quadratic",
        64,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(neg_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected BenchError::WorkLimitExceeded for quadratic workload, got: {neg_res:?}"
    );
}
