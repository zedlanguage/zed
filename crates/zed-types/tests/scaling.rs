//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for `zed-types` using
//! `zed_benchkit` (verifying `<= 9.0x` preferred ratio on BOTH
//! `RetiredInstructions` and `CountingAllocator` heap bytes across all 5 core
//! type-system workloads).

use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, assert_bytes_ratio,
    check_scaling, check_scaling_fresh,
};
use zed_domains::{FloatInterval64, Interval};
use zed_intern::Interner;
use zed_num::CanonF64;
use zed_types::{
    KeyValidity, LookupOutcome, SubtypeChecker, TypeArena, TypeWitness, classify_lookup,
    format_type, format_witness, is_finite_collection, is_valid_key_type, record_with_field,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.bytes_ratio.is_some(),
        "{} CountingAllocator must observe heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn zed_types_o_n_log_n_scaling_suite() {
    // 1. Arena hash-consing (bulk intern + deduplication hits).
    let intern_rep = check_scaling(
        "type_arena_hash_consing",
        1_024,
        3,
        |n| {
            let mut interner = Interner::new();
            let syms: Vec<_> = (0..n)
                .map(|i| interner.intern(&format!("tag_{i}")))
                .collect();
            syms
        },
        |syms| {
            let mut arena = TypeArena::new();
            let mut ids = Vec::with_capacity(syms.len() * 3);
            for (i, &sym) in syms.iter().enumerate() {
                let lo = (i as i64) * 3;
                let iv = arena.int_interval(Interval::from_i64(lo, lo + 1));
                let atom = arena.atom(sym);
                let tup = arena.tuple([iv, atom]);
                let f = arena.func([iv], tup);
                // Re-intern identical types to exercise hash-consing dedup hits.
                let iv_dup = arena.int_interval(Interval::from_i64(lo, lo + 1));
                let tup_dup = arena.tuple([iv_dup, atom]);
                debug_assert_eq!(tup, tup_dup);
                ids.push(f);
            }
            black_box((arena.len(), ids));
        },
    )
    .unwrap();
    assert_scaling(&intern_rep);

    // 2. Canonical union & intersection normalization on large mixed type sets.
    let norm_rep = check_scaling(
        "union_inter_canonicalize",
        1_024,
        3,
        |n| {
            let mut interner = Interner::new();
            let syms: Vec<_> = (0..n)
                .map(|i| interner.intern(&format!("err_{i}")))
                .collect();
            syms
        },
        |syms| {
            let mut arena = TypeArena::new();
            let mut members = Vec::with_capacity(syms.len() * 3);
            for (i, &sym) in syms.iter().enumerate() {
                let base = (i as i64) * 4;
                members.push(arena.int_interval(Interval::from_i64(base, base + 1)));
                let f_lo = (i as f64) * 4.0;
                members.push(arena.f64_interval(FloatInterval64::closed(
                    CanonF64::new(f_lo),
                    CanonF64::new(f_lo + 1.0),
                    false,
                )));
                members.push(arena.atom(sym));
            }
            let u = arena.union(members);
            let first_atom = arena.atom(syms[0]);
            let not_first = arena.neg(first_atom);
            let narrowed = arena.inter([u, not_first]);
            black_box((u, narrowed));
        },
    )
    .unwrap();
    assert_scaling(&norm_rep);

    // 3. Semantic subtyping on large unions of refined ints, floats, and bare/payload atoms.
    let scalar_sub_rep = check_scaling(
        "semantic_subtyping_scalars_and_atoms",
        1_024,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut sub_parts = Vec::with_capacity(n * 3);
            let mut sup_parts = Vec::with_capacity(n * 3 + 1);
            let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
            let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
            for i in 0..n {
                let base = (i as i64) * 10;
                sub_parts.push(arena.int_interval(Interval::from_i64(base, base + 4)));
                sup_parts.push(arena.int_interval(Interval::from_i64(base, base + 6)));

                let f = (i as f64) * 10.0;
                sub_parts.push(arena.f64_interval(FloatInterval64::closed(
                    CanonF64::new(f),
                    CanonF64::new(f + 2.0),
                    false,
                )));
                sup_parts.push(arena.f64_interval(FloatInterval64::closed(
                    CanonF64::new(f),
                    CanonF64::new(f + 4.0),
                    false,
                )));

                let tag = interner.intern(&format!("e_{i}"));
                if i % 2 == 0 {
                    sub_parts.push(arena.atom(tag));
                    sup_parts.push(arena.atom(tag));
                } else {
                    sub_parts.push(arena.atom_payload(tag, r0_5));
                    sup_parts.push(arena.atom_payload(tag, r0_10));
                }
            }
            let extra = interner.intern("extra_tail");
            sup_parts.push(arena.atom(extra));
            let sub = arena.union(sub_parts);
            let sup = arena.union(sup_parts);
            (arena, sub, sup)
        },
        |(arena, sub, sup)| {
            let mut checker = SubtypeChecker::new(arena);
            let ok = checker.is_subtype(*sub, *sup).unwrap();
            let rev = checker.is_subtype(*sup, *sub).unwrap();
            assert!(ok);
            assert!(!rev);
            black_box((ok, rev));
        },
    )
    .unwrap();
    assert_scaling(&scalar_sub_rep);

    // 4. Semantic subtyping on large unions of tuples and arrows (including function-holding tuples).
    let compound_sub_rep = check_scaling(
        "semantic_subtyping_tuples_and_arrows",
        512,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let mut tup_sub = Vec::with_capacity(n);
            let mut tup_sup = Vec::with_capacity(n + 1);
            let mut fn_sub = Vec::with_capacity(n);
            let mut fn_sup = Vec::with_capacity(n + 1);
            let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
            let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
            for i in 0..n {
                let k = (i as i64) * 3;
                let dom = arena.int_interval(Interval::from_i64(k, k + 1));
                let f_narrow = arena.func([dom], r0_5);
                let f_wide = arena.func([dom], r0_10);
                fn_sub.push(f_narrow);
                fn_sup.push(f_wide);
                tup_sub.push(arena.tuple([dom, arena.bool_true]));
                tup_sup.push(arena.tuple([dom, arena.bool_true]));
            }
            let extra_dom = arena.int_interval(Interval::from_i64(-100, -90));
            tup_sup.push(arena.tuple([extra_dom, arena.bool_false]));
            fn_sup.push(arena.func([extra_dom], r0_10));
            let ts = arena.union(tup_sub);
            let tsup = arena.union(tup_sup);
            let fs = arena.union(fn_sub);
            let fsup = arena.union(fn_sup);
            (arena, ts, tsup, fs, fsup)
        },
        |(arena, ts, tsup, fs, fsup)| {
            let mut checker = SubtypeChecker::new(arena);
            let t_ok = checker.is_subtype(*ts, *tsup).unwrap();
            let f_ok = checker.is_subtype(*fs, *fsup).unwrap();
            assert!(t_ok);
            assert!(f_ok);
            black_box((t_ok, f_ok));
        },
    )
    .unwrap();
    assert_scaling(&compound_sub_rep);

    // 5. Canonical TyDoc formatting on large mixed unions.
    let print_rep = check_scaling(
        "ty_doc_canonical_printing",
        1_024,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut parts = Vec::with_capacity(n * 2);
            for i in 0..n {
                let base = (i as i64) * 4;
                let iv = arena.int_interval(Interval::from_i64(base, base + 1));
                let sym = interner.intern(&format!("a_{i:05}"));
                parts.push(iv);
                parts.push(arena.atom(sym));
            }
            let union_ty = arena.union(parts);
            (arena, interner, union_ty)
        },
        |(arena, interner, union_ty)| {
            let text = format_type(arena, interner, *union_ty);
            black_box(text);
        },
    )
    .unwrap();
    assert_scaling(&print_rep);

    // 6. Wide structural records: interning, width+depth subtyping, `with` update, and TyDoc print.
    let record_rep = check_scaling(
        "structural_records_subtyping_and_print",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let syms: Vec<_> = (0..n)
                .map(|i| interner.intern(&format!("field_{i:05}")))
                .collect();
            (interner, syms)
        },
        |(interner, syms)| {
            let mut arena = TypeArena::new();
            let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
            let r0_10 = arena.int_interval(Interval::from_i64(0, 10));
            let wide_fields: Vec<_> = syms.iter().map(|&s| (s, r0_5)).collect();
            let narrow_fields: Vec<_> = syms
                .iter()
                .take(syms.len() / 2)
                .map(|&s| (s, r0_10))
                .collect();
            let wide = arena.record(wide_fields);
            let narrow = arena.record(narrow_fields);
            let str_ty = arena.str_ty;
            let updated = record_with_field(&mut arena, wide, syms[0], str_ty).unwrap();
            let mut checker = SubtypeChecker::new(&arena);
            assert!(checker.is_subtype(wide, narrow).unwrap());
            assert!(!checker.is_subtype(narrow, wide).unwrap());
            assert!(!checker.is_subtype(updated, narrow).unwrap());
            let printed = format_type(&arena, interner, wide);
            black_box((wide, narrow, updated, printed.len()));
        },
    )
    .unwrap();
    assert_scaling(&record_rep);

    // 7. R3-01 collections: single growing size-`n` union of Maps, Sets, Ranges,
    //    and length-refined Arrays checked under one SubtypeChecker + key check + print
    //    using `check_scaling_fresh` (zero `arena.clone()` in the timed closure).
    let coll_rep = check_scaling_fresh(
        "collections_subtyping_and_key_check",
        256,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let interner = Interner::new();
            let mut m_sub_parts = Vec::with_capacity(n);
            let mut m_sup_parts = Vec::with_capacity(n);
            let mut a_sub_parts = Vec::with_capacity(n);
            let mut a_sup_parts = Vec::with_capacity(n);
            let mut key_parts = Vec::with_capacity(n);
            let mut s_sub_parts = Vec::with_capacity(n);
            let mut s_sup_parts = Vec::with_capacity(n);
            for i in 0..n {
                let lo = (i as i64) * 8;
                let k_sub = arena.int_interval(Interval::from_i64(lo, lo + 2));
                let k_sup = arena.int_interval(Interval::from_i64(lo, lo + 5));
                key_parts.push(k_sub);
                m_sub_parts.push(arena.map(k_sub, arena.bool_true));
                m_sup_parts.push(arena.map(k_sup, arena.bool_ty));
                s_sub_parts.push(arena.set(k_sub));
                s_sup_parts.push(arena.set(k_sup));
                a_sub_parts.push(arena.array_exact_len(k_sub, i + 1));
                a_sup_parts.push(arena.array_exact_len(k_sup, i + 1));
            }
            let m_sub = arena.union(m_sub_parts);
            let m_sup = arena.union(m_sup_parts);
            let s_sub = arena.union(s_sub_parts);
            let s_sup = arena.union(s_sup_parts);
            let a_sub = arena.union(a_sub_parts);
            let a_sup = arena.union(a_sup_parts);
            let big_key = arena.union(key_parts);
            let r_sub = arena.finite_range(big_key);
            let r_sup = arena.range(arena.int_ty);
            let arr_big = arena.array_exact_len(arena.int_ty, n + 2);
            let idx0 = arena.int_interval(Interval::from_i64(0, 0));
            (
                arena, interner, m_sub, m_sup, s_sub, s_sup, a_sub, a_sup, r_sub, r_sup, big_key,
                arr_big, idx0,
            )
        },
        |(
            mut arena,
            interner,
            m_sub,
            m_sup,
            s_sub,
            s_sup,
            a_sub,
            a_sup,
            r_sub,
            r_sup,
            big_key,
            arr_big,
            idx0,
        )| {
            let mut checker = SubtypeChecker::new(&arena);
            assert!(checker.is_subtype(m_sub, m_sup).unwrap());
            assert!(checker.is_subtype(s_sub, s_sup).unwrap());
            assert!(checker.is_subtype(a_sub, a_sup).unwrap());
            assert!(checker.is_subtype(r_sub, r_sup).unwrap());
            assert_eq!(is_valid_key_type(&arena, big_key), KeyValidity::Valid);
            assert!(is_finite_collection(&arena, m_sub));
            assert!(!is_finite_collection(&arena, r_sup));
            let printed = format_type(&arena, &interner, a_sub);
            assert!(matches!(
                classify_lookup(&mut arena, arr_big, idx0),
                LookupOutcome::Total(_)
            ));
            black_box(printed.len());
        },
    )
    .unwrap();
    assert_scaling(&coll_rep);

    // 8. Deeply nested TypeWitness surface formatting (`256 -> 2,048` depth) must scale O(d).
    let build_deep_witness = |depth: usize| {
        let arena = TypeArena::new();
        let mut interner = Interner::new();
        let tag = interner.intern("wrap");
        let field = interner.intern("v");
        let mut cur = TypeWitness::Int(zed_num::Int::from(7));
        for i in 0..depth {
            cur = match i % 3 {
                0 => TypeWitness::Tuple(vec![cur]),
                1 => TypeWitness::Atom {
                    name: tag,
                    payload: Some(Box::new(cur)),
                },
                _ => TypeWitness::Record(vec![(field, cur)]),
            };
        }
        (arena, interner, cur)
    };
    // Exact structural rendering verification independent of the timed scaling closure.
    {
        let (a, i, w) = build_deep_witness(6);
        assert_eq!(
            format_witness(&a, &i, &w),
            "{ v: #wrap(({ v: #wrap((7,)) },)) }"
        );
    }
    let witness_fmt_rep = check_scaling(
        "deep_witness_formatting",
        256,
        3,
        build_deep_witness,
        |(arena, interner, witness)| black_box(format_witness(arena, interner, witness)),
    )
    .unwrap();
    assert_bytes_ratio(&witness_fmt_rep, BytesExpectation::MustAllocate).unwrap();
    assert_scaling(&witness_fmt_rep);

    eprintln!(
        "ZED-TYPES SCALING SUMMARY:\n  type_arena_hash_consing:                work={:.2}x ({:?}) bytes={:.2}x\n  union_inter_canonicalize:               work={:.2}x ({:?}) bytes={:.2}x\n  semantic_subtyping_scalars_and_atoms:   work={:.2}x ({:?}) bytes={:.2}x\n  semantic_subtyping_tuples_and_arrows:   work={:.2}x ({:?}) bytes={:.2}x\n  ty_doc_canonical_printing:              work={:.2}x ({:?}) bytes={:.2}x\n  structural_records_subtyping_and_print: work={:.2}x ({:?}) bytes={:.2}x\n  collections_subtyping_and_key_check:    work={:.2}x ({:?}) bytes={:.2}x\n  deep_witness_formatting:                work={:.2}x ({:?}) bytes={:.2}x",
        intern_rep.work_ratio,
        intern_rep.metric,
        intern_rep.bytes_ratio.unwrap_or(0.0),
        norm_rep.work_ratio,
        norm_rep.metric,
        norm_rep.bytes_ratio.unwrap_or(0.0),
        scalar_sub_rep.work_ratio,
        scalar_sub_rep.metric,
        scalar_sub_rep.bytes_ratio.unwrap_or(0.0),
        compound_sub_rep.work_ratio,
        compound_sub_rep.metric,
        compound_sub_rep.bytes_ratio.unwrap_or(0.0),
        print_rep.work_ratio,
        print_rep.metric,
        print_rep.bytes_ratio.unwrap_or(0.0),
        record_rep.work_ratio,
        record_rep.metric,
        record_rep.bytes_ratio.unwrap_or(0.0),
        coll_rep.work_ratio,
        coll_rep.metric,
        coll_rep.bytes_ratio.unwrap_or(0.0),
        witness_fmt_rep.work_ratio,
        witness_fmt_rep.metric,
        witness_fmt_rep.bytes_ratio.unwrap_or(0.0),
    );
}
