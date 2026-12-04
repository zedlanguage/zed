//! Kernel unit regressions and hardware-PMU `1x -> 8x` scaling benchmarks for:
//! - shared-start sparse-survivor interval overlap join (`O((n + m) log(n + m) + K)`
//!   plane sweep eliminating dead-chain scans),
//! - `O(log n)` `PVec` binary-search `sliceByKey` and `O(1)` `Range` endpoint
//!   clamping `sliceByKey`,
//! - `Map.sortBy` / `sortByDesc` / `chunkBy` passing actual `(k, v)` entries,
//! - `discardTopDown` passing `Value::Tuple(full_path)` at depths `>= 2`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, IntRange, MemoryPorts, Prim, Term, TermArena, TermId,
    Value, eval, eval_with_ports,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct KernelBenchFixture {
    arena: TermArena,
    root: TermId,
    env: BTreeMap<zed_intern::SymId, Value>,
    atoms: BuiltinAtoms,
}

fn iv(x: i64) -> Value {
    Value::Int(Int::from(x))
}

fn make_interval(lo: i64, hi: i64, payload: i64) -> Value {
    Value::Tuple(vec![iv(lo), iv(hi), iv(payload)])
}

/// Builds a shared-start sparse-survivor interval join fixture:
/// - `right`: 1 long surviving interval `[0, 10_000_000]` (`payload = -1`) PLUS
///   `n` dead short intervals `[0, 1]` (`payload = i`), ALL sharing `start = 0`!
///   (A start-keyed segment tree puts all `n + 1` intervals in leaf `0` with
///   `max_end = 10_000_000`, scanning all `n` dead intervals per query -> `O(n^2)`!)
/// - `left`: `n` disjoint query intervals `[100 + 2*i, 100 + 2*i + 1]`.
///
/// Exact output cardinality is `k = n`.
fn build_shared_start_sparse_survivor_fixture(n: usize, mode: i64) -> KernelBenchFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let ls = interner.intern("left");
    let rs = interner.intern("right");

    let mut left_items = Vec::with_capacity(n);
    let mut right_items = Vec::with_capacity(n + 1);
    right_items.push(make_interval(0, 10_000_000, -1));
    for i in 0..n {
        let qi = 100 + (i as i64) * 2;
        left_items.push(make_interval(qi, qi + 1, i as i64));
        right_items.push(make_interval(0, 1, i as i64));
    }

    let mut env = BTreeMap::new();
    env.insert(ls, Value::Tuple(left_items));
    env.insert(rs, Value::Tuple(right_items));

    let mut arena = TermArena::new();
    let m = arena.alloc(Term::Lit(iv(mode)));
    let lv = arena.alloc(Term::Var(ls));
    let rv = arena.alloc(Term::Var(rs));
    let root = arena.alloc(Term::Prim {
        prim: Prim::JoinNWay,
        args: vec![m, lv, rv],
    });
    KernelBenchFixture {
        arena,
        root,
        env,
        atoms,
    }
}

/// Builds a benchmark fixture that evaluates `Prim::SeqSliceByKey` `iters` times
/// over a pre-constructed `PVec` of `n` sorted integers (`0..n`) inside a single
/// `EvalSession` (constructed via `Let` binding `seq = SeqMake(...)` outside the
/// inner loop? No — to pre-build `PVec` outside the measured closure, we pass
/// `Value::Range` for `Range` and for `PVec` we pre-evaluate `SeqMake`? Note
/// `eval` materializes outputs; inside one `EvalSession`, `Let seq = SeqMake(...)`
/// would include `SeqMake` in `run`! Instead, for `Range` `Value::Range` is passed
/// directly in `env` (`O(1)`!), and for `PVec` we build a `PVec` of size `n` once
/// or run `K = 512` `SeqSliceByKey` queries per `SeqMake`? NO — `512` `O(log n)`
/// queries + `1` `O(n)` `SeqMake` would still have an `O(n)` term!).
/// Wait: how do we pass a live `Value::Lazy(PVec)` into `EvalSession` without
/// `O(n)` `SeqMake` inside `run`? Look at `Value::Range` (`O(1)` in `env`!):
/// `Range` `sliceByKey` takes `Value::Range(IntRange::half_open(0, n))` directly
/// in `env`, so `setup` is `O(1)` and `run` executes ONLY `SeqSliceByKey` (`<= 1.5x`)!
fn build_range_slice_by_key_fixture(n: usize, with_key_fn: bool) -> KernelBenchFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let rs = interner.intern("rng");
    let xs = interner.intern("x");
    let mid = (n / 2) as i64;

    let mut env = BTreeMap::new();
    env.insert(
        rs,
        Value::Range(IntRange::half_open(Int::zero(), Int::from(n as i64))),
    );

    let mut arena = TermArena::new();
    let mut expr = arena.alloc(Term::Lit(iv(0)));
    // Execute 64 independent `sliceByKey` queries per `eval` call so PMU instruction
    // count is well above measurement noise while remaining `O(1)` / `O(log n)` in `n`.
    for q in 0..64i64 {
        let rv = arena.alloc(Term::Var(rs));
        let slice_call = if with_key_fn {
            let flags = arena.alloc(Term::Lit(iv(2 | 8))); // HAS_KEY_FN | INCLUSIVE_HI
            let lo = arena.alloc(Term::Lit(iv((mid + q) * 2)));
            let hi = arena.alloc(Term::Lit(iv((mid + q + 3) * 2)));
            let vx = arena.alloc(Term::Var(xs));
            let c2 = arena.alloc(Term::Lit(iv(2)));
            let body = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![vx, c2],
            });
            let kf = arena.alloc(Term::Lambda {
                params: vec![xs],
                body,
            });
            arena.alloc(Term::Prim {
                prim: Prim::SeqSliceByKey,
                args: vec![rv, flags, lo, hi, kf],
            })
        } else {
            let flags = arena.alloc(Term::Lit(iv(4))); // RANGE_ARG
            let bnd = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
                Int::from(mid + q),
                Int::from(mid + q + 4),
            ))));
            arena.alloc(Term::Prim {
                prim: Prim::SeqSliceByKey,
                args: vec![rv, flags, bnd],
            })
        };
        let len_call = arena.alloc(Term::Prim {
            prim: Prim::ArrayLen,
            args: vec![slice_call],
        });
        expr = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![expr, len_call],
        });
    }
    KernelBenchFixture {
        arena,
        root: expr,
        env,
        atoms,
    }
}

#[test]
fn kernel_shared_start_sparse_survivor_interval_join_and_range_slice_pmu_scaling() -> TestRes {
    // 1. Shared-start sparse-survivor interval join (`n = 1024 -> 8192`) in both modes.
    for (label, mode) in [
        ("kernel_interval_join_shared_start_closed", 2i64),
        ("kernel_interval_join_shared_start_half_open", 3i64),
    ] {
        let rep = check_scaling_fresh(
            label,
            1024,
            3,
            |n| build_shared_start_sparse_survivor_fixture(n, mode),
            |mut fx| {
                let mut ports = MemoryPorts::new();
                let out = eval_with_ports(
                    &fx.arena,
                    fx.root,
                    &mut fx.env,
                    &mut ports,
                    fx.atoms,
                    EvalConfig::default(),
                );
                assert!(out.is_ok());
                black_box((out, fx, ports))
            },
        )?;
        eprintln!(
            "[scaling] {}: metric={:?} work={:.2}x bytes={:?}",
            rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
        );
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{label} work ratio {:.2}x > {PREFERRED_RATIO}x: {rep:?}",
            rep.work_ratio
        );
        assert!(
            rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
            "{label} bytes ratio exceeded {PREFERRED_RATIO}x: {rep:?}"
        );
    }

    // 2. `O(1)` `Range.sliceByKey(lo..<hi)` (`n = 4096 -> 32768`, `<= 1.5x` work & bytes).
    let rng_o1 = check_scaling_fresh(
        "kernel_range_slice_by_key_endpoint_clamp_o1",
        4_096,
        3,
        |n| build_range_slice_by_key_fixture(n, false),
        |mut fx| {
            let out = eval(&fx.arena, fx.root, &mut fx.env, fx.atoms);
            assert!(out.is_ok());
            black_box((out, fx))
        },
    )?;
    eprintln!(
        "[scaling] {}: work={:.2}x bytes={:?}",
        rng_o1.name, rng_o1.work_ratio, rng_o1.bytes_ratio
    );
    rng_o1.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rng_o1.work_ratio <= 1.5,
        "Range O(1) sliceByKey work ratio {:.2}x > 1.5x: {rng_o1:?}",
        rng_o1.work_ratio
    );
    assert!(
        rng_o1.bytes_ratio.is_some_and(|r| r <= 1.5),
        "Range O(1) sliceByKey bytes ratio > 1.5x: {rng_o1:?}"
    );

    // 3. `O(log n)` `Range.sliceByKey(x -> x * 2, lo, hi)` binary search (`<= 2.0x`).
    let rng_bsearch = check_scaling_fresh(
        "kernel_range_slice_by_key_bsearch_ologn",
        4_096,
        3,
        |n| build_range_slice_by_key_fixture(n, true),
        |mut fx| {
            let out = eval(&fx.arena, fx.root, &mut fx.env, fx.atoms);
            assert!(out.is_ok());
            black_box((out, fx))
        },
    )?;
    eprintln!(
        "[scaling] {}: work={:.2}x bytes={:?}",
        rng_bsearch.name, rng_bsearch.work_ratio, rng_bsearch.bytes_ratio
    );
    rng_bsearch.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rng_bsearch.work_ratio <= 2.0,
        "Range O(log n) sliceByKey work ratio {:.2}x > 2.0x: {rng_bsearch:?}",
        rng_bsearch.work_ratio
    );

    // 4. Negative control: unpruned shared-start dead-chain scan (`O(n^2)`) MUST trip WorkLimitExceeded.
    let neg = check_scaling(
        "shared_start_dead_chain_negative_control",
        128,
        3,
        |n| {
            let mut chain = vec![10_000_000i64];
            chain.extend(std::iter::repeat_n(1i64, n));
            let queries: Vec<i64> = (0..n as i64).map(|i| 100 + 2 * i).collect();
            (chain, queries)
        },
        |(chain, queries)| {
            let mut matches = 0u64;
            for &q in queries {
                for &r_end in chain {
                    if r_end >= q {
                        matches += 1;
                    }
                }
            }
            black_box(matches)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected shared-start dead-chain scan to fail WorkLimitExceeded, got {neg:?}"
    );
    Ok(())
}

#[test]
fn kernel_map_sort_chunk_by_pvec_slice_and_top_down_tuple_keypath() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let ks = interner.intern("k");
    let vs = interner.intern("v");
    let ms = interner.intern("m");
    let err_sym = interner.intern("boom");

    // 1. `Map.sortBy` and `Map.chunkBy` with 2-arg `(k, v)` receive actual map keys `100, 200, 300`.
    let mut map_entries = BTreeMap::new();
    map_entries.insert(iv(100), iv(3));
    map_entries.insert(iv(200), iv(1));
    map_entries.insert(iv(300), iv(2));

    let mut arena = TermArena::new();
    let mv = arena.alloc(Term::Var(ms));
    let kv = arena.alloc(Term::Var(ks));
    let vv = arena.alloc(Term::Var(vs));
    // sortByDesc `(k, v) -> k + v * 10`: real keys give `130, 210, 320` -> desc `[2, 1, 3]`,
    // asc `[3, 1, 2]` (whereas buggy ordinals `0, 1, 2` would give `30, 11, 22` -> `[3, 2, 1]` / `[1, 2, 3]`).
    let c10 = arena.alloc(Term::Lit(iv(10)));
    let vm = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![vv, c10],
    });
    let sum = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![kv, vm],
    });
    let lam = arena.alloc(Term::Lambda {
        params: vec![ks, vs],
        body: sum,
    });
    let flags_sort = arena.alloc(Term::Lit(iv(1 | 4))); // DESC | HAS_KEY_FN
    let sort_root = arena.alloc(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![mv, flags_sort, lam],
    });
    let mut env = BTreeMap::new();
    env.insert(ms, Value::Family(map_entries.clone()));
    assert_eq!(
        eval(&arena, sort_root, &mut env, atoms)?,
        Value::Tuple(vec![iv(2), iv(1), iv(3)])
    );
    let flags_sort_asc = arena.alloc(Term::Lit(iv(4))); // HAS_KEY_FN
    let sort_asc_root = arena.alloc(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![mv, flags_sort_asc, lam],
    });
    assert_eq!(
        eval(&arena, sort_asc_root, &mut env, atoms)?,
        Value::Tuple(vec![iv(3), iv(1), iv(2)])
    );

    // chunkBy `(k, _v) -> k div 250`: `100->0, 200->0, 300->1` -> `[[3, 1], [2]]`.
    let c250 = arena.alloc(Term::Lit(iv(250)));
    let kdiv = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![kv, c250],
    });
    let chunk_lam = arena.alloc(Term::Lambda {
        params: vec![ks, vs],
        body: kdiv,
    });
    let mv2 = arena.alloc(Term::Var(ms));
    let chunk_root = arena.alloc(Term::Prim {
        prim: Prim::SeqChunkBy,
        args: vec![mv2, chunk_lam],
    });
    assert_eq!(
        eval(&arena, chunk_root, &mut env, atoms)?,
        Value::Tuple(vec![
            Value::Tuple(vec![iv(3), iv(1)]),
            Value::Tuple(vec![iv(2)])
        ])
    );

    // 2. `PVec` `sliceByKey`: ascending, descending, empty, 2-arg key_fn, and fallible `#boom`.
    let elems: Vec<TermId> = [10, 20, 30, 40, 50]
        .into_iter()
        .map(|x| arena.alloc(Term::Lit(iv(x))))
        .collect();
    let pvec_make = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: elems,
    });
    let f_rng_inc = arena.alloc(Term::Lit(iv(4)));
    let bnd_20_40 = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(20),
        Int::from(40),
    ))));
    let pvec_asc = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pvec_make, f_rng_inc, bnd_20_40],
    });
    assert_eq!(
        eval(&arena, pvec_asc, &mut env, atoms)?,
        Value::Tuple(vec![iv(20), iv(30), iv(40)])
    );

    // Descending `PVec` `[50, 40, 30, 20, 10]` with `SLICE_KEY_FLAG_DESC | SLICE_KEY_FLAG_RANGE_ARG`.
    let desc_elems: Vec<TermId> = [50, 40, 30, 20, 10]
        .into_iter()
        .map(|x| arena.alloc(Term::Lit(iv(x))))
        .collect();
    let pvec_desc_make = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: desc_elems,
    });
    let f_desc = arena.alloc(Term::Lit(iv(1 | 4)));
    let bnd_open = arena.alloc(Term::Lit(Value::Range(IntRange::open(Int::from(35)))));
    let pvec_desc = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pvec_desc_make, f_desc, bnd_open],
    });
    assert_eq!(
        eval(&arena, pvec_desc, &mut env, atoms)?,
        Value::Tuple(vec![iv(50), iv(40)])
    );
    // Closed bound on descending PVec + empty PVec + empty/open/key_fn/fallible Range!
    let pvec_desc_cl = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pvec_desc_make, f_desc, bnd_20_40],
    });
    assert_eq!(
        eval(&arena, pvec_desc_cl, &mut env, atoms)?,
        Value::Tuple(vec![iv(40), iv(30), iv(20)])
    );
    let pvec_empty_make = arena.alloc(Term::Prim {
        prim: Prim::SeqMake,
        args: Vec::new(),
    });
    let pvec_emp_slice = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pvec_empty_make, f_desc, bnd_20_40],
    });
    assert_eq!(
        eval(&arena, pvec_emp_slice, &mut env, atoms)?,
        Value::Tuple(Vec::new())
    );
    let f_asc_rng = arena.alloc(Term::Lit(iv(4)));
    let rng_emp_lit = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
        Int::from(10),
        Int::from(5),
    ))));
    let rng_emp_slice = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_emp_lit, f_asc_rng, bnd_20_40],
    });
    assert_eq!(
        eval(&arena, rng_emp_slice, &mut env, atoms)?,
        Value::Tuple(Vec::new())
    );
    let rng_10_50 = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(10),
        Int::from(40),
    ))));
    let rng_open_bnd = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_10_50, f_asc_rng, bnd_open],
    });
    assert_eq!(
        eval(&arena, rng_open_bnd, &mut env, atoms)?,
        Value::Tuple(vec![iv(35), iv(36), iv(37), iv(38), iv(39), iv(40)])
    );
    let rng_cl_bnd = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_10_50, f_asc_rng, bnd_20_40],
    });
    assert!(matches!(
        eval(&arena, rng_cl_bnd, &mut env, atoms)?,
        Value::Tuple(ref xs) if xs.len() == 21
    ));
    let rng_unb = arena.alloc(Term::Lit(Value::Range(IntRange::open(Int::from(0)))));
    let rng_unb_slice = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_unb, f_asc_rng, bnd_20_40],
    });
    assert!(eval(&arena, rng_unb_slice, &mut env, atoms).is_err());

    // Unary identity `key_fn` on PVec and Range (`bsearch_part` + `eval_slice_key_opt` `Some(kf)`):
    let v_id_lam = arena.alloc(Term::Lambda {
        params: vec![vs],
        body: vv,
    });
    let f_has_kf_rng = arena.alloc(Term::Lit(iv(2 | 4)));
    let pvec_kf = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pvec_make, f_has_kf_rng, bnd_20_40, v_id_lam],
    });
    assert_eq!(
        eval(&arena, pvec_kf, &mut env, atoms)?,
        Value::Tuple(vec![iv(20), iv(30), iv(40)])
    );
    let rng_kf = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_10_50, f_has_kf_rng, bnd_20_40, v_id_lam],
    });
    assert!(matches!(
        eval(&arena, rng_kf, &mut env, atoms)?,
        Value::Tuple(ref xs) if xs.len() == 21
    ));

    // Large finite IntRange cardinality (`2^63` for `0..=i64::MAX`, `2^64` for `i64::MIN..=i64::MAX`)
    // MUST succeed in O(log n) without `to_i64()` truncation across asc, desc, open-hi, 2-arg, empty.
    let rng_2p63 = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::zero(),
        Int::from(i64::MAX),
    ))));
    let bnd_4_6 = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(4),
        Int::from(6),
    ))));
    let rng_2p63_sl = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_2p63, f_has_kf_rng, bnd_4_6, v_id_lam],
    });
    assert_eq!(
        eval(&arena, rng_2p63_sl, &mut env, atoms)?,
        Value::Tuple(vec![iv(4), iv(5), iv(6)])
    );
    let rng_2p64 = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(i64::MIN),
        Int::from(i64::MAX),
    ))));
    let rng_2p64_sl = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_2p64, f_has_kf_rng, bnd_4_6, v_id_lam],
    });
    assert_eq!(
        eval(&arena, rng_2p64_sl, &mut env, atoms)?,
        Value::Tuple(vec![iv(4), iv(5), iv(6)])
    );
    // Open upper bound near `i64::MAX` (`(0..=i64::MAX).sliceByKey(x -> x, (i64::MAX - 2)..)`):
    let bnd_tail_open = arena.alloc(Term::Lit(Value::Range(IntRange::open(Int::from(
        i64::MAX - 2,
    )))));
    let rng_2p63_tail = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_2p63, f_has_kf_rng, bnd_tail_open, v_id_lam],
    });
    assert_eq!(
        eval(&arena, rng_2p63_tail, &mut env, atoms)?,
        Value::Tuple(vec![iv(i64::MAX - 2), iv(i64::MAX - 1), iv(i64::MAX)])
    );
    // 2-arg descending key_fn `(k, v) -> -v` on `0..=i64::MAX` (closed & open upper bound + empty):
    let c0 = arena.alloc(Term::Lit(iv(0)));
    let neg_v = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![c0, vv],
    });
    let neg_2arg_lam = arena.alloc(Term::Lambda {
        params: vec![ks, vs],
        body: neg_v,
    });
    let f_desc_kf_rng = arena.alloc(Term::Lit(iv(1 | 2 | 4)));
    let bnd_neg6_neg4 = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(-6),
        Int::from(-4),
    ))));
    let rng_2p63_desc = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_2p63, f_desc_kf_rng, bnd_neg6_neg4, neg_2arg_lam],
    });
    assert_eq!(
        eval(&arena, rng_2p63_desc, &mut env, atoms)?,
        Value::Tuple(vec![iv(4), iv(5), iv(6)])
    );
    let bnd_neg2_open = arena.alloc(Term::Lit(Value::Range(IntRange::open(Int::from(-2)))));
    let rng_2p63_desc_open = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_2p63, f_desc_kf_rng, bnd_neg2_open, neg_2arg_lam],
    });
    assert_eq!(
        eval(&arena, rng_2p63_desc_open, &mut env, atoms)?,
        Value::Tuple(vec![iv(0), iv(1), iv(2)])
    );
    let bnd_empty_inv = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(10),
        Int::from(5),
    ))));
    let rng_2p63_empty = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_2p63, f_has_kf_rng, bnd_empty_inv, v_id_lam],
    });
    assert_eq!(
        eval(&arena, rng_2p63_empty, &mut env, atoms)?,
        Value::Tuple(Vec::new())
    );
    // `key_fn = None` descending path on finite range (exercises `None => elem` in `bsearch_range_part`):
    let rng_0_5 = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::zero(),
        Int::from(5),
    ))));
    let rng_desc_none = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_0_5, f_desc, bnd_4_6],
    });
    assert_eq!(
        eval(&arena, rng_desc_none, &mut env, atoms)?,
        Value::Tuple(Vec::new())
    );
    // Half-open bounds (`inclusive_hi = false`) + fallible `key_fn` on `AscHi`, `DescHi`, `DescLo`:
    let bnd_4_6_ho = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
        Int::from(4),
        Int::from(6),
    ))));
    let rng_ho_asc = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_2p63, f_has_kf_rng, bnd_4_6_ho, v_id_lam],
    });
    assert_eq!(
        eval(&arena, rng_ho_asc, &mut env, atoms)?,
        Value::Tuple(vec![iv(4), iv(5)])
    );
    let bnd_neg6_neg4_ho = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
        Int::from(-6),
        Int::from(-4),
    ))));
    let rng_ho_desc = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_2p63, f_desc_kf_rng, bnd_neg6_neg4_ho, neg_2arg_lam],
    });
    assert_eq!(
        eval(&arena, rng_ho_desc, &mut env, atoms)?,
        Value::Tuple(vec![iv(5), iv(6)])
    );
    let boom_lit_r = arena.alloc(Term::Lit(Value::atom(err_sym)));
    let boom_lam_r = arena.alloc(Term::Lambda {
        params: vec![vs],
        body: boom_lit_r,
    });
    let rng_desc_err = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_0_5, f_desc_kf_rng, bnd_neg6_neg4, boom_lam_r],
    });
    assert_eq!(
        eval(&arena, rng_desc_err, &mut env, atoms)?,
        Value::atom(err_sym)
    );
    let rng_desc_open_err = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_0_5, f_desc_kf_rng, bnd_neg2_open, boom_lam_r],
    });
    assert_eq!(
        eval(&arena, rng_desc_open_err, &mut env, atoms)?,
        Value::atom(err_sym)
    );
    let non_fn_lit = arena.alloc(Term::Lit(iv(99)));
    let pvec_bad_kf = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pvec_make, f_has_kf_rng, bnd_20_40, non_fn_lit],
    });
    assert!(eval(&arena, pvec_bad_kf, &mut env, atoms).is_err());
    let rng_bad_kf = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_10_50, f_has_kf_rng, bnd_20_40, non_fn_lit],
    });
    assert!(eval(&arena, rng_bad_kf, &mut env, atoms).is_err());

    // Fallible `key_fn` (`SLICE_KEY_FLAG_HAS_KEY_FN | SLICE_KEY_FLAG_KEY_FN_MAY_FAIL`) returns `#boom`
    // on both PVec and Range (`force_scan` branch on Range).
    let boom_lit = arena.alloc(Term::Lit(Value::atom(err_sym)));
    let boom_lam = arena.alloc(Term::Lambda {
        params: vec![vs],
        body: boom_lit,
    });
    let f_may_fail = arena.alloc(Term::Lit(iv(2 | 4 | 16)));
    let pvec_fail = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pvec_make, f_may_fail, bnd_20_40, boom_lam],
    });
    assert_eq!(
        eval(&arena, pvec_fail, &mut env, atoms)?,
        Value::atom(err_sym)
    );
    let rng_fail = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_10_50, f_may_fail, bnd_20_40, boom_lam],
    });
    assert_eq!(
        eval(&arena, rng_fail, &mut env, atoms)?,
        Value::atom(err_sym)
    );
    // Also exercise `SliceStop::Early` inside `slice_pvec_by_key` & `slice_range_by_key` (`!force_scan`):
    let pvec_bs_early = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![pvec_make, f_has_kf_rng, bnd_20_40, boom_lam],
    });
    assert_eq!(
        eval(&arena, pvec_bs_early, &mut env, atoms)?,
        Value::atom(err_sym)
    );
    let rng_bs_early = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![rng_10_50, f_has_kf_rng, bnd_20_40, boom_lam],
    });
    assert_eq!(
        eval(&arena, rng_bs_early, &mut env, atoms)?,
        Value::atom(err_sym)
    );

    // Map with `SLICE_KEY_FLAG_KEY_PROJ_IDENTITY` (`32`) and with arbitrary 2-arg `key_fn`.
    let id_lam = arena.alloc(Term::Lambda {
        params: vec![ks, vs],
        body: kv,
    });
    let f_id_proj = arena.alloc(Term::Lit(iv(2 | 4 | 32)));
    let bnd_150_300 = arena.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::from(150),
        Int::from(300),
    ))));
    let mv3 = arena.alloc(Term::Var(ms));
    let map_id_slice = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![mv3, f_id_proj, bnd_150_300, id_lam],
    });
    let mut expected_map = BTreeMap::new();
    expected_map.insert(iv(200), iv(1));
    expected_map.insert(iv(300), iv(2));
    assert_eq!(
        eval(&arena, map_id_slice, &mut env, atoms)?,
        Value::Family(expected_map.clone())
    );

    // Map with non-identity 2-arg `key_fn` (`SLICE_KEY_FLAG_HAS_KEY_FN | SLICE_KEY_FLAG_RANGE_ARG`)
    // scans in canonical order while preserving `Value::Family`.
    let f_scan_map = arena.alloc(Term::Lit(iv(2 | 4 | 16)));
    let mv4 = arena.alloc(Term::Var(ms));
    let map_scan_slice = arena.alloc(Term::Prim {
        prim: Prim::SeqSliceByKey,
        args: vec![mv4, f_scan_map, bnd_150_300, id_lam],
    });
    assert_eq!(
        eval(&arena, map_scan_slice, &mut env, atoms)?,
        Value::Family(expected_map)
    );

    // 3. `Term::Discard { mode: DiscardMode::TopDown }` passes `Value::Tuple([1, 10])` at depth 2!
    let mut inner_m = BTreeMap::new();
    inner_m.insert(iv(10), iv(5));
    inner_m.insert(iv(20), iv(6));
    let mut outer_m = BTreeMap::new();
    outer_m.insert(iv(1), Value::Family(inner_m));
    env.insert(ms, Value::Family(outer_m));

    let t_one = arena.alloc(Term::Lit(iv(1)));
    let t_tup = arena.alloc(Term::Lit(Value::Tuple(vec![iv(1), iv(10)])));
    let eq_outer = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![kv, t_one],
    });
    let eq_inner = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![kv, t_tup],
    });
    let t_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let pred_body = arena.alloc(Term::If {
        cond: eq_outer,
        then_br: t_true,
        else_br: eq_inner,
    });
    let mv5 = arena.alloc(Term::Var(ms));
    let td_term = arena.alloc(Term::Discard {
        source: mv5,
        key_var: ks,
        val_var: vs,
        pred: pred_body,
        mode: DiscardMode::TopDown,
    });
    let td_out = eval(&arena, td_term, &mut env, atoms)?;
    let mut exp_inner = BTreeMap::new();
    exp_inner.insert(iv(10), iv(5));
    let mut exp_outer = BTreeMap::new();
    exp_outer.insert(iv(1), Value::Family(exp_inner));
    assert_eq!(td_out, Value::Family(exp_outer));
    Ok(())
}
