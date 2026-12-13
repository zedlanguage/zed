//! GitHub Issue #6 functional regression, grain-sweep bit-exactness, and
//! zero-copy `PVecRoot` / fused single-pass C-ABI parity tests.
//!
//! Hardware-PMU `1x -> 8x` scaling and `CountingAllocator` zero-allocation
//! suites live in `par_fold_issue6_scaling.rs` (single-test binary so
//! process-global allocation counters are never perturbed by parallel test threads).

use std::sync::{Arc, Barrier};
use std::thread;
use std::time::Duration;

use zed_rt::abi::{zed_rt_par_fold_canonical_tree, zed_rt_par_fold_seq_canonical};
use zed_rt::{
    DEFAULT_MIN_GRAIN, F64ReduceOp, HeartbeatConfig, HeartbeatScheduler,
    PAR_FOLD_MIN_PARALLEL_ELEMS, RtContext, RtHeap, Word, builtin_atom, par_fold_carrier,
    par_fold_f64_canonical, par_fold_f64_compensated, par_fold_f64_exact, par_fold_map,
    par_fold_op, par_fold_policy, try_par_fold_map,
};

const EMPTY_ATOM: u32 = 41;
const TYPE_ERR_ATOM: u32 = 42;
const USER_ATOM: u32 = 77;

fn mk_flags(policy: u8, carrier: u8, workers: u32) -> u32 {
    (u32::from(policy) << 4) | (u32::from(carrier) << 6) | ((workers & 0x1FF) << 16)
}

#[expect(unsafe_code, reason = "C-ABI test wrapper")]
fn call_words(ctx: &mut RtContext, xs: &[Word], op: u8, flags: u32) -> Word {
    // SAFETY: `ctx` is exclusively borrowed and `xs` holds live Words.
    unsafe {
        zed_rt_par_fold_canonical_tree(
            ctx,
            xs.as_ptr(),
            xs.len(),
            op,
            flags,
            EMPTY_ATOM,
            TYPE_ERR_ATOM,
        )
    }
}

#[expect(unsafe_code, reason = "C-ABI test wrapper")]
fn call_seq(ctx: &mut RtContext, coll: Word, op: u8, flags: u32) -> Word {
    // SAFETY: `ctx` is exclusively borrowed and `coll` belongs to `ctx.heap`.
    unsafe { zed_rt_par_fold_seq_canonical(ctx, coll, op, flags, EMPTY_ATOM, TYPE_ERR_ATOM) }
}

#[test]
fn issue6_default_timed_eliminates_promotion_storm_and_runt_tails() {
    assert_eq!(DEFAULT_MIN_GRAIN, 4_096);
    assert_eq!(PAR_FOLD_MIN_PARALLEL_ELEMS, 16_384);

    let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4)).unwrap();
    // 1. Inputs <= DEFAULT_MIN_GRAIN: zero splits, zero promotions, zero joins.
    let small: Vec<i64> = (1..=DEFAULT_MIN_GRAIN as i64).collect();
    let s_sum = par_fold_map(&sched, &small, 0i64, &|&x| x, &|a, b| a + b);
    assert_eq!(
        s_sum,
        (DEFAULT_MIN_GRAIN as i64) * (DEFAULT_MIN_GRAIN as i64 + 1) / 2
    );
    let st_small = sched.stats();
    assert_eq!(st_small.promoted_tasks, 0);
    assert_eq!(st_small.total_joins, 0);

    // 2. 100k elements on 4 workers: O(P) bounded promotions (NOT 99,999!).
    let big: Vec<i64> = (1..=100_000i64).collect();
    let got = par_fold_map(&sched, &big, 0i64, &|&x| x, &|a, b| a + b);
    assert_eq!(got, 100_000i64 * 100_001 / 2);
    let st_big = sched.stats();
    assert_eq!(
        st_big.total_joins,
        st_big.inline_joins + st_big.promoted_tasks
    );
    assert!(
        (1..=64).contains(&st_big.promoted_tasks),
        "expected O(P) bounded promotions in 1..=64, got {}",
        st_big.promoted_tasks
    );
    assert!(
        st_big.total_joins <= 128,
        "expected <= 128 coarse joins on 100k elements, got {}",
        st_big.total_joins
    );

    // 3. Adversarial 2^16 + 1 = 65_537: root runt tail (len = 1) never promotes, left 65_536 splits cleanly.
    let before = sched.stats();
    let adv: Vec<i64> = (1..=65_537i64).collect();
    let adv_sum = par_fold_map(&sched, &adv, 0i64, &|&x| x, &|a, b| a + b);
    assert_eq!(adv_sum, 65_537i64 * 65_538 / 2);
    let adv_promoted = sched.stats().promoted_tasks - before.promoted_tasks;
    assert!(
        (1..=32).contains(&adv_promoted),
        "expected bounded coarse promotions on 65_537, got {adv_promoted}"
    );

    // 4. par_for_each_mut on 100k elements also stays O(P)-bounded.
    let fe_before = sched.stats().promoted_tasks;
    let mut buf: Vec<u64> = (0..100_000u64).collect();
    sched.scope(|ctx| {
        ctx.par_for_each_mut(&mut buf, &|v| *v = v.wrapping_mul(3).wrapping_add(1));
    });
    assert_eq!(buf[0], 1);
    assert_eq!(buf[99_999], 99_999u64 * 3 + 1);
    let fe_promoted = sched.stats().promoted_tasks - fe_before;
    assert!((1..=64).contains(&fe_promoted), "fe_promoted={fe_promoted}");

    // 5. Explicit tiny timed grain (< 64) falls through to timed heartbeat polling cleanly.
    let tiny_timed =
        HeartbeatScheduler::new(HeartbeatConfig::with_workers(2).with_min_grain(16)).unwrap();
    let tiny_sum = par_fold_map(&tiny_timed, &small, 0i64, &|&x| x, &|a, b| a + b);
    assert_eq!(tiny_sum, s_sum);
    tiny_timed.shutdown();
    sched.shutdown();
}

#[test]
fn grain_sweep_bit_exact_across_f64_nonassoc_and_fallible_leftmost_err() {
    let ref_sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 1)).unwrap();
    let grains = [1usize, 7, 64, 1024, 4096, 16_384];
    let lengths = [
        1usize, 2, 3, 5, 6, 7, 8, 31, 32, 33, 63, 64, 65, 257, 4097, 20_000,
    ];

    for &n in &lengths {
        let vals: Vec<f64> = (0..n)
            .map(|i| match i % 11 {
                0 => 1e16,
                1 => -1e16,
                2 => -0.0,
                3 => 1e-12 * ((i + 1) as f64),
                4 => -std::f64::consts::PI / ((i % 19 + 1) as f64),
                _ => ((i as f64) * 0.37).sin() * 100.0,
            })
            .collect();
        let want_canon = par_fold_f64_canonical(&ref_sched, &vals, F64ReduceOp::Add)
            .unwrap()
            .to_bits();
        let want_comp = par_fold_f64_compensated(&ref_sched, &vals).to_bits();
        let want_exact = par_fold_f64_exact(&ref_sched, &vals).to_bits();
        let want_gen = par_fold_map(&ref_sched, &vals, -0.0, &|&x| x, &|a, b| a + b).to_bits();

        for &g in &grains {
            let s = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4).with_min_grain(g))
                .unwrap();
            assert_eq!(
                par_fold_f64_canonical(&s, &vals, F64ReduceOp::Add)
                    .unwrap()
                    .to_bits(),
                want_canon,
                "canonical f64 mismatch at n={n}, grain={g}"
            );
            assert_eq!(
                par_fold_f64_compensated(&s, &vals).to_bits(),
                want_comp,
                "compensated f64 mismatch at n={n}, grain={g}"
            );
            assert_eq!(
                par_fold_f64_exact(&s, &vals).to_bits(),
                want_exact,
                "exact f64 mismatch at n={n}, grain={g}"
            );
            assert_eq!(
                par_fold_map(&s, &vals, -0.0, &|&x| x, &|a, b| a + b).to_bits(),
                want_gen,
                "generic par_fold_map f64 mismatch at n={n}, grain={g}"
            );
            let idx_data: Vec<usize> = (0..n).collect();
            let err_a = n / 3;
            let err_b = (2 * n) / 3;
            let got_err = try_par_fold_map(
                &s,
                &idx_data,
                0usize,
                &|&i| {
                    if i == err_a || i == err_b {
                        Err(i)
                    } else {
                        Ok(i)
                    }
                },
                &|a, b| Ok(a.wrapping_add(b)),
            );
            assert_eq!(
                got_err,
                Err(err_a),
                "leftmost err mismatch at n={n}, grain={g}"
            );
            s.shutdown();
        }
    }
    ref_sched.shutdown();
}

#[test]
#[expect(
    unsafe_code,
    reason = "RtHeap raw Word allocation and RC release in test"
)]
fn zerocopy_pvec_and_single_pass_words_preserve_exact_edge_semantics() {
    let mut ctx = RtContext::default();
    let f_auto = mk_flags(par_fold_policy::CANONICAL_TREE, par_fold_carrier::AUTO, 0);
    let f_w4 = mk_flags(par_fold_policy::CANONICAL_TREE, par_fold_carrier::AUTO, 4);
    let f_comp = mk_flags(par_fold_policy::COMPENSATED_F64, par_fold_carrier::AUTO, 4);
    let f_exact = mk_flags(par_fold_policy::EXACT_F64, par_fold_carrier::AUTO, 4);

    // SAFETY: All Words allocated below are scalars or live handles in `ctx.heap` and released below.
    unsafe {
        // 1. PVecView::Empty, Single (<= 32), Leaves (> 32 & 20_000), and ChunkTree (wide slice).
        for n in [0usize, 1, 31, 32, 33, 64, 65, 513, 20_000] {
            let words: Vec<Word> = (1..=n as i64).map(Word::int).collect();
            let pv = ctx.heap.alloc_pvec(&words).unwrap();
            let got = call_seq(&mut ctx, pv, par_fold_op::ADD, f_auto);
            let want = (n as i64) * (n as i64 + 1) / 2;
            assert_eq!(got, Word::int(want), "pvec int sum mismatch n={n}");
            let fwords: Vec<Word> = (0..n).map(|i| Word::f64((i as f64) * 0.25 + 0.5)).collect();
            let fpv = ctx.heap.alloc_pvec(&fwords).unwrap();
            let arr = ctx.heap.alloc_array(&fwords).unwrap();
            for flags in [f_w4, f_comp, f_exact] {
                let gp = call_seq(&mut ctx, fpv, par_fold_op::ADD, flags);
                let ga = call_seq(&mut ctx, arr, par_fold_op::ADD, flags);
                assert_eq!(gp, ga, "pvec vs array f64 mismatch n={n} flags={flags:#x}");
            }
            ctx.heap.dec_rc(pv).unwrap();
            ctx.heap.dec_rc(fpv).unwrap();
            ctx.heap.dec_rc(arr).unwrap();
        }

        // 2. Wide PVec slice -> PVecView::ChunkTree path!
        let big_words: Vec<Word> = (1..=200i64).map(Word::int).collect();
        let big_pv = ctx.heap.alloc_pvec(&big_words).unwrap();
        let sliced = ctx.heap.pvec_slice(big_pv, 10, 190).unwrap();
        let expected_slice: i64 = (11..=190i64).sum();
        assert_eq!(
            call_seq(&mut ctx, sliced, par_fold_op::ADD, f_w4),
            Word::int(expected_slice)
        );
        ctx.heap.dec_rc(sliced).unwrap();
        ctx.heap.dec_rc(big_pv).unwrap();

        // 3. Critical slow-path priority: overflow before user atom MUST still return user atom!
        let mut ov_atom = vec![Word::int(i64::MAX), Word::int(i64::MAX)];
        ov_atom.extend((0..64).map(|_| Word::int(1)));
        ov_atom.push(Word::atom(USER_ATOM));
        assert_eq!(
            call_words(&mut ctx, &ov_atom, par_fold_op::MUL, f_w4),
            Word::atom(USER_ATOM)
        );
        let pv_ov = ctx.heap.alloc_pvec(&ov_atom).unwrap();
        assert_eq!(
            call_seq(&mut ctx, pv_ov, par_fold_op::MUL, f_w4),
            Word::atom(USER_ATOM)
        );
        ctx.heap.dec_rc(pv_ov).unwrap();

        // 4. Overflow before type mismatch MUST still return TYPE_ERR_ATOM!
        let ov_type = [Word::int(i64::MAX), Word::int(i64::MAX), Word::bool(true)];
        assert_eq!(
            call_words(&mut ctx, &ov_type, par_fold_op::MUL, f_w4),
            Word::atom(TYPE_ERR_ATOM)
        );

        // 5. Invalid op on PVec Leaves, explicit BOOL carrier, and atom-first PVec slow path.
        let bwords: Vec<Word> = (0..100).map(|i| Word::bool(i % 2 == 0)).collect();
        let bpv = ctx.heap.alloc_pvec(&bwords).unwrap();
        let f_bool = mk_flags(par_fold_policy::CANONICAL_TREE, par_fold_carrier::BOOL, 4);
        assert_eq!(
            call_seq(&mut ctx, bpv, par_fold_op::AND, f_bool),
            Word::bool(false)
        );
        assert_eq!(
            call_seq(&mut ctx, bpv, par_fold_op::OR, f_w4),
            Word::bool(true)
        );
        assert_eq!(
            call_seq(&mut ctx, bpv, par_fold_op::ADD, f_w4),
            Word::atom(TYPE_ERR_ATOM)
        );
        ctx.heap.dec_rc(bpv).unwrap();

        let mut atom_first = vec![Word::atom(USER_ATOM)];
        atom_first.extend((0..64).map(Word::int));
        let apv = ctx.heap.alloc_pvec(&atom_first).unwrap();
        assert_eq!(
            call_seq(&mut ctx, apv, par_fold_op::ADD, f_w4),
            Word::atom(USER_ATOM)
        );
        ctx.heap.dec_rc(apv).unwrap();

        // 6. Range parity + leaf carry/drain overflow + i128 BigInt OOM fail-closed.
        let rng = ctx.heap.alloc_range(1, 20_000, 1, true).unwrap();
        let r1 = call_seq(&mut ctx, rng, par_fold_op::ADD, mk_flags(0, 0, 1));
        let r4 = call_seq(&mut ctx, rng, par_fold_op::ADD, f_w4);
        assert_eq!(r1, Word::int(20_000i64 * 20_001 / 2));
        assert_eq!(r4, r1);
        assert_eq!(
            call_seq(&mut ctx, rng, par_fold_op::MUL, f_w4),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        assert_eq!(
            call_seq(&mut ctx, rng, par_fold_op::MUL, mk_flags(0, 0, 1)),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        // len = 21 (binary 10101): overflows at final drain combine!
        let rng_drain = ctx.heap.alloc_range(1, 21, 1, true).unwrap();
        assert_eq!(
            call_seq(&mut ctx, rng_drain, par_fold_op::MUL, mk_flags(0, 0, 1)),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        // len = 2 (binary 10): overflows at last-element carry combine!
        let rng_carry = ctx
            .heap
            .alloc_range(i64::MAX - 1, i64::MAX, 1, true)
            .unwrap();
        assert_eq!(
            call_seq(&mut ctx, rng_carry, par_fold_op::MUL, mk_flags(0, 0, 1)),
            Word::atom(builtin_atom::INT_OVERFLOW)
        );
        let rng_one = ctx.heap.alloc_range(42, 42, 1, true).unwrap();
        assert_eq!(
            call_seq(&mut ctx, rng_one, par_fold_op::ADD, mk_flags(0, 0, 1)),
            Word::int(42)
        );
        for w in [rng, rng_drain, rng_carry, rng_one] {
            ctx.heap.dec_rc(w).unwrap();
        }
    }

    // i128 -> BigInt promotion OOM returns ALLOC_FAILED cleanly.
    let mut oom_ctx = RtContext::default();
    oom_ctx.heap = RtHeap::with_memory_limit(16);
    let big_pair = [Word::int(i64::MAX), Word::int(i64::MAX)];
    assert_eq!(
        call_words(&mut oom_ctx, &big_pair, par_fold_op::ADD, mk_flags(0, 0, 1)),
        Word::atom(builtin_atom::ALLOC_FAILED)
    );
    assert_eq!(oom_ctx.heap.live_objects(), 0);

    // 7. Concurrent overlapping external scopes exercise BOTH External deque and Injector fallback.
    let sched = Arc::new(HeartbeatScheduler::new(HeartbeatConfig::with_workers(4)).unwrap());
    let bar = Arc::new(Barrier::new(2));
    let s2 = Arc::clone(&sched);
    let b2 = Arc::clone(&bar);
    let handle = thread::spawn(move || {
        s2.scope(|ctx| {
            b2.wait();
            let xs: Vec<i64> = (1..=20_000).collect();
            let v = ctx.par_reduce_canonical_tree(&xs, 0i64, &|&x| x, &|a, b| a + b);
            b2.wait();
            v
        })
    });
    let main_v = sched.scope(|ctx| {
        bar.wait();
        let xs: Vec<i64> = (1..=20_000).collect();
        let v = ctx.par_reduce_canonical_tree(&xs, 0i64, &|&x| x, &|a, b| a + b);
        bar.wait();
        v
    });
    assert_eq!(main_v, 20_000i64 * 20_001 / 2);
    assert_eq!(handle.join().unwrap(), main_v);

    // 8. Timed idle-worker saturation gate: saturating all bg workers keeps extra joins inline.
    let sat_sched = HeartbeatScheduler::new(HeartbeatConfig {
        worker_count: 2,
        mode: zed_rt::HeartbeatMode::Timed {
            interval: Duration::from_nanos(1),
            check_stride: 1,
        },
        ..HeartbeatConfig::default()
    })
    .unwrap();
    let hold = Arc::new(Barrier::new(2));
    let h1 = Arc::clone(&hold);
    let h2 = Arc::clone(&hold);
    sat_sched.scope(|ctx| {
        ctx.join_with_priority(
            zed_rt::TaskPriority::Mandatory,
            move |c| {
                h1.wait();
                let (a, b) = c.join(|_| 10usize, |_| 20usize);
                assert_eq!(a + b, 30);
                h1.wait();
            },
            move |_| {
                h2.wait();
                h2.wait();
            },
        )
    });
    sat_sched.shutdown();
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
#[expect(unsafe_code, reason = "C-ABI serial and pooled range coverage test")]
fn serial_cabi_and_pooled_range_overflow_coverage() {
    use zed_rt::abi::zed_rt_fold_seq_serial;
    use zed_rt::par_fold::fold_canonical_serial;

    assert_eq!(fold_canonical_serial(&[], 7i64, &|a, b| a + b), 7);

    let f1 = mk_flags(par_fold_policy::CANONICAL_TREE, par_fold_carrier::AUTO, 1);
    let f4 = mk_flags(par_fold_policy::CANONICAL_TREE, par_fold_carrier::AUTO, 4);
    let f_bool = mk_flags(par_fold_policy::CANONICAL_TREE, par_fold_carrier::BOOL, 1);
    // SAFETY: null ctx is handled cleanly by returning `TYPE_ERR_ATOM`.
    let null_res = unsafe {
        zed_rt_fold_seq_serial(
            std::ptr::null_mut(),
            Word::unit(),
            par_fold_op::ADD,
            f1,
            EMPTY_ATOM,
            TYPE_ERR_ATOM,
        )
    };
    assert_eq!(null_res, Word::atom(TYPE_ERR_ATOM));

    let mut ctx = RtContext::default();
    ctx.set_par_fold_workers(Some(4));
    // SAFETY: `ctx` is exclusively owned and all allocated words belong to `ctx.heap`.
    unsafe {
        let bad =
            zed_rt_fold_seq_serial(&mut ctx, Word::unit(), 255, f1, EMPTY_ATOM, TYPE_ERR_ATOM);
        assert_eq!(bad, Word::atom(TYPE_ERR_ATOM));

        let ints: Vec<Word> = (1..=64).map(Word::int).collect();
        let int_arr = ctx.heap.alloc_array(&ints).unwrap();
        assert_eq!(
            zed_rt_fold_seq_serial(
                &mut ctx,
                int_arr,
                par_fold_op::ADD,
                f1,
                EMPTY_ATOM,
                TYPE_ERR_ATOM
            ),
            Word::int(2080)
        );
        ctx.heap.dec_rc(int_arr).unwrap();

        let bools: Vec<Word> = [true, true, false, true]
            .into_iter()
            .map(Word::bool)
            .collect();
        let bool_arr = ctx.heap.alloc_array(&bools).unwrap();
        assert_eq!(
            zed_rt_fold_seq_serial(
                &mut ctx,
                bool_arr,
                par_fold_op::AND,
                f_bool,
                EMPTY_ATOM,
                TYPE_ERR_ATOM
            ),
            Word::bool(false)
        );
        ctx.heap.dec_rc(bool_arr).unwrap();

        let rng = ctx.heap.alloc_range(1, 100, 1, true).unwrap();
        assert_eq!(
            zed_rt_fold_seq_serial(
                &mut ctx,
                rng,
                par_fold_op::ADD,
                f1,
                EMPTY_ATOM,
                TYPE_ERR_ATOM
            ),
            Word::int(5050)
        );
        ctx.heap.dec_rc(rng).unwrap();

        let empty = ctx.heap.alloc_array(&[]).unwrap();
        assert_eq!(
            zed_rt_fold_seq_serial(
                &mut ctx,
                empty,
                par_fold_op::ADD,
                f1 | zed_rt::PAR_FOLD_FLAG_EMPTY_ATOM,
                EMPTY_ATOM,
                TYPE_ERR_ATOM,
            ),
            Word::atom(EMPTY_ATOM)
        );
        ctx.heap.dec_rc(empty).unwrap();

        let big_rng = ctx.heap.alloc_range(1, 50_000, 1, true).unwrap();
        let ov = call_seq(&mut ctx, big_rng, par_fold_op::MUL, f4);
        assert_eq!(ov, Word::atom(builtin_atom::INT_OVERFLOW));
        ctx.heap.dec_rc(big_rng).unwrap();

        // Range with 0 in left half and overflow in right half hits `ro?` in par_fold_range_ctx.
        let z_rng = ctx.heap.alloc_range(0, 50_000, 1, true).unwrap();
        let ov_z = call_seq(&mut ctx, z_rng, par_fold_op::MUL, f4);
        assert_eq!(ov_z, Word::atom(builtin_atom::INT_OVERFLOW));
        ctx.heap.dec_rc(z_rng).unwrap();

        // Array MUL where every leaf fits i64 (`4e9`), so overflow fires specifically during
        // tree combine (`par_fold.rs:245` and `:345`).
        let mut comb_words: Vec<Word> = vec![Word::int(1); 20_000];
        comb_words[0] = Word::int(4_000_000_000);
        comb_words[10_000] = Word::int(4_000_000_000);
        let comb_arr = ctx.heap.alloc_array(&comb_words).unwrap();
        let comb_ov_a = call_seq(&mut ctx, comb_arr, par_fold_op::MUL, f4);
        assert_eq!(comb_ov_a, Word::atom(builtin_atom::INT_OVERFLOW));
        ctx.heap.dec_rc(comb_arr).unwrap();

        let default_ctx = zed_rt::abi::zed_rt_ctx_new(0);
        assert!(!default_ctx.is_null());
        zed_rt::abi::zed_rt_ctx_free(default_ctx);
        assert_eq!(zed_rt::abi::zed_rt_ctx_try_free(std::ptr::null_mut()), 0);
    }
    let sched =
        HeartbeatScheduler::new(HeartbeatConfig::with_workers(4).with_min_grain(8)).unwrap();
    let xs: Vec<i64> = (0..256).collect();
    assert_eq!(
        try_par_fold_map(
            &sched,
            &xs,
            0i64,
            &|&x| if x == 5 || x == 200 { Err(x) } else { Ok(1) },
            &|a, b| Ok(a + b),
        ),
        Err(5)
    );
    assert_eq!(
        try_par_fold_map(&sched, &xs, 0i64, &|_| Ok(1i64), &|a, b| if a + b > 30 {
            Err(-1)
        } else {
            Ok(a + b)
        },),
        Err(-1)
    );
    let det_sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).unwrap();
    let xs_det: Vec<i64> = (0..64).collect();
    assert_eq!(
        try_par_fold_map(
            &det_sched,
            &xs_det,
            0i64,
            &|&x| if x == 3 || x == 50 { Err(x) } else { Ok(1) },
            &|a, b| Ok(a + b),
        ),
        Err(3)
    );
    assert_eq!(
        try_par_fold_map(
            &det_sched,
            &xs_det,
            0i64,
            &|_| Ok(1i64),
            &|a, b| if a + b > 10 { Err(-2) } else { Ok(a + b) },
        ),
        Err(-2)
    );
    assert_eq!(
        zed_rt::fold_canonical_serial(&[1i64, 2, 3, 4, 5], 0, &|a, b| a + b),
        15
    );
    det_sched.shutdown();
    sched.shutdown();
    assert_eq!(ctx.heap.live_objects(), 0);
}
