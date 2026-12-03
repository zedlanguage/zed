//! Comprehensive unit, algebraic-law, differential-oracle, float bit-identity,
//! and negative-control test suite for `zed_rt::zset` (`R5-02a/zset`,
//! `design/03-05 §5.3`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;

use zed_rt::pam_monoid::AsF64;
use zed_rt::{
    AltNeu, AltNeuInput, CANON_NAN_BITS, CanonF64, CanonicalF64Sum, F64ReduceOp, FloatFoldPolicy,
    HeartbeatConfig, HeartbeatScheduler, PamBudget, PamError, ZArrangement, ZBatch, ZEntry,
    ZFloatTree, ZSetError, altneu_join_k_delta, altneu_join2_delta, altneu_join3_delta,
    par_fold_f64_canonical, par_fold_f64_compensated, par_fold_f64_exact,
};

type TestResult = Result<(), Box<dyn Error>>;

fn entry<K, V>(k: K, v: V, w: i64) -> ZEntry<K, V> {
    ZEntry::new(k, v, w)
}

fn batch_i64(items: &[(i64, i64, i64)]) -> Result<ZBatch<i64, i64>, ZSetError> {
    ZBatch::from_unsorted(items.iter().map(|&(k, v, w)| entry(k, v, w)))
}

fn batch_f64(items: &[(i64, f64, i64)]) -> Result<ZBatch<i64, CanonF64>, ZSetError> {
    ZBatch::from_unsorted(items.iter().map(|&(k, v, w)| entry(k, CanonF64::new(v), w)))
}

/// Verifies exact bit-for-bit parity (`.to_bits()`) of [`ZFloatTree`] against
/// fresh batch `CanonicalF64Sum`, `par_fold_f64_canonical` (`Add`/`Mul`/`Min`/`Max`),
/// `par_fold_f64_compensated`, and `par_fold_f64_exact`.
fn assert_float_tree_bit_identical(sched: &HeartbeatScheduler, ft: &ZFloatTree<i64>, label: &str) {
    let vals = ft.active_values();
    assert_eq!(ft.len(), vals.len(), "{label}: len mismatch");
    assert_eq!(ft.is_empty(), vals.is_empty(), "{label}: is_empty mismatch");

    let expected_canon = CanonicalF64Sum::reduce_slice(&vals);
    assert_eq!(
        ft.canonical_sum().to_bits(),
        expected_canon.to_bits(),
        "{label}: canonical_sum mismatch vs CanonicalF64Sum"
    );
    assert_eq!(
        ft.fold(FloatFoldPolicy::CanonicalTree).to_bits(),
        expected_canon.to_bits(),
        "{label}: fold(CanonicalTree) mismatch"
    );

    for op in [
        F64ReduceOp::Add,
        F64ReduceOp::Mul,
        F64ReduceOp::Min,
        F64ReduceOp::Max,
    ] {
        let got = ft.canonical_reduce(op).map(f64::to_bits);
        let exp = par_fold_f64_canonical(sched, &vals, op).map(f64::to_bits);
        assert_eq!(got, exp, "{label}: canonical_reduce({op:?}) mismatch");
    }

    let expected_comp = par_fold_f64_compensated(sched, &vals);
    assert_eq!(
        ft.compensated_sum().to_bits(),
        expected_comp.to_bits(),
        "{label}: compensated_sum mismatch"
    );
    assert_eq!(
        ft.fold(FloatFoldPolicy::Compensated).to_bits(),
        expected_comp.to_bits(),
        "{label}: fold(Compensated) mismatch"
    );

    let expected_exact = par_fold_f64_exact(sched, &vals);
    assert_eq!(
        ft.exact_sum().to_bits(),
        expected_exact.to_bits(),
        "{label}: exact_sum mismatch"
    );
    assert_eq!(
        ft.exact_acc().to_f64().to_bits(),
        expected_exact.to_bits(),
        "{label}: exact_acc mismatch"
    );
    assert_eq!(
        ft.fold(FloatFoldPolicy::Exact).to_bits(),
        expected_exact.to_bits(),
        "{label}: fold(Exact) mismatch"
    );
}

#[test]
fn canon_f64_ordering_and_nan_canonicalization() {
    let neg_zero = CanonF64::new(-0.0);
    let pos_zero = CanonF64::from(0.0);
    let pos_inf = CanonF64::new(f64::INFINITY);
    let neg_inf = CanonF64::new(f64::NEG_INFINITY);
    let nan_a = CanonF64::new(f64::from_bits(0x7ff8_0000_0000_0042));
    let nan_b = CanonF64::new(f64::from_bits(0xfff8_0000_0000_1234));

    assert_eq!(nan_a.to_bits(), CANON_NAN_BITS);
    assert_eq!(nan_b.to_bits(), CANON_NAN_BITS);
    assert_eq!(nan_a, nan_b);
    assert_eq!(nan_a.cmp(&nan_b), Ordering::Equal);
    assert_eq!(nan_a.partial_cmp(&nan_b), Some(Ordering::Equal));
    assert_eq!(neg_zero.cmp(&pos_zero), Ordering::Less);
    assert_eq!(pos_zero.cmp(&neg_zero), Ordering::Greater);
    assert_eq!(neg_inf.cmp(&neg_zero), Ordering::Less);
    assert_eq!(pos_inf.cmp(&nan_a), Ordering::Less);
    assert_eq!(nan_a.cmp(&pos_inf), Ordering::Greater);
    assert_eq!(neg_zero.as_f64_val().to_bits(), (-0.0f64).to_bits());
    assert_eq!(pos_zero.to_f64().to_bits(), 0.0f64.to_bits());
}

#[test]
fn zbatch_abelian_group_laws_and_canonical_invariants() -> TestResult {
    let zero: ZBatch<i64, i64> = ZBatch::default();
    assert!(zero.is_empty());
    assert_eq!(zero.len(), 0);
    assert_eq!(zero.total_weight()?, 0);
    assert!(ZBatch::singleton(1i64, 2i64, 0).is_empty());

    let s = ZBatch::singleton(5i64, 10i64, 3);
    assert_eq!(s.len(), 1);
    assert_eq!(s.weight_of(&5, &10), 3);
    assert_eq!(s.weight_of(&5, &11), 0);
    assert_eq!(s.iter().count(), 1);

    let a = batch_i64(&[
        (2, 10, 3),
        (1, 5, -2),
        (2, 10, -1),
        (4, 1, 7),
        (4, 1, -7),
        (3, 9, 0),
    ])?;
    let b = batch_i64(&[(1, 5, 2), (2, 10, 4), (3, 7, -5), (5, 1, 1)])?;
    let c = batch_i64(&[(1, 5, 1), (3, 7, 5), (6, 2, -3)])?;

    // Zero cancellations dropped cleanly.
    assert_eq!(a.len(), 2);
    assert_eq!(a.weight_of(&2, &10), 2);
    assert_eq!(a.weight_of(&4, &1), 0);
    assert_eq!(a.total_weight()?, 0);

    // Identity: a + 0 == a, 0 + a == a.
    assert_eq!(a.add(&zero)?, a);
    assert_eq!(zero.add(&a)?, a);

    // Commutativity: a + b == b + a.
    assert_eq!(a.add(&b)?, b.add(&a)?);

    // Associativity: (a + b) + c == a + (b + c).
    assert_eq!(a.add(&b)?.add(&c)?, a.add(&b.add(&c)?)?);

    // Additive inverse: a + (-a) == 0, a - a == 0, a - b == a + (-b).
    let neg_a = a.negate()?;
    assert_eq!(a.add(&neg_a)?, zero);
    assert_eq!(a.sub(&a)?, zero);
    assert_eq!(a.sub(&b)?, a.add(&b.negate()?)?);
    assert_eq!(zero.sub(&b)?, b.negate()?);
    assert_eq!(b.sub(&zero)?, b);

    // Scaling laws.
    assert_eq!(a.scale(0)?, zero);
    assert_eq!(zero.scale(9)?, zero);
    assert_eq!(a.scale(-1)?, neg_a);
    assert_eq!(a.scale(2)?, a.add(&a)?);

    // Key slice lookup & checked constructor.
    let multi = batch_i64(&[(1, 10, 1), (2, 20, 2), (2, 30, -1), (4, 40, 5)])?;
    assert_eq!(multi.key_slice(&2).len(), 2);
    assert!(multi.key_slice(&3).is_empty());
    let cloned_entries = multi.clone().into_entries();
    let checked = ZBatch::from_canonical_checked(cloned_entries)?;
    assert_eq!(checked, multi);

    assert!(matches!(
        ZBatch::from_canonical_checked(vec![entry(1, 1, 0)]),
        Err(ZSetError::InvalidCanonicalBatch { .. })
    ));
    assert!(matches!(
        ZBatch::from_canonical_checked(vec![entry(2, 1, 1), entry(1, 1, 1)]),
        Err(ZSetError::InvalidCanonicalBatch { .. })
    ));
    assert!(matches!(
        ZBatch::from_canonical_checked(vec![entry(1, 1, 1), entry(1, 1, 2)]),
        Err(ZSetError::InvalidCanonicalBatch { .. })
    ));
    Ok(())
}

#[test]
fn zbatch_linear_ops_bilinear_join_semijoin_and_overflow_controls() -> TestResult {
    let a = batch_i64(&[(1, 10, 2), (1, 20, -1), (2, 30, 3), (4, 40, -2)])?;
    let b = batch_i64(&[(1, 100, 3), (1, 200, -2), (3, 300, 1), (4, 400, 4)])?;

    let filtered = a.filter(|&k, &v| k == 1 || v == 40);
    assert_eq!(
        filtered,
        batch_i64(&[(1, 10, 2), (1, 20, -1), (4, 40, -2)])?
    );

    // map_keys_values with collision + cancellation.
    let mapped = a.map_keys_values(|&k, &v| (k % 2, v % 10))?;
    // (1,10,2)+(1,20,-1) -> (1,0,+1); (2,30,3)+(4,40,-2) -> (0,0,+1)
    assert_eq!(mapped, batch_i64(&[(0, 0, 1), (1, 0, 1)])?);

    let mapped_vals = a.map_values(|_, &v| v / 20)?;
    assert_eq!(
        mapped_vals,
        batch_i64(&[(1, 0, 2), (1, 1, -1), (2, 1, 3), (4, 2, -2)])?
    );

    assert_eq!(a.positive_part(), batch_i64(&[(1, 10, 2), (2, 30, 3)])?);
    assert_eq!(a.distinct_batch(), batch_i64(&[(1, 10, 1), (2, 30, 1)])?);

    let joined = a.bilinear_join(&b)?;
    let expected_join = ZBatch::from_unsorted([
        entry(1, (10, 100), 6),
        entry(1, (10, 200), -4),
        entry(1, (20, 100), -3),
        entry(1, (20, 200), 2),
        entry(4, (40, 400), -8),
    ])?;
    assert_eq!(joined, expected_join);

    let semi = a.semijoin(&b);
    assert_eq!(semi, batch_i64(&[(1, 10, 2), (1, 20, -1), (4, 40, -2)])?);

    // Checked i64 overflow negative controls across every arithmetic entrypoint.
    let max_b = ZBatch::singleton(1i64, 1i64, i64::MAX);
    let min_b = ZBatch::singleton(1i64, 1i64, i64::MIN);
    let one_b = ZBatch::singleton(1i64, 1i64, 1);
    let two_b = ZBatch::singleton(1i64, 1i64, 2);

    assert_eq!(min_b.negate(), Err(ZSetError::WeightOverflow));
    assert_eq!(max_b.add(&one_b), Err(ZSetError::WeightOverflow));
    assert_eq!(min_b.sub(&one_b), Err(ZSetError::WeightOverflow));
    assert_eq!(ZBatch::empty().sub(&min_b), Err(ZSetError::WeightOverflow));
    assert_eq!(
        ZBatch::singleton(0i64, 0i64, 1).sub(&min_b),
        Err(ZSetError::WeightOverflow)
    );
    assert_eq!(max_b.scale(2), Err(ZSetError::WeightOverflow));
    assert_eq!(max_b.bilinear_join(&two_b), Err(ZSetError::WeightOverflow));
    assert_eq!(
        ZBatch::from_unsorted([entry(1, 1, i64::MAX), entry(1, 1, 1)]),
        Err(ZSetError::WeightOverflow)
    );
    let two_max =
        ZBatch::from_canonical_checked(vec![entry(1i64, 1i64, i64::MAX), entry(2i64, 1i64, 1)])?;
    assert_eq!(two_max.total_weight(), Err(ZSetError::WeightOverflow));
    Ok(())
}

#[test]
fn zarrangement_single_trace_diff_distinct_and_exception_safety() -> TestResult {
    let mut trace: ZArrangement<i64, i64> = ZArrangement::default();
    assert!(trace.is_empty());
    assert_eq!(trace.len(), 0);
    assert_eq!(trace.total_weight(), 0);

    let mut oracle_state: ZBatch<i64, i64> = ZBatch::empty();
    let mut integrated_distinct_out: ZBatch<i64, i64> = ZBatch::empty();

    // Multi-wave schedule covering ALL 9 sign/threshold transitions:
    // 0->+1, 0->+3, +1->+2, +2->+1, +1->0, +2->-1, 0->-1, -2->-1, -1->+1.
    let waves: &[&[(i64, i64, i64)]] = &[
        &[(1, 10, 1), (2, 20, 3), (3, 30, -1), (4, 40, -2)],
        &[(1, 10, 1), (2, 20, -1), (3, 30, 2), (4, 40, 1)],
        &[(1, 10, -2), (2, 20, -3), (3, 30, -1), (4, 40, 1)],
        &[(1, 10, 5), (2, 20, 2), (5, 50, 1), (5, 51, 2)],
        &[(1, 10, -5), (2, 20, -1), (5, 50, -1)],
    ];

    for (w_idx, wave) in waves.iter().enumerate() {
        let delta = batch_i64(wave)?;
        oracle_state = oracle_state.add(&delta)?;
        let d_out = trace.diff_distinct(&delta)?;
        integrated_distinct_out = integrated_distinct_out.add(&d_out)?;

        assert_eq!(
            trace.to_batch(),
            oracle_state,
            "wave {w_idx}: trace state diverged from integrated Z-set"
        );
        assert_eq!(
            integrated_distinct_out,
            oracle_state.distinct_batch(),
            "wave {w_idx}: I(diff_distinct(s)) != distinct(I(s))"
        );
        assert_eq!(
            trace.to_distinct_batch(),
            oracle_state.distinct_batch(),
            "wave {w_idx}: to_distinct_batch mismatch"
        );
    }

    assert_eq!(trace.key_weight_sum(&5), 2);
    assert_eq!(trace.key_weight_sum(&999), 0);
    assert!(trace.has_key(&5));
    assert!(!trace.has_key(&999));

    // Strong exception safety: overflow on second entry must leave trace 100% unchanged!
    let snap_before = trace.to_batch();
    let overflow_delta = batch_i64(&[(10, 1, 1), (5, 51, i64::MAX)])?;
    assert_eq!(
        trace.integrate(&overflow_delta),
        Err(ZSetError::WeightOverflow)
    );
    assert_eq!(trace.to_batch(), snap_before);
    assert_eq!(
        trace.diff_distinct(&overflow_delta),
        Err(ZSetError::WeightOverflow)
    );
    assert_eq!(trace.to_batch(), snap_before);

    // Persistent O(1) share isolates subsequent updates.
    let shared_snap = trace.share()?;
    trace.integrate(&batch_i64(&[(99, 1, 4)])?)?;
    assert_eq!(shared_snap.weight_of(&99, &1), 0);
    assert_eq!(trace.weight_of(&99, &1), 4);

    // Strong exception safety on PamError::OutOfMemory (mid-delta op #2 must leave trace untouched!).
    let mut probe_trace = ZArrangement::from_batch(&trace.to_batch())?;
    let mut probe_budget = PamBudget::new();
    probe_trace.integrate_budgeted(&batch_i64(&[(200, 1, 1)])?, &mut probe_budget)?;
    let one_op_bytes = probe_budget.stats().live_bytes;
    let before_oom = trace.to_batch();
    assert!(matches!(
        trace.integrate_budgeted(&batch_i64(&[(200, 1, 1)])?, &mut PamBudget::with_limit(0)),
        Err(ZSetError::Pam(PamError::OutOfMemory { .. }))
    ));
    assert_eq!(trace.to_batch(), before_oom);
    assert!(matches!(
        trace.integrate_budgeted(
            &batch_i64(&[(200, 1, 1), (201, 2, 1)])?,
            &mut PamBudget::with_limit(one_op_bytes),
        ),
        Err(ZSetError::Pam(PamError::OutOfMemory { .. }))
    ));
    assert_eq!(trace.to_batch(), before_oom);
    // Subsequent valid integrate succeeds cleanly.
    trace.integrate(&batch_i64(&[(200, 1, 1), (201, 2, 1)])?)?;
    assert_eq!(trace.weight_of(&200, &1), 1);
    assert_eq!(trace.weight_of(&201, &2), 1);
    Ok(())
}

#[test]
fn zarrangement_stream_join_heavy_key_and_semijoin_parity() -> TestResult {
    // Key 1 has 6 values (> SMALL_MATCH_NTH_LIMIT = 4) to exercise PamTree::range path;
    // Key 2 has 2 values (<= 4) to exercise zero-alloc PamTree::nth path;
    // Key 3 is absent.
    let mut base_entries = Vec::new();
    for v in 0..6i64 {
        base_entries.push((1i64, v * 10, if v % 2 == 0 { 2 } else { -1 }));
    }
    base_entries.push((2, 100, 3));
    base_entries.push((2, 200, -2));
    let base_batch = batch_i64(&base_entries)?;
    let arr = ZArrangement::from_batch(&base_batch)?;
    assert_eq!(arr.total_weight(), i128::from(base_batch.total_weight()?));

    let delta = batch_i64(&[(1, 7, 2), (1, 8, -1), (2, 9, 4), (3, 11, 5)])?;

    let left_j = arr.stream_join(&delta)?;
    assert_eq!(left_j, delta.bilinear_join(&base_batch)?);

    let right_j = arr.stream_join_right(&delta)?;
    assert_eq!(right_j, base_batch.bilinear_join(&delta)?);

    let semi = arr.stream_semijoin(&delta);
    assert_eq!(semi, delta.semijoin(&base_batch));

    // Overflow propagation in both one-sided join directions.
    let big_delta = ZBatch::singleton(2i64, 1i64, i64::MAX);
    assert_eq!(arr.stream_join(&big_delta), Err(ZSetError::WeightOverflow));
    assert_eq!(
        arr.stream_join_right(&big_delta),
        Err(ZSetError::WeightOverflow)
    );

    // Exact crossover boundary parity (count = 4 nth path vs count = 5 range path).
    for count in [4i64, 5i64] {
        let rows: Vec<(i64, i64, i64)> = (0..count).map(|v| (7, v * 3, v + 1)).collect();
        let b = batch_i64(&rows)?;
        let a = ZArrangement::from_batch(&b)?;
        let probe = batch_i64(&[(7, 99, 2)])?;
        assert_eq!(a.stream_join(&probe)?, probe.bilinear_join(&b)?);
        assert_eq!(a.stream_join_right(&probe)?, b.bilinear_join(&probe)?);
    }
    Ok(())
}

#[test]
fn altneu_2way_and_3way_incremental_joins_match_batch_oracle() -> TestResult {
    let mut a: AltNeu<i64, i64> = AltNeu::default();
    let mut b: AltNeu<i64, String> = AltNeu::from_arrangement(ZArrangement::new())?;
    let mut c: AltNeu<i64, CanonF64> = AltNeu::new();

    let mut full_a: ZBatch<i64, i64> = ZBatch::empty();
    let mut full_b: ZBatch<i64, String> = ZBatch::empty();
    let mut full_c: ZBatch<i64, CanonF64> = ZBatch::empty();

    let mut inc_ab: ZBatch<i64, (i64, String)> = ZBatch::empty();
    let mut inc_abc: ZBatch<i64, (i64, String, CanonF64)> = ZBatch::empty();

    type I64Rows = Vec<(i64, i64, i64)>;
    type StrRows<'a> = Vec<(i64, &'a str, i64)>;
    type F64Rows = Vec<(i64, f64, i64)>;
    let waves: Vec<(I64Rows, StrRows<'_>, F64Rows)> = vec![
        // Wave 0: all three non-empty inserts.
        (
            vec![(1, 10, 1), (2, 20, 2)],
            vec![(1, "x", 1), (2, "y", 1), (3, "z", 1)],
            vec![(1, 1.5, 2), (2, -0.5, 1)],
        ),
        // Wave 1: simultaneous inserts + retracts + duplicates across all 3.
        (
            vec![(1, 11, 2), (2, 20, -1), (3, 30, 1)],
            vec![(1, "x", 1), (2, "y2", 3)],
            vec![(1, 2.5, 1), (3, 4.0, 2)],
        ),
        // Wave 2: only A changes (B and C empty deltas).
        (vec![(1, 10, -1), (3, 31, 2)], vec![], vec![]),
        // Wave 3: only B changes.
        (vec![], vec![(1, "x", -2), (3, "z", -1)], vec![]),
        // Wave 4: only C changes (retractions to zero).
        (vec![], vec![], vec![(1, 1.5, -2), (2, -0.5, -1)]),
        // Wave 5: re-inserts after retractions.
        (
            vec![(2, 20, -1), (4, 40, 1)],
            vec![(1, "x", 1), (4, "w", 2)],
            vec![(1, 1.5, 1), (4, 9.0, 1)],
        ),
    ];

    for (w_idx, (wa, wb, wc)) in waves.into_iter().enumerate() {
        let da = batch_i64(&wa)?;
        let db = ZBatch::from_unsorted(wb.into_iter().map(|(k, v, w)| entry(k, v.to_owned(), w)))?;
        let dc = batch_f64(&wc)?;

        // Stage into AltNeu (leaving old() untouched during delta evaluation).
        a.stage_delta(&da)?;
        b.stage_delta(&db)?;
        c.stage_delta(&dc)?;

        // Test rollback on wave 0, then re-stage cleanly!
        if w_idx == 0 {
            a.rollback()?;
            assert!(a.new_state().is_empty());
            a.stage_delta(&da)?;
        }

        let d_ab = altneu_join2_delta(&a, &da, &b, &db)?;
        let d_abc = altneu_join3_delta(&a, &da, &b, &db, &c, &dc)?;

        a.commit()?;
        b.commit()?;
        c.commit()?;

        full_a = full_a.add(&da)?;
        full_b = full_b.add(&db)?;
        full_c = full_c.add(&dc)?;
        inc_ab = inc_ab.add(&d_ab)?;
        inc_abc = inc_abc.add(&d_abc)?;

        let oracle_ab = full_a.bilinear_join(&full_b)?;
        assert_eq!(inc_ab, oracle_ab, "wave {w_idx}: 2-way AltNeu mismatch");

        let oracle_abc_nested = oracle_ab.bilinear_join(&full_c)?;
        let oracle_abc = ZBatch::from_unsorted(
            oracle_abc_nested
                .into_entries()
                .into_iter()
                .map(|e| ZEntry::new(e.key, (e.val.0.0, e.val.0.1, e.val.1), e.weight)),
        )?;
        assert_eq!(inc_abc, oracle_abc, "wave {w_idx}: 3-way AltNeu mismatch");
    }
    Ok(())
}

#[test]
fn altneu_k_way_4_relations_and_edge_cases() -> TestResult {
    // k = 0 empty slice.
    let empty_inputs: &[AltNeuInput<'_, i64, i64>] = &[];
    assert!(altneu_join_k_delta(empty_inputs)?.is_empty());

    // k = 1 single relation.
    let mut single = AltNeu::new();
    let d1 = batch_i64(&[(1, 10, 2), (2, 20, -1)])?;
    single.stage_delta(&d1)?;
    let out1 = altneu_join_k_delta(&[(&single, &d1)])?;
    assert_eq!(
        out1,
        ZBatch::from_unsorted([entry(1, vec![10], 2), entry(2, vec![20], -1)])?
    );

    // k = 4 multi-wave incremental join vs batch oracle.
    let mut rels: [AltNeu<i64, i64>; 4] =
        [AltNeu::new(), AltNeu::new(), AltNeu::new(), AltNeu::new()];
    let mut fulls: [ZBatch<i64, i64>; 4] = [
        ZBatch::empty(),
        ZBatch::empty(),
        ZBatch::empty(),
        ZBatch::empty(),
    ];
    let mut inc_out: ZBatch<i64, Vec<i64>> = ZBatch::empty();

    type RowSlice<'a> = &'a [(i64, i64, i64)];
    let waves: [&[RowSlice<'_>]; 4] = [
        &[
            &[(1, 1, 1), (2, 2, 1), (9, 9, 1)],
            &[(1, 10, 2), (2, 20, 1)],
            &[(1, 100, 1), (2, 200, 1)],
            &[(1, 1000, 1)],
        ],
        &[
            &[(1, 2, 1), (2, 3, 2)],
            &[(1, 11, 1)],
            &[],
            &[(2, 2000, 3), (1, 1001, -1)],
        ],
        &[
            &[(1, 1, -1)],
            &[(2, 20, -1)],
            &[(1, 100, -1)],
            &[(1, 1000, -1)],
        ],
        &[&[(1, 5, 2)], &[(2, 20, 1)], &[(1, 100, 2)], &[(1, 1000, 1)]],
    ];

    for (w_idx, wave) in waves.iter().enumerate() {
        let d0 = batch_i64(wave[0])?;
        let d1 = batch_i64(wave[1])?;
        let d2 = batch_i64(wave[2])?;
        let d3 = batch_i64(wave[3])?;
        let ds = [&d0, &d1, &d2, &d3];
        for i in 0..4 {
            rels[i].stage_delta(ds[i])?;
        }
        let delta_out = altneu_join_k_delta(&[
            (&rels[0], ds[0]),
            (&rels[1], ds[1]),
            (&rels[2], ds[2]),
            (&rels[3], ds[3]),
        ])?;
        for i in 0..4 {
            rels[i].commit()?;
            fulls[i] = fulls[i].add(ds[i])?;
        }
        inc_out = inc_out.add(&delta_out)?;

        // Batch 4-way oracle.
        let j01 = fulls[0].bilinear_join(&fulls[1])?;
        let j012 = j01.bilinear_join(&fulls[2])?;
        let j0123 = j012.bilinear_join(&fulls[3])?;
        let oracle = ZBatch::from_unsorted(j0123.into_entries().into_iter().map(|e| {
            let (((v0, v1), v2), v3) = e.val;
            entry(e.key, vec![v0, v1, v2, v3], e.weight)
        }))?;
        assert_eq!(inc_out, oracle, "wave {w_idx}: 4-way AltNeu mismatch");
    }

    // Overflow control inside k-way product AND across AltNeu 2-way / 3-way / k-way stages.
    let mut ov_a = AltNeu::new();
    let mut ov_b = AltNeu::new();
    let da = ZBatch::singleton(1i64, 1i64, i64::MAX);
    let db = ZBatch::singleton(1i64, 2i64, 2);
    ov_a.stage_delta(&da)?;
    ov_b.stage_delta(&db)?;
    assert_eq!(
        altneu_join_k_delta(&[(&ov_a, &da), (&ov_b, &db)]),
        Err(ZSetError::WeightOverflow)
    );
    assert_eq!(
        altneu_join2_delta(&ov_a, &da, &ov_b, &db),
        Err(ZSetError::WeightOverflow)
    );
    ov_a.commit()?;
    ov_b.commit()?;
    let da2 = ZBatch::singleton(1i64, 1i64, 1);
    let empty_i: ZBatch<i64, i64> = ZBatch::empty();
    // Term 0 overflow in altneu_join2_delta (`da ⋈ b_old`: MAX * 2).
    assert_eq!(
        altneu_join2_delta(&ov_a, &da, &ov_b, &empty_i),
        Err(ZSetError::WeightOverflow)
    );
    // Term sum overflow in altneu_join_k_delta (t0 = MAX, t1 = 1 -> MAX + 1).
    let mut sa =
        AltNeu::from_arrangement(ZArrangement::from_batch(&ZBatch::singleton(1i64, 1i64, 1))?)?;
    let mut sb =
        AltNeu::from_arrangement(ZArrangement::from_batch(&ZBatch::singleton(1i64, 2i64, 1))?)?;
    let sda = ZBatch::singleton(1i64, 1i64, i64::MAX);
    let sdb = ZBatch::singleton(1i64, 2i64, 1);
    sa.stage_delta(&empty_i)?; // keep a.new_state() = 1 so t1 = 1 * 1 = 1
    sb.stage_delta(&sdb)?;
    assert_eq!(
        altneu_join_k_delta(&[(&sa, &sda), (&sb, &sdb)]),
        Err(ZSetError::WeightOverflow)
    );
    // All 7 overflow propagation stages in altneu_join3_delta.
    let one = ZBatch::singleton(1i64, 1i64, 1);
    let two = ZBatch::singleton(1i64, 1i64, 2);
    let max_one = ZBatch::singleton(1i64, 1i64, i64::MAX);
    let a1 = AltNeu::from_arrangement(ZArrangement::from_batch(&one)?)?;
    let a2 = AltNeu::from_arrangement(ZArrangement::from_batch(&two)?)?;
    let a_max = AltNeu::from_arrangement(ZArrangement::from_batch(&max_one)?)?;
    // t0 ab overflow (da * b_old) and t0 abc overflow ((da * b_old) * c_old).
    assert_eq!(
        altneu_join3_delta(&a1, &max_one, &a2, &empty_i, &a1, &empty_i),
        Err(ZSetError::WeightOverflow)
    );
    assert_eq!(
        altneu_join3_delta(&a1, &max_one, &a1, &empty_i, &a2, &empty_i),
        Err(ZSetError::WeightOverflow)
    );
    // t1 ab overflow (a_new * db) and t1 abc overflow ((a_new * db) * c_old).
    assert_eq!(
        altneu_join3_delta(&a2, &empty_i, &a1, &max_one, &a1, &empty_i),
        Err(ZSetError::WeightOverflow)
    );
    assert_eq!(
        altneu_join3_delta(&a1, &empty_i, &a1, &max_one, &a2, &empty_i),
        Err(ZSetError::WeightOverflow)
    );
    // t2 bc overflow (b_new * dc) and t2 abc overflow (a_new * (b_new * dc)).
    assert_eq!(
        altneu_join3_delta(&a1, &empty_i, &a2, &empty_i, &a1, &max_one),
        Err(ZSetError::WeightOverflow)
    );
    assert_eq!(
        altneu_join3_delta(&a2, &empty_i, &a1, &empty_i, &a1, &max_one),
        Err(ZSetError::WeightOverflow)
    );
    // t0 + t1 sum overflow (MAX + 1).
    assert_eq!(
        altneu_join3_delta(&a_max, &max_one, &a1, &da2, &a1, &empty_i),
        Err(ZSetError::WeightOverflow)
    );
    Ok(())
}

#[test]
fn zfloat_tree_bit_identical_across_cancellation_subnormals_inf_nan_and_boundaries() -> TestResult {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 64))?;
    let mut ft: ZFloatTree<i64> = ZFloatTree::default();
    assert_float_tree_bit_identical(&sched, &ft, "empty");
    assert_eq!(ft.canonical_sum().to_bits(), (-0.0f64).to_bits());
    assert_eq!(ft.compensated_sum().to_bits(), (-0.0f64).to_bits());
    assert_eq!(ft.exact_sum().to_bits(), (-0.0f64).to_bits());
    assert_eq!(ft.canonical_reduce(F64ReduceOp::Mul), Some(1.0));
    assert_eq!(ft.canonical_reduce(F64ReduceOp::Min), None);
    assert_eq!(ft.canonical_reduce(F64ReduceOp::Max), None);
    assert_eq!(ft.get(&0), None);
    assert_eq!(ft.retract(&0)?, None);

    // Catastrophic cancellation, subnormals, -0.0, +0.0 across power-of-two boundaries (0..=18).
    let subnormal = f64::MIN_POSITIVE / 4.0;
    let seed_vals = [
        1.0e16, 1.0, -1.0e16, subnormal, -0.0, 0.0, 0.1, 0.2, 0.3, -subnormal, 1.0e-12, 3.5, -2.25,
        1.0e15, -1.0e15, 0.125, 7.75, -7.75,
    ];
    for (idx, &v) in seed_vals.iter().enumerate() {
        let key = (idx as i64) * 10;
        assert_eq!(ft.insert_or_update(key, v)?, None);
        assert_float_tree_bit_identical(&sched, &ft, &format!("tail_insert_{idx}"));
    }

    // Exact sum must recover the exact uncancelled residual, while canonical matches CanonicalF64Sum!
    assert_eq!(ft.get(&0), Some(CanonF64::new(1.0e16)));

    // In-place updates across every height (rank 0, mid, 15, 16, 17).
    for (key, new_v) in [
        (0, 2.0e16),
        (20, -2.0e16),
        (50, -0.0),
        (150, 0.0625),
        (160, f64::INFINITY),
        (170, f64::from_bits(0x7ff8_0000_0000_0099)),
    ] {
        assert!(ft.insert_or_update(key, new_v)?.is_some());
        assert_float_tree_bit_identical(&sched, &ft, &format!("update_{key}"));
    }
    assert_eq!(ft.canonical_sum().to_bits(), CANON_NAN_BITS);

    // Retract NaN and +Inf at tail (crossing 18 -> 17 -> 16 -> 15 power-of-two boundary!).
    assert!(ft.retract(&170)?.is_some());
    assert_float_tree_bit_identical(&sched, &ft, "retract_tail_nan_17");
    assert!(ft.retract(&160)?.is_some());
    assert_float_tree_bit_identical(&sched, &ft, "retract_tail_inf_16");
    assert!(ft.retract(&150)?.is_some());
    assert_float_tree_bit_identical(&sched, &ft, "retract_tail_15");

    // Mid-sequence insert & retract exercising both kept > 0 and kept == 0 prefix preservation.
    assert_eq!(ft.insert_or_update(95, -f64::INFINITY)?, None);
    assert_float_tree_bit_identical(&sched, &ft, "mid_insert_neginf");
    assert!(ft.retract(&95)?.is_some());
    assert_float_tree_bit_identical(&sched, &ft, "mid_retract_neginf");
    assert_eq!(ft.insert_or_update(-5, 42.25)?, None);
    assert_float_tree_bit_identical(&sched, &ft, "front_insert");
    assert!(ft.retract(&-5)?.is_some());
    assert_float_tree_bit_identical(&sched, &ft, "front_retract");

    // Build via from_sorted and verify parity.
    let sorted_pairs: Vec<(i64, f64)> = (0..19).map(|i| (i, (i as f64) * 0.1 + 1.0e-9)).collect();
    let ft_sorted = ZFloatTree::from_sorted(sorted_pairs)?;
    assert_float_tree_bit_identical(&sched, &ft_sorted, "from_sorted_19");
    Ok(())
}

#[test]
fn zfloat_tree_apply_delta_fast_structural_and_error_safety() -> TestResult {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 64))?;
    let initial: Vec<(i64, f64)> = (0..16).map(|i| (i * 2, (i as f64) + 0.125)).collect();
    let mut ft = ZFloatTree::from_sorted(initial)?;
    assert_float_tree_bit_identical(&sched, &ft, "delta_init");

    // Empty delta is a clean no-op.
    ft.apply_delta(&ZBatch::empty())?;
    assert_float_tree_bit_identical(&sched, &ft, "delta_empty");

    // Fast path: combined in-place updates (both (-1,+1) and (+1,-1) orderings), tail retract, and tail append.
    let d_fast = batch_f64(&[
        (2, 1.125, -1),
        (2, 99.5, 1), // old < new -> (-1, +1)
        (6, 3.125, -1),
        (6, -50.25, 1), // new < old -> (+1, -1) after sort!
        (30, 15.125, -1),
        (32, 100.0, 1),
        (34, -0.0, 1),
    ])?;
    ft.apply_delta(&d_fast)?;
    assert_float_tree_bit_identical(&sched, &ft, "delta_fast_mixed");

    // Structural path (kept > 0): pre-structural update + mid insert + mid retract + post-structural update.
    let d_struct_hi = batch_f64(&[
        (4, 2.125, -1),
        (4, 12.75, 1),
        (19, 0.3, 1),
        (20, 10.125, -1),
        (26, 13.125, -1),
        (26, -13.125, 1),
    ])?;
    ft.apply_delta(&d_struct_hi)?;
    assert_float_tree_bit_identical(&sched, &ft, "delta_structural_kept_prefix");

    // Structural path (kept == 0): retract-first + multi-insert structural delta.
    let d_struct_retract_first =
        batch_f64(&[(0, 0.125, -1), (1, 0.5, 1), (3, 1.5, 1), (-2, 1.0e16, 1)])?;
    ft.apply_delta(&d_struct_retract_first)?;
    assert_float_tree_bit_identical(&sched, &ft, "delta_structural_retract_and_multi_insert");

    // Retract-first structural delta where first structural op is Retract (not Insert).
    let d_retract_only_mid = batch_f64(&[(1, 0.5, -1), (3, 1.5, -1)])?;
    ft.apply_delta(&d_retract_only_mid)?;
    assert_float_tree_bit_identical(&sched, &ft, "delta_retract_first_structural");

    // Unsorted from_sorted rejection & PamBudget OOM strong exception safety tests.
    assert!(matches!(
        ZFloatTree::from_sorted([(2i64, 1.0), (1i64, 2.0)]),
        Err(ZSetError::Pam(PamError::UnsortedInput))
    ));
    assert!(matches!(
        ZFloatTree::from_sorted_budgeted([(1i64, 1.0)], &mut PamBudget::with_limit(0)),
        Err(ZSetError::Pam(PamError::OutOfMemory { .. }))
    ));

    // (a) insert_or_update_budgeted OOM on insert leaves tree + forest 100% unchanged.
    let mut ft_b = ZFloatTree::from_sorted((0..16usize).map(|i| ((i as i64) * 2, i as f64)))?;
    let before_b = ft_b.active_values();
    assert!(matches!(
        ft_b.insert_or_update_budgeted(100, 1.0, &mut PamBudget::with_limit(0)),
        Err(ZSetError::Pam(PamError::OutOfMemory { .. }))
    ));
    assert_eq!(ft_b.active_values(), before_b);
    assert_float_tree_bit_identical(&sched, &ft_b, "ft_b_post_oom");
    assert_eq!(ft_b.insert_or_update(100, 1.0)?, None);
    assert_float_tree_bit_identical(&sched, &ft_b, "ft_b_recovered");

    // (b) Exact insert-only budget on len=12 (0b1100, kept=8): insert succeeds,
    //     range_by_budgeted hits OOM, leaving BOTH tree and forest 100% unmodified!
    let mut ft_probe = ZFloatTree::from_sorted((0..12usize).map(|i| ((i as i64) * 2, i as f64)))?;
    let mut probe_b = PamBudget::new();
    ft_probe.insert_or_update_budgeted(19, 9.5, &mut probe_b)?;
    let insert_only_bytes = probe_b.stats().live_bytes;
    assert!(probe_b.stats().peak_live_bytes > insert_only_bytes);

    let mut ft_b1 = ZFloatTree::from_sorted((0..12usize).map(|i| ((i as i64) * 2, i as f64)))?;
    let before_b1 = ft_b1.active_values();
    assert!(matches!(
        ft_b1.insert_or_update_budgeted(19, 9.5, &mut PamBudget::with_limit(insert_only_bytes)),
        Err(ZSetError::Pam(PamError::OutOfMemory { .. }))
    ));
    assert_eq!(ft_b1.active_values(), before_b1);
    assert_float_tree_bit_identical(&sched, &ft_b1, "ft_b1_post_range_oom");
    assert_eq!(ft_b1.insert_or_update(19, 9.5)?, None);
    assert_float_tree_bit_identical(&sched, &ft_b1, "ft_b1_recovered");

    // (c) apply_delta_budgeted OOM on tail fast path (op #1 AND mid-delta op #2) + recovery!
    let mut ft_p2 = ZFloatTree::from_sorted((0..16usize).map(|i| ((i as i64) * 2, i as f64)))?;
    let mut probe_tail = PamBudget::new();
    ft_p2.apply_delta_budgeted(&batch_f64(&[(100, 1.0, 1)])?, &mut probe_tail)?;
    let tail_one_op_bytes = probe_tail.stats().live_bytes;

    let mut ft_b2 = ZFloatTree::from_sorted((0..16usize).map(|i| ((i as i64) * 2, i as f64)))?;
    let before_b2 = ft_b2.active_values();
    assert!(matches!(
        ft_b2.apply_delta_budgeted(&batch_f64(&[(100, 1.0, 1)])?, &mut PamBudget::with_limit(0)),
        Err(ZSetError::Pam(PamError::OutOfMemory { .. }))
    ));
    assert_eq!(ft_b2.active_values(), before_b2);
    assert_float_tree_bit_identical(&sched, &ft_b2, "ft_b2_post_oom_op1");
    let d_tail_two = batch_f64(&[(100, 1.0, 1), (102, 2.0, 1)])?;
    assert!(matches!(
        ft_b2.apply_delta_budgeted(&d_tail_two, &mut PamBudget::with_limit(tail_one_op_bytes)),
        Err(ZSetError::Pam(PamError::OutOfMemory { .. }))
    ));
    assert_eq!(ft_b2.active_values(), before_b2);
    assert_float_tree_bit_identical(&sched, &ft_b2, "ft_b2_post_oom_op2");
    ft_b2.apply_delta(&d_tail_two)?;
    assert_float_tree_bit_identical(&sched, &ft_b2, "ft_b2_recovered");

    // (d) apply_delta_budgeted OOM on structural path (mid-delta op #2) + recovery!
    let mut ft_p3 = ZFloatTree::from_sorted((0..12usize).map(|i| ((i as i64) * 2, i as f64)))?;
    let mut probe_mid = PamBudget::new();
    ft_p3.apply_delta_budgeted(&batch_f64(&[(2, 1.0, -1), (2, 7.5, 1)])?, &mut probe_mid)?;
    let mid_one_op_bytes = probe_mid.stats().live_bytes;

    let mut ft_b3 = ZFloatTree::from_sorted((0..12usize).map(|i| ((i as i64) * 2, i as f64)))?;
    let before_b3 = ft_b3.active_values();
    let d_mid_two = batch_f64(&[(2, 1.0, -1), (2, 7.5, 1), (19, 9.5, 1)])?;
    assert!(matches!(
        ft_b3.apply_delta_budgeted(&d_mid_two, &mut PamBudget::with_limit(mid_one_op_bytes)),
        Err(ZSetError::Pam(PamError::OutOfMemory { .. }))
    ));
    assert_eq!(ft_b3.active_values(), before_b3);
    assert_float_tree_bit_identical(&sched, &ft_b3, "ft_b3_post_structural_oom");
    ft_b3.apply_delta(&d_mid_two)?;
    assert_float_tree_bit_identical(&sched, &ft_b3, "ft_b3_recovered");

    // Strong exception safety: EVERY invalid delta class must error and leave state untouched!
    let snapshot_vals = ft.active_values();
    let snap_sum = ft.canonical_sum().to_bits();

    // 1) Duplicate +1 insert on existing key.
    let err_dup = batch_f64(&[(2, 5.0, 1)])?;
    assert!(matches!(
        ft.apply_delta(&err_dup),
        Err(ZSetError::InvalidFloatDelta { .. })
    ));

    // 2) Retract absent key or wrong active value.
    let err_wrong_val = batch_f64(&[(2, 1234.0, -1)])?;
    assert!(matches!(
        ft.apply_delta(&err_wrong_val),
        Err(ZSetError::InvalidFloatDelta { .. })
    ));

    // 3) Invalid 2-entry group (mismatched old value or both +1).
    let err_two = batch_f64(&[(2, 1.0, 1), (2, 2.0, 1)])?;
    assert!(matches!(
        ft.apply_delta(&err_two),
        Err(ZSetError::InvalidFloatDelta { .. })
    ));

    // 4) Non-unit weight (|w| > 1) after a valid first op — proves pre-validation leaves tree untouched!
    let err_weight = batch_f64(&[(2, 99.5, -1), (2, 77.0, 1), (999, 1.0, 2)])?;
    assert!(matches!(
        ft.apply_delta(&err_weight),
        Err(ZSetError::InvalidFloatDelta { .. })
    ));

    assert_eq!(ft.active_values(), snapshot_vals);
    assert_eq!(ft.canonical_sum().to_bits(), snap_sum);

    // Retract ALL remaining keys via tail fast path back to empty (-0.0).
    let retract_all = ZBatch::from_unsorted(
        ft.active_values()
            .into_iter()
            .zip([
                -2, 2, 4, 6, 8, 10, 12, 14, 16, 18, 19, 22, 24, 26, 28, 32, 34,
            ])
            .map(|(v, k)| entry(k, CanonF64::new(v), -1)),
    )?;
    ft.apply_delta(&retract_all)?;
    assert!(ft.is_empty());
    assert_float_tree_bit_identical(&sched, &ft, "delta_retract_all_empty");
    Ok(())
}
