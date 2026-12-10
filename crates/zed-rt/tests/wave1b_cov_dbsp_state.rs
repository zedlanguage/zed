//! Coverage integration tests for `abi_dbsp_state.rs` and nested-fix / wave ops
//! in `abi_dbsp_word.rs`.

#![forbid(unsafe_code)]

use zed_rt::abi_dbsp_state::{
    MAX_SLIDING_WINDOW_OVERLAP, NestedReachHandle, SlidingWindowState, WaveScopeState,
    propagate_edges_indexed, validate_scoped_graph_edges,
};
use zed_rt::abi_dbsp_word::{DbspFail, DbspVal, dbsp_op, eval_dbsp_value};
use zed_rt::dbsp::{DbspError, WaveStamp};
use zed_rt::zset::{ZArrangement, ZBatch, ZEntry};

fn zlist(items: &[(i64, i64, i64)]) -> DbspVal {
    DbspVal::List(
        items
            .iter()
            .map(|&(k, v, w)| {
                DbspVal::Tuple(vec![DbspVal::Int(k), DbspVal::Int(v), DbspVal::Int(w)])
            })
            .collect(),
    )
}

#[test]
fn dbsp_word_nested_fix_wave_advance_and_validate_graph() {
    let u = DbspVal::Unit;
    let edges = zlist(&[(1, 2, 1), (2, 3, 1)]);
    let seeds = DbspVal::List(vec![zlist(&[(1, 0, 1)]), zlist(&[(1, 0, -1)])]);
    assert!(eval_dbsp_value(dbsp_op::STREAM_NESTED_FIX, &edges, &seeds, &DbspVal::Int(8)).is_ok());
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_NESTED_FIX, &edges, &seeds, &DbspVal::Int(0)),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_NESTED_FIX,
            &edges,
            &seeds,
            &DbspVal::Int(-1)
        ),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_NESTED_FIX, &edges, &seeds, &DbspVal::Int(1)),
        Err(DbspFail::FuelExhausted)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_NESTED_FIX, &u, &seeds, &DbspVal::Int(4)),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_NESTED_FIX, &edges, &u, &DbspVal::Int(4)),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_NESTED_FIX, &edges, &seeds, &u),
        Err(DbspFail::Invalid)
    );

    let root = DbspVal::List(vec![DbspVal::Int(5)]);
    let nested = eval_dbsp_value(
        dbsp_op::WAVE_ADVANCE,
        &root,
        &DbspVal::Int(0),
        &DbspVal::Int(2),
    )
    .expect("enter");
    assert_eq!(
        nested,
        DbspVal::List(vec![DbspVal::Int(5), DbspVal::Int(2)])
    );
    let adv = eval_dbsp_value(
        dbsp_op::WAVE_ADVANCE,
        &nested,
        &DbspVal::Int(2),
        &DbspVal::Int(3),
    )
    .expect("advance");
    assert_eq!(adv, DbspVal::List(vec![DbspVal::Int(5), DbspVal::Int(5)]));
    let left = eval_dbsp_value(
        dbsp_op::WAVE_ADVANCE,
        &adv,
        &DbspVal::Int(1),
        &DbspVal::Int(0),
    )
    .expect("leave");
    assert_eq!(left, root);
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::WAVE_ADVANCE,
            &root,
            &DbspVal::Int(1),
            &DbspVal::Int(0)
        ),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::WAVE_ADVANCE,
            &root,
            &DbspVal::Int(9),
            &DbspVal::Int(0)
        ),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::WAVE_ADVANCE,
            &DbspVal::List(vec![]),
            &DbspVal::Int(0),
            &DbspVal::Int(0)
        ),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::WAVE_ADVANCE,
            &DbspVal::List(vec![DbspVal::Int(i64::MAX)]),
            &DbspVal::Int(2),
            &DbspVal::Int(1)
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::WAVE_ADVANCE,
            &DbspVal::List(vec![DbspVal::Int(0), DbspVal::Int(i64::MAX)]),
            &DbspVal::Int(2),
            &DbspVal::Int(1)
        ),
        Err(DbspFail::Overflow)
    );
    // Cover every `?` error path in `eval_wave_advance` and `eval_wave_validate_graph`.
    for (st, op_v, arg_v) in [
        (u.clone(), DbspVal::Int(0), DbspVal::Int(0)),
        (
            DbspVal::List(vec![u.clone()]),
            DbspVal::Int(0),
            DbspVal::Int(0),
        ),
        (
            DbspVal::List(vec![DbspVal::Int(-1)]),
            DbspVal::Int(0),
            DbspVal::Int(0),
        ),
        (
            DbspVal::List(vec![DbspVal::Int(0), u.clone()]),
            DbspVal::Int(0),
            DbspVal::Int(0),
        ),
        (
            DbspVal::List(vec![DbspVal::Int(0), DbspVal::Int(-1)]),
            DbspVal::Int(0),
            DbspVal::Int(0),
        ),
        (root.clone(), u.clone(), DbspVal::Int(0)),
        (root.clone(), DbspVal::Int(0), u.clone()),
        (root.clone(), DbspVal::Int(0), DbspVal::Int(-1)),
        (root.clone(), DbspVal::Int(2), u.clone()),
        (root.clone(), DbspVal::Int(2), DbspVal::Int(-1)),
        (
            DbspVal::List(vec![DbspVal::Int(i64::MAX)]),
            DbspVal::Int(2),
            DbspVal::Int(i64::MAX),
        ),
    ] {
        assert!(eval_dbsp_value(dbsp_op::WAVE_ADVANCE, &st, &op_v, &arg_v).is_err());
    }

    let depths = DbspVal::List(vec![DbspVal::Int(0), DbspVal::Int(0)]);
    let ok_edges = DbspVal::List(vec![DbspVal::List(vec![
        DbspVal::Int(0),
        DbspVal::Int(1),
        DbspVal::Int(1),
        DbspVal::Int(0),
        DbspVal::Int(1),
    ])]);
    assert_eq!(
        eval_dbsp_value(dbsp_op::WAVE_VALIDATE_GRAPH, &depths, &ok_edges, &u),
        Ok(DbspVal::Bool(true))
    );
    for (dv, ev) in [
        (u.clone(), ok_edges.clone()),
        (DbspVal::List(vec![u.clone()]), ok_edges.clone()),
        (DbspVal::List(vec![DbspVal::Int(-1)]), ok_edges.clone()),
        (depths.clone(), u.clone()),
        (depths.clone(), DbspVal::List(vec![u.clone()])),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![DbspVal::Int(0)])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                u.clone(),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(-1),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(0),
                u.clone(),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(0),
                DbspVal::Int(-1),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(0),
                DbspVal::Int(0),
                u.clone(),
                DbspVal::Int(0),
                DbspVal::Int(0),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(-1),
                DbspVal::Int(0),
                DbspVal::Int(0),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
                u.clone(),
                DbspVal::Int(0),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(-1),
                DbspVal::Int(0),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
                u.clone(),
            ])]),
        ),
        (
            depths.clone(),
            DbspVal::List(vec![DbspVal::List(vec![
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(0),
                DbspVal::Int(-1),
            ])]),
        ),
    ] {
        assert_eq!(
            eval_dbsp_value(dbsp_op::WAVE_VALIDATE_GRAPH, &dv, &ev, &u),
            Err(DbspFail::Invalid)
        );
    }
    let zero_cycle = DbspVal::List(vec![DbspVal::List(vec![
        DbspVal::Int(0),
        DbspVal::Int(0),
        DbspVal::Int(0),
        DbspVal::Int(0),
        DbspVal::Int(0),
    ])]);
    assert_eq!(
        eval_dbsp_value(dbsp_op::WAVE_VALIDATE_GRAPH, &depths, &zero_cycle, &u),
        Err(DbspFail::Invalid)
    );
}

#[test]
fn dbsp_state_sliding_window_wave_scope_graph_and_reach_edges() {
    assert!(SlidingWindowState::new(0, 1).is_err());
    assert!(SlidingWindowState::new(10, 0).is_err());
    assert!(SlidingWindowState::new(MAX_SLIDING_WINDOW_OVERLAP * 2, 1).is_err());

    let mut sw = SlidingWindowState::new(10, 4).expect("sw");
    assert_eq!(sw.active_windows(), 0);
    // Non-dividing width/slide adjustment: 0 + 10 <= 10 -> first_start += 4.
    assert!(sw.push(10, 1, 100, 1).expect("p10").is_empty());
    assert!(sw.active_windows() >= 1);
    assert_eq!(sw.push(14, 1, 100, 0).expect("p14 zero").len(), 1);
    let _ = sw.push(13, 2, 200, 1).expect("partial overlap");
    let _ = sw.push(14, 9, 9, 1).expect("add 9");
    let _ = sw.push(14, 9, 9, -1).expect("cancel 9");
    assert!(matches!(
        sw.push(0, 1, 1, 1),
        Err(DbspError::LateRejected { .. })
    ));

    let mut sw_max = SlidingWindowState::new(10, 5).expect("sw max");
    assert!(matches!(
        sw_max.push(i64::MIN, 1, 1, 1),
        Err(DbspError::WindowTimeOverflow)
    ));
    assert!(matches!(
        sw_max.push(i64::MAX, 1, 1, 1),
        Err(DbspError::WindowTimeOverflow)
    ));
    // Boundary overflow checks covering `first_lo`, `first_start`, and `first_start + width`.
    let mut sw_lo = SlidingWindowState::new(20, 10).expect("sw lo");
    assert!(matches!(
        sw_lo.push(i64::MIN + 10, 1, 1, 1),
        Err(DbspError::WindowTimeOverflow)
    ));
    let mut sw_fs = SlidingWindowState::new(10, 10).expect("sw fs");
    assert!(matches!(
        sw_fs.push(i64::MIN + 15, 1, 1, 1),
        Err(DbspError::WindowTimeOverflow)
    ));
    let mut sw_w8 = SlidingWindowState::new(8, 8).expect("sw w8");
    assert!(matches!(
        sw_w8.push(i64::MAX, 1, 1, 1),
        Err(DbspError::WindowTimeOverflow)
    ));
    // Near i64::MAX with slide > width hits `cur.checked_add(self.slide) == None` break arm (line 91)!
    let mut sw_edge = SlidingWindowState::new(1, 10).expect("sw edge");
    let near_max = (i64::MAX / 10) * 10;
    assert!(sw_edge.push(near_max, 1, 1, 1).is_ok());
    let _ = sw_edge.finish();
    // Window weight overflow on existing window hits `insert_window_entry` Err (line 87/164).
    let mut sw_ovf = SlidingWindowState::new(10, 5).expect("sw ovf");
    assert!(sw_ovf.push(10, 1, 1, i64::MAX).is_ok());
    assert!(sw_ovf.push(10, 1, 1, 1).is_err());
    // Out-of-bounds node in `validate_scoped_graph_edges` hits `graph.add_edge(...)` Err.
    assert!(validate_scoped_graph_edges(&[0], &[0], &[9], &[0], &[0], &[0]).is_err());
    // `propagate_edges_indexed` weight overflow on stream_join and from_unsorted.
    let big_edge = ZArrangement::from_batch(&ZBatch::singleton(1, 2, i64::MAX)).expect("be");
    assert!(propagate_edges_indexed(&big_edge, &ZBatch::singleton(1, 0, 2)).is_err());
    let two_edges = ZArrangement::from_batch(
        &ZBatch::from_unsorted(vec![ZEntry::new(1, 2, i64::MAX), ZEntry::new(3, 2, 1)])
            .expect("2e"),
    )
    .expect("2a");
    let two_seeds =
        ZBatch::from_unsorted(vec![ZEntry::new(1, 0, 1), ZEntry::new(3, 0, 1)]).expect("2s");
    assert!(propagate_edges_indexed(&two_edges, &two_seeds).is_err());
    assert!(NestedReachHandle::new(&ZBatch::empty(), 0).is_err());
    assert!(!sw.finish().is_empty());

    let mut ws = WaveScopeState::new(0);
    assert_eq!(ws.stamp, WaveStamp::root(0));
    assert!(ws.leave_scope().is_err());
    ws.enter_scope(3);
    ws.advance(2).expect("adv");
    assert!(ws.advance(u64::MAX).is_err());
    ws.leave_scope().expect("leave");

    assert!(validate_scoped_graph_edges(&[0], &[0], &[], &[0], &[0], &[0]).is_err());
    assert!(validate_scoped_graph_edges(&[0], &[0], &[0], &[], &[0], &[0]).is_err());
    assert!(validate_scoped_graph_edges(&[0], &[0], &[0], &[0], &[], &[0]).is_err());
    assert!(validate_scoped_graph_edges(&[0], &[0], &[0], &[0], &[0], &[]).is_err());
    assert!(validate_scoped_graph_edges(&[0], &[0], &[0], &[9], &[0], &[0]).is_err());
    assert!(
        validate_scoped_graph_edges(
            &[0, 1, 1, 0],
            &[0, 1, 2],
            &[1, 2, 3],
            &[2, 1, 3],
            &[0, 1, 0],
            &[0, 1, 0],
        )
        .is_ok()
    );

    let empty_arr = ZArrangement::<i64, i64>::new();
    let nonempty_batch = ZBatch::singleton(1, 2, 1);
    assert!(
        propagate_edges_indexed(&empty_arr, &nonempty_batch)
            .expect("empty edges")
            .is_empty()
    );
    let arr = ZArrangement::from_batch(&nonempty_batch).expect("arr");
    assert!(
        propagate_edges_indexed(&arr, &ZBatch::empty())
            .expect("empty delta")
            .is_empty()
    );
    let prop = propagate_edges_indexed(&arr, &ZBatch::singleton(1, 0, 1)).expect("prop");
    assert_eq!(prop.entries(), &[ZEntry::new(2, 0, 1)]);

    let mut reach = NestedReachHandle::new(&nonempty_batch, 4).expect("reach");
    let (delta, iters) = reach.step(0, &ZBatch::singleton(1, 0, 1)).expect("step");
    assert!(!delta.is_empty() && iters >= 1);
    assert_eq!(reach.distinct_snapshot().len(), 2);
}
