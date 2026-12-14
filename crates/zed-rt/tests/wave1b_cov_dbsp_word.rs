//! Coverage integration tests for `abi_dbsp_word.rs` Z-set & stream operators.

#![forbid(unsafe_code)]

use zed_rt::abi_dbsp_ops::{
    FILTER_ALWAYS_TRUE, FILTER_KEY_GE, FILTER_KEY_LT, FILTER_POS_WEIGHT, FILTER_VAL_GT,
    FILTER_VAL_LT, FILTER_VAL_MOD_ZERO, MAP_ADD_KEY, MAP_ADD_VAL, MAP_IDENTITY, MAP_KEY_MOD,
    MAP_MUL_KEY, MAP_MUL_VAL,
};
use zed_rt::abi_dbsp_word::{DbspFail, DbspVal, dbsp_op, eval_dbsp_value};
use zed_rt::dbsp::DbspError;
use zed_rt::zset::ZSetError;

fn triple(k: i64, v: i64, w: i64) -> DbspVal {
    DbspVal::Tuple(vec![DbspVal::Int(k), DbspVal::Int(v), DbspVal::Int(w)])
}

fn zlist(items: &[(i64, i64, i64)]) -> DbspVal {
    DbspVal::List(items.iter().map(|&(k, v, w)| triple(k, v, w)).collect())
}

#[test]
fn dbsp_fail_conversions_and_zset_ops() {
    assert_eq!(
        DbspFail::from(ZSetError::WeightOverflow),
        DbspFail::Overflow
    );
    assert_eq!(
        DbspFail::from(ZSetError::InvalidFloatDelta { reason: "r" }),
        DbspFail::Invalid
    );
    assert_eq!(
        DbspFail::from(ZSetError::InvalidCanonicalBatch { reason: "r" }),
        DbspFail::Invalid
    );
    assert_eq!(
        DbspFail::from(DbspError::ZSet(ZSetError::WeightOverflow)),
        DbspFail::Overflow
    );
    assert_eq!(
        DbspFail::from(DbspError::WindowTimeOverflow),
        DbspFail::Overflow
    );
    assert_eq!(
        DbspFail::from(DbspError::FixFuelExhausted { max_steps: 2 }),
        DbspFail::FuelExhausted
    );
    assert_eq!(
        DbspFail::from(DbspError::InvalidDelayDepth { depth: 0 }),
        DbspFail::Invalid
    );
    assert_eq!(
        DbspFail::from(DbspError::InvalidWindowConfig { reason: "w" }),
        DbspFail::Invalid
    );
    assert_eq!(
        DbspFail::from(DbspError::InvalidWaveOrder { reason: "o" }),
        DbspFail::Invalid
    );
    assert_eq!(
        DbspFail::from(DbspError::LateRejected {
            event_time: 0,
            window_start: 0,
            watermark: 10,
        }),
        DbspFail::Invalid
    );

    let u = DbspVal::Unit;
    assert_eq!(eval_dbsp_value(999, &u, &u, &u), Err(DbspFail::Invalid));

    let z1 = zlist(&[(1, 10, 2), (2, 20, -1), (1, 10, -2), (3, 30, 3)]);
    let c1 = eval_dbsp_value(dbsp_op::ZSET_NEW, &z1, &u, &u).expect("new");
    assert_eq!(c1, zlist(&[(2, 20, -1), (3, 30, 3)]));
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_NEW, &DbspVal::List(vec![]), &u, &u),
        Ok(DbspVal::List(vec![]))
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_NEW, &DbspVal::Bool(true), &u, &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::ZSET_NEW,
            &DbspVal::List(vec![DbspVal::Tuple(vec![DbspVal::Int(1)])]),
            &u,
            &u
        ),
        Err(DbspFail::Invalid)
    );
    // Cover each individual `as_int` `?` failure inside `as_triple` + `val_to_batch` overflow.
    for bad_t in [
        DbspVal::Tuple(vec![u.clone(), DbspVal::Int(1), DbspVal::Int(1)]),
        DbspVal::Tuple(vec![DbspVal::Int(1), u.clone(), DbspVal::Int(1)]),
        DbspVal::Tuple(vec![DbspVal::Int(1), DbspVal::Int(1), u.clone()]),
    ] {
        assert_eq!(
            eval_dbsp_value(dbsp_op::ZSET_NEW, &DbspVal::List(vec![bad_t]), &u, &u),
            Err(DbspFail::Invalid)
        );
    }
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::ZSET_NEW,
            &zlist(&[(1, 1, i64::MAX), (1, 1, 1)]),
            &u,
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_INSERT, &c1, &triple(2, 20, 0), &u),
        Ok(c1.clone())
    );
    let c2 = eval_dbsp_value(dbsp_op::ZSET_INSERT, &c1, &triple(2, 20, 1), &u).expect("ins");
    assert_eq!(c2, zlist(&[(3, 30, 3)]));
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::ZSET_INSERT,
            &zlist(&[(1, 1, i64::MAX)]),
            &triple(1, 1, 1),
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_INSERT, &u, &triple(1, 1, 1), &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_INSERT, &c1, &u, &u),
        Err(DbspFail::Invalid)
    );

    let sum = eval_dbsp_value(dbsp_op::ZSET_ADD, &c1, &c2, &u).expect("add");
    assert_eq!(sum, zlist(&[(2, 20, -1), (3, 30, 6)]));
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::ZSET_ADD,
            &zlist(&[(1, 1, i64::MAX)]),
            &zlist(&[(1, 1, 1)]),
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_ADD, &u, &c1, &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_ADD, &c1, &u, &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_NEGATE, &c2, &u, &u),
        Ok(zlist(&[(3, 30, -3)]))
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_NEGATE, &zlist(&[(1, 1, i64::MIN)]), &u, &u),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_NEGATE, &u, &u, &u),
        Err(DbspFail::Invalid)
    );

    for tag in [
        FILTER_ALWAYS_TRUE,
        FILTER_VAL_GT,
        FILTER_VAL_LT,
        FILTER_KEY_GE,
        FILTER_KEY_LT,
        FILTER_VAL_MOD_ZERO,
        FILTER_POS_WEIGHT,
    ] {
        assert!(
            eval_dbsp_value(
                dbsp_op::ZSET_FILTER,
                &c1,
                &DbspVal::Int(i64::from(tag)),
                &DbspVal::Int(5),
            )
            .is_ok()
        );
    }
    for (a, b, c) in [
        (&c1, &DbspVal::Int(-1), &DbspVal::Int(1)),
        (&c1, &u, &DbspVal::Int(1)),
        (&u, &DbspVal::Int(0), &DbspVal::Int(1)),
        (&c1, &DbspVal::Int(0), &u),
        (&c1, &DbspVal::Int(99), &DbspVal::Int(1)),
    ] {
        assert_eq!(
            eval_dbsp_value(dbsp_op::ZSET_FILTER, a, b, c),
            Err(DbspFail::Invalid)
        );
    }

    for tag in [
        MAP_IDENTITY,
        MAP_ADD_VAL,
        MAP_MUL_VAL,
        MAP_ADD_KEY,
        MAP_MUL_KEY,
        MAP_KEY_MOD,
    ] {
        assert!(
            eval_dbsp_value(
                dbsp_op::ZSET_MAP,
                &c1,
                &DbspVal::Int(i64::from(tag)),
                &DbspVal::Int(2),
            )
            .is_ok()
        );
    }
    for (a, b, c) in [
        (&c1, &DbspVal::Int(-1), &DbspVal::Int(1)),
        (&c1, &u, &DbspVal::Int(1)),
        (&u, &DbspVal::Int(0), &DbspVal::Int(1)),
        (&c1, &DbspVal::Int(0), &u),
    ] {
        assert_eq!(
            eval_dbsp_value(dbsp_op::ZSET_MAP, a, b, c),
            Err(DbspFail::Invalid)
        );
    }
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::ZSET_MAP,
            &zlist(&[(1, i64::MAX, 1)]),
            &DbspVal::Int(i64::from(MAP_ADD_VAL)),
            &DbspVal::Int(1),
        ),
        Err(DbspFail::Overflow)
    );

    let joined = eval_dbsp_value(
        dbsp_op::ZSET_JOIN,
        &zlist(&[(1, 10, 2)]),
        &zlist(&[(1, 20, 3)]),
        &u,
    )
    .expect("join");
    assert_eq!(
        joined,
        DbspVal::List(vec![DbspVal::Tuple(vec![
            DbspVal::Int(1),
            DbspVal::Tuple(vec![DbspVal::Int(10), DbspVal::Int(20)]),
            DbspVal::Int(6),
        ])])
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_JOIN, &u, &c1, &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_JOIN, &c1, &u, &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::ZSET_JOIN,
            &zlist(&[(1, 1, i64::MAX)]),
            &zlist(&[(1, 1, 2)]),
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_DISTINCT, &c1, &u, &u),
        Ok(zlist(&[(3, 30, 1)]))
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_DISTINCT, &u, &u, &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_COUNT, &c1, &u, &u),
        Ok(DbspVal::Int(2))
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::ZSET_COUNT,
            &zlist(&[(1, 1, i64::MAX), (2, 2, 1)]),
            &u,
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::ZSET_COUNT, &u, &u, &u),
        Err(DbspFail::Invalid)
    );
}

#[test]
fn dbsp_word_streams_and_windows() {
    let u = DbspVal::Unit;
    let waves = DbspVal::List(vec![
        zlist(&[(1, 10, 1)]),
        zlist(&[]),
        zlist(&[(1, 10, -1)]),
    ]);

    assert!(eval_dbsp_value(dbsp_op::STREAM_DELAY, &waves, &DbspVal::Int(1), &u).is_ok());
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_DELAY, &waves, &DbspVal::Int(0), &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_DELAY, &waves, &DbspVal::Int(-1), &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_DELAY, &u, &DbspVal::Int(1), &u),
        Err(DbspFail::Invalid)
    );
    assert!(eval_dbsp_value(dbsp_op::STREAM_INTEGRATE, &waves, &u, &u).is_ok());
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_INTEGRATE,
            &DbspVal::List(vec![zlist(&[(1, 1, i64::MAX)]), zlist(&[(1, 1, 1)])]),
            &u,
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_INTEGRATE, &u, &u, &u),
        Err(DbspFail::Invalid)
    );
    assert!(eval_dbsp_value(dbsp_op::STREAM_DIFFERENTIATE, &waves, &u, &u).is_ok());
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_DIFFERENTIATE,
            &DbspVal::List(vec![zlist(&[(1, 1, i64::MIN)]), zlist(&[(1, 1, 1)])]),
            &u,
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_DIFFERENTIATE, &u, &u, &u),
        Err(DbspFail::Invalid)
    );
    assert!(eval_dbsp_value(dbsp_op::STREAM_DISTINCT, &waves, &u, &u).is_ok());
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_DISTINCT,
            &DbspVal::List(vec![zlist(&[(1, 1, i64::MAX)]), zlist(&[(1, 1, 1)])]),
            &u,
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_DISTINCT, &u, &u, &u),
        Err(DbspFail::Invalid)
    );

    let events = DbspVal::List(vec![
        DbspVal::Tuple(vec![DbspVal::Int(0), DbspVal::Int(1), DbspVal::Int(10)]),
        DbspVal::Tuple(vec![
            DbspVal::Int(12),
            DbspVal::Int(2),
            DbspVal::Int(20),
            DbspVal::Int(2),
        ]),
    ]);
    let w_out = eval_dbsp_value(
        dbsp_op::STREAM_WINDOW,
        &events,
        &DbspVal::Int(10),
        &DbspVal::Int(0),
    )
    .expect("tumbling");
    assert!(matches!(w_out, DbspVal::List(ref xs) if xs.len() == 2));
    assert!(
        eval_dbsp_value(
            dbsp_op::STREAM_SLIDING_WINDOW,
            &events,
            &DbspVal::Int(10),
            &DbspVal::Int(5),
        )
        .is_ok()
    );
    let bad_ev = DbspVal::List(vec![DbspVal::Tuple(vec![DbspVal::Int(1), DbspVal::Int(2)])]);
    let late_ev = DbspVal::List(vec![
        DbspVal::Tuple(vec![DbspVal::Int(20), DbspVal::Int(1), DbspVal::Int(1)]),
        DbspVal::Tuple(vec![DbspVal::Int(0), DbspVal::Int(1), DbspVal::Int(1)]),
    ]);
    let (i0, i5, i10) = (DbspVal::Int(0), DbspVal::Int(5), DbspVal::Int(10));
    for op in [dbsp_op::STREAM_WINDOW, dbsp_op::STREAM_SLIDING_WINDOW] {
        for (a, b, c) in [
            (&bad_ev, &i10, &i5),
            (&late_ev, &i10, &i5),
            (&events, &i0, &i5),
            (&events, &u, &i5),
            (&events, &i10, &u),
            (&u, &i10, &i5),
        ] {
            assert_eq!(eval_dbsp_value(op, a, b, c), Err(DbspFail::Invalid));
        }
    }
    let i1 = DbspVal::Int(1);
    for ev in [
        u.clone(),
        DbspVal::Tuple(vec![u.clone(), i1.clone(), i1.clone()]),
        DbspVal::Tuple(vec![i1.clone(), u.clone(), i1.clone()]),
        DbspVal::Tuple(vec![i1.clone(), i1.clone(), u.clone()]),
        DbspVal::Tuple(vec![u.clone(), i1.clone(), i1.clone(), i1.clone()]),
        DbspVal::Tuple(vec![i1.clone(), u.clone(), i1.clone(), i1.clone()]),
        DbspVal::Tuple(vec![i1.clone(), i1.clone(), u.clone(), i1.clone()]),
        DbspVal::Tuple(vec![i1.clone(), i1.clone(), i1.clone(), u.clone()]),
    ] {
        assert_eq!(
            eval_dbsp_value(dbsp_op::STREAM_WINDOW, &DbspVal::List(vec![ev]), &i10, &i0),
            Err(DbspFail::Invalid)
        );
    }

    let wa = DbspVal::List(vec![zlist(&[(1, 10, 1)]), zlist(&[])]);
    let wb = DbspVal::List(vec![zlist(&[]), zlist(&[(1, 20, 2)])]);
    assert!(eval_dbsp_value(dbsp_op::STREAM_JOIN, &wa, &wb, &u).is_ok());
    let empty_waves = DbspVal::List(vec![]);
    let bad_w = DbspVal::List(vec![u.clone()]);
    let one_empty = DbspVal::List(vec![zlist(&[])]);
    for (a, b) in [
        (&u, &wb),
        (&wa, &empty_waves),
        (&bad_w, &one_empty),
        (&one_empty, &bad_w),
    ] {
        assert_eq!(
            eval_dbsp_value(dbsp_op::STREAM_JOIN, a, b, &u),
            Err(DbspFail::Invalid)
        );
    }
    let ovf_2 = DbspVal::List(vec![zlist(&[(1, 1, i64::MAX)]), zlist(&[(1, 1, 1)])]);
    let emp_2 = DbspVal::List(vec![zlist(&[]), zlist(&[])]);
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_JOIN, &ovf_2, &emp_2, &u),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_JOIN, &emp_2, &ovf_2, &u),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_JOIN,
            &DbspVal::List(vec![zlist(&[(1, 1, i64::MAX)])]),
            &DbspVal::List(vec![zlist(&[(1, 2, 2)])]),
            &u
        ),
        Err(DbspFail::Overflow)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_DELAY, &waves, &u, &u),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::STREAM_INTEGRATE, &bad_w, &u, &u),
        Err(DbspFail::Invalid)
    );
    assert!(zed_rt::ZDelay::<i64, i64>::new(zed_rt::MAX_DELAY_DEPTH).is_ok());
    assert_eq!(
        zed_rt::ZDelay::<i64, i64>::new(zed_rt::MAX_DELAY_DEPTH + 1),
        Err(DbspError::InvalidDelayDepth {
            depth: zed_rt::MAX_DELAY_DEPTH + 1,
        })
    );
    assert_eq!(
        zed_rt::ZDelay::<i64, i64>::new(usize::MAX / 2),
        Err(DbspError::InvalidDelayDepth {
            depth: usize::MAX / 2,
        })
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_DELAY,
            &waves,
            &DbspVal::Int((zed_rt::MAX_DELAY_DEPTH as i64) + 1),
            &u,
        ),
        Err(DbspFail::Invalid)
    );
    assert!(
        eval_dbsp_value(
            dbsp_op::STREAM_DELAY,
            &waves,
            &DbspVal::Int(zed_rt::MAX_DELAY_DEPTH as i64),
            &u,
        )
        .is_ok()
    );
}
