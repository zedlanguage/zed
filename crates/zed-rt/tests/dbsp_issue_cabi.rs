//! C-ABI and pure `DbspVal` surface coverage for `ZedPL/zedc#7` plan handles and
//! `ZedPL/zedc#8` simultaneous seed + edge `nested_fix` waves.

#[path = "dbsp_issue_oracle/mod.rs"]
pub mod oracle;

use oracle::zb;
use zed_rt::RtContext;
use zed_rt::abi_dbsp::{
    zed_rt_dbsp_fix_new, zed_rt_dbsp_fix_step_reach_edges, zed_rt_dbsp_handle_free,
    zed_rt_dbsp_plan_commit, zed_rt_dbsp_plan_epoch, zed_rt_dbsp_plan_new, zed_rt_dbsp_plan_output,
    zed_rt_dbsp_plan_prepare, zed_rt_dbsp_plan_rollback, zed_rt_dbsp_plan_stage,
    zed_rt_zset_insert, zed_rt_zset_len, zed_rt_zset_new, zed_rt_zset_weight_of,
};
use zed_rt::abi_dbsp_word::{DbspFail, DbspVal, dbsp_op, eval_dbsp_value};

/// Rezono plan spec: `W = (L ⋈ R) -> (7, k)`, `A = distinct(W * 0)`.
const REZONO_SPEC: [i64; 42] = [
    0, 0, 0, 0, 0, 0, 0, // n0 = in0 (L)
    0, 0, 0, 0, 0, 0, 0, // n1 = in1 (R)
    5, 0, 1, 3, 7, 0, 0, // n2 = join, key = const 7, val = key
    1, 2, 2, 0, 0, 0, 0, // n3 = map MulVal 0
    6, 3, 0, 0, 0, 0, 0, // n4 = distinct
    10, 2, 0, 0, 0, 0, 0, // out0 = witness
];

fn full_spec() -> Vec<i64> {
    let mut s = REZONO_SPEC.to_vec();
    s.extend_from_slice(&[10, 4, 0, 0, 0, 0, 0]);
    s
}

fn zlist(entries: &[(i64, i64, i64)]) -> DbspVal {
    DbspVal::List(
        entries
            .iter()
            .map(|&(k, v, w)| {
                DbspVal::Tuple(vec![DbspVal::Int(k), DbspVal::Int(v), DbspVal::Int(w)])
            })
            .collect(),
    )
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising DBSP plan and nested-fix C-ABI entrypoints"
)]
fn plan_and_fix_edges_cabi_roundtrip_and_error_paths() {
    let mut ctx = RtContext::new(64);
    let cp = &raw mut ctx;
    let null_m: *mut RtContext = std::ptr::null_mut();
    let spec = full_spec();
    // SAFETY: Null pointers are handled explicitly; live pointers belong to `ctx`/`spec`.
    unsafe {
        assert_eq!(zed_rt_dbsp_plan_new(null_m, spec.as_ptr(), spec.len()), 0);
        assert_eq!(zed_rt_dbsp_plan_new(cp, std::ptr::null(), 7), 0);
        assert_eq!(zed_rt_dbsp_plan_new(cp, spec.as_ptr(), 3), 0);
        let plan = zed_rt_dbsp_plan_new(cp, spec.as_ptr(), spec.len());
        assert_ne!(plan, 0);
        let z = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, z, 100, 0, 1), 0);
        for bad in [0u64, z] {
            assert_eq!(zed_rt_dbsp_plan_stage(cp, bad, 0, z), -1);
            assert_eq!(zed_rt_dbsp_plan_prepare(cp, bad), -1);
            assert_eq!(zed_rt_dbsp_plan_commit(cp, bad), -1);
            assert_eq!(zed_rt_dbsp_plan_rollback(cp, bad), -1);
            assert_eq!(zed_rt_dbsp_plan_output(cp, bad, 0), 0);
            assert_eq!(zed_rt_dbsp_plan_epoch(cp, bad), -1);
        }
        assert_eq!(zed_rt_dbsp_plan_stage(null_m, plan, 0, z), -1);
        assert_eq!(zed_rt_dbsp_plan_prepare(null_m, plan), -1);
        assert_eq!(zed_rt_dbsp_plan_commit(null_m, plan), -1);
        assert_eq!(zed_rt_dbsp_plan_rollback(null_m, plan), -1);
        assert_eq!(zed_rt_dbsp_plan_output(null_m, plan, 0), 0);
        assert_eq!(zed_rt_dbsp_plan_epoch(std::ptr::null(), plan), -1);
        assert_eq!(zed_rt_dbsp_plan_stage(cp, plan, 9, z), -1);
        assert_eq!(zed_rt_dbsp_plan_stage(cp, plan, 0, 0xDEAD), -1);
        assert_eq!(zed_rt_dbsp_plan_commit(cp, plan), -1);
        // Call 1: +α on both inputs (stage port 1 twice, once via the empty handle 0).
        assert_eq!(zed_rt_dbsp_plan_stage(cp, plan, 0, z), 0);
        assert_eq!(zed_rt_dbsp_plan_stage(cp, plan, 1, z), 0);
        assert_eq!(zed_rt_dbsp_plan_stage(cp, plan, 1, 0), 0);
        assert_eq!(zed_rt_dbsp_plan_prepare(cp, plan), 0);
        assert_eq!(zed_rt_dbsp_plan_stage(cp, plan, 0, z), -1);
        assert_eq!(zed_rt_dbsp_plan_prepare(cp, plan), -1);
        let staged_w = zed_rt_dbsp_plan_output(cp, plan, 0);
        assert_eq!(zed_rt_zset_weight_of(cp, staged_w, 7, 100), 1);
        assert_eq!(zed_rt_dbsp_plan_rollback(cp, plan), 0);
        assert_eq!(zed_rt_dbsp_plan_epoch(cp, plan), 0);
        assert_eq!(zed_rt_dbsp_plan_stage(cp, plan, 0, z), 0);
        assert_eq!(zed_rt_dbsp_plan_stage(cp, plan, 1, z), 0);
        assert_eq!(zed_rt_dbsp_plan_prepare(cp, plan), 0);
        assert_eq!(zed_rt_dbsp_plan_commit(cp, plan), 0);
        assert_eq!(zed_rt_dbsp_plan_epoch(cp, plan), 1);
        let ans = zed_rt_dbsp_plan_output(cp, plan, 1);
        assert_eq!(zed_rt_zset_weight_of(cp, ans, 7, 0), 1);
        assert_eq!(zed_rt_dbsp_plan_output(cp, plan, 2), 0);
        assert_eq!(zed_rt_dbsp_handle_free(cp, plan), 1);

        // Simultaneous seed + edge nested_fix through the C-ABI (issue #8 step 1, 2).
        let fix = zed_rt_dbsp_fix_new(cp, zed_rt_zset_new(cp), 16);
        let seed = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, seed, 1, 0, 1), 0);
        let edges = zed_rt_zset_new(cp);
        for (u, v) in [(1, 2), (2, 3), (3, 2)] {
            assert_eq!(zed_rt_zset_insert(cp, edges, u, v, 1), 0);
        }
        let mut iters = 0usize;
        assert_eq!(
            zed_rt_dbsp_fix_step_reach_edges(null_m, fix, 0, seed, edges, &raw mut iters),
            0
        );
        assert_eq!(
            zed_rt_dbsp_fix_step_reach_edges(cp, fix, 0, 0xBAD, edges, std::ptr::null_mut()),
            0
        );
        assert_eq!(
            zed_rt_dbsp_fix_step_reach_edges(cp, seed, 0, seed, edges, std::ptr::null_mut()),
            0
        );
        let d1 = zed_rt_dbsp_fix_step_reach_edges(cp, fix, 0, seed, edges, &raw mut iters);
        assert_eq!(zed_rt_zset_len(cp, d1), 3);
        assert!(iters >= 1);
        let cut = zed_rt_zset_new(cp);
        assert_eq!(zed_rt_zset_insert(cp, cut, 1, 2, -1), 0);
        let d2 = zed_rt_dbsp_fix_step_reach_edges(cp, fix, 1, 0, cut, std::ptr::null_mut());
        assert_eq!(zed_rt_zset_weight_of(cp, d2, 2, 0), -1);
        assert_eq!(zed_rt_zset_weight_of(cp, d2, 3, 0), -1);
        // Stale stamp fails closed.
        assert_eq!(
            zed_rt_dbsp_fix_step_reach_edges(cp, fix, 1, 0, cut, std::ptr::null_mut()),
            0
        );
    }
}

#[test]
fn surface_nested_fix_with_edge_waves_matches_issue8_table() {
    let edges = DbspVal::List(vec![
        zlist(&[(1, 2, 1), (2, 3, 1), (3, 2, 1)]),
        zlist(&[(1, 2, -1)]),
        zlist(&[(1, 2, 1)]),
        zlist(&[(1, 2, -1), (4, 3, 1)]),
    ]);
    let seeds = DbspVal::List(vec![
        zlist(&[(1, 0, 1)]),
        zlist(&[]),
        zlist(&[]),
        zlist(&[(1, 0, -1), (4, 0, 1)]),
    ]);
    let got = eval_dbsp_value(
        dbsp_op::STREAM_NESTED_FIX,
        &edges,
        &seeds,
        &DbspVal::Int(16),
    );
    let want = DbspVal::List(vec![
        zlist(&[(1, 0, 1), (2, 0, 1), (3, 0, 1)]),
        zlist(&[(2, 0, -1), (3, 0, -1)]),
        zlist(&[(2, 0, 1), (3, 0, 1)]),
        zlist(&[(1, 0, -1), (4, 0, 1)]),
    ]);
    assert_eq!(got, Ok(want));
    // More edge waves than seed waves; static-edge form still works.
    let short = DbspVal::List(vec![zlist(&[(1, 0, 1)])]);
    let got = eval_dbsp_value(
        dbsp_op::STREAM_NESTED_FIX,
        &edges,
        &short,
        &DbspVal::Int(16),
    );
    assert!(matches!(got, Ok(DbspVal::List(ref xs)) if xs.len() == 4));
    let stat = zlist(&[(1, 2, 1)]);
    let got = eval_dbsp_value(dbsp_op::STREAM_NESTED_FIX, &stat, &short, &DbspVal::Int(4));
    assert_eq!(got, Ok(DbspVal::List(vec![zlist(&[(1, 0, 1), (2, 0, 1)])])));
    // Kernel-bridge encoding (arrays as tuples) and empty waves are recognized as wave lists.
    let tuple_waves = DbspVal::Tuple(vec![
        DbspVal::Tuple(vec![DbspVal::Tuple(vec![
            DbspVal::Int(1),
            DbspVal::Int(2),
            DbspVal::Int(1),
        ])]),
        DbspVal::Tuple(vec![]),
    ]);
    let got = eval_dbsp_value(
        dbsp_op::STREAM_NESTED_FIX,
        &tuple_waves,
        &short,
        &DbspVal::Int(4),
    );
    assert_eq!(
        got,
        Ok(DbspVal::List(vec![
            zlist(&[(1, 0, 1), (2, 0, 1)]),
            zlist(&[])
        ]))
    );
    let unit_wave = DbspVal::List(vec![DbspVal::Unit]);
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_NESTED_FIX,
            &unit_wave,
            &short,
            &DbspVal::Int(4)
        ),
        Err(DbspFail::Invalid)
    );
    let bad_wave = DbspVal::List(vec![DbspVal::List(vec![DbspVal::Int(1)])]);
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_NESTED_FIX,
            &bad_wave,
            &short,
            &DbspVal::Int(4)
        ),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_NESTED_FIX,
            &DbspVal::Int(3),
            &short,
            &DbspVal::Int(4)
        ),
        Err(DbspFail::Invalid)
    );
    let _ = zb(&[]);
}

#[test]
fn surface_dbsp_plan_steps_once_per_call_with_empty_deltas() {
    let spec = DbspVal::List(vec![
        DbspVal::List(vec![DbspVal::Int(0)]),
        DbspVal::Tuple(vec![DbspVal::Int(0)]),
        DbspVal::List([5, 0, 1, 3, 7, 0, 0].map(DbspVal::Int).to_vec()),
        DbspVal::List([1, 2, 2, 0].map(DbspVal::Int).to_vec()),
        DbspVal::List([6, 3].map(DbspVal::Int).to_vec()),
        DbspVal::Int(10),
        DbspVal::Int(2),
        DbspVal::Int(0),
        DbspVal::Int(0),
        DbspVal::Int(0),
        DbspVal::Int(0),
        DbspVal::Int(0),
        DbspVal::List([10, 4].map(DbspVal::Int).to_vec()),
    ]);
    let calls = DbspVal::List(vec![
        DbspVal::List(vec![zlist(&[(100, 0, 1)]), zlist(&[(100, 0, 1)])]),
        DbspVal::List(vec![
            zlist(&[(100, 0, -1), (200, 0, 1)]),
            zlist(&[(100, 0, -1), (200, 0, 1)]),
        ]),
        DbspVal::List(vec![zlist(&[]), zlist(&[(200, 0, -1)])]),
    ]);
    let got = eval_dbsp_value(dbsp_op::DBSP_PLAN, &spec, &calls, &DbspVal::Unit);
    let want = DbspVal::List(vec![
        DbspVal::List(vec![zlist(&[(7, 100, 1)]), zlist(&[(7, 0, 1)])]),
        DbspVal::List(vec![zlist(&[(7, 100, -1), (7, 200, 1)]), zlist(&[])]),
        DbspVal::List(vec![zlist(&[(7, 200, -1)]), zlist(&[(7, 0, -1)])]),
    ]);
    assert_eq!(got, Ok(want));
    let too_long = DbspVal::List(vec![DbspVal::List(vec![DbspVal::Int(0); 8])]);
    let bool_rec = DbspVal::List(vec![DbspVal::Bool(true)]);
    let unit_rec = DbspVal::List(vec![DbspVal::Unit]);
    for bad in [too_long, bool_rec, unit_rec, DbspVal::Int(1)] {
        assert_eq!(
            eval_dbsp_value(dbsp_op::DBSP_PLAN, &bad, &calls, &DbspVal::Unit),
            Err(DbspFail::Invalid)
        );
    }
    let wrong_arity = DbspVal::List(vec![DbspVal::List(vec![zlist(&[])])]);
    assert_eq!(
        eval_dbsp_value(dbsp_op::DBSP_PLAN, &spec, &wrong_arity, &DbspVal::Unit),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(dbsp_op::DBSP_PLAN, &spec, &DbspVal::Unit, &DbspVal::Unit),
        Err(DbspFail::Invalid)
    );
}
