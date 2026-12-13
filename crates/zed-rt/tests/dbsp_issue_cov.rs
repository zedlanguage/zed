//! Targeted branch-coverage tests for Issues #7 and #8 DBSP runtime modules
//! (`dbsp_fix`, `dbsp_fix_reach`, `dbsp_plan`, `dbsp_plan_exec`, `dbsp_plan_spec`,
//! and `abi_dbsp_word_plan`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::abi_dbsp_ops::{FILTER_VAL_MOD_ZERO, MAP_KEY_MOD};
use zed_rt::abi_dbsp_word::{DbspFail, DbspVal, dbsp_op, eval_dbsp_value};
use zed_rt::dbsp::{
    DbspPlanBuilder, FixConfig, FixOutcome, FixTerminationWitness, JoinColumn, JoinProjection,
    MutableReach, PlanOp, WaveStamp, cross_edge_delta, decode_plan_spec, fact_map_change_delta,
    plan_spec_op, propagate_payloads,
};
use zed_rt::zset::{ZArrangement, ZBatch, ZEntry};

type TestRes = Result<(), Box<dyn Error>>;

fn zb(rows: &[(i64, i64, i64)]) -> Result<ZBatch<i64, i64>, Box<dyn Error>> {
    Ok(ZBatch::from_unsorted(
        rows.iter().map(|&(k, v, w)| ZEntry::new(k, v, w)),
    )?)
}

fn zval(rows: &[(i64, i64, i64)]) -> DbspVal {
    DbspVal::List(
        rows.iter()
            .map(|&(k, v, w)| {
                DbspVal::List(vec![DbspVal::Int(k), DbspVal::Int(v), DbspVal::Int(w)])
            })
            .collect(),
    )
}

#[test]
fn fix_termination_witness_all_variants_and_zero_digest_edges() -> TestRes {
    let zero = [0u8; 32];
    let good = [7u8; 32];

    assert_eq!(FixTerminationWitness::Unverified.step_bound(), None);
    assert!(FixTerminationWitness::Unverified.validate(4).is_err());
    assert!(FixConfig::with_witness(0, FixTerminationWitness::ExplicitFuel { fuel: 4 }).is_err());
    assert!(FixConfig::with_witness(4, FixTerminationWitness::ExplicitFuel { fuel: 0 }).is_err());

    let fl_ok = FixTerminationWitness::FiniteLattice {
        max_height: 5,
        monotone_proved: true,
        cert_digest: good,
    };
    assert_eq!(fl_ok.step_bound(), Some(5));
    assert_eq!(fl_ok.validate(3)?, 3);
    assert_eq!(fl_ok.validate(9)?, 5);
    for bad in [
        FixTerminationWitness::FiniteLattice {
            max_height: 0,
            monotone_proved: true,
            cert_digest: good,
        },
        FixTerminationWitness::FiniteLattice {
            max_height: 5,
            monotone_proved: false,
            cert_digest: good,
        },
        FixTerminationWitness::FiniteLattice {
            max_height: 5,
            monotone_proved: true,
            cert_digest: zero,
        },
    ] {
        assert_eq!(bad.step_bound(), None);
        assert!(bad.validate(4).is_err());
    }

    let wf_ok = FixTerminationWitness::WellFoundedRank {
        max_rank: 7,
        min_decrease: 2,
        monotone_proved: true,
        cert_digest: good,
    };
    assert_eq!(wf_ok.step_bound(), Some(4));
    for bad in [
        FixTerminationWitness::WellFoundedRank {
            max_rank: 0,
            min_decrease: 1,
            monotone_proved: true,
            cert_digest: good,
        },
        FixTerminationWitness::WellFoundedRank {
            max_rank: 4,
            min_decrease: 0,
            monotone_proved: true,
            cert_digest: good,
        },
        FixTerminationWitness::WellFoundedRank {
            max_rank: 4,
            min_decrease: 1,
            monotone_proved: false,
            cert_digest: good,
        },
        FixTerminationWitness::WellFoundedRank {
            max_rank: 4,
            min_decrease: 1,
            monotone_proved: true,
            cert_digest: zero,
        },
    ] {
        assert_eq!(bad.step_bound(), None);
    }

    let sc_ok = FixTerminationWitness::StrictContraction {
        initial_diameter: 9,
        min_step: 4,
        cert_digest: good,
    };
    assert_eq!(sc_ok.step_bound(), Some(3));
    for bad in [
        FixTerminationWitness::StrictContraction {
            initial_diameter: 0,
            min_step: 1,
            cert_digest: good,
        },
        FixTerminationWitness::StrictContraction {
            initial_diameter: 4,
            min_step: 0,
            cert_digest: good,
        },
        FixTerminationWitness::StrictContraction {
            initial_diameter: 4,
            min_step: 1,
            cert_digest: zero,
        },
    ] {
        assert_eq!(bad.step_bound(), None);
    }

    let out: FixOutcome<i64, i64> = FixOutcome {
        outer_stamp: WaveStamp::root(0),
        final_stamp: WaveStamp::root(0),
        iterations: 0,
        delta_out: ZBatch::empty(),
    };
    assert!(out.is_empty());
    Ok(())
}

#[test]
fn reach_empty_negative_weight_and_mutable_edges_paths() -> TestRes {
    let empty_arr: ZArrangement<i64, i64> = ZArrangement::new();
    let empty_b: ZBatch<i64, i64> = ZBatch::empty();
    let some_b = zb(&[(1, 2, 1)])?;
    assert!(propagate_payloads(&empty_arr, &some_b)?.is_empty());
    assert!(propagate_payloads(&ZArrangement::from_batch(&some_b)?, &empty_b)?.is_empty());

    let neg_trace = ZArrangement::from_batch(&zb(&[(1, 99, -2), (1, 7, 1)])?)?;
    let crossed = cross_edge_delta(&neg_trace, &zb(&[(1, 2, 1)])?)?;
    assert_eq!(crossed, zb(&[(2, 7, 1)])?);

    let cfg = FixConfig::with_witness(8, FixTerminationWitness::ExplicitFuel { fuel: 8 })?;
    let mut reach = MutableReach::<i64, i64>::new(&empty_b, cfg)?;
    let o1 = reach.step(WaveStamp::root(0), &zb(&[(1, 10, 1)])?, &empty_b)?;
    assert_eq!(o1.delta_out, zb(&[(1, 10, 1)])?);
    let o2 = reach.step(WaveStamp::root(1), &empty_b, &zb(&[(1, 2, 1)])?)?;
    assert_eq!(o2.delta_out, zb(&[(2, 10, 1)])?);
    assert_eq!(reach.distinct_snapshot(), zb(&[(1, 10, 1), (2, 10, 1)])?);
    Ok(())
}

#[test]
fn plan_builder_accessors_spec_opcodes_and_integral_rollback() -> TestRes {
    // Exercise every opcode and join column in decode_plan_spec.
    let spec: Vec<i64> = [
        [plan_spec_op::INPUT, 0, 0, 0, 0, 0, 0],
        [plan_spec_op::INPUT, 0, 0, 0, 0, 0, 0],
        [plan_spec_op::FILTER, 0, 0, 0, 0, 0, 0],
        [plan_spec_op::ADD, 0, 2, 0, 0, 0, 0],
        [plan_spec_op::NEGATE, 3, 0, 0, 0, 0, 0],
        [plan_spec_op::JOIN, 0, 1, 1, 0, 2, 0],
        [plan_spec_op::DELAY, 0, 1, 0, 0, 0, 0],
        [plan_spec_op::WINDOW, 0, 2, 0, 0, 0, 0],
        [plan_spec_op::NESTED_REACH, 0, 1, 4, 0, 0, 0],
        [plan_spec_op::OUTPUT, 4, 0, 0, 0, 0, 0],
        [plan_spec_op::OUTPUT, 5, 0, 0, 0, 0, 0],
        [plan_spec_op::OUTPUT, 6, 0, 0, 0, 0, 0],
        [plan_spec_op::OUTPUT, 7, 0, 0, 0, 0, 0],
        [plan_spec_op::OUTPUT, 8, 0, 0, 0, 0, 0],
    ]
    .into_iter()
    .flatten()
    .collect();
    let plan = decode_plan_spec(&spec)?;
    assert_eq!(plan.node_count(), 9);
    assert_eq!(plan.input_count(), 2);
    assert_eq!(plan.output_count(), 5);
    assert_eq!(plan.ops().len(), 9);
    let p0 = plan.input_port("in0").ok_or("missing in0")?;
    let o0 = plan.output_port("out0").ok_or("missing out0")?;
    let o4 = plan.output_port("out4").ok_or("missing out4")?;
    let n0 = plan.input_node(p0).ok_or("missing in0 node")?;
    let n8 = plan.output_node(o4).ok_or("missing out4 node")?;
    assert!(plan.output_node(o0).is_some());
    assert!(plan.is_arranged(n0));
    assert!(!plan.is_arranged(n8));

    // Spec error paths covering every op's node/tag/column/count error branches.
    let bad_specs: [&[i64]; 20] = [
        &[],
        &[0, 1, 2],
        &[99, 0, 0, 0, 0, 0, 0],
        &[plan_spec_op::MAP, -1, 0, 0, 0, 0, 0],
        &[plan_spec_op::MAP, 0, -1, 0, 0, 0, 0],
        &[plan_spec_op::FILTER, -1, 0, 0, 0, 0, 0],
        &[plan_spec_op::FILTER, 0, -1, 0, 0, 0, 0],
        &[plan_spec_op::ADD, -1, 0, 0, 0, 0, 0],
        &[plan_spec_op::ADD, 0, -1, 0, 0, 0, 0],
        &[plan_spec_op::JOIN, -1, 0, 0, 0, 0, 0],
        &[plan_spec_op::JOIN, 0, -1, 0, 0, 0, 0],
        &[plan_spec_op::JOIN, 0, 0, 9, 0, 0, 0],
        &[plan_spec_op::JOIN, 0, 0, 0, 0, 9, 0],
        &[plan_spec_op::DISTINCT, -1, 0, 0, 0, 0, 0],
        &[plan_spec_op::DELAY, -1, 1, 0, 0, 0, 0],
        &[plan_spec_op::DELAY, 0, -1, 0, 0, 0, 0],
        &[plan_spec_op::WINDOW, -1, 1, 0, 0, 0, 0],
        &[plan_spec_op::WINDOW, 0, -1, 0, 0, 0, 0],
        &[plan_spec_op::NESTED_REACH, -1, 0, 1, 0, 0, 0],
        &[plan_spec_op::OUTPUT, -1, 0, 0, 0, 0, 0],
    ];
    for s in bad_specs {
        assert!(decode_plan_spec(s).is_err());
    }
    assert!(decode_plan_spec(&[plan_spec_op::NESTED_REACH, 0, -1, 1, 0, 0, 0]).is_err());
    assert!(decode_plan_spec(&[plan_spec_op::NESTED_REACH, 0, 0, -1, 0, 0, 0]).is_err());
    assert!(
        decode_plan_spec(&[
            plan_spec_op::INPUT,
            0,
            0,
            0,
            0,
            0,
            0,
            plan_spec_op::DELAY,
            0,
            0,
            0,
            0,
            0,
            0,
        ])
        .is_err()
    );

    // Builder error paths.
    let mut b = DbspPlanBuilder::new();
    let n0 = b.input("x")?;
    assert!(b.input("x").is_err());
    assert!(
        b.push(PlanOp::Map {
            src: n0,
            tag: MAP_KEY_MOD,
            param: 0
        })
        .is_err()
    );
    assert!(
        b.push(PlanOp::Map {
            src: n0,
            tag: MAP_KEY_MOD + 1,
            param: 1
        })
        .is_err()
    );
    assert!(
        b.push(PlanOp::Filter {
            src: n0,
            tag: FILTER_VAL_MOD_ZERO,
            param: 0
        })
        .is_err()
    );
    assert!(
        b.push(PlanOp::Filter {
            src: n0,
            tag: FILTER_VAL_MOD_ZERO + 1,
            param: 1
        })
        .is_err()
    );
    assert!(b.push(PlanOp::Delay { src: n0, depth: 0 }).is_err());
    assert!(b.push(PlanOp::WaveWindow { src: n0, width: 0 }).is_err());
    assert!(
        b.push(PlanOp::NestedReach {
            edges: n0,
            seeds: n0,
            max_steps: 0
        })
        .is_err()
    );
    let o0 = b.output("o", n0)?;
    assert_eq!(o0.index(), 0);
    assert!(b.output("o", n0).is_err());
    assert!(DbspPlanBuilder::new().build().is_err());

    // Trigger stage_integrals overflow rollback in DbspPlanHandle::prepare_with.
    let mut b2 = DbspPlanBuilder::new();
    let x = b2.input("x")?;
    let _ = b2.output("out", x)?;
    let mut handle = b2.build()?.instantiate()?;
    handle.step(&[zb(&[(1, 1, i64::MAX)])?])?;
    assert!(handle.step(&[zb(&[(1, 1, 1)])?]).is_err());
    // Committed state must remain untouched after integral-overflow rollback.
    assert_eq!(handle.epoch(), 1);
    let _ = JoinProjection {
        key: JoinColumn::Key,
        val: JoinColumn::Const(0),
    };
    Ok(())
}

#[test]
fn abi_dbsp_word_plan_non_seq_and_wave_edges() {
    let seeds = DbspVal::List(vec![zval(&[(1, 0, 1)]), zval(&[])]);
    let edges_waves = DbspVal::List(vec![zval(&[(1, 2, 1)]), zval(&[])]);
    let ok = eval_dbsp_value(
        dbsp_op::STREAM_NESTED_FIX,
        &edges_waves,
        &seeds,
        &DbspVal::Int(4),
    );
    assert!(ok.is_ok());

    for bad_edge in [
        DbspVal::List(vec![DbspVal::Bool(true)]),
        DbspVal::List(vec![DbspVal::Int(1)]),
        DbspVal::Bool(false),
        DbspVal::List(vec![DbspVal::List(vec![DbspVal::Bool(true)])]),
    ] {
        assert_eq!(
            eval_dbsp_value(
                dbsp_op::STREAM_NESTED_FIX,
                &bad_edge,
                &seeds,
                &DbspVal::Int(4),
            ),
            Err(DbspFail::Invalid)
        );
    }
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_NESTED_FIX,
            &edges_waves,
            &seeds,
            &DbspVal::Bool(true),
        ),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_NESTED_FIX,
            &edges_waves,
            &seeds,
            &DbspVal::Int(-1),
        ),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_NESTED_FIX,
            &edges_waves,
            &seeds,
            &DbspVal::Int(0),
        ),
        Err(DbspFail::Invalid)
    );
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::STREAM_NESTED_FIX,
            &edges_waves,
            &DbspVal::Bool(false),
            &DbspVal::Int(4),
        ),
        Err(DbspFail::Invalid)
    );
    let bad_spec_row = DbspVal::List(vec![DbspVal::List(vec![DbspVal::Bool(true)])]);
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::DBSP_PLAN,
            &bad_spec_row,
            &DbspVal::List(vec![]),
            &DbspVal::Int(0),
        ),
        Err(DbspFail::Invalid)
    );
    let ok_spec = DbspVal::List(vec![
        DbspVal::List(vec![
            DbspVal::Int(plan_spec_op::INPUT),
            DbspVal::Int(0),
            DbspVal::Int(0),
            DbspVal::Int(0),
            DbspVal::Int(0),
            DbspVal::Int(0),
            DbspVal::Int(0),
        ]),
        DbspVal::List(vec![
            DbspVal::Int(plan_spec_op::OUTPUT),
            DbspVal::Int(0),
            DbspVal::Int(0),
            DbspVal::Int(0),
            DbspVal::Int(0),
            DbspVal::Int(0),
            DbspVal::Int(0),
        ]),
    ]);
    assert_eq!(
        eval_dbsp_value(
            dbsp_op::DBSP_PLAN,
            &ok_spec,
            &DbspVal::List(vec![DbspVal::Bool(true)]),
            &DbspVal::Int(0),
        ),
        Err(DbspFail::Invalid)
    );
}

#[test]
fn dbsp_fix_reach_weight_overflow_paths() -> TestRes {
    let big = zb(&[(1, 2, i64::MAX)])?;
    let one = zb(&[(1, 2, 1)])?;
    let e_big = ZArrangement::from_batch(&big)?;
    assert!(propagate_payloads(&e_big, &big).is_err());
    // Trigger ZBatch::from_unsorted(out)? overflow in propagate_payloads and fact_map_change_delta.
    let e_two = ZArrangement::from_batch(&zb(&[(1, 3, 1), (2, 3, 1)])?)?;
    let d_two = zb(&[(1, 9, i64::MAX), (2, 9, i64::MAX)])?;
    assert!(propagate_payloads(&e_two, &d_two).is_err());
    assert!(fact_map_change_delta(&ZArrangement::new(), &d_two, &e_two, &ZBatch::empty()).is_err());
    let t_two = ZArrangement::from_batch(&zb(&[(1, 9, 1), (2, 9, 1)])?)?;
    let ed_two = zb(&[(1, 3, i64::MAX), (2, 3, i64::MAX)])?;
    assert!(cross_edge_delta(&t_two, &ed_two).is_err());
    assert!(fact_map_change_delta(&e_big, &big, &e_big, &ZBatch::empty()).is_err());
    assert!(
        fact_map_change_delta(
            &e_big,
            &ZBatch::empty(),
            &ZArrangement::<i64, i64>::new(),
            &big,
        )
        .is_err()
    );
    let bad_cfg = FixConfig {
        max_steps: 4,
        witness: FixTerminationWitness::Unverified,
    };
    assert!(MutableReach::<i64, i64>::new(&big, bad_cfg).is_err());
    let cfg = FixConfig::with_witness(
        4,
        FixTerminationWitness::FiniteLattice {
            max_height: 4,
            monotone_proved: true,
            cert_digest: [7u8; 32],
        },
    )?;
    let reach = MutableReach::new(&big, cfg)?;
    assert!(reach.prepare(WaveStamp::root(0), &one, &one).is_err());
    Ok(())
}
