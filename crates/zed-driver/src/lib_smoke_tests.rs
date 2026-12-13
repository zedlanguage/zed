//! Smoke unit tests for top-level [`super`] driver entrypoints.

use zed_zir::{NodeId, ZirNode, ZirOp, ZirRegion};

use super::*;

#[test]
fn driver_checks_source_and_runs_verified_jit_pipeline() {
    let summary = check_source("x = 20 + 22;\n").unwrap();
    assert_eq!(summary.token_count, 6);
    assert!(summary.diagnostics.is_empty());

    let graph = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(20),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(22),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
            ],
            result: Some(NodeId(2)),
        }],
    };
    let run = optimize_verify_and_run_i64(&graph, OptLevel::Fast).unwrap();
    assert_eq!(run.grade, Grade::Proved);
    assert_eq!(run.result, 42);

    // Cover lex failure in `check_source`, invalid graph, and leak/error helpers.
    assert!(matches!(
        check_source("x = @;\n"),
        Err(DriverError::Syntax(_))
    ));
    let bad_graph = ZirGraph { regions: vec![] };
    assert!(optimize_verify_and_run_i64(&bad_graph, OptLevel::Fast).is_err());
    let bad_op_graph = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::MakeTuple,
                inputs: vec![],
            }],
            result: Some(NodeId(0)),
        }],
    };
    assert!(optimize_verify_and_run_i64(&bad_op_graph, OptLevel::Fast).is_err());

    let mut rt = zed_rt::RtContext::default();
    assert_eq!(check_zero_leaks(&rt), Ok(0));
    let w = rt
        .heap
        .alloc_rope_str_owned("probe-heap-leak-object")
        .unwrap();
    assert_eq!(
        check_zero_leaks(&rt),
        Err(DriverError::HeapLeak { live_objects: 1 })
    );
    rt.heap.release(w).unwrap();
    assert!(matches!(rt_err("r"), DriverError::Runtime(_)));
    assert!(matches!(io_err("i"), DriverError::Io(_)));
}
