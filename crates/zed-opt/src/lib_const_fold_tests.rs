//! Unit tests for root constant-folding pass [`super::fold_constants`].

#![forbid(unsafe_code)]

use super::*;

#[test]
fn folds_add_sub_mul_and_leaves_overflow_and_other_ops_intact() {
    let graph = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(19),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(23),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
                ZirNode {
                    op: ZirOp::SubI64,
                    inputs: vec![NodeId(2), NodeId(0)],
                },
                ZirNode {
                    op: ZirOp::MulI64,
                    inputs: vec![NodeId(3), NodeId(0)],
                },
                ZirNode {
                    op: ZirOp::ConstBool(true),
                    inputs: vec![],
                },
            ],
            result: Some(NodeId(4)),
        }],
    };
    let (opt, cert) = fold_constants(&graph).unwrap();
    assert_eq!(opt.regions[0].nodes[2].op, ZirOp::ConstI64(42));
    assert_eq!(opt.regions[0].nodes[3].op, ZirOp::ConstI64(23));
    assert_eq!(opt.regions[0].nodes[4].op, ZirOp::ConstI64(437));
    assert_eq!(cert.steps.len(), 1);
    assert_eq!(cert.initial, graph.content_address());
    assert_eq!(cert.final_addr, opt.content_address());

    let (opt2, cert2) = fold_constants(&opt).unwrap();
    assert_eq!(opt2, opt);
    assert!(cert2.steps.is_empty());

    let overflow = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(i64::MAX),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(1),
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
    let (opt_ovf, cert_ovf) = fold_constants(&overflow).unwrap();
    assert_eq!(opt_ovf.regions[0].nodes[2].op, ZirOp::AddI64);
    assert!(cert_ovf.steps.is_empty());

    assert!(matches!(
        fold_constants(&ZirGraph::default()),
        Err(OptError::InvalidZir(_))
    ));
}
