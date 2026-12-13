//! Unit tests for the fused quantized micro-kernel executors and error bounds.

use zed_intern::SymId;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::ml_kernel::{KernelShape, QuantFormat, QuantKernelPlan, ReductionOrder};
use zed_zir::{
    ConstId, ConstVal, EdgeFact, IdSpan, ModuleBuilder, Node, NodeId, NodeKind, ParamSpec, PrimOp,
    Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::{
    QuantFuseConfig, QuantOperand, block_error_bound, plan_quant_kernels, quant_gemv_fused,
    quant_gemv_reference,
};
use crate::ml_view::{MlView, child_regions};
use crate::online_reduce_fuse::{ReduceFuseConfig, plan_reduce_fusion};
use crate::vmap_batch_lift::{BatchLiftConfig, plan_batch_lifts, plan_scan_checkpoints};

fn plan(format: QuantFormat, order: ReductionOrder) -> QuantKernelPlan {
    QuantKernelPlan {
        theta: NodeId(0),
        update: NodeId(1),
        format,
        codec: format.canonical_codec(),
        shape: KernelShape::Gemv,
        block: format.canonical_block(),
        super_block: if format == QuantFormat::Q4K { 64 } else { 0 },
        lanes: 4,
        order,
        row_parallel: true,
    }
}

fn pseudo(n: usize, seed: u64) -> Vec<f64> {
    let mut s = seed | 1;
    (0..n)
        .map(|_| {
            s = s
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            ((s >> 11) as f64 / (1u64 << 53) as f64) - 0.5
        })
        .collect()
}

fn bits(v: &[f64]) -> Vec<u64> {
    v.iter().map(|f| f.to_bits()).collect()
}

#[test]
fn fused_matches_reference_for_every_format() {
    let (rows, cols) = (5usize, 128usize);
    let x = pseudo(cols, 3);
    let scales = pseudo(rows * cols, 5);
    let supers = pseudo(rows * cols, 7);
    for format in QuantFormat::ALL {
        let p = plan(format, ReductionOrder::SequentialLeftToRight);
        let cpw = p.codec.codes_per_word as usize;
        let words: Vec<i64> = (0..rows * cols / cpw)
            .map(|i| i64::try_from(i.wrapping_mul(2_654_435_761) % 65_536).unwrap_or(0))
            .map(|w| {
                if p.codec.mask == 0 {
                    (w % 255) - 127
                } else {
                    w
                }
            })
            .collect();
        let lut = format.decode_table();
        let op = QuantOperand {
            words: &words,
            scales: &scales,
            super_scales: &supers,
            lut: if p.codec.lut { &lut } else { &[] },
            rows,
            cols,
        };
        let r = quant_gemv_reference(&p, &op, &x);
        for chunks in [1, 3, 99] {
            assert_eq!(
                bits(&r),
                bits(&quant_gemv_fused(&p, &op, &x, chunks)),
                "{format:?}"
            );
        }
        let t = plan(format, ReductionOrder::CanonicalBlockTree);
        let tree1 = quant_gemv_fused(&t, &op, &x, 1);
        assert_eq!(
            bits(&tree1),
            bits(&quant_gemv_fused(&t, &op, &x, 2)),
            "{format:?}"
        );
        for (a, b) in tree1.iter().zip(&r) {
            let tol = 1e-9 * (1.0 + b.abs());
            assert!(
                (a - b).abs() <= tol || a.is_nan() && b.is_nan(),
                "{format:?}"
            );
        }
    }
}

#[test]
fn out_of_range_lut_and_empty_rows_are_total() {
    let p = plan(QuantFormat::MxFp4, ReductionOrder::SequentialLeftToRight);
    let op = QuantOperand {
        words: &[0x77; 16],
        scales: &[1.0],
        super_scales: &[],
        lut: &[],
        rows: 1,
        cols: 32,
    };
    assert_eq!(quant_gemv_fused(&p, &op, &[1.0; 32], 1), vec![0.0]);
    let empty = QuantOperand { rows: 0, ..op };
    assert!(quant_gemv_fused(&p, &empty, &[], 4).is_empty());
    let mut per_tensor = plan(QuantFormat::I8, ReductionOrder::SequentialLeftToRight);
    per_tensor.block = 0;
    let words = [1_i64, 2, 3, 4, 5, 6, 7, 8];
    let op8 = QuantOperand {
        words: &words,
        scales: &[0.5],
        rows: 1,
        cols: 8,
        ..op
    };
    assert_eq!(
        quant_gemv_fused(&per_tensor, &op8, &[1.0; 8], 1),
        vec![18.0]
    );
    assert_eq!(
        quant_gemv_reference(&per_tensor, &op8, &[1.0; 8]),
        vec![18.0]
    );
}

#[test]
fn fptaylor_block_bounds_attach_and_compare_to_budget() {
    let cfg = QuantFuseConfig::default();
    let tight = Rat::new(Int::from(1), Int::pow2(80)).unwrap_or_default();
    let loose = Rat::one();
    for format in QuantFormat::ALL {
        let p = plan(format, ReductionOrder::SequentialLeftToRight);
        let ok = block_error_bound(&p, &cfg, &loose).expect("loose bound");
        assert!(ok.within_budget && ok.abs_error.is_positive(), "{format:?}");
        let bad = block_error_bound(&p, &cfg, &tight).expect("tight bound");
        assert!(!bad.within_budget, "{format:?}");
    }
    let mut per_tensor = plan(QuantFormat::I8, ReductionOrder::SequentialLeftToRight);
    per_tensor.block = 0;
    let b = block_error_bound(&per_tensor, &cfg, &loose);
    assert_eq!(b.map(|x| x.block_len), Some(4));
    let huge_cfg = QuantFuseConfig {
        scale_bound: Rat::from_int(Int::pow2(1200)),
        ..cfg
    };
    assert!(block_error_bound(&per_tensor, &huge_cfg, &loose).is_none());
}

#[test]
fn empty_and_invalid_modules_behave_cleanly() {
    let m = ZirModule::new();
    let rep = plan_quant_kernels(&m, &QuantFuseConfig::default());
    assert!(rep.is_ok_and(|r| r.kernels.is_empty()));
    let mut bad = ZirModule::new();
    bad.node_spans.push(Span::synthetic());
    assert!(plan_quant_kernels(&bad, &QuantFuseConfig::default()).is_err());
    assert!(plan_reduce_fusion(&bad, None, &ReduceFuseConfig::default()).is_err());
    assert!(plan_batch_lifts(&bad, &BatchLiftConfig::default()).is_err());
    assert!(plan_scan_checkpoints(&bad, &BatchLiftConfig::default(), &[]).is_err());
}

#[test]
fn ml_view_edge_queries_are_total() {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (root, params) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(EdgeFact::unknown())])
        .expect("root");
    let (_, c_bool) = b
        .emit_const(root, ConstVal::Bool(true), EdgeFact::unknown(), sp)
        .expect("bool");
    let (tbody, tparams) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(EdgeFact::unknown())],
        )
        .expect("tbody");
    b.set_region_results(tbody, &[c_bool, tparams[0]])
        .expect("tret");
    let (theta_nid, t_outs) = b
        .emit_theta(root, tbody, &[params[0]], &[EdgeFact::unknown()], sp)
        .expect("theta");
    let mut chain = params[0];
    for _ in 0..7 {
        let (_, next) = b
            .emit_prim(root, PrimOp::TupleGet(0), &[chain], EdgeFact::unknown(), sp)
            .expect("tget");
        chain = next;
    }
    let (lbody, _) = b.create_region(RegionKind::Lambda, &[]).expect("lbody");
    b.set_region_results(lbody, &[c_bool]).expect("lret");
    let (_, _) = b
        .emit_lambda(root, lbody, 0, 1, &[], EdgeFact::unknown(), sp)
        .expect("lam");
    b.set_region_results(root, &[chain]).expect("ret");
    let m = b.finish();
    let view = MlView::new(&m);
    assert_eq!(view.const_int(c_bool), None);
    assert_eq!(view.loop_of(t_outs[0]), Some(theta_nid));
    assert_eq!(view.loop_of(chain), None);
    assert!(view.loops_feeding(chain, 2).is_empty());
    assert!(view.inductions(RegionId(99)).is_empty());
    assert!(view.accumulators(RegionId(99)).is_empty());
    assert!(view.accumulators(tbody).is_empty());
    assert_eq!(view.producer(ValueId(999)), None);
    assert!(child_regions(&m, NodeKind::Return).is_empty());
    assert_eq!(
        child_regions(
            &m,
            NodeKind::Lambda {
                body: lbody,
                param_count: 0,
                result_count: 1
            }
        ),
        vec![lbody]
    );
    // Corrupt/unvalidated handles must never panic inside `MlView`.
    let mut bad = ZirModule::new();
    let span = IdSpan { start: 99, len: 2 };
    let bad_node = |kind| Node {
        region: RegionId(99),
        kind,
        inputs: span,
        outputs: span,
    };
    let n_prim = bad.nodes.push(bad_node(NodeKind::Prim(PrimOp::Add)));
    let n_const = bad.nodes.push(bad_node(NodeKind::Const(ConstId(99))));
    let n_else = bad.nodes.push(bad_node(NodeKind::ElseHandle {
        body: RegionId(99),
        arms: span,
        default_arm: None,
    }));
    let n_gamma = bad.nodes.push(bad_node(NodeKind::Gamma { branches: span }));
    let n_rmake = bad.nodes.push(bad_node(NodeKind::Prim(PrimOp::RecordMake)));
    let n_tget = bad
        .nodes
        .push(bad_node(NodeKind::Prim(PrimOp::TupleGet(0))));
    let v_of = |bad: &mut ZirModule, node| {
        bad.values.push(ValueDef {
            region: RegionId(99),
            origin: ValueOrigin::NodeOutput { node, index: 0 },
            name: None,
        })
    };
    let v_prim = v_of(&mut bad, n_prim);
    let v_const = v_of(&mut bad, n_const);
    let v_else = v_of(&mut bad, n_else);
    let v_gamma = v_of(&mut bad, n_gamma);
    let v_rmake = v_of(&mut bad, n_rmake);
    let v_tget = v_of(&mut bad, n_tget);
    let v_oob = v_of(&mut bad, NodeId(99));
    let r_bad = bad.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![v_prim],
        nodes: vec![n_prim, NodeId(99)],
        results: vec![v_prim],
    });
    let bv = MlView::new(&bad);
    assert!(bv.prim(v_prim).is_none() && bv.prim(v_oob).is_none());
    assert!(bv.const_int(v_const).is_none() && bv.const_int(v_oob).is_none());
    assert!(bv.read(v_else).is_none() && bv.read(v_oob).is_none());
    assert!(bv.loop_of(v_gamma).is_none() && bv.loop_of(v_rmake).is_none());
    assert!(bv.loop_of(v_tget).is_none() && bv.loop_of(v_oob).is_none());
    assert!(bv.region_of(ValueId(999)).is_none());
    assert!(bv.accumulators(r_bad).is_empty());
    assert_eq!(bv.theta_depth(n_prim), 0);
    assert!(!bv.inside(RegionId(99), r_bad));
    assert!(bv.free_uses(r_bad).is_empty());

    // Valid-arena edge shapes: empty ElseHandle body, swapped `1 + p` induction, short `nexts`,
    // out-of-range accumulator slot, Gamma with OOB branch, empty-input TupleGet, all-const RecordMake.
    let mut e = ZirModule::new();
    let empty_sp = IdSpan { start: 0, len: 0 };
    let r_empty = e.regions.push(Region {
        kind: RegionKind::ElseBody,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let n_eh = e.nodes.push(Node {
        region: r_empty,
        kind: NodeKind::ElseHandle {
            body: r_empty,
            arms: empty_sp,
            default_arm: None,
        },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let v_eh = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::NodeOutput {
            node: n_eh,
            index: 0,
        },
        name: None,
    });
    let c1 = e.consts.push(ConstVal::Int(Int::from(1)));
    let n_c1 = e.nodes.push(Node {
        region: r_empty,
        kind: NodeKind::Const(c1),
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let v_c1 = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::NodeOutput {
            node: n_c1,
            index: 0,
        },
        name: None,
    });
    let v_p = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::RegionParam {
            region: r_empty,
            index: 0,
        },
        name: None,
    });
    let add_in_start = u32::try_from(e.value_pool.len()).unwrap_or(0);
    e.value_pool.extend_from_slice(&[v_c1, v_p]);
    let n_add = e.nodes.push(Node {
        region: r_empty,
        kind: NodeKind::Prim(PrimOp::Add),
        inputs: IdSpan {
            start: add_in_start,
            len: 2,
        },
        outputs: empty_sp,
    });
    let v_add = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::NodeOutput {
            node: n_add,
            index: 0,
        },
        name: None,
    });
    let r_ind = e.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![v_p],
        nodes: vec![n_add],
        results: vec![v_c1, v_add],
    });
    let tg_in = u32::try_from(e.value_pool.len()).unwrap_or(0);
    e.value_pool.push(v_p);
    let n_tg9 = e.nodes.push(Node {
        region: r_empty,
        kind: NodeKind::Prim(PrimOp::TupleGet(9)),
        inputs: IdSpan {
            start: tg_in,
            len: 1,
        },
        outputs: empty_sp,
    });
    let v_tg9 = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::NodeOutput {
            node: n_tg9,
            index: 0,
        },
        name: None,
    });
    let out_tg9 = u32::try_from(e.value_pool.len()).unwrap_or(0);
    e.value_pool.push(v_tg9);
    if let Some(nd) = e.nodes.get_mut(n_tg9) {
        nd.outputs = IdSpan {
            start: out_tg9,
            len: 1,
        };
    }
    let n_tm = e.nodes.push(Node {
        region: r_empty,
        kind: NodeKind::Prim(PrimOp::TupleMake),
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let v_tm = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::NodeOutput {
            node: n_tm,
            index: 0,
        },
        name: None,
    });
    let r_short = e.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![v_p],
        nodes: vec![n_tg9],
        results: vec![v_c1],
    });
    let r_oob_slot = e.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: vec![v_p],
        nodes: vec![n_tg9],
        results: vec![v_c1, v_tm],
    });
    let g_br = u32::try_from(e.region_pool.len()).unwrap_or(0);
    e.region_pool.push(RegionId(99));
    let n_g_oob = e.nodes.push(Node {
        region: r_empty,
        kind: NodeKind::Gamma {
            branches: IdSpan {
                start: g_br,
                len: 1,
            },
        },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let v_g_oob = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::NodeOutput {
            node: n_g_oob,
            index: 0,
        },
        name: None,
    });
    let n_tg_empty = e.nodes.push(Node {
        region: r_empty,
        kind: NodeKind::Prim(PrimOp::TupleGet(0)),
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let v_tg_empty = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::NodeOutput {
            node: n_tg_empty,
            index: 0,
        },
        name: None,
    });
    let rm_in = u32::try_from(e.value_pool.len()).unwrap_or(0);
    e.value_pool.push(v_c1);
    let n_rm_const = e.nodes.push(Node {
        region: r_empty,
        kind: NodeKind::Prim(PrimOp::RecordMake),
        inputs: IdSpan {
            start: rm_in,
            len: 1,
        },
        outputs: empty_sp,
    });
    let v_rm_const = e.values.push(ValueDef {
        region: r_empty,
        origin: ValueOrigin::NodeOutput {
            node: n_rm_const,
            index: 0,
        },
        name: None,
    });
    let ev = MlView::new(&e);
    assert!(ev.read(v_eh).is_none() && ev.inductions(r_ind) == vec![v_p]);
    assert!(ev.accumulators(r_short).is_empty() && ev.accumulators(r_oob_slot).is_empty());
    assert!(ev.loop_of(v_g_oob).is_none() && ev.loop_of(v_tg_empty).is_none());
    assert!(ev.loop_of(v_rm_const).is_none() && ev.accumulators(RegionId(99_999)).is_empty());
    assert!(ev.loop_of(v_p).is_none() && ev.free_uses(RegionId(99_999)).is_empty());
    // Cover split_mul + strip_offset (both non-invariant) + code_codec BitAnd non-const.
    let mut bmul = ModuleBuilder::new();
    let ifact = EdgeFact::typed(ZirType::Int);
    let ps = [ParamSpec::new(ifact.clone()), ParamSpec::new(ifact.clone())];
    let (_, rmul, pmul) = bmul.begin_function(SymId(77), &ps, true, sp).expect("rmul");
    let (_, mv) = bmul
        .emit_prim(rmul, PrimOp::Mul, &[pmul[0], pmul[1]], ifact.clone(), sp)
        .expect("mv");
    let (_, av) = bmul
        .emit_prim(rmul, PrimOp::Add, &[pmul[0], pmul[1]], ifact.clone(), sp)
        .expect("av");
    let (_, bv) = bmul
        .emit_prim(rmul, PrimOp::BitAnd, &[pmul[0], pmul[1]], ifact, sp)
        .expect("bv");
    bmul.set_region_results(rmul, &[mv]).expect("rmr");
    let mmul = bmul.finish();
    let vmul = MlView::new(&mmul);
    assert_eq!(
        super::split_mul(&vmul, mv, |v| v == pmul[0]),
        Some((pmul[1], pmul[0]))
    );
    assert_eq!(super::split_mul(&vmul, mv, |_| false), None);
    assert_eq!(super::strip_offset(&vmul, av, rmul), av);
    assert!(super::code_codec(&vmul, bv, rmul, false).is_none());
    let bad_c = zed_zir::ml_kernel::QuantCodec {
        codes_per_word: 16,
        mask: 3,
        zero_point: 0,
        lut: true,
    };
    assert!(super::infer_format(bad_c, &[]).is_none());
}
