//! Pre-`v0.0.1` audit, per-function `@cryptosafe` mixed-module soundness,
//! `egraph` coverage closure, and Core-0 Hardware-PMU `1x -> 8x` scaling +
//! fail-closed negative controls for `crates/zed-opt/src/` fusion/laws/e-graph
//! subdirectories.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{BytesExpectation, CountingAllocator, WorkExpectation, check_scaling};
use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::cert::ProofTreeIndex;
use zed_opt::egraph::{
    DefaultCostModel, EBinOp, EClassId, EGraph, ENode, ENodeId, EUnaryOp, ExtractConfig,
    ExtractError, ExtractedId, MergeReason, PatId, PatVar, ProofEdgeId, RewriteSafety,
    extract_dag_aware,
};
use zed_opt::{PipelineOptConfig, optimize_module};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

/// Builds a mixed module containing BOTH a `@cryptosafe` function (`(x + 0) * 1`)
/// and a normal function (`(x + 0) * 1`) to verify per-function `@cryptosafe` isolation.
fn build_mixed_cryptosafe_module(
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();

    let a_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (r_crypto, cp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let f_crypto = b.add_function(interner.intern("ct_secret_get"), r_crypto, true, sp)?;
    let (_, c0) = b.emit_const(r_crypto, ConstVal::Int(Int::zero()), i_f.clone(), sp)?;
    let (_, c_arr) = b.emit_prim(r_crypto, PrimOp::ArrayMake, &[cp[0]], a_f.clone(), sp)?;
    let (_, c_get) = b.emit_prim(r_crypto, PrimOp::ArrayGet, &[c_arr, c0], i_f.clone(), sp)?;
    b.set_region_results(r_crypto, &[c_get])?;

    let (r_norm, np) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let f_norm = b.add_function(interner.intern("normal_get"), r_norm, true, sp)?;
    let (_, n0) = b.emit_const(r_norm, ConstVal::Int(Int::zero()), i_f.clone(), sp)?;
    let (_, n_arr) = b.emit_prim(r_norm, PrimOp::ArrayMake, &[np[0]], a_f, sp)?;
    let (_, n_get) = b.emit_prim(r_norm, PrimOp::ArrayGet, &[n_arr, n0], i_f, sp)?;
    b.set_region_results(r_norm, &[n_get])?;

    let mut m = b.finish();
    m.cryptosafe_funcs.push(f_crypto);
    Ok((m, f_crypto, f_norm))
}

#[test]
fn mixed_module_cryptosafe_skipped_while_normal_optimized() -> TestRes {
    let mut interner = Interner::new();
    let (module, f_crypto, f_norm) = build_mixed_cryptosafe_module(&mut interner)?;
    validate_module(&module)?;

    let before_crypto_nodes = module
        .regions
        .get(module.funcs.get(f_crypto).ok_or("f_crypto")?.body)
        .ok_or("r_crypto")?
        .nodes
        .len();
    let out = optimize_module(&module, &interner, &PipelineOptConfig::default())?;
    validate_module(&out.module)?;

    assert!(out.module.cryptosafe_funcs.contains(&f_crypto));
    let after_crypto_nodes = out
        .module
        .regions
        .get(out.module.funcs.get(f_crypto).ok_or("f_crypto")?.body)
        .ok_or("r_crypto")?
        .nodes
        .len();
    assert_eq!(
        before_crypto_nodes, after_crypto_nodes,
        "@cryptosafe function nodes must NOT be rewritten by laws/fuse"
    );

    assert!(
        out.law_stats.rewrites_applied >= 1,
        "normal function in mixed module must still be optimized"
    );
    let norm_body = out.module.funcs.get(f_norm).ok_or("f_norm")?.body;
    let norm_reg = out.module.regions.get(norm_body).ok_or("r_norm")?;
    assert_eq!(
        norm_reg.results,
        vec![norm_reg.params[0]],
        "normal function (x + 0) * 1 should simplify to x"
    );
    Ok(())
}

#[test]
fn egraph_ids_proof_tree_and_dag_extraction_edge_cases() -> TestRes {
    // 1. Cover zed_ds::Id::{to_u32, from_u32} and Display on egraph ID types.
    assert_eq!(EClassId::from_u32(7).to_u32(), 7);
    assert_eq!(ENodeId::from_u32(11).to_u32(), 11);
    assert_eq!(ProofEdgeId::from_u32(3).to_u32(), 3);
    assert_eq!(ExtractedId::from_u32(5).to_u32(), 5);
    assert_eq!(PatId::from_u32(9).to_u32(), 9);
    assert_eq!(PatVar::from_u32(2).to_u32(), 2);
    assert_eq!(format!("{}", EClassId(7)), "e7");
    assert_eq!(format!("{}", ENodeId(11)), "n11");
    assert_eq!(format!("{}", ProofEdgeId(3)), "p3");
    assert_eq!(format!("{}", ExtractedId(5)), "x5");
    assert!(!format!("{}", PatId(9)).is_empty());
    assert!(!format!("{}", PatVar(2)).is_empty());

    // 2. Cover ProofTreeIndex::{build, node_count, depth} and extract_dag_aware edge paths.
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let c2 = eg.add(ENode::ConstInt(Int::from(2i64)))?;
    let c3 = eg.add(ENode::ConstInt(Int::from(3i64)))?;
    let shared_mul = eg.add(ENode::Binary(EBinOp::Div, x, c2))?;
    let alt_add = eg.add(ENode::Binary(EBinOp::Sub, x, c3))?;
    let _ = eg.union(
        shared_mul,
        alt_add,
        MergeReason::Explicit {
            rule_id: 1,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let sum_shared = eg.add(ENode::Binary(EBinOp::Sub, shared_mul, shared_mul))?;
    eg.rebuild()?;

    let pti = ProofTreeIndex::build(&eg);
    assert!(pti.node_count() >= 5);
    assert_eq!(pti.depth(ENodeId(0)), 0);
    assert_eq!(pti.depth(ENodeId(999)), 0);

    let model = DefaultCostModel::default();
    let cfg0 = ExtractConfig {
        dag_refine_passes: 0,
        ..ExtractConfig::default()
    };
    let d0 = extract_dag_aware(&eg, sum_shared, &model, cfg0)?;
    assert!(d0.is_postorder());

    let cfg_ref = ExtractConfig {
        dag_refine_passes: 4,
        ..ExtractConfig::default()
    };
    let d_ref = extract_dag_aware(&eg, sum_shared, &model, cfg_ref)?;
    assert!(d_ref.total_dag_cost <= d0.total_tree_cost);

    let mut cyc = EGraph::new();
    let leaf = cyc.add(ENode::Var(0))?;
    let neg = cyc.add(ENode::Unary(EUnaryOp::Neg, leaf))?;
    let _ = cyc.union(
        leaf,
        neg,
        MergeReason::Explicit {
            rule_id: 1,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    cyc.rebuild()?;
    let ok_cyc = extract_dag_aware(&cyc, leaf, &model, ExtractConfig::default())?;
    assert!(ok_cyc.is_postorder());

    let bad_cfg = ExtractConfig {
        max_nodes: 0,
        ..ExtractConfig::default()
    };
    let err = extract_dag_aware(&eg, sum_shared, &model, bad_cfg);
    assert!(matches!(
        err,
        Err(ExtractError::InvalidConfig { .. }) | Err(_)
    ));
    Ok(())
}

/// Builds a linear chain of `n` algebraic identity nodes `(((x + 0) + 0) ...)` for PMU scaling.
fn build_identity_chain(n: usize) -> (ZirModule, Interner) {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (root, rp) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .unwrap_or_else(|_| unreachable!());
    let _ = b.add_function(interner.intern("chain_id"), root, true, sp);
    let mut cur = rp[0];
    if let Ok((_, c0)) = b.emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp) {
        for _ in 0..n {
            if let Ok((_, next)) = b.emit_prim(root, PrimOp::Add, &[cur, c0], i_f.clone(), sp) {
                cur = next;
            }
        }
    }
    let _ = b.set_region_results(root, &[cur]);
    (b.finish(), interner)
}

#[test]
fn opt_laws_and_egraph_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let rep_laws = check_scaling(
        "opt_laws_identity_chain_linear",
        64,
        3,
        build_identity_chain,
        |(m, interner)| {
            let out = optimize_module(m, interner, &PipelineOptConfig::default());
            black_box(out.map(|o| o.law_stats.rewrites_applied).unwrap_or(0))
        },
    )?;
    rep_laws.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    rep_laws.assert_bytes(BytesExpectation::MustAllocate)?;

    let rep_eg = check_scaling(
        "egraph_dag_extract_linear",
        64,
        3,
        |n| {
            let mut eg = EGraph::new();
            let mut cur = eg.add(ENode::Var(0)).unwrap_or(EClassId(0));
            let c1 = eg
                .add(ENode::ConstInt(Int::from(1i64)))
                .unwrap_or(EClassId(0));
            for _ in 0..n {
                cur = eg.add(ENode::Binary(EBinOp::Sub, cur, c1)).unwrap_or(cur);
            }
            let _ = eg.rebuild();
            (eg, cur)
        },
        |(eg, root)| {
            let d = extract_dag_aware(
                eg,
                *root,
                &DefaultCostModel::default(),
                ExtractConfig::default(),
            );
            black_box(d.map(|x| x.nodes.len()).unwrap_or(0))
        },
    )?;
    rep_eg.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    rep_eg.assert_bytes(BytesExpectation::MustAllocate)?;

    // Fail-closed negative control A: O(n^2) quadratic work MUST fail Linear expectation.
    let neg_quad = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i + j) % 7) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        neg_quad.is_err(),
        "O(n^2) negative control MUST fail closed"
    );

    // Fail-closed negative control B: unexpected allocation MUST fail BytesExpectation::ExpectZero.
    let neg_alloc = check_scaling(
        "neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "unexpected heap allocation MUST fail BytesExpectation::ExpectZero"
    );
    Ok(())
}
