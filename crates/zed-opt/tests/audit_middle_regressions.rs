//! Middle-end audit regression tests for `zed-opt`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::CanonF64;
use zed_opt::placement::{
    DeviceAssignment, PlacementConfig, PlacementProfile, PlacementTargetKind, plan_placement,
    verify_placement_plan,
};
use zed_opt::symbolic::{
    AlgebraLaws, BinderAssumptions, BinderSpec, SymArena, SymCarrier, SymNode, WorkBudget,
    simplify, to_zir_region,
};
use zed_opt::{StreamEvalOutcome, StreamRow, eval_fused_push_pull_fold_zero_alloc};
use zed_span::Span;
use zed_zir::{
    CostHint, DdgEdgeRank, EdgeFact, FuncId, FusedChainStep, FusedTerminalFold, ModuleBuilder,
    NodeKind, ParamSpec, PrimOp, RegionKind, StreamEffect, StreamFoldOp, StreamMapOp, ValueDdgRank,
    VersionRank, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

/// BUG-05: `StreamMapOp::KeyMod` must return a structured failure outcome instead
/// of panicking on `modulus == 0` or `i64::MIN.rem_euclid(-1)`.
#[test]
fn bug05_stream_map_key_mod_zero_and_min_neg1_no_panic() -> TestRes {
    let rows = [StreamRow::new(i64::MIN, 7, 1)];
    let effect = StreamEffect::MayFailPure { failure_tag: 99 };
    let fold = FusedTerminalFold {
        op: StreamFoldOp::SumWeighted,
        effect: StreamEffect::Pure,
    };

    let res_zero = eval_fused_push_pull_fold_zero_alloc(
        &rows,
        &[FusedChainStep::Map {
            op: StreamMapOp::KeyMod { modulus: 0 },
            effect,
        }],
        fold,
    );
    assert_eq!(
        res_zero,
        StreamEvalOutcome::FailureAtom(99),
        "expected structured FailureAtom(99) for KeyMod(0), got {res_zero:?}"
    );

    let res_overflow = eval_fused_push_pull_fold_zero_alloc(
        &rows,
        &[FusedChainStep::Map {
            op: StreamMapOp::KeyMod { modulus: -1 },
            effect,
        }],
        fold,
    );
    assert_eq!(
        res_overflow,
        StreamEvalOutcome::FailureAtom(99),
        "expected structured FailureAtom(99) for KeyMod(-1) on i64::MIN, got {res_overflow:?}"
    );
    Ok(())
}

/// BUG-06: `placement::taint` must propagate `#secret` control-dependence from a
/// `Gamma` predicate to inner nodes inside its branch regions even when those
/// inner nodes only read outer public values directly (not via branch params).
#[test]
fn bug06_placement_secret_gamma_pred_taints_inner_branch_nodes() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let pub_int = EdgeFact::typed(ZirType::Int);
    let mut heavy_int = EdgeFact::typed(ZirType::Int);
    heavy_int.cost = CostHint::WorkSpan {
        work_lb: 1_000_000,
        work_ub: 1_000_000,
        depth_ub: 16,
        alloc_bytes_ub: 0,
        super_constant: false,
    };

    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("secret_branch_offload");
    let (_, body, params) = b.begin_function(
        f_sym,
        &[ParamSpec::new(bool_f), ParamSpec::new(pub_int.clone())],
        true,
        span,
    )?;
    let sec_pred = params[0];
    let pub_x = params[1];

    let (br_true, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, inner_a) = b.emit_prim(
        br_true,
        PrimOp::Mul,
        &[pub_x, pub_x],
        heavy_int.clone(),
        span,
    )?;
    let (_, inner_b) = b.emit_prim(br_true, PrimOp::Add, &[pub_x, pub_x], heavy_int, span)?;
    let (_, inner_out) = b.emit_prim(
        br_true,
        PrimOp::Add,
        &[inner_a, inner_b],
        pub_int.clone(),
        span,
    )?;
    b.set_region_results(br_true, &[inner_out])?;

    let (br_false, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_false, &[pub_x])?;

    let (_, gamma_outs) =
        b.emit_gamma(body, sec_pred, &[], &[br_true, br_false], &[pub_int], span)?;
    b.set_region_results(body, &[gamma_outs[0]])?;
    let mut module = b.finish();
    module.ddg_ranks = vec![
        ValueDdgRank::new(
            pub_x,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            inner_a,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            inner_b,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
    ];

    let mut cfg = PlacementConfig::new(PlacementProfile::hybrid_cpu_gpu(
        4,
        PlacementTargetKind::GpuCuda,
    ));
    cfg.secret_values.insert(sec_pred);
    let plan = plan_placement(&module, None, &cfg)?;
    verify_placement_plan(&module, &plan, &cfg)?;

    for vid in [inner_a, inner_b] {
        let dev = plan
            .placements
            .iter()
            .find(|p| p.value == vid)
            .map(|p| p.device);
        assert!(
            matches!(dev, Some(DeviceAssignment::CpuSerial)),
            "secret-control-dependent inner value {vid:?} must be pinned to CpuSerial, got {dev:?}"
        );
    }
    Ok(())
}

/// BUG-07: `rewrite_bool_and_or` must not drop a fallible RHS (`may_fail = true`)
/// when simplifying strict `Bool` `false && b` or `true || b`.
#[test]
fn bug07_symbolic_bool_and_or_preserves_fallible_rhs() -> TestRes {
    let mut arena = SymArena::new();
    let f_lit = arena.intern(SymNode::ConstBool(false));
    let b_fallible = arena.intern(SymNode::Var {
        index: 0,
        carrier: SymCarrier::Bool,
    });
    let and_expr = arena.intern(SymNode::And(f_lit, b_fallible));

    let mut assumptions = BinderAssumptions::default();
    assumptions.push(BinderSpec {
        carrier: SymCarrier::Bool,
        domain: None,
        may_fail: true,
        name_hint: None,
    });

    let res = simplify(
        &mut arena,
        and_expr,
        &assumptions,
        AlgebraLaws::StrictIeee,
        WorkBudget::DEFAULT,
    )?;
    assert_ne!(
        res.expr, f_lit,
        "strict false && fallible_bool must not drop fallible RHS"
    );
    Ok(())
}

/// BUG-08: `symbolic::zir_lower::emit_pow_node` must not rewrite `Pow(x, 3)` to
/// repeated `PrimOp::Mul` for IEEE-754 float types (`F64`/`F32`).
#[test]
fn bug08_symbolic_lower_f64_pow_does_not_expand_to_mul() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();

    let mut arena = SymArena::new();
    let x = arena.intern(SymNode::Var {
        index: 0,
        carrier: SymCarrier::F64,
    });
    let three = arena.intern(SymNode::ConstF64(CanonF64::new(3.0)));
    let pow3 = arena.intern(SymNode::Pow(x, three));

    let mut assumptions = BinderAssumptions::default();
    assumptions.push(BinderSpec {
        carrier: SymCarrier::F64,
        domain: None,
        may_fail: false,
        name_hint: None,
    });

    let f_sym = interner.intern("f64_cube");
    let module = to_zir_region(&arena, pow3, &assumptions, f_sym, span)?;
    let func = module.funcs.get(FuncId(0)).ok_or("missing func")?;
    let reg = module.regions.get(func.body).ok_or("missing body")?;
    let has_mul = reg.nodes.iter().any(|&nid| {
        matches!(
            module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::Mul))
        )
    });
    let has_pow = reg.nodes.iter().any(|&nid| {
        matches!(
            module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::Pow))
        )
    });
    assert!(
        !has_mul && has_pow,
        "F64 Pow(x, 3.0) must lower to PrimOp::Pow, not repeated PrimOp::Mul (has_mul={has_mul}, has_pow={has_pow})"
    );
    Ok(())
}
