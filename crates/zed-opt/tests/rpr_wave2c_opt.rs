//! Regression cases for signed path arithmetic, scheduling and symbolic proofs.

#![forbid(unsafe_code)]

use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::newton_fix::*;
use zed_opt::symbolic::*;
use zed_opt::{DagTaskGraph, DagTaskNode, coarsen_and_schedule_dag, fold_constants};
use zed_zir::{NodeId, WorkQuantum, ZirGraph, ZirNode, ZirOp, ZirRegion};

type TestResult = Result<(), Box<dyn std::error::Error>>;

#[test]
fn multi_region_fold_certificate() -> TestResult {
    let constant = |x| ZirNode {
        op: ZirOp::ConstI64(x),
        inputs: vec![],
    };
    let r = ZirRegion {
        nodes: vec![constant(5)],
        result: Some(NodeId(0)),
    };
    let mut g = ZirGraph {
        regions: vec![r.clone(), r.clone()],
    };
    for count in 0..2 {
        let (out, cert) = fold_constants(&g)?;
        let steps: Vec<_> = cert.steps.iter().map(|s| (s.before, s.after)).collect();
        assert_eq!(steps.len(), count);
        assert_eq!(out.regions.len(), 2);
        assert_eq!(out.regions[0], r);
        assert_eq!(
            out.regions[1].nodes.last().unwrap().op,
            ZirOp::ConstI64(if count == 0 { 5 } else { 7 })
        );
        assert_eq!(
            zed_verify::verify_hash_chain(&g, &out, &steps)?,
            zed_verify::Grade::Proved
        );
        g.regions[1] = ZirRegion {
            nodes: vec![
                constant(3),
                constant(4),
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
            ],
            result: Some(NodeId(2)),
        };
    }
    Ok(())
}

#[test]
fn lifted_closure_and_overflow() -> TestResult {
    use TropicalI64::{Finite, Inf, Overflow};
    let mut matrix = [Inf; 25];
    let e = 1_000_000_000_000_000_000;
    for (i, w) in [-6, -6, 7, 7].into_iter().enumerate() {
        matrix[5 * i + i + 1] = Finite(w * e);
    }
    kleene_star_matrix(&mut matrix, 5)?;
    assert_eq!(matrix[4], Finite(2 * e));
    assert_eq!(matrix[2], Overflow);
    assert_eq!(matrix[14], Overflow);
    for sign in [-1, 1] {
        let mut sys = PolySystem::new();
        let mut prev = sys
            .add_equation(PolyExpr::new().with_term(PolyTerm::constant(Finite(sign * (1 << 62)))));
        for _ in 0..66 {
            prev = sys.add_equation(
                PolyExpr::new().with_term(PolyTerm::new(Finite(0), vec![prev, prev])),
            );
        }
        assert_eq!(
            solve_newton(&sys, NewtonConfig::default()),
            Err(NewtonError::Overflow)
        );
        assert_eq!(solve_kleene_naive(&sys, 70), Err(NewtonError::Overflow));
    }
    Ok(())
}

#[test]
fn missing_vars_and_weighted_distributivity() {
    let term = PolyTerm::new(BoolSemiring(true), vec![PolyVar(1)]);
    let expr = PolyExpr::new().with_term(term.clone());
    let mut sys = PolySystem::new();
    sys.add_equation(expr.clone());
    assert_eq!(term.eval_at(&[]), BoolSemiring(false));
    assert_eq!(expr.eval_at(&[]), BoolSemiring(false));
    assert_eq!(sys.eval_var_at(7, &[]), BoolSemiring(false));
    assert_eq!(sys.eval_at(&[]), [BoolSemiring(false)]);
    use TropicalWeighted::Finite;
    for a in [Finite(u64::MAX - 1, 100), Finite(u64::MAX - 2, u64::MAX)] {
        let b = Finite(u64::MAX, 0);
        for c in [Finite(0, 1), Finite(1, 1), Finite(2, 2)] {
            assert_eq!(a.add(&b).mul(&c), a.mul(&c).add(&b.mul(&c)));
        }
    }
}

#[test]
fn communication_and_worker_bounds() -> TestResult {
    let node = |id, work| DagTaskNode {
        id,
        quantum: WorkQuantum::constant(work, work, 0),
        comm_cost_us: 0,
    };
    let mut graph = DagTaskGraph {
        tasks: vec![node(0, 200), node(1, 150), node(2, 120)],
        edges: vec![(0, 2), (1, 2)],
    };
    let before = coarsen_and_schedule_dag(&graph, 50, 2, 256)?;
    graph.tasks[1].comm_cost_us = 400;
    let after = coarsen_and_schedule_dag(&graph, 50, 2, 256)?;
    let lane =
        |s: &zed_opt::CoarsenedDagSchedule, task: usize| s.chunks[s.task_to_chunk[task]].heft_lane;
    assert_ne!(lane(&before, 1), lane(&before, 2));
    assert_eq!(lane(&after, 1), lane(&after, 2));
    assert_eq!(
        coarsen_and_schedule_dag(&graph, 50, u32::MAX, 256)?,
        coarsen_and_schedule_dag(&graph, 50, 3, 256)?
    );
    assert!(
        zed_opt::placement::PlacementProfile::multicore_cpu(u32::MAX)
            .validate()
            .is_err()
    );
    Ok(())
}

#[test]
fn exp_underflow_and_derivative_trace() -> TestResult {
    let mut arena = SymArena::new();
    let assumptions = BinderAssumptions::new();
    for carrier in [SymCarrier::F32, SymCarrier::F64] {
        let x = arena.var(0, carrier);
        let e = arena.exp(x);
        let one = arena.one_of(carrier);
        let div = arena.div(one, e);
        assert!(!domain_proves_nonzero(&arena, e, &assumptions));
        assert!(arena.may_fail_expr(div, &assumptions));
        let zero = arena.zero_of(carrier);
        let sub = arena.sub(zero, x);
        assert_eq!(
            derivative(&mut arena, sub, 0, AlgebraLaws::Reals, WorkBudget::DEFAULT)?
                .trace
                .semantic_change,
            SemanticChange::FloatRealLaws
        );
        let n = arena.var(1, SymCarrier::Int);
        let pow = arena.pow(x, n);
        assert!(matches!(
            derivative(&mut arena, pow, 0, AlgebraLaws::Reals, WorkBudget::DEFAULT),
            Err(SymRefusal::CarrierMismatch { .. })
        ));
    }
    Ok(())
}

#[test]
fn rational_rounding_and_carrier_refusals() -> TestResult {
    let mut arena = SymArena::new();
    for (carrier, p) in [(SymCarrier::F32, 24), (SymCarrier::F64, 53)] {
        let den = Int::pow2(100);
        for above in [false, true] {
            let num = den
                .add(&Int::pow2(100 - p))
                .add(&Int::from(u32::from(above)));
            let r = Rat::new(num, den.clone())?;
            let id = Poly::constant(carrier, r).to_sym_expr(&mut arena)?;
            let bit = u32::from(above);
            match carrier {
                SymCarrier::F32 => assert_eq!(
                    arena.get(id),
                    Some(&SymNode::ConstF32(CanonF32::new(f32::from_bits(
                        1f32.to_bits() + bit
                    ))))
                ),
                _ => assert_eq!(
                    arena.get(id),
                    Some(&SymNode::ConstF64(CanonF64::new(f64::from_bits(
                        1f64.to_bits() + u64::from(bit)
                    ))))
                ),
            }
        }
    }
    for carrier in [SymCarrier::Bool, SymCarrier::Int] {
        assert!(
            Poly::constant(carrier, Rat::new(Int::one(), Int::from(2))?)
                .to_sym_expr(&mut arena)
                .is_err()
        );
    }
    let b = WorkBudget(100);
    let mut base = Poly::zero(SymCarrier::Int);
    for v in 0..3 {
        base = base.poly_add(&Poly::var(SymCarrier::Int, v).poly_pow(2, b)?, b)?;
    }
    assert!(matches!(
        base.poly_pow(40, b),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_pow",
            predicted: 861,
            ..
        })
    ));
    assert!(matches!(
        base.poly_sub(&Poly::var(SymCarrier::Int, 5), WorkBudget(1)),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_sub",
            ..
        })
    ));
    Ok(())
}

#[test]
fn load_param_failure_round_trip() -> TestResult {
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, RegionId, ZirType};
    let name = zed_intern::Interner::new().intern("fallible");
    let span = zed_span::Span::synthetic();
    let mut arena = SymArena::new();
    for index in [0, 1] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(
            name,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Bool))],
            true,
            span,
        )?;
        b.set_entry(fid);
        let ty = ZirType::Union(vec![ZirType::Bool, ZirType::Atom(None)]);
        let (_, value) = b.emit_load_param(rid, index, EdgeFact::typed(ty), span)?;
        b.set_region_results(rid, &[value])?;
        let bundle = from_zir_region(&b.finish(), rid, &mut arena);
        if index == 1 {
            assert!(bundle.is_err());
            continue;
        }
        let bundle = bundle?;
        assert!(bundle.assumptions.may_fail(0));
        let module = to_zir_region(&arena, bundle.expr, &bundle.assumptions, name, span)?;
        zed_zir::validate_module(&module)?;
        assert!(
            from_zir_region(&module, RegionId(0), &mut arena)?
                .assumptions
                .may_fail(0)
        );
    }
    Ok(())
}

#[test]
fn overflow_in_a_matrix_does_not_publish_partial_closure() {
    use TropicalI64::{Finite, Inf, NegInf, Overflow};
    for mut matrix in [
        [Overflow, Finite(1), Inf, NegInf],
        [Finite(0), Overflow, Inf, Finite(0)],
    ] {
        let before = matrix;
        assert_eq!(
            kleene_star_matrix(&mut matrix, 2),
            Err(NewtonError::Overflow)
        );
        assert_eq!(matrix, before);
    }
}

#[test]
fn dag_coarsens_a_short_chain_and_rejects_invalid_edges() -> TestResult {
    let task = DagTaskNode {
        id: 0,
        quantum: WorkQuantum::constant(1, 2, 0),
        comm_cost_us: 3,
    };
    let mut graph = DagTaskGraph {
        tasks: vec![task; 3],
        edges: vec![(0, 1), (1, 2)],
    };
    let plan = coarsen_and_schedule_dag(&graph, 100, 100, 4)?;
    assert_eq!(plan.chunks.len(), 1);
    assert_eq!(plan.chunks[0].task_indices, [0, 1, 2]);
    graph.edges.push((2, 3));
    assert!(coarsen_and_schedule_dag(&graph, 100, 1, 4).is_err());
    Ok(())
}

#[test]
fn commuted_exact_constants_and_exp_real_opt_in() -> TestResult {
    let mut a = SymArena::new();
    let assumed = BinderAssumptions::new();
    let x = a.var(0, SymCarrier::Rat);
    let c = a.rat(Rat::from_int(Int::from(3)));
    let d = a.rat(Rat::from_int(Int::from(4)));
    for mult in [false, true] {
        let op = if mult { SymArena::mul } else { SymArena::add };
        let folded = a.rat(Rat::from_int(Int::from(if mult { 12 } else { 7 })));
        let want = op(&mut a, x, folded);
        for (u, v) in [(x, c), (c, x)] {
            let inner = op(&mut a, u, v);
            for (left, right) in [(inner, d), (d, inner)] {
                let root = op(&mut a, left, right);
                assert_eq!(
                    simplify(
                        &mut a,
                        root,
                        &assumed,
                        AlgebraLaws::StrictIeee,
                        WorkBudget::DEFAULT
                    )?
                    .expr,
                    want
                );
            }
        }
    }
    let x = a.var(0, SymCarrier::F64);
    let exp = a.exp(x);
    let div = a.div(exp, exp);
    let one = a.one_of(SymCarrier::F64);
    for (laws, expected) in [(AlgebraLaws::StrictIeee, div), (AlgebraLaws::Reals, one)] {
        assert_eq!(
            simplify(&mut a, div, &assumed, laws, WorkBudget::DEFAULT)?.expr,
            expected
        );
    }
    Ok(())
}

#[test]
fn bounded_nonlinear_newton_leaves_unresolved_values() -> TestResult {
    use TropicalI64::{Finite, Inf};
    let mut sys = PolySystem::with_vars(2);
    sys.push_term(PolyVar(0), PolyTerm::constant(Finite(1)))?;
    sys.push_term(PolyVar(0), PolyTerm::new(Finite(0), vec![PolyVar(1)]))?;
    sys.push_term(
        PolyVar(1),
        PolyTerm::new(Finite(0), vec![PolyVar(0), PolyVar(0)]),
    )?;
    let (values, report) = solve_newton(
        &sys,
        NewtonConfig {
            max_rounds: 1,
            ..Default::default()
        },
    )?;
    assert_eq!(values, [Finite(1), Inf]);
    assert_eq!(report.rounds, 1);
    assert!(!report.converged);
    Ok(())
}

#[test]
fn fold_plan_rederives_float_laws() -> TestResult {
    use zed_opt::fold_plan::*;
    let exact = classify_monoid(MonoidOp::Add, FoldCarrier::Int)?;
    let forged = MonoidSpec {
        carrier: FoldCarrier::F64,
        ..exact
    };
    let plan = FoldPlan::from_spec(forged, PolicyRequest::Auto, Determinism::BitIdentical)?;
    assert_eq!(plan.spec, classify_monoid(MonoidOp::Add, FoldCarrier::F64)?);
    assert_eq!(plan.policy, FoldPolicy::CanonicalTree);
    Ok(())
}
