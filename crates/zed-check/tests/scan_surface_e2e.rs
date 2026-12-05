//! End-to-end surface Zed typechecking, associative combiner synthesis,
//! multi-accumulator tupling, coupled matrix lifting, `ScanFSM`, monotonic
//! `OrderRelation` propagation, and `zed-check -> zed-zir` lowering tests
//! (`R3-02b2/scan-comb`).

use std::error::Error;

use zed_check::{
    ChunkByGrouping, OrderDir, SeqOrderFact, SortPruningDecision, check_module_source,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, ExprId, Stmt};
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, ScanDirection, ScanExecutionStrategy, ScanIdentity,
    ScanMonoidOp, ScanScalarCarrier, ScanSemiring, lower_scan_plan_to_zir, validate_module,
    validate_scan_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn check(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (parsed, resolved, typed, interner)
}

fn stmt_rhs(
    parsed: &zed_syntax::ParseOutput,
    interner: &Interner,
    fn_name: &str,
    bind_name: &str,
) -> Result<ExprId, Box<dyn Error>> {
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(did)
            && interner.resolve(*name) == Some(fn_name)
            && let Some(Expr::Block { stmts, .. }) = parsed.arena.expr(*body)
        {
            for &sid in stmts {
                if let Some(Stmt::Bind { targets, value, .. }) = parsed.arena.stmt(sid)
                    && let Some(zed_syntax::ast::BindTarget::Name(sym)) = targets.first()
                    && interner.resolve(*sym) == Some(bind_name)
                {
                    return Ok(*value);
                }
            }
        }
    }
    Err(format!("missing binding `{bind_name}` in `{fn_name}`").into())
}

fn verify_lowers_cleanly(
    typed: &zed_check::TypedUnit,
    id: ExprId,
    interner: &mut Interner,
) -> TestRes {
    let plan = typed
        .zir_scan_plan(id)
        .ok_or("expected recorded ZIR ScanPlan")?;
    assert!(plan.verify_digest());
    validate_scan_plan(plan)?;
    let lowered = lower_scan_plan_to_zir(plan, interner)?;
    validate_module(&lowered.module)?;
    assert!(lowered.verify_digest(interner));
    Ok(())
}

#[test]
fn direct_monoids_all_spellings_and_float_canonical_tree() -> TestRes {
    let src = "\
        scans(xs: [int], bs: [bool], ss: [Utf8String], fs: [f64], f32s: [f32]) = {\n\
            local s_add = xs.scan(0, (a, x) -> a + x);\n\
            local s_op1 = xs.scan((+));\n\
            local s_op2 = xs.scanLeft(1, (*));\n\
            local s_inc = xs.scanInclusive(0, (a, x) -> a - x);\n\
            local s_exc = xs.scanExclusive(0, (a, x) -> x + a);\n\
            local s_min = xs.scan(0, min);\n\
            local s_max = xs.scan(0, (a, x) -> if a > x { a } else { x });\n\
            local s_and = bs.scan(true, (a, x) -> a && x);\n\
            local s_or  = bs.scan(false, (a, x) -> a || x);\n\
            local s_xor = bs.scan(false, (a, x) -> a != x);\n\
            local s_cat = ss.scan(\"\", (a, x) -> a ++ x);\n\
            local s_f64 = fs.scan(0.0, (a, x) -> a + x);\n\
            local s_f32 = f32s.scan(1.0f32, (*), #canonicalTree);\n\
            local s_seq = xs.scan(0, (a, x) -> a + x, #sequential);\n\
            local s_par = xs.scan(0, (a, x) -> a + x, #parallel);\n\
            (s_add, s_op1, s_op2, s_inc, s_exc, s_min, s_max, s_and, s_or, s_xor, s_cat, s_f64, s_f32, s_seq, s_par)\n\
        };\n";
    let (parsed, resolved, typed, mut interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    let names = [
        "s_add", "s_op1", "s_op2", "s_inc", "s_exc", "s_min", "s_max", "s_and", "s_or", "s_xor",
        "s_cat", "s_f64", "s_f32", "s_seq", "s_par",
    ];
    for name in names {
        let id = stmt_rhs(&parsed, &interner, "scans", name)?;
        verify_lowers_cleanly(&typed, id, &mut interner)?;
    }

    let p_exc = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "scans", "s_exc")?)
        .ok_or("s_exc plan")?;
    assert_eq!(p_exc.plan.direction, ScanDirection::Exclusive);
    assert_eq!(p_exc.plan.strategy, ScanExecutionStrategy::BlellochParallel);

    let p_f64 = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "scans", "s_f64")?)
        .ok_or("s_f64 plan")?;
    assert_eq!(
        p_f64.plan.strategy,
        ScanExecutionStrategy::CanonicalTreeScan
    );
    assert_eq!(p_f64.plan.identity, ScanIdentity::FloatNegZero);
    assert!(!p_f64.plan.proof.associative);

    let p_seq = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "scans", "s_seq")?)
        .ok_or("s_seq plan")?;
    assert_eq!(
        p_seq.plan.strategy,
        ScanExecutionStrategy::SequentialLeftToRight
    );
    assert!(p_seq.explicit_strategy);

    let p_cat = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "scans", "s_cat")?)
        .ok_or("s_cat plan")?;
    assert_eq!(
        p_cat.plan.combiner,
        AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::Concat,
            carrier: ScanScalarCarrier::Str,
        })
    );
    assert!(!p_cat.plan.proof.commutative);

    let p_xor = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "scans", "s_xor")?)
        .ok_or("s_xor plan")?;
    assert_eq!(
        p_xor.plan.combiner,
        AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::Xor,
            carrier: ScanScalarCarrier::Bool,
        })
    );
    Ok(())
}

#[test]
fn semiring_affine_synthesis_covers_all_five_semirings() -> TestRes {
    let src = "\
        affines(xs: [int], bs: [bool]) = {\n\
            local a_lin = xs.scan(0, (a, x) -> 2 * a + x, #parallel);\n\
            local a_sub = xs.scan(0, (a, x) -> x - a, #parallel);\n\
            local a_if  = xs.scan(0, (a, x) -> if x > 0 { 3 * a + x } else { a }, #parallel);\n\
            local a_kad = xs.scan(0, (a, x) -> max(a + x, x), #parallel);\n\
            local a_kif = xs.scan(0, (a, x) -> if a + x > 0 { a + x } else { 0 }, #parallel);\n\
            local a_min = xs.scan(0, (a, x) -> min(a + x, x), #parallel);\n\
            local a_bot = xs.scan(0, (a, x) -> max(min(a, x), 0), #parallel);\n\
            local a_or1 = bs.scan(false, (a, x) -> (a && x) || x, #parallel);\n\
            local a_or2 = bs.scan(false, (a, x) -> if x { a } else { true }, #parallel);\n\
            (a_lin, a_sub, a_if, a_kad, a_kif, a_min, a_bot, a_or1, a_or2)\n\
        };\n";
    let (parsed, resolved, typed, mut interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    let expected = [
        ("a_lin", ScanSemiring::AddMul, ScanScalarCarrier::Int),
        ("a_sub", ScanSemiring::AddMul, ScanScalarCarrier::Int),
        ("a_if", ScanSemiring::AddMul, ScanScalarCarrier::Int),
        ("a_kad", ScanSemiring::MaxAdd, ScanScalarCarrier::Int),
        ("a_kif", ScanSemiring::MaxAdd, ScanScalarCarrier::Int),
        ("a_min", ScanSemiring::MinAdd, ScanScalarCarrier::Int),
        ("a_bot", ScanSemiring::MaxMin, ScanScalarCarrier::Int),
        ("a_or1", ScanSemiring::OrAnd, ScanScalarCarrier::Bool),
        ("a_or2", ScanSemiring::OrAnd, ScanScalarCarrier::Bool),
    ];
    for (name, sr, carrier) in expected {
        let id = stmt_rhs(&parsed, &interner, "affines", name)?;
        verify_lowers_cleanly(&typed, id, &mut interner)?;
        let plan = typed.zir_scan_plan(id).ok_or("missing affine plan")?;
        assert_eq!(
            plan.strategy,
            ScanExecutionStrategy::BlellochParallel,
            "{name}"
        );
        assert_eq!(
            plan.combiner,
            AssociativeCombiner::Single(AtomicCombiner::AffineLinear {
                semiring: sr,
                carrier,
            }),
            "{name}"
        );
    }
    Ok(())
}

#[test]
fn tupling_coupled_matrix_and_scan_fsm_synthesis() -> TestRes {
    let src = "\
        multi(xs: [int], bs: [bool]) = {\n\
            local t_pair = xs.scan((0, 0), (st, x) -> (st[0] + x, st[1] + 1), #parallel);\n\
            local t_rec  = xs.scan({ sum: 0, cnt: 0 }, (st, x) -> { sum: st.sum + x, cnt: st.cnt + 1 }, #parallel);\n\
            local t_with = xs.scan({ sum: 0, cnt: 0 }, (st, x) -> st with { sum = st.sum + x }, #parallel);\n\
            local m_fib  = xs.scan((0, 1), (st, _x) -> { local a, b = st; (b, a + b) }, #parallel);\n\
            local m_dbl  = xs.scan((0, 0), (st, x) -> (st[0] + x, st[1] + st[0]), #parallel);\n\
            local m_kad2 = xs.scan({ cur: 0, best: 0 }, (st, x) -> {\n\
                local nc = max(st.cur + x, x);\n\
                { cur: nc, best: max(st.best, nc) }\n\
            }, #parallel);\n\
            local m_bool = bs.scan((false, false), (st, x) -> (st[0] || x, st[1] || (st[0] && x)), #parallel);\n\
            local init_int: int[0..=3] = 0;\n\
            local f_int  = xs.scan(init_int, (st, x) -> if x > 0 { (st + 1) mod 4 } else { st }, #parallel);\n\
            local init_st: #idle | #busy | #done = #idle;\n\
            local f_atom = xs.scan(init_st, (st, x) -> if x > 0 { #busy } else { if x < 0 { #done } else { st } }, #parallel);\n\
            (t_pair, t_rec, t_with, m_fib, m_dbl, m_kad2, m_bool, f_int, f_atom)\n\
        };\n";
    let (parsed, resolved, typed, mut interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    for name in ["t_pair", "t_rec", "t_with"] {
        let id = stmt_rhs(&parsed, &interner, "multi", name)?;
        verify_lowers_cleanly(&typed, id, &mut interner)?;
        let plan = typed.zir_scan_plan(id).ok_or("tupled plan")?;
        assert_eq!(
            plan.strategy,
            ScanExecutionStrategy::BlellochParallel,
            "{name}"
        );
        assert_eq!(plan.accumulator_arity(), 2, "{name}");
        assert!(
            matches!(plan.combiner, AssociativeCombiner::Tupled(_)),
            "{name}"
        );
    }

    for (name, sr, carrier) in [
        ("m_fib", ScanSemiring::AddMul, ScanScalarCarrier::Int),
        ("m_dbl", ScanSemiring::AddMul, ScanScalarCarrier::Int),
        ("m_kad2", ScanSemiring::MaxAdd, ScanScalarCarrier::Int),
        ("m_bool", ScanSemiring::OrAnd, ScanScalarCarrier::Bool),
    ] {
        let id = stmt_rhs(&parsed, &interner, "multi", name)?;
        verify_lowers_cleanly(&typed, id, &mut interner)?;
        let plan = typed.zir_scan_plan(id).ok_or("matrix plan")?;
        assert_eq!(
            plan.strategy,
            ScanExecutionStrategy::BlellochParallel,
            "{name}"
        );
        assert_eq!(
            plan.combiner,
            AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
                semiring: sr,
                carrier,
                dim: 2,
            }),
            "{name}"
        );
    }

    for (name, states) in [("f_int", 4u32), ("f_atom", 3u32)] {
        let id = stmt_rhs(&parsed, &interner, "multi", name)?;
        verify_lowers_cleanly(&typed, id, &mut interner)?;
        let plan = typed.zir_scan_plan(id).ok_or("fsm plan")?;
        assert_eq!(
            plan.strategy,
            ScanExecutionStrategy::BlellochParallel,
            "{name}"
        );
        assert_eq!(
            plan.combiner,
            AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { states }),
            "{name}"
        );
    }
    Ok(())
}

#[test]
fn monotonic_prefix_scans_preserve_order_and_discharge_downstream_ops() -> TestRes {
    let src = "\
        ordered(pos: [int[1..=100]], nonneg: [int[0..=100]], neg: [int[-100..=-1]], any_i: [int], bs: [bool]) = {\n\
            local p_strict = pos.scan(0, (a, x) -> a + x);\n\
            local p_sorted = p_strict.sortBy(z -> z);\n\
            local p_sliced = p_strict.sliceByKey(10..=500);\n\
            local p_chunks = p_strict.chunkBy(z -> z);\n\
            local p_stable = nonneg.scan(0, (a, x) -> a + x);\n\
            local p_desc   = neg.scan(0, (a, x) -> a + x);\n\
            local p_rev    = p_desc.sortBy(z -> z);\n\
            local p_sub    = pos.scan(0, (a, x) -> a - x);\n\
            local p_max    = any_i.scan(0, (a, x) -> max(a, x));\n\
            local p_min    = any_i.scan(0, (a, x) -> min(a, x));\n\
            local p_or     = bs.scan(false, (a, x) -> a || x);\n\
            local p_and    = bs.scan(true, (a, x) -> a && x);\n\
            local p_aff    = pos.scan(1, (a, x) -> 2 * a + x);\n\
            local p_mul    = pos.scan(1, (a, x) -> a * x);\n\
            (p_sorted, p_sliced, p_chunks, p_stable, p_rev, p_sub, p_max, p_min, p_or, p_and, p_aff, p_mul)\n\
        };\n";
    let (parsed, resolved, typed, interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    let id_strict = stmt_rhs(&parsed, &interner, "ordered", "p_strict")?;
    let p_strict = typed.scan_plan(id_strict).ok_or("p_strict")?;
    assert!(p_strict.plan.proof.monotone_non_decreasing);
    assert!(p_strict.plan.proof.strictly_increasing);
    assert!(matches!(
        &p_strict.output_order,
        SeqOrderFact::Ordered(r) if r.dir == OrderDir::Asc && r.strict
    ));
    assert_eq!(
        typed.sort_pruning_decision(stmt_rhs(&parsed, &interner, "ordered", "p_sorted")?),
        Some(SortPruningDecision::ElideNoOp)
    );
    let chunk_id = stmt_rhs(&parsed, &interner, "ordered", "p_chunks")?;
    assert!(matches!(
        typed.order_plan(chunk_id),
        Some(zed_check::SeqOrderPlan::ChunkBy(c))
            if matches!(c.grouping, ChunkByGrouping::GlobalUniqueKeys { .. })
    ));

    let p_stable = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "ordered", "p_stable")?)
        .ok_or("p_stable")?;
    assert!(p_stable.plan.proof.monotone_non_decreasing);
    assert!(!p_stable.plan.proof.strictly_increasing);

    assert_eq!(
        typed.sort_pruning_decision(stmt_rhs(&parsed, &interner, "ordered", "p_rev")?),
        Some(SortPruningDecision::ReverseOnly)
    );

    let p_sub = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "ordered", "p_sub")?)
        .ok_or("p_sub")?;
    assert!(matches!(
        &p_sub.output_order,
        SeqOrderFact::Ordered(r) if r.dir == OrderDir::Desc && r.strict
    ));

    for (name, expected_dir, expected_strict) in [
        ("p_max", OrderDir::Asc, false),
        ("p_min", OrderDir::Desc, false),
        ("p_or", OrderDir::Asc, false),
        ("p_and", OrderDir::Desc, false),
        ("p_aff", OrderDir::Asc, true),
        ("p_mul", OrderDir::Asc, false),
    ] {
        let sp = typed
            .scan_plan(stmt_rhs(&parsed, &interner, "ordered", name)?)
            .ok_or("scan plan")?;
        assert!(
            matches!(
                &sp.output_order,
                SeqOrderFact::Ordered(r) if r.dir == expected_dir && r.strict == expected_strict
            ),
            "{name}: got {:?}",
            sp.output_order
        );
    }
    Ok(())
}
