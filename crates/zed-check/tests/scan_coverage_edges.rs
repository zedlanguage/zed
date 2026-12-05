//! Comprehensive edge-case coverage suite exercising every branch across
//! `zed-check/src/scan/{affine,ast_util,carrier,check,check_ty,matrix,order_prop,synth,tupling}.rs`
//! (`R3-02b2`).

use std::error::Error;

use zed_check::{
    CheckInputs, E_SCAN_NON_ASSOCIATIVE, OrderDir, ScanOrderInputs, ScanRefusalReason,
    ScanSynthCtx, SeqOrderFact, TypeEnv, check_module_source, derive_scan_output_order,
    finite_state_cardinality, scalar_carrier_of_type, standard_prelude_with_collections,
    synthesize_scan_combiner,
};
use zed_domains::{Bound, Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{
    ast::{Decl, Expr, ExprId, Stmt},
    parse_module,
};
use zed_types::TypeArena;
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, ScanDirection, ScanExecutionStrategy, ScanMonoidOp,
    ScanScalarCarrier, ScanSemiring,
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

#[test]
fn affine_and_ast_util_edge_orientations_and_block_locals() -> TestRes {
    let src = "\
        edges(xs: [int], rs: [rat], bs: [bool], ss: [Utf8String], bys: [Bytes], fs: [f64], nonpos: [int[-10..=0]], u_int: [int[1..=2] | int[5..=8]], u_lo: [int[..=0] | int[5..=10]], u_hi: [int[1..=2] | int[5..]]) = {\n\
            local e_neg = xs.scan(0, (a, x) -> -a + x, #parallel);\n\
            local e_negc = xs.scan(0, (a, x) -> (-2) * a + x, #parallel);\n\
            local e_rmul = xs.scan(0, (a, x) -> x + a * 2, #parallel);\n\
            local e_pow1 = xs.scan(0, (a, x) -> (a ^ 1) + x, #parallel);\n\
            local e_dbl = xs.scan(0, (a, x) -> a + a, #parallel);\n\
            local e_const = xs.scan(0, (_a, x) -> x + 1, #parallel);\n\
            local e_blk = xs.scan(0, (a, x) -> { local t = a + x; t + 1 }, #parallel);\n\
            local e_inblk = xs.scan(0, (a, x) -> x + { local k = a + 1; k });\n\
            local e_if_el = xs.scan(0, (a, x) -> if x > 0 { 1 } else { a + x }, #parallel);\n\
            local e_if_same = xs.scan(0, (a, x) -> { local v = a; if v > x { v } else { x } }, #parallel);\n\
            local e_krev = xs.scan(0, (a, x) -> max(0, x + a), #parallel);\n\
            local e_ksub = xs.scan(0, (a, x) -> max(a - x, 0), #parallel);\n\
            local e_ifmin = xs.scan(0, (a, x) -> if a < x { a } else { x }, #parallel);\n\
            local e_ifswp = xs.scan(0, (a, x) -> if x < a { a } else { x }, #parallel);\n\
            local e_ifswp2 = xs.scan(0, (a, x) -> if x > a { a } else { x }, #parallel);\n\
            local e_or_swp = bs.scan(false, (a, x) -> x || (x && a), #parallel);\n\
            local e_or_if2 = bs.scan(false, (a, x) -> if x { false } else { a }, #parallel);\n\
            local e_bool_neg = bs.scan(false, (a, _x) -> !a, #parallel);\n\
            local e_bool_bad = bs.scan(false, (a, x) -> x || (!a), #parallel);\n\
            local e_rat = rs.scan(0r, (+), #parallel);\n\
            local e_f64_op = fs.scan(0.0, (+));\n\
            local e_and_op = bs.scan(true, (&&), #parallel);\n\
            local e_or_op = bs.scan(false, (||), #parallel);\n\
            local e_str_op = ss.scan(\"\", (++), #parallel);\n\
            local e_byt_op = bys.scan(Bytes(), (++), #parallel);\n\
            local e_np = nonpos.scan(0, (a, x) -> a + x);\n\
            local e_ui = u_int.scan(0, (a, x) -> a + x);\n\
            local e_ulo = u_lo.scan(0, (a, x) -> a + x);\n\
            local e_uhi = u_hi.scan(0, (a, x) -> a + x);\n\
            local e_len1 = [1].scan(0, (a, x) -> a + x);\n\
            local e_atom_lit = xs.scan(#idle, (s, _x) -> s);\n\
            local e_atom_u = xs.scan(#idle, (s: #idle | #busy, x) -> if x > 0 { #busy } else { s });\n\
            local e_init_expr = xs.scan(1 + 2, (a: int, x) -> a + x);\n\
            (e_neg, e_negc, e_rmul, e_pow1, e_dbl, e_const, e_blk, e_inblk, e_if_el, e_if_same, e_krev, e_ksub, e_ifmin, e_ifswp, e_ifswp2, e_or_swp, e_or_if2, e_bool_neg, e_bool_bad, e_rat, e_f64_op, e_and_op, e_or_op, e_str_op, e_byt_op, e_np, e_ui, e_ulo, e_uhi, e_len1, e_atom_lit, e_atom_u, e_init_expr)\n\
        };\n";
    let (parsed, resolved, typed, interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    let p_np = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "edges", "e_np")?)
        .ok_or("e_np")?;
    assert!(matches!(
        &p_np.output_order,
        SeqOrderFact::Ordered(r) if r.dir == OrderDir::Desc && !r.strict
    ));

    let p_ui = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "edges", "e_ui")?)
        .ok_or("e_ui")?;
    assert!(matches!(
        &p_ui.output_order,
        SeqOrderFact::Ordered(r) if r.dir == OrderDir::Asc && r.strict
    ));

    let p_atom = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "edges", "e_atom_u")?)
        .ok_or("e_atom_u")?;
    assert_eq!(
        p_atom.plan.combiner,
        AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { states: 2 })
    );
    Ok(())
}

#[test]
fn tupling_and_matrix_slot_variants_and_refusals() -> TestRes {
    let src = "\
        tup_ok(xs: [int], bs: [bool], ss: [Utf8String], fs: [f64]) = {\n\
            local t_alias = xs.scan({ s: 0, c: 0 }, (st, x) -> { local cur = st.s; { s: cur + x, c: st.c + 1 } }, #parallel);\n\
            local t_ops   = xs.scan((1, 0, 0), (st, x) -> (st[0] * x, st[1] - x, max(st[2], x)), #parallel);\n\
            local t_bstr  = bs.scan((true, false), (st, x) -> (st[0] && x, st[1] || x), #parallel);\n\
            local t_cat   = ss.scan((\"\", \"\"), (st, x) -> (st[0] ++ x, st[1] ++ x), #parallel);\n\
            local t_aff   = xs.scan((0, 0), (st, x) -> (2 * st[0] + x, st[1] + 1), #parallel);\n\
            local st_i: int[0..=3] = 0;\n\
            local t_fsm   = xs.scan((st_i, 0), (st, x) -> ((st[0] + 1) mod 4, st[1] + x), #parallel);\n\
            local st_a: #idle | #busy = #idle;\n\
            local t_afsm  = xs.scan((st_a, 0), (st, x) -> (if x > 0 { #busy } else { st[0] }, st[1] + x), #parallel);\n\
            local t_rfsm  = xs.scan({ fsm: st_a, sum: 0 }, (st, x) -> { fsm: if x > 0 { #busy } else { st.fsm }, sum: st.sum + x }, #parallel);\n\
            local t_swap  = xs.scan((0, 0), (st, x) -> (x + st[0], max(x, st[1])), #parallel);\n\
            local t_maxaf = xs.scan((0, 0), (st, x) -> (max(st[0] + 1, x), st[1] + x), #parallel);\n\
            local t_wbool = xs.scan({ a: 0, b: false, s: \"\" }, (st, x) -> st with { a = st.a + x }, #parallel);\n\
            local t_f64   = fs.scan((0.0, 0), (st, x) -> (st[0] + x, st[1] + 1));\n\
            local m_min2  = xs.scan({ cur: 0, best: 0 }, (st, x) -> { local nc = min(x + st.cur, x); { cur: nc, best: min(st.best, nc) } }, #parallel);\n\
            local m_neg   = xs.scan((0, 1), (st, x) -> (-st[0] + st[1], 2 * st[1] + x), #parallel);\n\
            local m_bf2   = bs.scan((false, false), (st, x) -> (st[0] || x, (x && st[0]) || st[1]), #parallel);\n\
            local m_bswap = bs.scan((false, false), (st, x) -> (st[1], x), #parallel);\n\
            (t_alias, t_ops, t_bstr, t_cat, t_aff, t_fsm, t_afsm, t_rfsm, t_swap, t_maxaf, t_wbool, t_f64, m_min2, m_neg, m_bf2, m_bswap)\n\
        };\n";
    let (parsed, resolved, typed, interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    let p_f64 = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "tup_ok", "t_f64")?)
        .ok_or("t_f64")?;
    assert_eq!(
        p_f64.plan.strategy,
        ScanExecutionStrategy::SequentialLeftToRight
    );

    let p_min2 = typed
        .scan_plan(stmt_rhs(&parsed, &interner, "tup_ok", "m_min2")?)
        .ok_or("m_min2")?;
    assert_eq!(
        p_min2.plan.combiner,
        AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
            semiring: ScanSemiring::MinAdd,
            carrier: zed_zir::ScanScalarCarrier::Int,
            dim: 2,
        })
    );
    Ok(())
}

#[test]
fn tupling_matrix_and_scalar_refusal_edge_cases() -> TestRes {
    let cases = [
        // Unchanged float in `with`
        "f(xs: [int]) = { local y = xs.scan({ a: 0, f: 0.0 }, (st, x) -> st with { a = st.a + x }, #parallel); y };",
        // Non-exact float slot affine
        "f(fs: [f64]) = { local y = fs.scan((0.0, 0), (st, x) -> (0.5 * st[0] + x, st[1] + 1), #parallel); y };",
        // Coupled float matrix refused
        "f(fs: [f64]) = { local y = fs.scan((0.0, 1.0), (st, x) -> (st[1], st[0] + st[1] + x), #parallel); y };",
        // Coupled mixed-carrier (int, bool) refused
        "f(xs: [int]) = { local y = xs.scan((0, false), (st, x) -> (st[0] + x, st[1] || (st[0] > 0)), #parallel); y };",
        // Coupled > MAX_MATRIX_DIM (9 slots) refused
        "f(xs: [int]) = { local y = xs.scan((0,0,0,0,0,0,0,0,0), (st, x) -> (st[1]+x,st[2],st[3],st[4],st[5],st[6],st[7],st[8],st[0]), #parallel); y };",
        // Coupled mixed semiring (AddMul + MaxAdd) refused
        "f(xs: [int]) = { local y = xs.scan((0, 0), (st, x) -> (st[0] + st[1] + x, max(st[0] + x, st[1])), #parallel); y };",
        // Coupled div and pow refused
        "f(xs: [int]) = { local y = xs.scan((0, 1), (st, x) -> (st[1], (st[0] div 2) + x), #parallel); y };",
        "f(xs: [int]) = { local y = xs.scan((0, 1), (st, x) -> (st[1], (st[0] ^ 2) + x), #parallel); y };",
        // Coupled non-linear bool (st[0] && st[1]) falls back to ScanFSM (4 states!) -> test with int/opaque instead
        "f(xs: [int]) = { local y = xs.scan((0, 0), (st, _x) -> st, #parallel); y };",
        // Named opaque function step
        "add2(a: int, b: int) -> int = a + b;\nf(xs: [int]) = { local y = xs.scan(0, add2, #parallel); y };",
        // Shadowed min is NOT prelude min
        "min(a: int, b: int) -> int = a + b;\nf(xs: [int]) = { local y = xs.scan(0, (a, x) -> min(a, x), #parallel); y };",
        // Non-linear / opaque string transform
        "f(ss: [Utf8String]) = { local y = ss.scan(\"\", (a, x) -> x ++ a, #parallel); y };",
        // Non-extremum if comparing !=
        "f(xs: [int]) = { local y = xs.scan(0, (a, x) -> if a == x { a } else { x }, #parallel); y };",
        // Bool opaque non-affine op with large carrier (int comparison)
        "f(xs: [int]) = { local y = xs.scan(0, (a, x) -> if a == 0 { x } else { a + 1 }, #parallel); y };",
        // Non-tropical max(a * 2, x) -> falls through tropical recognizer
        "f(xs: [int]) = { local y = xs.scan(0, (a, x) -> max(a * 2, x), #parallel); y };",
        // Non-name callee in extremum call
        "mk() -> (int, int) -> int = (p, q) -> p + q;\nf(xs: [int]) = { local y = xs.scan(0, (a, x) -> mk()(a, x), #parallel); y };",
        // Non-linear independent tuple slot + reversed string tuple slot
        "f(xs: [int]) = { local y = xs.scan((0, 0), (st, x) -> (st[0] * st[0], st[1] + x), #parallel); y };",
        "f(ss: [Utf8String]) = { local y = ss.scan((\"\", 0), (st, x) -> (x ++ st[0], st[1] + 1), #parallel); y };",
        // Whole-tuple escape into helper function (hits is_acc_ref in collect_slot_deps)
        "use_pair(p: (int, int)) -> int = p[0] + p[1];\nf(xs: [int]) = { local y = xs.scan((0, 0), (st, x) -> (use_pair(st), st[1] + x), #parallel); y };",
        // Nested block + lambda inside expression mentioning acc
        "f(xs: [int]) = { local y = xs.scan(0, (a, x) -> { local g = (z: int) -> a + z; g(x) }, #parallel); y };",
        // Float `<`-conditional extremum is NON-associative on NaN / -0.0
        "f(fs: [f64]) = { local y = fs.scan(0.0, (a, x) -> if a < x { a } else { x }, #parallel); y };",
        // Record field punning (rf.value == None) and nested `with` path
        "f(xs: [int]) = { local y = xs.scan({ a: 0, b: 0 }, (st, x) -> { local a = st.a + x; { a:, b: st.b + 1 } }, #parallel); y };",
        "f(xs: [int]) = { local y = xs.scan({ inner: { a: 0 }, b: 0 }, (st, x) -> st with { inner.a = x }, #parallel); y };",
    ];
    for src in cases {
        let (_, resolved, typed, _) = check(src);
        assert!(resolved.errors.is_empty(), "{src}: {:?}", resolved.errors);
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_SCAN_NON_ASSOCIATIVE),
            "expected E_SCAN_NON_ASSOCIATIVE for {src}, got {:?}",
            typed.diags
        );
    }
    Ok(())
}

#[test]
fn direct_carrier_refusal_summary_and_synth_edges() {
    for reason in [
        ScanRefusalReason::FloatNonAssociative,
        ScanRefusalReason::NonLinearRecurrence,
        ScanRefusalReason::NonLinearCoupling,
        ScanRefusalReason::NonAssociativeOp,
        ScanRefusalReason::OpaqueAccTransform,
        ScanRefusalReason::ControlFlowInStep,
        ScanRefusalReason::UnliftedAtoms,
        ScanRefusalReason::UnsupportedCarrier,
        ScanRefusalReason::MissingIdentity,
    ] {
        assert!(!reason.summary().is_empty());
    }

    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let fs_dom = IntDomain::reduce(
        Interval::closed(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(10))),
        Congruence::top(),
        Some(FiniteSet::from_vec(vec![
            Int::from(1),
            Int::from(5),
            Int::from(9),
        ])),
    );
    if let Some(dom) = fs_dom {
        let ty = arena.int_domain(dom);
        assert_eq!(finite_state_cardinality(&arena, ty), Some(3));
    }
    let ten = arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(0)),
        Bound::Finite(Int::from(9)),
    ));
    let big_pair = arena.tuple([ten, ten]);
    assert_eq!(finite_state_cardinality(&arena, big_pair), None);

    let atoms_65: Vec<_> = (0..65)
        .map(|i| arena.atom(interner.intern(&format!("st_{i}"))))
        .collect();
    let big_union = arena.union(atoms_65);
    assert_eq!(finite_state_cardinality(&arena, big_union), None);
    let mixed = arena.union([arena.int_ty, arena.bool_ty]);
    assert_eq!(scalar_carrier_of_type(&arena, mixed), None);
    let closed_rec = arena.closed_record([(interner.intern("b"), arena.bool_ty)]);
    assert_eq!(finite_state_cardinality(&arena, closed_rec), Some(2));
    assert_eq!(finite_state_cardinality(&arena, arena.unit), Some(1));

    // Direct derive_scan_output_order edge cases (None bounds & a>=2, seed>=1, b>=0).
    let add_comb = AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
        op: ScanMonoidOp::Add,
        carrier: ScanScalarCarrier::Int,
    });
    assert_eq!(
        derive_scan_output_order(&add_comb, &ScanOrderInputs::default()),
        SeqOrderFact::Unknown
    );
    let mul_comb = AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
        op: ScanMonoidOp::Mul,
        carrier: ScanScalarCarrier::Int,
    });
    assert_eq!(
        derive_scan_output_order(&mul_comb, &ScanOrderInputs::default()),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        derive_scan_output_order(
            &mul_comb,
            &ScanOrderInputs {
                rhs_bounds: Some((Bound::Finite(Int::from(2)), Bound::PosInf)),
                ..ScanOrderInputs::default()
            }
        ),
        SeqOrderFact::Unknown
    );
    let aff_comb = AssociativeCombiner::Single(AtomicCombiner::AffineLinear {
        semiring: ScanSemiring::AddMul,
        carrier: ScanScalarCarrier::Int,
    });
    assert_eq!(
        derive_scan_output_order(
            &aff_comb,
            &ScanOrderInputs {
                affine_const_a: Some(Int::from(2)),
                rhs_bounds: Some((Bound::Finite(Int::from(0)), Bound::PosInf)),
                seed_bounds: None,
                ..ScanOrderInputs::default()
            }
        ),
        SeqOrderFact::Unknown
    );
    assert!(matches!(
        derive_scan_output_order(
            &aff_comb,
            &ScanOrderInputs {
                affine_const_a: Some(Int::from(2)),
                rhs_bounds: Some((Bound::Finite(Int::from(0)), Bound::PosInf)),
                seed_bounds: Some((Bound::Finite(Int::from(1)), Bound::Finite(Int::from(1)))),
                ..ScanOrderInputs::default()
            }
        ),
        SeqOrderFact::Ordered(r) if r.dir == OrderDir::Asc && r.strict
    ));

    // Direct synthesize_scan_combiner with missing step_expr.
    let parsed = parse_module(FileId(0), "f() = 0;", &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let env = TypeEnv::new(&resolved, &mut interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: None,
    };
    let plan = synthesize_scan_combiner(
        &env,
        &inputs,
        ScanSynthCtx {
            direction: ScanDirection::Inclusive,
            acc_ty: env.arena.int_ty,
            elem_ty: env.arena.int_ty,
            seed_ty: env.arena.int_ty,
            step_expr: None,
            has_atoms: false,
            output_trivial: false,
            strategy_override: None,
        },
    );
    assert_eq!(plan.refusal, Some(ScanRefusalReason::OpaqueAccTransform));
    assert_eq!(
        plan.plan.strategy,
        ScanExecutionStrategy::SequentialLeftToRight
    );
}
