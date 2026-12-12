//! Algorithmic and surface edge-case integration tests driving consolidated
//! `--all-features` coverage across all `crates/zed-check/src/gen*.rs` modules
//! (`R4-01a/gen-check`).

#![forbid(unsafe_code)]

use zed_check::gen_check::boundary::{
    Boundary1D, BoundaryReadReason, MultiDimBoundary, MultiDimRead, SelfRead1D,
    check_1d_boundary_collisions, check_1d_boundary_coverage, check_multi_dim_boundaries,
};
use zed_check::gen_check::boundary_expr::{
    RelativeOffset, classify_relative_offset, expr_mentions_sym, extract_const_i64,
    extract_const_range_interval, extract_index_key_start_const,
};
use zed_check::gen_check::checkpoint::{
    BindingNodeInput, BreakDagInput, BreakNodeInput, compute_break_checkpoints,
};
use zed_check::gen_check::disjoint::{
    DisjointnessProof, ExclusiveArm, PiecewiseDomain, check_piecewise_disjointness,
};
use zed_check::gen_check::disjoint_ast::{extract_piecewise_domain, find_non_key_mut_calls};
use zed_check::gen_check::presburger::ClosedFormLen;
use zed_check::gen_check::retention::{
    BoundFacetValidation, RetentionWindow, validate_bound_facet,
};
use zed_check::{
    E_GEN_PRIMED_READ, E_GEN_SELF_LOOP_FIELD, E_GEN_UNBOUNDED_LOOKBACK, check_unit,
    standard_prelude_with_collections,
};
use zed_intern::{Interner, SymId};
use zed_resolve::resolve_unit;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{CallArg, Expr, ExprId, IndexKey, StmtId, SyntaxMode};
use zed_syntax::parser::{parse_expr, parse_module, parse_module_with_mode};

fn sp(a: u32, b: u32) -> Span {
    Span::new(FileId(0), BytePos(a), BytePos(b))
}

fn rd(lo: i64, hi: i64, s: u32) -> SelfRead1D {
    SelfRead1D {
        lo,
        hi,
        span: sp(s, s + 1),
        reason: BoundaryReadReason::ExplicitRead,
    }
}

fn md_b(box_bounds: Vec<(i64, i64)>, s: u32) -> MultiDimBoundary {
    MultiDimBoundary {
        box_bounds,
        span: sp(s, s + 1),
    }
}

fn md_r(domain: Vec<(i64, i64)>, offsets: Vec<i64>, s: u32) -> MultiDimRead {
    MultiDimRead {
        domain,
        offsets,
        span: sp(s, s + 1),
    }
}

fn sym_split(
    lo_sym: Option<SymId>,
    lo_off: i64,
    hi_sym: Option<SymId>,
    hi_off: i64,
    s: u32,
    arm: Option<ExclusiveArm>,
) -> PiecewiseDomain {
    PiecewiseDomain::SymbolicSplit {
        lo_sym,
        lo_off,
        hi_sym,
        hi_off,
        span: sp(s, s + 1),
        arm,
    }
}

fn check_module(src: &str) -> zed_check::TypedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors for:\n{src}\n{:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    )
}

#[test]
fn boundary_1d_multidim_and_expr_edges() {
    assert!(check_1d_boundary_collisions(&[]).is_empty());
    let inv = [
        Boundary1D::range(5, 2, sp(0, 1)),
        Boundary1D::point(0, sp(1, 2)),
    ];
    assert!(check_1d_boundary_collisions(&inv).is_empty());
    let cols = check_1d_boundary_collisions(&[
        Boundary1D::range(-10, -2, sp(0, 1)),
        Boundary1D::range(-5, -3, sp(2, 3)),
        Boundary1D::range(-3, 0, sp(4, 5)),
    ]);
    assert_eq!(cols.len(), 2);

    let cov = check_1d_boundary_coverage(
        &[
            Boundary1D::range(-10, -8, sp(0, 1)),
            Boundary1D::range(-5, -3, sp(2, 3)),
        ],
        &[
            rd(2, 1, 0),
            rd(-12, -11, 1),
            rd(-7, -6, 2),
            rd(-5, -1, 3),
            rd(-10, -8, 4),
        ],
    );
    let wits: Vec<i64> = cov.uncovered.iter().map(|u| u.witness).collect();
    assert_eq!(wits, vec![-12, -7, -2]);

    let md = check_multi_dim_boundaries(
        &[
            md_b(vec![(-1, -1)], 0),
            md_b(vec![(-1, 3), (-1, 3), (-1, 3)], 1),
        ],
        &[
            md_r(vec![], vec![], 0),
            md_r(vec![(0, 2), (0, 2)], vec![0], 1),
            md_r(vec![(0, 2), (0, 2)], vec![0, 0], 2),
            md_r(vec![(0, 2), (0, 2), (0, 2)], vec![-1, -1, -1], 3),
        ],
    );
    assert_eq!(md.len(), 4);
    assert!(!md[0].discharged && !md[1].discharged && md[2].discharged && md[3].discharged);
    let md_sub = check_multi_dim_boundaries(
        &[md_b(vec![(-1, -1), (1, 2)], 0)],
        &[md_r(vec![(0, 2), (0, 2)], vec![-1, 0], 1)],
    );
    assert!(!md_sub[0].discharged && md_sub[0].counterexample.is_some());

    let mut interner = Interner::new();
    for (s, exp) in [
        ("(1 + 2) - (-3)", Some(6)),
        ("99999999999999999999999999", None),
        ("9223372036854775807 + 1", None),
        ("-9223372036854775807 - 10", None),
        ("-(-9223372036854775807 - 1)", None),
    ] {
        let (a, e, _) = parse_expr(FileId(0), s, &mut interner);
        assert_eq!(extract_const_i64(&a, &interner, e), exp, "src={s}");
    }
    let (a2, e2, _) = parse_expr(FileId(0), "0..=5", &mut interner);
    assert_eq!(
        extract_const_range_interval(&a2, &interner, e2),
        Some((0, 5))
    );
    let (a3, e3, _) = parse_expr(FileId(0), "0..", &mut interner);
    assert_eq!(extract_const_range_interval(&a3, &interner, e3), None);

    let offsets: &[(&str, RelativeOffset)] = &[
        ("t - 2", RelativeOffset::NegativeLookback(2)),
        ("t - 0", RelativeOffset::ZeroOffset),
        ("t - (-2)", RelativeOffset::ForwardRead(2)),
        ("t - k", RelativeOffset::UnboundedLookback),
        ("t + 2", RelativeOffset::ForwardRead(2)),
        ("2 + t", RelativeOffset::ForwardRead(2)),
        ("t + 0", RelativeOffset::ZeroOffset),
        ("t + (-3)", RelativeOffset::NegativeLookback(3)),
        ("t + k", RelativeOffset::UnboundedLookback),
        ("a + b", RelativeOffset::UnboundedLookback),
        ("foo", RelativeOffset::Unrelated),
        ("42", RelativeOffset::Constant(42)),
        ("f(t)", RelativeOffset::UnboundedLookback),
    ];
    for &(src, expected) in offsets {
        let (arena, eid, _) = parse_expr(FileId(0), src, &mut interner);
        let t_sym = interner.intern("t");
        assert_eq!(
            classify_relative_offset(&arena, &interner, eid, Some(t_sym)),
            expected
        );
    }
    let (a_no, e_no, _) = parse_expr(FileId(0), "k", &mut interner);
    assert_eq!(
        classify_relative_offset(&a_no, &interner, e_no, None),
        RelativeOffset::UnboundedLookback
    );

    let rich = r#"
f(a: int, b: int, r: { x: int }) = (
  -a, r.x, a is int, a + b, 0..=a, g(a), a.m(b), a*.bump(b),
  (a::frames with bound(2)), [a, b], { x: a },
  if a > 0 { b } else { a },
  match a { 0 where b > 0 -> b, _ -> a },
  (a else #e -> b), (r with { x = a }),
  (for j in 0..<a where j > 0 { j })
);
"#;
    let parsed = parse_module(FileId(0), rich, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let b_sym = interner.intern("b");
    let z_sym = interner.intern("zzz_missing");
    let mut found_b = false;
    for raw in 0..parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if matches!(parsed.arena.expr(eid), Some(Expr::Tuple(_))) {
            found_b |= expr_mentions_sym(&parsed.arena, eid, b_sym);
            assert!(!expr_mentions_sym(&parsed.arena, eid, z_sym));
        }
    }
    assert!(found_b);
}

#[test]
fn disjoint_ast_and_piecewise_comprehensive_edges() {
    let mut interner = Interner::new();
    let parse_k = |s: &str, int: &mut Interner| {
        let (arena, expr, errs) = parse_expr(FileId(0), s, int);
        assert!(errs.is_empty(), "{s}: {errs:?}");
        (arena, expr)
    };
    let expr_cases = [
        "5",
        "2 * i",
        "2 * i + 1",
        "i * 3 - 1",
        "1 * i",
        "(a + b) + 1",
        "f(i)",
    ];
    let mut res = Vec::new();
    for s in expr_cases {
        let (a, e) = parse_k(s, &mut interner);
        res.push(extract_piecewise_domain(
            &a,
            &interner,
            IndexKey::Expr {
                expr: e,
                span: sp(0, 1),
            },
            None,
        ));
    }
    assert!(matches!(
        res[0],
        PiecewiseDomain::Interval { lo: 5, hi: 5, .. }
    ));
    assert!(matches!(
        res[1],
        PiecewiseDomain::Residue {
            modulus: 2,
            rem: 0,
            ..
        }
    ));
    assert!(matches!(
        res[2],
        PiecewiseDomain::Residue {
            modulus: 2,
            rem: 1,
            ..
        }
    ));
    assert!(matches!(
        res[3],
        PiecewiseDomain::Residue {
            modulus: 3,
            rem: 2,
            ..
        }
    ));
    assert!(matches!(res[4], PiecewiseDomain::Arbitrary { .. }));
    assert!(matches!(res[5], PiecewiseDomain::Arbitrary { .. }));
    assert!(matches!(res[6], PiecewiseDomain::Arbitrary { .. }));

    let i_sym = interner.intern("i");
    for (s, exp_sym) in [
        ("0..=warm", true),
        ("warm - 1 ..< n + 2", true),
        ("0..", false),
        ("xs", false),
        ("f(x) ..< n", false),
        ("warm ..< f(n)", false),
        ("(a + 1) + 2 ..< n", false),
    ] {
        let (a, e) = parse_k(s, &mut interner);
        let d = extract_piecewise_domain(
            &a,
            &interner,
            IndexKey::Bound {
                name: i_sym,
                iter: e,
                span: sp(0, 1),
            },
            None,
        );
        assert_eq!(
            matches!(d, PiecewiseDomain::SymbolicSplit { .. }),
            exp_sym,
            "s={s}"
        );
    }

    let (am, em) = parse_k(
        "{ _a = grid[i].cell*.relax(); _b = mat[0][i]*.relax(); _c = (a -> a*.bump()); return c*.bump(); }",
        &mut interner,
    );
    assert!(find_non_key_mut_calls(&am, em, &[]).is_empty());
    assert_eq!(find_non_key_mut_calls(&am, em, &[i_sym]).len(), 1);

    assert_eq!(
        check_piecewise_disjointness(&[], false),
        DisjointnessProof::Disjoint
    );
    let arm0 = Some(ExclusiveArm {
        branch_id: 7,
        arm_idx: 0,
    });
    let arm1 = Some(ExclusiveArm {
        branch_id: 7,
        arm_idx: 1,
    });
    let iv = |lo: i64, hi: i64, s: u32, arm: Option<ExclusiveArm>| PiecewiseDomain::Interval {
        lo,
        hi,
        span: sp(s, s + 1),
        arm,
    };
    let rs =
        |m: i64, r: i64, lo: Option<i64>, hi: Option<i64>, s: u32, arm: Option<ExclusiveArm>| {
            PiecewiseDomain::Residue {
                modulus: m,
                rem: r,
                lo,
                hi,
                span: sp(s, s + 1),
                arm,
            }
        };

    // Interval overlap where hi <= active.hi and exclusive-arm intervals.
    assert!(matches!(
        check_piecewise_disjointness(&[iv(0, 10, 0, None), iv(2, 5, 1, None)], false),
        DisjointnessProof::Collision(_)
    ));
    assert_eq!(
        check_piecewise_disjointness(&[iv(0, 5, 0, arm0), iv(0, 5, 1, arm1)], false),
        DisjointnessProof::Disjoint
    );
    // Residue overlap (hi <= active.hi AND hi > active.hi), exclusive-arm residues, disjoint residues.
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                rs(3, 1, Some(0), Some(10), 0, None),
                rs(3, 1, Some(2), Some(5), 1, None),
                rs(3, 1, Some(4), Some(15), 2, None),
            ],
            false,
        ),
        DisjointnessProof::Collision(_)
    ));
    assert_eq!(
        check_piecewise_disjointness(
            &[
                rs(2, 0, Some(0), Some(10), 0, arm0),
                rs(2, 0, Some(0), Some(10), 1, arm1),
            ],
            false,
        ),
        DisjointnessProof::Disjoint
    );
    // Symbolic splits: cross-boundary collision, reversed b.hi < a.lo, const upper bound, same-lo overlap, exclusive arms.
    let s10 = Some(SymId(10));
    let s11 = Some(SymId(11));
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                sym_split(None, 0, s10, 0, 0, None),
                sym_split(s10, 0, s11, -1, 2, None)
            ],
            false,
        ),
        DisjointnessProof::Collision(_)
    ));
    assert_eq!(
        check_piecewise_disjointness(
            &[
                sym_split(s10, 0, s11, -1, 2, None),
                sym_split(None, 0, s10, -1, 0, None)
            ],
            false,
        ),
        DisjointnessProof::Disjoint
    );
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                sym_split(s10, 0, None, 10, 0, None),
                sym_split(s10, 1, None, 20, 2, None)
            ],
            false,
        ),
        DisjointnessProof::Collision(_)
    ));
    assert_eq!(
        check_piecewise_disjointness(
            &[
                sym_split(s10, 0, s11, -1, 0, arm0),
                sym_split(s10, 0, s11, -1, 2, arm1)
            ],
            false,
        ),
        DisjointnessProof::Disjoint
    );
    // Arbitrary vs Interval, Residue, SymbolicSplit, Arbitrary + exclusive arms + reducer.
    let req = check_piecewise_disjointness(
        &[
            iv(5, 2, 0, None),
            iv(1, 1, 1, None),
            rs(0, 0, None, None, 2, None),
            PiecewiseDomain::Arbitrary {
                span: sp(3, 4),
                arm: None,
            },
            rs(2, 0, None, None, 4, None),
        ],
        false,
    );
    assert!(matches!(req, DisjointnessProof::RequiresAssertEmpty(ref obs) if obs.len() >= 4));
    let req_sym = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Arbitrary {
                span: sp(3, 4),
                arm: None,
            },
            sym_split(Some(SymId(5)), 0, Some(SymId(6)), -1, 5, None),
        ],
        false,
    );
    assert!(matches!(
        req_sym,
        DisjointnessProof::RequiresAssertEmpty(ref obs) if obs.len() == 1
    ));
    assert_eq!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Arbitrary {
                    span: sp(0, 1),
                    arm: arm0
                },
                PiecewiseDomain::Arbitrary {
                    span: sp(1, 2),
                    arm: arm1
                },
            ],
            false,
        ),
        DisjointnessProof::Disjoint
    );
    let arm2 = arm0.map(|a| ExclusiveArm {
        branch_id: a.branch_id,
        arm_idx: 2,
    });
    let arm3 = arm0.map(|a| ExclusiveArm {
        branch_id: a.branch_id,
        arm_idx: 3,
    });
    assert_eq!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Arbitrary {
                    span: sp(0, 1),
                    arm: arm0
                },
                iv(0, 5, 2, arm1),
                rs(2, 0, None, None, 3, arm2),
                sym_split(s10, 0, s11, -1, 4, arm3),
            ],
            false,
        ),
        DisjointnessProof::Disjoint
    );
    assert_eq!(
        check_piecewise_disjointness(&[iv(0, 5, 0, None), iv(2, 6, 1, None)], true),
        DisjointnessProof::ArbitratedByReducer
    );
}

#[test]
fn checkpoint_retention_and_closed_form_edges() {
    let empty_cp = compute_break_checkpoints(&BreakDagInput::default());
    assert!(empty_cp.acyclic && empty_cp.break_levels.is_empty());

    // Two breaks reading same binding `0` at different levels + OOB dep/reach/cond indices.
    let multi = compute_break_checkpoints(&BreakDagInput {
        bindings: vec![
            BindingNodeInput {
                name: SymId(1),
                stmt: StmtId(0),
                deps: vec![0, 999],
                reads_gen_or_frames: false,
                reads_primed: false,
            },
            BindingNodeInput {
                name: SymId(2),
                stmt: StmtId(1),
                deps: vec![0],
                reads_gen_or_frames: true,
                reads_primed: false,
            },
        ],
        breaks: vec![
            BreakNodeInput {
                stmt: StmtId(2),
                span: sp(0, 1),
                direct_reach_bindings: vec![0, 999],
                direct_break_deps: vec![0, 999],
                cond_bindings: vec![0, 999],
                direct_reads_primed: false,
            },
            BreakNodeInput {
                stmt: StmtId(3),
                span: sp(1, 2),
                direct_reach_bindings: vec![0, 1],
                direct_break_deps: vec![0],
                cond_bindings: vec![],
                direct_reads_primed: false,
            },
        ],
    });
    assert_eq!(multi.break_levels, vec![1, 2]);
    assert!(multi.in_u1(0) && !multi.in_u1(1) && multi.in_checkpoint(1, 2));

    let cyc = compute_break_checkpoints(&BreakDagInput {
        bindings: vec![
            BindingNodeInput {
                name: SymId(1),
                stmt: StmtId(0),
                deps: vec![1],
                reads_gen_or_frames: false,
                reads_primed: true,
            },
            BindingNodeInput {
                name: SymId(2),
                stmt: StmtId(1),
                deps: vec![0],
                reads_gen_or_frames: false,
                reads_primed: false,
            },
        ],
        breaks: vec![
            BreakNodeInput {
                stmt: StmtId(2),
                span: sp(0, 1),
                direct_reach_bindings: vec![0],
                direct_break_deps: vec![1],
                cond_bindings: vec![],
                direct_reads_primed: true,
            },
            BreakNodeInput {
                stmt: StmtId(3),
                span: sp(1, 2),
                direct_reach_bindings: vec![1],
                direct_break_deps: vec![0],
                cond_bindings: vec![],
                direct_reads_primed: false,
            },
        ],
    });
    assert!(!cyc.acyclic && cyc.primed_in_decision_closure);

    let e0 = ExprId(0);
    assert_eq!(
        ClosedFormLen::MaxZero {
            bound: e0,
            delta: 0
        }
        .exact_const(),
        None
    );
    assert_eq!(
        ClosedFormLen::Min(vec![
            ClosedFormLen::ExactConst(5),
            ClosedFormLen::MaxZero {
                bound: e0,
                delta: 0
            },
        ])
        .exact_const(),
        None
    );
    assert_eq!(
        ClosedFormLen::AffineCeilDiv {
            start: None,
            start_const: Some(10),
            bound: e0,
            bound_const: Some(5),
            step: 2,
            inclusive_adj: 0,
            min_steps: 1,
        }
        .exact_const(),
        Some(1)
    );

    let mut interner = Interner::new();
    let ast = zed_syntax::ast::AstArena::new();
    assert!(matches!(
        validate_bound_facet(&ast, &interner, &[], sp(0, 1)),
        BoundFacetValidation::Invalid { .. }
    ));
    let lbl = interner.intern("n");
    let pun = [CallArg {
        label: Some(lbl),
        value: None,
        span: sp(0, 1),
    }];
    assert!(matches!(
        validate_bound_facet(&ast, &interner, &pun, sp(0, 1)),
        BoundFacetValidation::Invalid { .. }
    ));
    assert_eq!(RetentionWindow::InPlaceZero.frames(), 0);
    assert_eq!(
        RetentionWindow::InPlaceZero.max_frames(0),
        RetentionWindow::InPlaceZero
    );
    assert_eq!(
        RetentionWindow::Fixed(3).max_frames(1),
        RetentionWindow::Fixed(3)
    );
}

#[test]
fn surface_flow_must_assign_presburger_and_indexed_bounds_edges() {
    // Flow + must-assign + presburger + indexed-bounds edge paths.
    let ok = check_module(
        r#"
edge_loops(c: bool, n: int, grid: [int]) = {
  // 1. Unconditional break, return inside loop, local decl fn/indexed/bind, nested for updating grid,
  //    uninterned push `uninit_p' <- 1`, `local x' = x + 1` Decl::Bind inside loop.
  l1 = loop t {
    initial .x: int = 0;
    initial .arr = grid;
    while t < 3;
    helper(z: int) = z + 1;
    arr_loc[i in 0..<2] = i with arr_loc[-1] = 0;
    a_p'[i in 0..<2] = i;
    for i in 0..<2 { arr[i]*.relax() };
    x' = x + 1;
    if t == 99 { return 0; };
    if c { break; };
    break;
  };
  loop { uninit_p' <- 1; until true; };
  // 2. Presburger wrong directions, unsupported op, non-invariant bound, non-affine sub, local induction.
  l2 = loop t { initial .k: int = 10; while k < 0; k' = k - 1; };
  l3 = loop t { initial .k = 0; k' = k + 1; until k' < 10; };
  l4 = loop t { initial .k = 0; while t != 5; k' = k + 1; };
  l5 = loop t { initial .k = 0; while t < k; k' = k + 1; };
  l6 = loop t { initial .k = 0; while k < 5; k' = 1 - k; };
  loop { initial k: int = 0; while k < 6; k' = k + 2; };
  // 3. 1D IndexedDef with covered negative constant lookback + outer array read.
  id1[i in 0..<4] = id1[i - 1] + id1[-1] + (grid[n] else #outOfBounds -> 0) with id1[-1] = 0;
  // 4. Nested loop referencing outer `walk::frames[t - 1].p`.
  walk = loop t {
    initial .p = 0;
    while t < 3;
    inner = loop s {
      initial .q = 0;
      while s < 2;
      outer_p = walk::frames[t - 1].p;
      q' = q + outer_p;
    };
    p' = p + inner.q;
  };
  (l1, l2, l3, l4, l5, l6, id1, walk)
};
"#,
    );
    assert!(
        !ok.has_errors(),
        "unexpected errors in edge_loops: {:#?}",
        ok.diags
    );

    let t_id2 = check_module(
        "f(n: int) = { id2[i in 0..<n][j in 0..<2] = id2[i - 1][j] + id2[i][j - 1] with id2[-1][j in 0..<2] = 0; id2 };",
    );
    assert!(
        t_id2
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == zed_check::E_GEN_MISSING_BOUNDARY)
    );
    let t_id2_fwd = check_module(
        "f(n: int) = { id2[i in 0..<2][j in 0..<2] = id2[i + 1][j] + id2[i - 1][j] + id2[n][j]; id2 };",
    );
    assert!(
        t_id2_fwd
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == zed_check::E_GEN_FORWARD_READ)
            && t_id2_fwd
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == "E_GEN_UNVERSIONED_SELF_READ")
    );

    // Flow negative controls: bare `walk` self-read, primed read inside `if` break condition,
    // and loop unbounded data-dependent lookback `walk::frames[t - ks[t]].p`.
    let t_self = check_module(
        "f() = { walk = loop t { initial .x = 0; while t < 2; y = walk; x' = x + 1; }; walk };",
    );
    assert!(
        t_self
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_SELF_LOOP_FIELD)
    );

    let t_primed = check_module("f() = loop t { initial .x = 0; while x' < 3; x' = x + 1; };");
    assert!(
        t_primed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_PRIMED_READ)
    );

    let t_unb = check_module(
        "f(ks: [int]) = { walk = loop t { initial .p = 0; while t < 3; q = walk::frames[t - ks[t]].p; p' = p + q; }; walk };",
    );
    assert!(
        t_unb
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_UNBOUNDED_LOOKBACK)
    );
}

#[test]
fn gen_check_decl_and_widening_edges() {
    // 1. Annotated local decls inside loop bodies (`Decl::Annotated` -> `Bind`, `IndexedDef`,
    // `Push`, `Expr`), tuple binds, countdown/flipped Presburger guards, port push, mut calls,
    // and union/float/tuple/lambda `initial` widening.
    let ok = check_module(
        r#"
int.bump(d: int) -> int = this + d;
mk_cell() -> int = 0;

f(c: bool, flag: bool, v16: f16, vb: bf16, v32: f32, cell0: int, grid: [[int]], a: int, b: int, k: int, s: Utf8String) = {
  // Annotated local decls + port push + tuple bind + mut-call update + non-root mut call
  l1 = loop t {
    initial .x = 0;
    initial .cell = cell0;
    initial .u = if c { 0 } else { 1.5 };
    initial .a16 = v16;
    initial .abf = vb;
    initial .a32 = v32;
    initial .p, .q = (0, 1);
    initial .fn_v = (y: int) -> y + 1;
    while t < 3;
    @note x' = 1 + x;
    @note loc_idx[i in 0..<2] = i;
    @note out::log <- x;
    @log 1 + 2;
    out::log <- x;
    ta, tb = (1, 2);
    cell*.bump(1);
    mk_cell()*.bump(1);
    u' = u;
    a16' = a16;
    abf' = abf;
    a32' = a32;
    p' = p + ta;
    q' = q + tb;
    fn_v' = fn_v;
  };
  // Presburger countdown (`Sub`), reversed `Add`, flipped `Eq`, non-binary guard, non-var cmp
  l_down = loop { initial .n = 5; while n > 0; n' = n - 1; };
  l_eq = loop { initial .n = 0; n' = n + 1; until 10 == n; };
  l_flag = loop { initial .n = 0; while flag; n' = n + 1; };
  l_cmp = loop { initial .n = 0; while 1 < 2; n' = n + 1; };
  // Disjoint AST: symbolic Below/Through/Sub/non-name/Open + affine residues + nested index mut
  s_rng[i in a..<b] = i;
  s_rng[i in b..=b + 2] = i;
  s_sub[i in a - 1..=b] = i;
  s_non[i in (a + b) + 1..=b + 5] = i;
  s_ab[i in a + b..=b + 5] = i;
  s_open[i in a..] = i;
  res_a[k * 2] = 1;
  res_a[k * 2 + 1] = 2;
  res_b[2 * k - 1] = 3;
  res_c[(k + 1) + 1] = 4;
  res_m1[k * 1 + 1] = 5;
  res_ma[k * 2 + a] = 6;
  res_ka[k * a] = 7;
  ok_grid[i in 0..<2] = grid[i][0]*.bump(1);
  msg = "step=${s}";
  // Lambda shadowing `t` in `initial`, lambda shadowing `x` in loop body, and non-empty array `for`.
  l_shad = loop t {
    initial .f = (t: int = a) -> t + 1;
    initial .x = 0;
    while t < 2;
    g = (x: int = 1) -> x + 2;
    _ = g(0);
    _for_arr = for i in [1, 2] { x + i };
    x' = x + 1;
    f' = f;
  };
  (l1, l_down, l_eq, l_flag, l_cmp, s_rng, s_sub, s_non, s_ab, s_open, res_a, res_b, res_c, res_m1, res_ma, res_ka, ok_grid, msg, l_shad)
};
"#,
    );
    assert!(
        !ok.has_errors(),
        "unexpected errors in decl_and_widening_edges: {:#?}",
        ok.diags
    );

    // Non-key mutating call WITH arguments (`args.iter().filter_map(|a| a.value)`)
    let t_mut_args = check_module(
        r#"
int.bump(d: int) -> int = this + d;
f(cell: int) = { out[i in 0..<2] = cell*.bump(i); out };
"#,
    );
    assert!(
        t_mut_args
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == zed_check::E_GEN_NON_DISJOINT_MUT)
    );

    // Unresolved name inside `initial` RHS (`Resolution::Error | None` branch)
    let t_init_err =
        check_module("f() = loop { initial .x = missing_outer_val; while x < 2; x' = x + 1; };");
    assert!(t_init_err.has_errors());

    // String interpolation `${x'}`, lambdas, and nested `for` reading `x'` are now legal
    // (DAG-scheduled after `x' = ...`); reading `x'` in a pre-step `while` guard still emits
    // `E_GEN_PRIMED_READ`.
    let t_interp_primed =
        check_module("f() = loop t { initial .x = 0; while t < 2; x' = x + 1; s = \"v=${x'}\"; };");
    assert!(
        !t_interp_primed.has_errors(),
        "primed read in string interpolation should succeed: {:?}",
        t_interp_primed.diags
    );

    // Soundness regressions: lambda capture in `initial`, primed reads in `while` guard, and empty/breaking `for`.
    let t_init_lam = check_module(
        "f() = loop t { initial .h = () -> t; initial .x = 0; while t < 2; x' = x + 1; h' = h; };",
    );
    assert!(
        t_init_lam
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == zed_check::E_GEN_INITIAL_SCOPE)
    );
    let t_lam_primed =
        check_module("f() = loop t { initial .x = 0; while t < 2; x' = x + 1; h = () -> x'; };");
    assert!(
        !t_lam_primed.has_errors(),
        "primed read in lambda inside loop body should succeed: {:?}",
        t_lam_primed.diags
    );
    let t_for_primed = check_module(
        "f() = loop t { initial .x = 0; while t < 2; x' = x + 1; .vals = for i in 0..<2 where i >= 0 { x' + i }; };",
    );
    assert!(
        !t_for_primed.has_errors(),
        "primed read inside nested for body should succeed: {:?}",
        t_for_primed.diags
    );
    let t_while_primed =
        check_module("f() = loop t { initial .x = 0; while x' < 2; x' = x + 1; };");
    assert!(
        t_while_primed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_PRIMED_READ)
    );
    // Legacy-mode `E_GEN_UNUPDATED_RECURRENCE` checks (DotAssign auto-carries-forward non-keyed initials).
    for bad_for in [
        "f() = loop t { initial x = 0; while t < 2; for i in 0..<0 { x' = x + 1; }; };",
        "f() = loop t { initial x = 0; while t < 2; for i in 0..<2 { if i == 0 { break; }; x' = x + 1; }; };",
        "f() = loop t { initial x = 0; while t < 2; if t == 1 { x' = x + 1; }; for i in 0..<2 { break; }; };",
        "f() = loop t { initial x = 0; while t < 2; for i in 0..<2 where i > 0 { x' = x + 1; }; };",
    ] {
        let mut i = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), bad_for, &mut i, SyntaxMode::Legacy);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let prelude = standard_prelude_with_collections(&mut i);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &i, &prelude);
        let res = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut i,
            Some(bad_for),
        );
        assert!(
            res.diags
                .as_slice()
                .iter()
                .any(|d| d.code == zed_check::E_GEN_UNUPDATED_RECURRENCE),
            "expected E_GEN_UNUPDATED_RECURRENCE for {bad_for}, got {:?}",
            res.diags
        );
    }

    let mut interner = Interner::new();
    let mut ast = zed_syntax::ast::AstArena::new();
    let k_sym = interner.intern("k");
    let bad_id = ExprId(999);
    let ik_e = |expr| IndexKey::Expr {
        expr,
        span: sp(0, 1),
    };
    let ik_b = |iter| IndexKey::Bound {
        name: k_sym,
        iter,
        span: sp(0, 2),
    };
    let k_expr = ast.alloc_expr(Expr::Name(k_sym), sp(0, 1));
    let syn_open = ast.alloc_expr(
        Expr::Range {
            start: k_expr,
            kind: zed_syntax::ast::RangeKind::Open,
            end: Some(k_expr),
        },
        sp(0, 3),
    );
    for key in [ik_e(bad_id), ik_b(bad_id), ik_b(syn_open)] {
        assert!(matches!(
            extract_piecewise_domain(&ast, &interner, key, None),
            PiecewiseDomain::Arbitrary { .. }
        ));
    }
    assert!(find_non_key_mut_calls(&ast, bad_id, &[k_sym]).is_empty());
    let zero_sym = interner.intern("0");
    let zero_e = ast.alloc_expr(Expr::Int(zero_sym), sp(0, 1));
    let rng_e = ast.alloc_expr(
        Expr::Range {
            start: zero_e,
            kind: zed_syntax::ast::RangeKind::Below,
            end: Some(zero_e),
        },
        sp(0, 2),
    );
    for (k, exp) in [
        (ik_e(zero_e), Some(0)),
        (ik_b(rng_e), Some(0)),
        (ik_b(k_expr), None),
    ] {
        assert_eq!(extract_index_key_start_const(&ast, &interner, k), exp);
    }
}
