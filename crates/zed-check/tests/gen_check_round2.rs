//! Round-2 soundness regressions covering all 5 audited defect groups for
//! `R4-01a/gen-check` (block-stmt traversal, Presburger `::len` & `for`
//! step counts, cross-category/exclusive-arm/multi-dim disjointness, static
//! boundaries & top-level `IndexedDef`, and per-variable retention/break/nested-loop/
//! `for`-with-`while` must-assign).

#![forbid(unsafe_code)]

use zed_check::diag::E_UNBOUND;
use zed_check::gen_check::boundary_expr::expr_mentions_sym;
use zed_check::{
    ClosedFormLen, DisjointnessProof, E_GEN_BOUNDARY_COLLISION, E_GEN_FORWARD_READ,
    E_GEN_INITIAL_SCOPE, E_GEN_MISSING_BOUNDARY, E_GEN_PIECEWISE_COLLISION, E_GEN_PRIMED_READ,
    E_GEN_SELF_LOOP_FIELD, E_GEN_UNBOUNDED_LOOKBACK, E_GEN_UNUPDATED_RECURRENCE, ExclusiveArm,
    GenLoopPlan, PiecewiseDomain, RetentionWindow, StepCountKind, TypedUnit,
    check_piecewise_disjointness, check_unit, standard_prelude_with_collections,
};
use zed_intern::{Interner, SymId};
use zed_resolve::resolve_unit;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Expr, SyntaxMode};
use zed_syntax::parser::{parse_expr, parse_module, parse_module_with_mode};

struct Checked {
    typed: TypedUnit,
    interner: Interner,
    loop_plans: Vec<GenLoopPlan>,
}

fn check_src(src: &str) -> Checked {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors for:\n{src}\n{:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let mut loop_plans = Vec::new();
    for raw in 0..parsed.arena.expr_count() {
        let eid = zed_syntax::ast::ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if matches!(
            parsed.arena.expr(eid),
            Some(Expr::Loop { .. } | Expr::For { .. })
        ) && let Some(p) = typed.gen_loop_plan(eid)
        {
            loop_plans.push(p.clone());
        }
    }
    Checked {
        typed,
        interner,
        loop_plans,
    }
}

fn has_code(c: &Checked, code: &str) -> bool {
    c.typed.diags.as_slice().iter().any(|d| d.code == code)
}

fn sp(a: u32, b: u32) -> Span {
    Span::new(FileId(0), BytePos(a), BytePos(b))
}

#[test]
fn group1_block_stmts_and_nested_loop_in_initial() {
    // 1. `initial` RHS block statements & inner `loop` capturing outer `t`.
    assert!(has_code(
        &check_src("f() = loop t { initial .x = { a = t; 0 }; while t < 2; x' = x + 1; };"),
        E_GEN_INITIAL_SCOPE
    ));
    assert!(has_code(
        &check_src(
            "f() = loop t { initial .x = (loop s { initial .y = t; while s < 2; y' = y + 1; }).y; while t < 2; x' = x + 1; };"
        ),
        E_GEN_INITIAL_SCOPE
    ));
    // Positive control: inner `loop t` shadows outer `t`.
    let shadow_ok = check_src(
        "f() = loop t { initial .x = (loop t { initial .y = 0; while t < 2; y' = y + 1; }).y; while t < 2; x' = x + 1; };",
    );
    assert!(
        !shadow_ok.typed.has_errors(),
        "{:#?}",
        shadow_ok.typed.diags
    );

    // 2. 1D & 2D `IndexedDef` self-reads inside block statements.
    assert!(has_code(
        &check_src("f() = { bad_cdf[i in 0..<8] = { p = bad_cdf[i - 1]; p + i }; bad_cdf };"),
        E_GEN_MISSING_BOUNDARY
    ));
    assert!(has_code(
        &check_src("f() = { bad_fwd[i in 0..<8] = { q = bad_fwd[i + 1]; q }; bad_fwd };"),
        E_GEN_FORWARD_READ
    ));
    assert!(has_code(
        &check_src(
            "f(ks: [int]) = { bad_unb[i in 0..<8] = { u = bad_unb[i - ks[i]]; u }; bad_unb };"
        ),
        E_GEN_UNBOUNDED_LOOKBACK
    ));
    assert!(has_code(
        &check_src(
            "f() = { bad_dp[i in 0..<4][j in 0..<4] = { up = bad_dp[i - 1][j]; up }; bad_dp };"
        ),
        E_GEN_MISSING_BOUNDARY
    ));

    // 3. `if` condition containing a block statement keeps `a` in `U_1`.
    let br = check_src(
        "f() = loop t { initial .x = 0; while t < 4; a = t - 1; if ({ tmp = a + 1; tmp < 0 }) { break; }; x' = x + 1; };",
    );
    assert!(!br.typed.has_errors(), "{:#?}", br.typed.diags);
    let plan = &br.loop_plans[0];
    let a_sym = br.interner.get("a").unwrap_or(SymId(u32::MAX));
    let a_plan = plan.step_locals.iter().find(|s| s.name == a_sym);
    assert!(a_plan.is_some_and(|s| s.in_u1));

    // 4. `expr_mentions_sym` descends into block statements (bind, push, indexed def, return, decl).
    let mut interner = Interner::new();
    let (arena, expr, _) = parse_expr(
        FileId(0),
        "{ a = target; @note b = target; c[i in 0..<target] = i with c[-1] = target; out[target] <- target; return target; 0 }",
        &mut interner,
    );
    let target = interner.intern("target");
    assert!(expr_mentions_sym(&arena, expr, target));
    let (arena2, expr2, _) = parse_expr(
        FileId(0),
        "{ @note c[i in 0..<1] = i with c[-1] = target; 0 }",
        &mut interner,
    );
    assert!(expr_mentions_sym(&arena2, expr2, target));
    let (arena3, expr3, _) = parse_expr(
        FileId(0),
        "{ @note c[i in 0..<target] = i; 0 }",
        &mut interner,
    );
    assert!(expr_mentions_sym(&arena3, expr3, target));
}

#[test]
fn group2_presburger_and_for_step_count_soundness() {
    // 2a: Mixed Presburger + runtime `while` or `break` -> exact_const = None, may_be_zero = true.
    let mixed_w = check_src(
        "f(flag: bool) = loop t { initial .x = 0; while t < 10; while flag; y = t + 1; x' = x + 1; };",
    );
    assert!(!mixed_w.typed.has_errors(), "{:#?}", mixed_w.typed.diags);
    let pw = &mixed_w.loop_plans[0];
    assert_eq!(pw.step_count.exact_const, None);
    assert!(pw.step_count.may_be_zero);
    assert!(pw.step_count.has_upper_bound);
    assert_eq!(pw.step_count.kind, StepCountKind::RuntimeTested);

    let mixed_b = check_src(
        "f(flag: bool) = loop t { initial .x = 0; while t < 10; if flag { break; }; y = t + 1; x' = x + 1; };",
    );
    assert!(!mixed_b.typed.has_errors(), "{:#?}", mixed_b.typed.diags);
    let pb = &mixed_b.loop_plans[0];
    assert_eq!(pb.step_count.exact_const, None);
    assert!(pb.step_count.may_be_zero);
    assert_eq!(pb.step_count.kind, StepCountKind::RuntimeTested);

    // 2b: `until ... == ...` rejects non-divisible step, wrong direction, and symbolic bound;
    // accepts exact divisible hits.
    for unproved in [
        "f() = loop { initial .k = 0; k' = k + 2; until k' == 5; };",
        "f() = loop { initial .k = 10; k' = k + 1; until k' == 5; };",
        "f(n: int) = loop { initial .k = 0; k' = k + 1; until k' == n; };",
    ] {
        let c = check_src(unproved);
        assert!(!c.typed.has_errors(), "{unproved}: {:#?}", c.typed.diags);
        let sc = &c.loop_plans[0].step_count;
        assert_eq!(sc.kind, StepCountKind::RuntimeTested, "{unproved}");
        assert!(!sc.has_upper_bound, "{unproved}");
    }
    let eq_hit_primed = check_src("f() = loop { initial .k = 0; k' = k + 2; until k' == 6; };");
    assert_eq!(eq_hit_primed.loop_plans[0].step_count.exact_const, Some(3));
    let eq_hit_pre = check_src("f() = loop { initial .k = 0; k' = k + 2; until k == 6; };");
    assert_eq!(eq_hit_pre.loop_plans[0].step_count.exact_const, Some(4));
    let eq_hit_zero = check_src("f() = loop { initial .k = 5; k' = k + 1; until k == 5; };");
    assert_eq!(eq_hit_zero.loop_plans[0].step_count.exact_const, Some(1));

    // 2c: Non-affine gen var and step-local bounds are rejected as loop-variant.
    for variant_bound in [
        "f() = loop t { initial .lim = 1; while t < lim; lim' = lim * 2; };",
        "f(xs: [int]) = loop t { initial .x = 0; lim = xs[t]; while t < lim; x' = x + 1; };",
    ] {
        let c = check_src(variant_bound);
        let sc = &c.loop_plans[0].step_count;
        assert_eq!(sc.kind, StepCountKind::RuntimeTested, "{variant_bound}");
        assert!(!sc.has_upper_bound, "{variant_bound}");
    }

    // 2d: Tuple-initialized or multi-update `k` is not registered as a simple affine induction.
    let tup_ind =
        check_src("f() = loop { initial .a, .k = (0, 5); while k < 10; a' = a + 1; k' = k + 1; };");
    assert_eq!(
        tup_ind.loop_plans[0].step_count.kind,
        StepCountKind::RuntimeTested
    );
    let multi_upd = check_src(
        "f(c: bool) = loop { initial .k = 0; while k < 10; if c { k' = k + 1; } else { k' = k + 2; }; k' = k + 1; };",
    );
    assert_eq!(
        multi_upd.loop_plans[0].step_count.kind,
        StepCountKind::RuntimeTested
    );

    // 2e: `for` step counts use range/array/DomainLen (never `state.body`) or RuntimeTested.
    let f_rng = check_src("f() = for i in 0..<4 { i + 1 };");
    assert_eq!(f_rng.loop_plans[0].step_count.exact_const, Some(4));
    assert!(!f_rng.loop_plans[0].step_count.may_be_zero);
    let f_arr = check_src("f() = for i in [1, 2, 3] { i };");
    assert_eq!(f_arr.loop_plans[0].step_count.exact_const, Some(3));
    let f_dyn = check_src("f(xs: [int]) = for i in xs { i + 1 };");
    assert!(matches!(
        f_dyn.loop_plans[0].step_count.kind,
        StepCountKind::Presburger(ClosedFormLen::DomainLen(_))
    ));
    let f_where = check_src("f() = for i in 0..<4 where i > 0 { i };");
    assert_eq!(
        f_where.loop_plans[0].step_count.kind,
        StepCountKind::RuntimeTested
    );
    // Positive control: pure Presburger `while t < 3` yields exact `::frames` and `::len` types.
    let exact_fac = check_src(
        "f() = { exact_sim = loop t { initial .z = 0; while t < 3; z' = z + 1; }; (exact_sim::frames, exact_sim::frames with bound(2), exact_sim::frames with bound(1), exact_sim::len) };",
    );
    assert!(
        !exact_fac.typed.has_errors(),
        "{:#?}",
        exact_fac.typed.diags
    );
    assert_eq!(exact_fac.loop_plans[0].step_count.exact_const, Some(3));
}

#[test]
fn group3_piecewise_cross_category_arms_and_multidim() {
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let c = interner.intern("c");
    let d = interner.intern("d");
    let warm = interner.intern("warm");

    // 3a: Interval vs SymbolicSplit, Interval vs Residue, Cross-Modulus Residue, Unrelated Symbolics.
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Interval {
                    lo: 0,
                    hi: 10,
                    span: sp(0, 1),
                    arm: None
                },
                PiecewiseDomain::SymbolicSplit {
                    lo_sym: None,
                    lo_off: 0,
                    hi_sym: Some(warm),
                    hi_off: -1,
                    span: sp(2, 3),
                    arm: None,
                },
            ],
            false
        ),
        DisjointnessProof::Collision(_)
    ));
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Interval {
                    lo: 0,
                    hi: 10,
                    span: sp(0, 1),
                    arm: None
                },
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: None,
                    hi: None,
                    span: sp(2, 3),
                    arm: None,
                },
            ],
            false
        ),
        DisjointnessProof::Collision(_)
    ));
    assert_eq!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Interval {
                    lo: 1,
                    hi: 1,
                    span: sp(0, 1),
                    arm: None
                },
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: None,
                    hi: None,
                    span: sp(2, 3),
                    arm: None,
                },
            ],
            false
        ),
        DisjointnessProof::Disjoint
    );
    // 2*i vs 3*i collide; 2*i vs 4*i+1 disjoint; bounded CRT miss disjoint.
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: None,
                    hi: None,
                    span: sp(0, 1),
                    arm: None
                },
                PiecewiseDomain::Residue {
                    modulus: 3,
                    rem: 0,
                    lo: None,
                    hi: None,
                    span: sp(2, 3),
                    arm: None
                },
            ],
            false
        ),
        DisjointnessProof::Collision(_)
    ));
    assert_eq!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: None,
                    hi: None,
                    span: sp(0, 1),
                    arm: None
                },
                PiecewiseDomain::Residue {
                    modulus: 4,
                    rem: 1,
                    lo: None,
                    hi: None,
                    span: sp(2, 3),
                    arm: None
                },
            ],
            false
        ),
        DisjointnessProof::Disjoint
    );
    assert_eq!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: Some(0),
                    hi: Some(1),
                    span: sp(0, 1),
                    arm: None
                },
                PiecewiseDomain::Residue {
                    modulus: 3,
                    rem: 2,
                    lo: Some(0),
                    hi: Some(1),
                    span: sp(2, 3),
                    arm: None
                },
            ],
            false
        ),
        DisjointnessProof::Disjoint
    );
    // Unrelated symbolic splits [a, b) vs [c, d) -> Collision; Symbolic vs Residue -> RequiresAssertEmpty.
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::SymbolicSplit {
                    lo_sym: Some(a),
                    lo_off: 0,
                    hi_sym: Some(b),
                    hi_off: -1,
                    span: sp(0, 1),
                    arm: None
                },
                PiecewiseDomain::SymbolicSplit {
                    lo_sym: Some(c),
                    lo_off: 0,
                    hi_sym: Some(d),
                    hi_off: -1,
                    span: sp(2, 3),
                    arm: None
                },
            ],
            false
        ),
        DisjointnessProof::Collision(_)
    ));
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::SymbolicSplit {
                    lo_sym: Some(a),
                    lo_off: 0,
                    hi_sym: Some(b),
                    hi_off: -1,
                    span: sp(0, 1),
                    arm: None
                },
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: None,
                    hi: None,
                    span: sp(2, 3),
                    arm: None
                },
            ],
            false
        ),
        DisjointnessProof::RequiresAssertEmpty(_)
    ));
    // Large (> 64) symbolic splits exercise `check_symbolic_splits_large`.
    let mut big_syms: Vec<PiecewiseDomain> = (0..70i64)
        .map(|i| PiecewiseDomain::SymbolicSplit {
            lo_sym: Some(a),
            lo_off: i * 2,
            hi_sym: Some(a),
            hi_off: i * 2 + 1,
            span: sp(
                u32::try_from(i).unwrap_or(0),
                u32::try_from(i + 1).unwrap_or(1),
            ),
            arm: None,
        })
        .collect();
    big_syms.push(PiecewiseDomain::SymbolicSplit {
        lo_sym: Some(a),
        lo_off: 0,
        hi_sym: Some(a),
        hi_off: 1,
        span: sp(199, 200),
        arm: None,
    });
    big_syms.push(PiecewiseDomain::SymbolicSplit {
        lo_sym: Some(c),
        lo_off: 0,
        hi_sym: Some(d),
        hi_off: 5,
        span: sp(200, 201),
        arm: None,
    });
    assert!(matches!(
        check_piecewise_disjointness(&big_syms, false),
        DisjointnessProof::Collision(_)
    ));

    // 3b: Exclusive-arm active horizon hiding collision A=[0,10](arm0), B=[1,12](arm1), C=[2,5](arm0),
    // plus cross-modulus exclusive arms & disjoint bands.
    let arm0 = Some(ExclusiveArm {
        branch_id: 1,
        arm_idx: 0,
    });
    let arm1 = Some(ExclusiveArm {
        branch_id: 1,
        arm_idx: 1,
    });
    assert_eq!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: Some(0),
                    hi: Some(5),
                    span: sp(0, 1),
                    arm: arm0,
                },
                PiecewiseDomain::Residue {
                    modulus: 3,
                    rem: 0,
                    lo: Some(0),
                    hi: Some(5),
                    span: sp(2, 3),
                    arm: arm1,
                },
                PiecewiseDomain::Residue {
                    modulus: 3,
                    rem: 0,
                    lo: Some(10),
                    hi: Some(20),
                    span: sp(4, 5),
                    arm: arm0,
                },
            ],
            false
        ),
        DisjointnessProof::Disjoint
    );
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Interval {
                    lo: 0,
                    hi: 10,
                    span: sp(0, 1),
                    arm: arm0
                },
                PiecewiseDomain::Interval {
                    lo: 1,
                    hi: 12,
                    span: sp(2, 3),
                    arm: arm1
                },
                PiecewiseDomain::Interval {
                    lo: 2,
                    hi: 5,
                    span: sp(4, 5),
                    arm: arm0
                },
            ],
            false
        ),
        DisjointnessProof::Collision(_)
    ));
    assert!(matches!(
        check_piecewise_disjointness(
            &[
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: Some(0),
                    hi: Some(10),
                    span: sp(0, 1),
                    arm: arm0
                },
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: Some(1),
                    hi: Some(12),
                    span: sp(2, 3),
                    arm: arm1
                },
                PiecewiseDomain::Residue {
                    modulus: 2,
                    rem: 0,
                    lo: Some(2),
                    hi: Some(5),
                    span: sp(4, 5),
                    arm: arm0
                },
            ],
            false
        ),
        DisjointnessProof::Collision(_)
    ));

    // 3c: 2D piecewise families disjoint on axis 1 pass; overlapping on both axes collide.
    let ok_2d = check_src(
        "f() = { grid[i in 0..<4][j in 0..<4] = 1; grid[i in 0..<4][j in 4..<8] = 2; grid };",
    );
    assert!(!ok_2d.typed.has_errors(), "{:#?}", ok_2d.typed.diags);
    let bad_2d = check_src(
        "f() = { grid[i in 0..<4][j in 0..<5] = 1; grid[i in 0..<4][j in 4..<8] = 2; grid };",
    );
    assert!(has_code(&bad_2d, E_GEN_PIECEWISE_COLLISION));
}

#[test]
fn group4_static_boundaries_and_top_level_indexed_def() {
    // 4a: Non-zero lower bound with symbolic upper bound (`1..<n`).
    let ok_1d = check_src("f(n: int) = { cdf[i in 1..<n] = cdf[i - 1] + i with cdf[0] = 0; cdf };");
    assert!(!ok_1d.typed.has_errors(), "{:#?}", ok_1d.typed.diags);
    let bad_1d =
        check_src("f(n: int) = { cdf[i in 1..<n] = cdf[i - 1] + i with cdf[-1] = 0; cdf };");
    assert!(has_code(&bad_1d, E_GEN_MISSING_BOUNDARY));

    // 4b: Multi-dim unbounded lookback, duplicate boundaries, and symbolic upper bounds.
    let md_unb = check_src(
        "f(ks: [int]) = { dp[i in 0..<4][j in 0..<4] = dp[i - ks[i]][j] with dp[-1][j in 0..<4] = 0; dp };",
    );
    assert!(has_code(&md_unb, E_GEN_UNBOUNDED_LOOKBACK));
    let md_dup = check_src(
        "f() = { dp[i in 0..<4][j in 0..<4] = dp[i - 1][j] with dp[-1][j in 0..<4] = 0, dp[-1][j in 2..<4] = 1; dp };",
    );
    assert!(has_code(&md_dup, E_GEN_BOUNDARY_COLLISION));
    let md_sym_miss =
        check_src("f(n: int, m: int) = { dp[i in 0..<n][j in 0..<m] = dp[i - 1][j]; dp };");
    assert!(has_code(&md_sym_miss, E_GEN_MISSING_BOUNDARY));
    let md_sym_ok = check_src(
        "f(n: int, m: int) = { dp[i in 0..<n][j in 0..<m] = dp[i - 1][j] with dp[-1][j in 0..<m] = 0; dp };",
    );
    assert!(
        !md_sym_ok.typed.has_errors(),
        "{:#?}",
        md_sym_ok.typed.diags
    );

    // 4c: Scoped constant negative frame lookback (`walk::frames[-2].p`) & unupdated `InitTarget::Indexed`.
    let scoped_const = check_src(
        r#"
f() = {
  walk = loop t {
    initial .p = 0;
    initial walk::frames[-2].p = 1;
    initial .q = 0;
    while t < 3;
    p' = p + walk::frames[-2].p;
    q' = q + 1;
  };
  walk
};
"#,
    );
    assert!(
        !scoped_const.typed.has_errors(),
        "{:#?}",
        scoped_const.typed.diags
    );
    let unupd_idx =
        check_src("f() = loop t { initial .u[0] = 0; initial .x = 0; while t < 2; x' = x + 1; };");
    assert!(has_code(&unupd_idx, E_GEN_INITIAL_SCOPE));

    // 4d: Top-level `Decl::IndexedDef` checks key expressions and preserves `selected_calls`.
    let top_bad_key = check_src("top_bad[i in 0..<missing_n] = i;");
    assert!(has_code(&top_bad_key, E_UNBOUND));
    let top_call = check_src(
        r#"
helper(k: int) -> int = k + 1;
helper(k: bool) -> int = 0;
top_ok[i in 0..<4] = helper(i);
"#,
    );
    assert!(!top_call.typed.has_errors(), "{:#?}", top_call.typed.diags);
    assert!(top_call.typed.selected_calls.iter().count() >= 1);
}

#[test]
fn group5_retention_break_reach_nested_loop_and_for_while() {
    // 5a: Per-variable retention (`p` = Fixed(3), independent `q` = InPlaceZero).
    let ret = check_src(
        r#"
f() = {
  walk = loop t {
    initial .p = 0;
    initial walk::frames[k in -3..=-2].p = 0;
    initial .q = 0;
    while t < 5;
    p' = p + walk::frames[t - 3].p;
    q' = q + 1;
  };
  walk
};
"#,
    );
    assert!(!ret.typed.has_errors(), "{:#?}", ret.typed.diags);
    let rplan = &ret.loop_plans[0];
    let p_sym = ret.interner.get("p").unwrap_or(SymId(u32::MAX));
    let q_sym = ret.interner.get("q").unwrap_or(SymId(u32::MAX));
    assert_eq!(
        rplan
            .gen_vars
            .iter()
            .find(|g| g.name == p_sym)
            .map(|g| g.retention),
        Some(RetentionWindow::Fixed(3))
    );
    assert_eq!(
        rplan
            .gen_vars
            .iter()
            .find(|g| g.name == q_sym)
            .map(|g| g.retention),
        Some(RetentionWindow::InPlaceZero)
    );

    // 5b: `match` arm guard puts `g` in `U_1`; break inside `if` condition excludes trailing `b`.
    let m_guard = check_src(
        r#"
f() = loop t {
  initial .x = 0;
  while t < 4;
  g = t + 1;
  match t {
    0 where g > 0 -> { break; },
    _ -> { if false { break; }; },
  };
  x' = x + 1;
};
"#,
    );
    assert!(!m_guard.typed.has_errors(), "{:#?}", m_guard.typed.diags);
    let g_sym = m_guard.interner.get("g").unwrap_or(SymId(u32::MAX));
    assert!(
        m_guard.loop_plans[0]
            .step_locals
            .iter()
            .find(|s| s.name == g_sym)
            .is_some_and(|s| s.in_u1)
    );

    let cond_brk = check_src(
        r#"
f() = loop t {
  initial .x = 0;
  while t < 4;
  a = t == 1;
  b = t == 2;
  if ({ if a { break; }; b }) { break; };
  x' = x + 1;
};
"#,
    );
    assert!(!cond_brk.typed.has_errors(), "{:#?}", cond_brk.typed.diags);
    let b_sym = cond_brk.interner.get("b").unwrap_or(SymId(u32::MAX));
    // First break only depends on `a`; second break depends on `b`, so `b` is at level 2 (not U_1)!
    assert!(
        cond_brk.loop_plans[0]
            .step_locals
            .iter()
            .find(|s| s.name == b_sym)
            .is_some_and(|s| !s.in_u1)
    );

    // 5c: Nested `Expr::Loop` sees outer `p` (disabling key_only & InPlaceZero), `p'`, and `walk.p`.
    let nested_ok = check_src(
        r#"
f() = {
  walk = loop t {
    initial .p = 0;
    while t < 3;
    inner = loop s {
      initial .y = p;
      while s < 2;
      y' = y + 1;
    };
    p' = p + inner.y;
  };
  walk
};
"#,
    );
    assert!(
        !nested_ok.typed.has_errors(),
        "{:#?}",
        nested_ok.typed.diags
    );
    let walk_sym = nested_ok.interner.get("walk");
    let outer_plan = nested_ok
        .loop_plans
        .iter()
        .find(|p| p.loop_name == walk_sym)
        .unwrap_or(&nested_ok.loop_plans[0]);
    let p2_sym = nested_ok.interner.get("p").unwrap_or(SymId(u32::MAX));
    let inner_sym = nested_ok.interner.get("inner").unwrap_or(SymId(u32::MAX));
    assert_eq!(
        outer_plan
            .gen_vars
            .iter()
            .find(|g| g.name == p2_sym)
            .map(|g| g.retention),
        Some(RetentionWindow::Fixed(1))
    );
    assert!(
        outer_plan
            .step_locals
            .iter()
            .find(|s| s.name == inner_sym)
            .is_some_and(|s| !s.key_only && !s.parallel_fam_eligible)
    );
    assert!(
        !check_src(
            "f() = loop t { initial .p = 0; while t < 2; p' = p + 1; inner = loop s { initial .y = p'; while s < 1; y' = y + 1; }; };"
        )
        .typed
        .has_errors()
    );
    assert!(has_code(
        &check_src("f() = loop t { initial .p = 0; while p' < 2; p' = p + 1; };"),
        E_GEN_PRIMED_READ
    ));
    assert!(has_code(
        &check_src(
            "f() = { walk = loop t { initial .p = 0; while t < 2; inner = loop s { initial .y = 0; while s < 1; y' = walk.p; }; p' = p + inner.y; }; walk };"
        ),
        E_GEN_SELF_LOOP_FIELD
    ));

    // 5d: `for` with `while` inside `loop` does NOT prove `x'` must-assigned (Legacy mode; DotAssign auto-carries-forward).
    {
        let mut interner = Interner::new();
        let src = "f(flag: bool) = loop t { initial x = 0; while t < 2; for i in 0..<3 { while flag; x' = x + 1; }; };";
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let typed = check_unit(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &mut interner,
            Some(src),
        );
        assert!(
            typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_GEN_UNUPDATED_RECURRENCE)
        );
    }
}

#[test]
fn round3_multidim_symbolic_boundary_soundness() {
    // Negative 1: swapped axis symbol (`m` on `n` axis) MUST fail (fails whenever `n > m`).
    assert!(has_code(
        &check_src(
            r#"
f(n: int, m: int) = {
  dp[i in 0..<n][j in 0..<m] = dp[i - 1][j] + dp[i][j - 1]
    with dp[-1][j in 0..<m] = 0, dp[i in 0..<m][-1] = 0;
  dp
};
"#
        ),
        E_GEN_MISSING_BOUNDARY
    ));

    // Negative 2: unrelated unseen symbol `k` on `m` axis MUST fail.
    assert!(has_code(
        &check_src(
            r#"
f(n: int, m: int, k: int) = {
  dp[i in 0..<n][j in 0..<m] = dp[i - 1][j]
    with dp[-1][j in 0..<k] = 0;
  dp
};
"#
        ),
        E_GEN_MISSING_BOUNDARY
    ));

    // Negative 3: fixed constant `0..<25` (or even `0..<2_000_000_000`) MUST NOT discharge symbolic `0..<m`.
    assert!(has_code(
        &check_src(
            r#"
f(n: int, m: int) = {
  dp[i in 0..<n][j in 0..<m] = dp[i - 1][j]
    with dp[-1][j in 0..<25] = 0;
  dp
};
"#
        ),
        E_GEN_MISSING_BOUNDARY
    ));
    assert!(has_code(
        &check_src(
            r#"
f(n: int, m: int) = {
  dp[i in 0..<n][j in 0..<m] = dp[i - 1][j]
    with dp[-1][j in 0..<2000000000] = 0;
  dp
};
"#
        ),
        E_GEN_MISSING_BOUNDARY
    ));

    // Negative 4: symbolic boundary `0..<k` on constant domain `0..<10` and `Below` on `Through` MUST fail.
    assert!(has_code(
        &check_src(
            r#"
f(k: int) = {
  dp[i in 0..<4][j in 0..<10] = dp[i - 1][j]
    with dp[-1][j in 0..<k] = 0;
  dp
};
"#
        ),
        E_GEN_MISSING_BOUNDARY
    ));
    assert!(has_code(
        &check_src(
            r#"
f(n: int, m: int) = {
  dp[i in 0..=n][j in 0..=m] = dp[i - 1][j]
    with dp[-1][j in 0..<m] = 0;
  dp
};
"#
        ),
        E_GEN_MISSING_BOUNDARY
    ));

    // Positive: exact matching symbolic bounds, piecewise split, range-key initial, and fixed lookbacks.
    for ok_src in [
        "f(n: int, m: int) = { dp[i in 0..<n][j in 0..<m] = dp[i - 1][j] + dp[i][j - 1] with dp[-1][j in 0..<m] = 0, dp[i in 0..<n][-1] = 0; dp2[i in 0..=n][j in 0..=m] = dp2[i - 1][j] with dp2[-1][j in 0..=m] = 0; dp };",
        "f(n: int, m: int) = { dp[i in 0..<n][j in 0..<m] = dp[i - 1][j] with dp[-1][j in 0..<25] = 0, dp[-1][j in 25..<m] = 1; dp };",
        "f(n: int) -> int = { walk = loop t { initial .p = 1; initial walk::frames[i in -3..<-1].p = -i * 100; while t < n; prev3 = walk::frames[t - 3].p; p' = p + prev3; }; walk.p };",
        "f(m: int, n: int, k: int) = { dp[i in 0..<m][j in 0..<n] = dp[-1][j] with dp[-1][j in 0..<n] = 0; empty_d[i in 0..<4][j in k..<k] = empty_d[i - 1][j]; brk_ne = loop t { initial .x = 0; if !(3 != t) { break; }; x' = x + 1; }; brk_dm = loop t { initial .x = 0; if !(t < 2 || t < 5) { break; }; x' = x + 1; }; brk_mix = loop t { initial .x = 0; if t >= 3 { break; }; if t >= n && t >= 4 { break; }; x' = x + 1; }; (dp, empty_d, brk_ne, brk_dm, brk_mix) };",
    ] {
        let res = check_src(ok_src);
        assert!(!res.typed.has_errors(), "{:#?}", res.typed.diags);
    }
    for (src, code) in [
        (
            "f() = { w = loop t { initial .p = 0; initial w::frames[-2].p = 0; while t < 3; .a = 1; d = w::frames[t - 2]; p' = p + a + d.p; }; w };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f() = loop t { initial .x: int = 0; initial .y = 0; while t < 2; x', y' = (\"bad\", 1); };",
            "E_TYPE_MISMATCH",
        ),
        (
            "f(n: int, xs: [int]) = { s[i in 0..<n] = s[xs[0]]; s };",
            "E_GEN_UNVERSIONED_SELF_READ",
        ),
        ("f() = { s[i in 0..] = s[-1]; s };", E_GEN_MISSING_BOUNDARY),
        (
            "f(n: int) = { s[i in 0..<n] = s[-2] with s[-1] = 0; s };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(n: int) = { s[i in 0..<4] = s[i - 1] with s[-n] = 0, s[0 - n] = 0; s };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(m: int, n: int, k: int) = { dp[i in 0..<m][j in 0..<n] = dp[i - 1][k]; dp };",
            "E_GEN_UNVERSIONED_SELF_READ",
        ),
        (
            "f(m: int, n: int, xs: [int]) = { dp[i in 0..<m][j in 0..<n] = dp[xs[0]][j]; dp };",
            "E_GEN_UNVERSIONED_SELF_READ",
        ),
        (
            "f() = { dp[i in 0..<4][j in 0..<4] = dp[0][j]; dp };",
            E_GEN_FORWARD_READ,
        ),
        (
            "f(m: int, n: int) = { dp[i in 0..<m][j in 0..<n] = dp[i - 1][j] with dp[-1] = 0; dp };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(m: int) = { dp[i in 0..<4][j in 0..<m] = dp[i - 1][j] with dp[-1][0] = 0, dp[-1][1] = 0, dp[-1] = 0, dp[-1][j in 0..<m] = 0; dp };",
            E_GEN_BOUNDARY_COLLISION,
        ),
        (
            "f(a: int) = { s[i in a..] = s[i - 1]; s };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(n: int, m: int, p: int, q: int) = { d4[t in 0..<n][x in 0..<m][y in 0..<p][z in 0..<q] = d4[t - 1][x][y][z] with d4[-1][1][1][1] = 0, d4[-1][3][3][3] = 0, d4[-1][5][5][5] = 0, d4[-1][7][7][7] = 0, d4[-1][9][9][9] = 0, d4[-1][i in 5..<2][0][0] = 0; d4 };",
            E_GEN_MISSING_BOUNDARY,
        ),
    ] {
        assert!(has_code(&check_src(src), code), "src={src}");
    }
}
