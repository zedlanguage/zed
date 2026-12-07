//! Non-vacuous Round-2 regressions closing all 6 `R6-01a/unit-check` findings:
//! 1. Symmetric `if`/`else` branch merging and strict unitless `1` matching.
//! 2. Exact `int_bounds` rescaling across `check_arg_rescale` for downstream comparisons.
//! 3. `assumedUnits` unitless adoption restricted to linear units (never point/log).
//! 4. Polymorphic kind unification enforced on `product_vars` (while dropping return kind).
//! 5. Duplicate conflict diagnostics and exhaustive `ast_bridge` AST traversal.
//! 6. `register_user_reduction` monotonic proof-grade bounding against `stage_grade`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::unit_check::{
    BinaryUnitOp, CmpKind, ConstNumericVal, E_UNIT_ASSUMED_POSITION, E_UNIT_COMPARISON_REJECTED,
    E_UNIT_DUPLICATE_CONFLICT, E_UNIT_MISMATCH, E_UNIT_POLYMORPHIC_ERROR, GradedUnit, NumericKind,
    PolyParamSpec, PolyUnitType, PolyUnitUnifier, QuantityType, RescaleSite, TernaryUnitOp,
    UnitArena, UnitCheckContext, UnitCheckEnv, UnitCheckMode, UnitExpr, UnitFnDecl, UnitOrigin,
    UnitTerm, UserFacetChecker, check_arg_rescale, check_ast_unit_annotations, check_binary_op,
    check_ternary_op, check_unit_comparison, check_unit_expr, check_unit_fn_decl,
};
use zed_check::{CheckerStageProfile, FiniteFacetSpec, ProofGrade, evidence_licenses_rewrite};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{
    FacetDef, FacetDefInput, FacetKind, FacetRegistry, FacetTarget, FiniteLattice, PrintedForm,
    ReductionDef, ReductionDefInput, TransferClass, TypeChangeKind,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_env() -> Result<(UnitCheckEnv, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut interner)?;
    Ok((env, interner))
}

fn qty(
    env: &mut UnitCheckEnv,
    int: &mut Interner,
    numeric: NumericKind,
    text: &str,
    assumed: bool,
) -> Result<QuantityType, Box<dyn Error>> {
    let u = env
        .resolve_unit_text(text, int, Span::synthetic())
        .map_err(|d| d.headline)?;
    let g = if assumed {
        GradedUnit::assumed(u)
    } else {
        GradedUnit::strict(u)
    };
    Ok(QuantityType {
        numeric,
        unit: Some(g),
        origin: UnitOrigin::Written,
        written: Some(text.to_owned()),
        const_val: None,
        int_bounds: None,
    })
}

#[test]
fn r2_d1_symmetric_if_else_and_strict_dimensionless_one() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let ctx = UnitCheckContext::default();
    let mut arena = UnitArena::new();

    let cond = arena.alloc(UnitExpr::Lit(QuantityType::unitless(NumericKind::Int)), sp);
    let zero = arena.alloc(
        UnitExpr::Lit(QuantityType::unitless_const(ConstNumericVal::Int(
            Int::from(0),
        ))),
        sp,
    );
    let len_ass = arena.alloc(
        UnitExpr::Lit(qty(
            &mut env,
            &mut int,
            NumericKind::Int,
            "codepoint",
            true,
        )?),
        sp,
    );
    let len_strict = arena.alloc(
        UnitExpr::Lit(qty(
            &mut env,
            &mut int,
            NumericKind::Int,
            "codepoint",
            false,
        )?),
        sp,
    );

    // 1a. `if c { s::len } else { 0 }` and `if c { 0 } else { s::len }` MUST both be rejected.
    let if_ass_zero = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: len_ass,
            else_br: zero,
        },
        sp,
    );
    let if_zero_ass = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: zero,
            else_br: len_ass,
        },
        sp,
    );
    assert_eq!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            if_ass_zero,
            &UnitCheckMode::Synth,
            &mut int
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            if_zero_ass,
            &UnitCheckMode::Synth,
            &mut int
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );

    // 1b. `if c { 1.0 } else { d / d }` and `if c { d / d } else { 1.0 }` MUST both pass symmetrically.
    let one_lit = arena.alloc(
        UnitExpr::Lit(QuantityType::unitless_const(ConstNumericVal::from_f64(1.0))),
        sp,
    );
    let dist = arena.alloc(
        UnitExpr::Lit(qty(&mut env, &mut int, NumericKind::F64, "m", false)?),
        sp,
    );
    let d_over_d = arena.alloc(
        UnitExpr::Binary {
            op: BinaryUnitOp::Div,
            lhs: dist,
            rhs: dist,
        },
        sp,
    );
    let if_lit_div = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: one_lit,
            else_br: d_over_d,
        },
        sp,
    );
    let if_div_lit = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: d_over_d,
            else_br: one_lit,
        },
        sp,
    );
    let r_ld = check_unit_expr(
        &mut env,
        &arena,
        &ctx,
        if_lit_div,
        &UnitCheckMode::Synth,
        &mut int,
    )
    .map_err(|d| d.headline)?;
    let r_dl = check_unit_expr(
        &mut env,
        &arena,
        &ctx,
        if_div_lit,
        &UnitCheckMode::Synth,
        &mut int,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(r_ld.ty, r_dl.ty);
    assert!(r_ld.ty.effective_unit().is_dimensionless_unkinded());

    // 1c. Symmetric `if`/`else` assumed flag, unitless-unitless, and numeric mismatch:
    let if_aa = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: len_ass,
            else_br: len_ass,
        },
        sp,
    );
    let if_as = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: len_ass,
            else_br: len_strict,
        },
        sp,
    );
    let if_sa = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: len_strict,
            else_br: len_ass,
        },
        sp,
    );
    let if_uu = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: zero,
            else_br: zero,
        },
        sp,
    );
    let if_num_bad = arena.alloc(
        UnitExpr::If {
            cond,
            then_br: zero,
            else_br: one_lit,
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            if_aa,
            &UnitCheckMode::Synth,
            &mut int
        )
        .map_err(|d| d.headline)?
        .ty
        .is_assumed()
    );
    assert!(
        !check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            if_as,
            &UnitCheckMode::Synth,
            &mut int
        )
        .map_err(|d| d.headline)?
        .ty
        .is_assumed()
    );
    assert!(
        !check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            if_sa,
            &UnitCheckMode::Synth,
            &mut int
        )
        .map_err(|d| d.headline)?
        .ty
        .is_assumed()
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            if_uu,
            &UnitCheckMode::Synth,
            &mut int
        )
        .map_err(|d| d.headline)?
        .ty
        .is_unitless()
    );
    assert_eq!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            if_num_bad,
            &UnitCheckMode::Synth,
            &mut int
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );

    // 1d. `let x: f64 with units("1") = 1.0;` and `f() -> f64 with units("1") { 1.0 }` pass:
    let x_sym = int.intern("x_one");
    let x_var = arena.alloc(UnitExpr::Var(x_sym), sp);
    let let_one = arena.alloc(
        UnitExpr::Let {
            name: x_sym,
            declared_units: Some("1".to_owned()),
            declared_assumed: None,
            init: one_lit,
            body: x_var,
        },
        sp,
    );
    let r_let = check_unit_expr(
        &mut env,
        &arena,
        &ctx,
        let_one,
        &UnitCheckMode::Synth,
        &mut int,
    )
    .map_err(|d| d.headline)?;
    assert!(r_let.ty.effective_unit().is_dimensionless_unkinded());

    let fn_one = UnitFnDecl {
        name: int.intern("ret_one"),
        params: Vec::new(),
        ret_numeric: NumericKind::F64,
        ret_units: Some("1"),
        ret_assumed: None,
        body: one_lit,
        span: sp,
    };
    let checked_fn =
        check_unit_fn_decl(&mut env, &arena, &ctx, &fn_one, &mut int).map_err(|d| d.headline)?;
    assert!(
        checked_fn
            .sig
            .ret_unit
            .as_ref()
            .is_some_and(|g| !g.assumed && g.unit.is_dimensionless_unkinded())
    );

    // Negative control: `let bad: f64 with units("m") = 1.0;` MUST still fail, and point assumed Check fails:
    let let_bad_m = arena.alloc(
        UnitExpr::Let {
            name: x_sym,
            declared_units: Some("m".to_owned()),
            declared_assumed: None,
            init: one_lit,
            body: x_var,
        },
        sp,
    );
    assert_eq!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            let_bad_m,
            &UnitCheckMode::Synth,
            &mut int
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    let u_c = env
        .resolve_unit_text("°C", &mut int, sp)
        .map_err(|d| d.headline)?;
    let mode_ass_c = UnitCheckMode::Check {
        expected_numeric: NumericKind::F64,
        expected_unit: Some(GradedUnit::assumed(u_c)),
        rescale_site: None,
    };
    assert_eq!(
        check_unit_expr(&mut env, &arena, &ctx, one_lit, &mode_ass_c, &mut int)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    Ok(())
}

#[test]
fn r2_d2_rescale_scales_int_bounds_for_downstream_cmp() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let u_m = env
        .resolve_unit_text("m", &mut int, sp)
        .map_err(|d| d.headline)?;

    // 2a. `int` in `km` with bounds `[0..=10^14]` (fits in ±2^53) rescaled to `m` (x1000) -> `[0..=10^17]` (> 2^53):
    let mut big_km = qty(&mut env, &mut int, NumericKind::Int, "km", false)?;
    big_km.int_bounds = Some((Int::from(0), Int::from(100_000_000_000_000_i64)));
    let rescaled = check_arg_rescale(
        &env,
        &big_km,
        Some(&GradedUnit::strict(u_m.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        rescaled.result.int_bounds,
        Some((Int::from(0), Int::from(100_000_000_000_000_000_i64)))
    );

    // Downstream comparison against `f64 with units("m")` MUST NOT certify lossless `f64(x)` repair!
    let f64_m = qty(&mut env, &mut int, NumericKind::F64, "m", false)?;
    let cmp_err = check_unit_comparison(&env, &rescaled.result, &f64_m, CmpKind::Lt, &int, sp)
        .err()
        .ok_or("expected int-vs-f64 error")?;
    assert_eq!(cmp_err.code.0, E_UNIT_COMPARISON_REJECTED);
    assert!(
        !cmp_err
            .repairs
            .iter()
            .any(|r| r.description.contains("lossless") && r.edits[0].replacement.contains("f64")),
        "10^17 > 2^53 must NOT be certified as lossless f64 repair: {:?}",
        cmp_err.repairs
    );

    // 2b. Positive control: `[0..=100] km` rescaled to `m` -> `[0..=100_000]` (fits in ±2^53):
    let mut small_km = qty(&mut env, &mut int, NumericKind::Int, "km", false)?;
    small_km.int_bounds = Some((Int::from(0), Int::from(100)));
    let small_res = check_arg_rescale(
        &env,
        &small_km,
        Some(&GradedUnit::strict(u_m.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        small_res.result.int_bounds,
        Some((Int::from(0), Int::from(100_000)))
    );
    let small_cmp_err =
        check_unit_comparison(&env, &small_res.result, &f64_m, CmpKind::Lt, &int, sp)
            .err()
            .ok_or("expected explicit numeric coercion diag")?;
    assert!(
        small_cmp_err
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement.contains("f64"))
    );

    // 2c. Identity preserves bounds; float rescaling clears int_bounds to None:
    let mut same_m = qty(&mut env, &mut int, NumericKind::Int, "m", false)?;
    same_m.int_bounds = Some((Int::from(-5), Int::from(42)));
    let id_res = check_arg_rescale(
        &env,
        &same_m,
        Some(&GradedUnit::strict(u_m.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        id_res.result.int_bounds,
        Some((Int::from(-5), Int::from(42)))
    );

    let mut f64_km = qty(&mut env, &mut int, NumericKind::F64, "km", false)?;
    f64_km.int_bounds = Some((Int::from(0), Int::from(10)));
    let flt_res = check_arg_rescale(
        &env,
        &f64_km,
        Some(&GradedUnit::strict(u_m)),
        NumericKind::F64,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(flt_res.result.int_bounds, None);
    Ok(())
}

#[test]
fn r2_d3_assumed_units_never_adopts_into_point_or_log() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    let c_ass = qty(&mut env, &mut int, NumericKind::F64, "°C", true)?;
    let log_ass = qty(&mut env, &mut int, NumericKind::F64, "log(m)", true)?;
    let bare = QuantityType::unitless_const(ConstNumericVal::from_f64(5.0));
    let zero_f = QuantityType::unitless_const(ConstNumericVal::from_f64(0.0));
    let hun_f = QuantityType::unitless_const(ConstNumericVal::from_f64(100.0));

    // 3a. Point `assumedUnits("°C")` MUST NOT adopt unitless operands in `-`, `+`, `min`, `clamp`, or comparisons:
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Sub, &c_ass, &bare, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Sub, &bare, &c_ass, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        check_binary_op(&env, BinaryUnitOp::Add, &c_ass, &bare, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        check_ternary_op(
            &env,
            TernaryUnitOp::Clamp,
            &c_ass,
            &zero_f,
            &hun_f,
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_MISMATCH)
    );
    assert_eq!(
        check_unit_comparison(&env, &c_ass, &zero_f, CmpKind::Gt, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_COMPARISON_REJECTED)
    );
    assert_eq!(
        check_unit_comparison(&env, &zero_f, &c_ass, CmpKind::Lt, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_COMPARISON_REJECTED)
    );

    // 3b. Log `assumedUnits("log(m)")` MUST preserve `log(m)` on `+/-` with unitless (§4.12(1))
    //     and MUST reject comparisons with unitless `0.0` (§4.12(3)):
    let add_lr = check_binary_op(&env, BinaryUnitOp::Add, &log_ass, &bare, &int, sp)
        .map_err(|d| d.headline)?;
    let add_rl = check_binary_op(&env, BinaryUnitOp::Add, &bare, &log_ass, &int, sp)
        .map_err(|d| d.headline)?;
    let sub_lr = check_binary_op(&env, BinaryUnitOp::Sub, &log_ass, &bare, &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(
        env.format_unit_base(&add_lr.effective_unit(), &int),
        "log(m)"
    );
    assert_eq!(
        env.format_unit_base(&add_rl.effective_unit(), &int),
        "log(m)"
    );
    assert_eq!(
        env.format_unit_base(&sub_lr.effective_unit(), &int),
        "log(m)"
    );
    assert!(!add_lr.is_assumed());
    assert_eq!(
        check_unit_comparison(&env, &log_ass, &zero_f, CmpKind::Gt, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_COMPARISON_REJECTED)
    );
    assert_eq!(
        check_unit_comparison(&env, &zero_f, &log_ass, CmpKind::Lt, &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_COMPARISON_REJECTED)
    );

    // 3c. Linear `assumedUnits("codepoint")` continues to adopt unitless in comparisons & arithmetic:
    let cp_ass = qty(&mut env, &mut int, NumericKind::Int, "codepoint", true)?;
    let zero_i = QuantityType::unitless_const(ConstNumericVal::Int(Int::from(0)));
    assert!(check_unit_comparison(&env, &cp_ass, &zero_i, CmpKind::Gt, &int, sp).is_ok());
    assert!(check_unit_comparison(&env, &zero_i, &cp_ass, CmpKind::Lt, &int, sp).is_ok());
    Ok(())
}

#[test]
fn r2_d4_poly_kind_unification_enforced_on_product_vars() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    // `fn sq_sum(a: f64 with units(u), b: f64 with units(u)) -> f64 with units(u^2)`:
    let mut unif = PolyUnitUnifier::new();
    let u = unif.fresh_var();
    let ret_v = unif.fresh_var();
    let u_term = UnitTerm::var(u);
    unif.constrain_mul(UnitTerm::var(ret_v), &u_term, &u_term);
    let scheme = unif
        .generalize_scheme(
            &env,
            int.intern("sq_sum"),
            vec![
                PolyParamSpec {
                    name: int.intern("a"),
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::var(u),
                    assumed: false,
                },
                PolyParamSpec {
                    name: int.intern("b"),
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::var(u),
                    assumed: false,
                },
            ],
            NumericKind::F64,
            PolyUnitType::var(ret_v),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;
    assert!(!scheme.product_vars.is_empty());

    let gy = qty(&mut env, &mut int, NumericKind::F64, "Gy", false)?;
    let sv = qty(&mut env, &mut int, NumericKind::F64, "Sv", false)?;
    let joule = qty(&mut env, &mut int, NumericKind::F64, "J", false)?;
    let torque = qty(&mut env, &mut int, NumericKind::F64, "N m #torque", false)?;
    let celsius = qty(&mut env, &mut int, NumericKind::F64, "°C", false)?;

    // Distinct kinds on the same unit var `u` MUST be rejected even though `u` is in `product_vars`:
    assert_eq!(
        zed_check::unit_check::instantiate_poly_call(&env, &scheme, &[gy.clone(), sv], &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_POLYMORPHIC_ERROR)
    );
    assert_eq!(
        zed_check::unit_check::instantiate_poly_call(&env, &scheme, &[joule, torque], &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_POLYMORPHIC_ERROR)
    );
    // Point unit in product MUST still be rejected (§4.10.3):
    assert_eq!(
        zed_check::unit_check::instantiate_poly_call(
            &env,
            &scheme,
            &[celsius.clone(), celsius],
            &int,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_POLYMORPHIC_ERROR)
    );
    // Matching kind `Gy` + `Gy` succeeds and drops kind on `u^2` return (§4.8(2)):
    let ok =
        zed_check::unit_check::instantiate_poly_call(&env, &scheme, &[gy.clone(), gy], &int, sp)
            .map_err(|d| d.headline)?;
    assert_eq!(ok.result.effective_unit().kind, None);
    Ok(())
}

#[test]
fn r2_d5_ast_bridge_duplicate_conflicts_and_exhaustive_walk() -> TestRes {
    let (mut env, mut int) = mk_env()?;

    // 5a. Conflicting duplicate annotations & type facets + Type::Apply & Type::AtomApply:
    let conflicts_src = r#"
@units("m")
@units("s")
dup_u() -> f64 = 1.0;

@assumedUnits("m")
@assumedUnits("s")
dup_a() -> f64 = 1.0;

@units("m")
@units("m")
same_u() -> f64 = 1.0;

type DupAssType = int with assumedUnits("m") with assumedUnits("s");
type BadApply = List(int with assumedUnits("B"));
type BadAtom = #ok(int with assumedUnits("B"));
"#;
    let parsed_c = parse_module(FileId(10), conflicts_src, &mut int);
    assert!(
        parsed_c.errors.is_empty(),
        "conflicts_src parse errors: {:?}",
        parsed_c.errors
    );
    let rep_c =
        check_ast_unit_annotations(&mut env, &parsed_c.arena, &parsed_c.top_decls, &mut int);
    let dup_count = rep_c
        .diagnostics
        .iter()
        .filter(|d| d.code.0 == E_UNIT_DUPLICATE_CONFLICT)
        .count();
    let pos_count = rep_c
        .diagnostics
        .iter()
        .filter(|d| d.code.0 == E_UNIT_ASSUMED_POSITION)
        .count();
    assert_eq!(
        dup_count, 3,
        "expected 3 duplicate-conflict diags: {:?}",
        rep_c.diagnostics
    );
    assert_eq!(
        pos_count, 3,
        "expected 3 assumed-position diags for List, #ok, type alias: {:?}",
        rep_c.diagnostics
    );

    // 5b. Exhaustive walk over composite Decl, Type, Stmt, and Expr variants:
    let walk_src = r#"
struct Base { x: int }
struct Sub {
    import Base(int with assumedUnits("B")),
    y: int[0..=(1 with assumedUnits("B"))] = 0,
}
type NegAnd = !(int with assumedUnits("B")) & (int with units("m"));
sig_item: int with assumedUnits("B");
top_arr[i in 0..<(4 with assumedUnits("B"))] = (i with units("m")) with top_arr[0] = (0 with assumedUnits("B"));
out_port[0 with assumedUnits("B")] <- (1 with assumedUnits("B"));
(9 with assumedUnits("B"));

Point.step(p: int = (1 with assumedUnits("B"))) -> int = {
    nested_fn(k: int) -> int = k with assumedUnits("B");
    m = p.foo(2 with assumedUnits("B"));
    p*.bump(3 with assumedUnits("B"));
    f1 = (p with assumedUnits("B")).x;
    f2 = (p with assumedUnits("B"))?.x;
    f3 = (p with assumedUnits("B"))::len;
    f4 = (p with assumedUnits("B")) ~add~ (1 with assumedUnits("B"));
    f5 = arr[0 with assumedUnits("B")];
    f6 = (p with assumedUnits("B")) is List(int with assumedUnits("B"));
    f7 = (0 with assumedUnits("B"))..<(5 with assumedUnits("B"));
    f8 = ((1 with assumedUnits("B")), [2 with assumedUnits("B")]);
    f9 = { a: (1 with assumedUnits("B")) };
    f10 = ({}, { 1 with assumedUnits("B") }, { (1 with assumedUnits("B")) -> (2 with assumedUnits("B")) });
    f11 = "val=${1 with assumedUnits("B")}";
    f12 = (z: int with units("m")) -> (z with assumedUnits("B"));
    f13 = (p with assumedUnits("B")) else #err -> (0 with assumedUnits("B"));
    f14 = match (p with assumedUnits("B")) {
        x where (x with assumedUnits("B")) > 0 -> (x with assumedUnits("B")),
        _ -> 0,
    };
    f15 = (p with assumedUnits("B")) with { x = (4 with assumedUnits("B")) };
    f16 = for i in (0..<(3 with assumedUnits("B"))) where (i with assumedUnits("B")) > 0 {
        i with assumedUnits("B")
    };
    f17 = loop {
        initial s: int with assumedUnits("B") = 0;
        initial a = 1;
        initial g[0 with assumedUnits("B")] = 2;
        local_arr[i in 0..<2] = (i with assumedUnits("B")) with local_arr[0] = 0;
        p_out[0] <- (1 with assumedUnits("B"));
        until (s with assumedUnits("B")) > 0;
        break;
    };
    m
} test {
    (1 with assumedUnits("B")) -> (2 with assumedUnits("B")),
}
"#;
    let parsed_w = parse_module(FileId(11), walk_src, &mut int);
    assert!(
        parsed_w.errors.is_empty(),
        "walk_src parse errors: {:?}",
        parsed_w.errors
    );
    let rep_w =
        check_ast_unit_annotations(&mut env, &parsed_w.arena, &parsed_w.top_decls, &mut int);
    assert!(
        rep_w.diagnostics.len() >= 30,
        "expected every nested assumedUnits across all composite AST forms to be diagnosed, got {} ({:?})",
        rep_w.diagnostics.len(),
        rep_w.diagnostics
    );
    assert!(
        rep_w
            .diagnostics
            .iter()
            .all(|d| d.code.0 == E_UNIT_ASSUMED_POSITION)
    );
    Ok(())
}

#[test]
fn r2_d6_register_user_reduction_preserves_stage_grade() -> TestRes {
    let sp = Span::synthetic();
    let mut reg = FacetRegistry::with_prelude();
    let ufc = UserFacetChecker::with_prelude(&reg);

    let meet_tbl: Vec<Option<u16>> = [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0, 1, 2, 3]
        .into_iter()
        .map(Some)
        .collect();
    let lat_parity = FiniteLattice::new(
        vec!["bot".into(), "even".into(), "odd".into(), "either".into()],
        3,
        vec![
            true, true, true, true, false, true, false, true, false, false, true, true, false,
            false, false, true,
        ],
        vec![0, 1, 2, 3, 1, 1, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3],
        Some(meet_tbl),
        None,
        None,
    )?;
    let lat_zero = FiniteLattice::chain(vec!["zero".into(), "any".into()])?;

    let mk_spec = |name: &str,
                   kind: FacetKind,
                   lat: FiniteLattice,
                   is_p: bool|
     -> Result<FiniteFacetSpec<i64>, Box<dyn Error>> {
        let def = FacetDef::new(FacetDefInput {
            name: name.into(),
            kind,
            transfer_class: TransferClass::EvidenceHint,
            lattice: lat,
            has_holds: kind == FacetKind::Evidence,
            printed_form: PrintedForm::With,
            targets: FacetTarget::VALUE,
            type_change: TypeChangeKind::Identity,
            removable: false,
            repeatable: false,
        })?;
        Ok(FiniteFacetSpec {
            def,
            values: vec![0, 1, 2, 3],
            domain_complete: true,
            holds: if kind == FacetKind::Evidence {
                Some(if is_p {
                    Box::new(|e, &x| match e {
                        0 => false,
                        1 => x % 2 == 0,
                        2 => x % 2 != 0,
                        _ => true,
                    })
                } else {
                    Box::new(|e, &x| if e == 0 { x == 0 } else { true })
                })
            } else {
                None
            },
            eval_unary: Box::new(|_, &x| x),
            eval_binary: Box::new(|_, &x, &y| x + y),
            transfer_unary: Box::new(|_, e| e),
            transfer_binary: Box::new(|_, _, _| 1),
            project1: None,
            project2: None,
            shares: None,
        })
    };

    let p_ev = mk_spec("r2EvParity", FacetKind::Evidence, lat_parity.clone(), true)?;
    let z_ev = mk_spec("r2EvZero", FacetKind::Evidence, lat_zero.clone(), false)?;
    let p_hint = mk_spec("r2HintParity", FacetKind::Hint, lat_parity, true)?;
    let p_ev_id = reg.register_facet(p_ev.def.clone())?;
    let z_ev_id = reg.register_facet(z_ev.def.clone())?;
    let p_hint_id = reg.register_facet(p_hint.def.clone())?;

    let mk_red = |name: &str, of_id, from_id| {
        ReductionDef::new(ReductionDefInput {
            name: name.into(),
            of: of_id,
            from: from_id,
            of_len: 4,
            from_len: 2,
            // reduce(bot,*)=bot; reduce(even,*)=even; reduce(odd,zero)=bot; reduce(odd,any)=odd;
            // reduce(either,zero)=even; reduce(either,any)=either
            table: vec![0, 0, 1, 1, 0, 2, 1, 3],
        })
    };
    let mk_stage = |name: &str, is_ev: bool, grade: ProofGrade| CheckerStageProfile {
        name: name.into(),
        is_evidence: is_ev,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: grade,
        span: sp,
    };

    // 6a. Assumed stage grade MUST NOT upgrade to CheckedExhaustive:
    let (_, g_assumed) = ufc
        .register_user_reduction(
            &mut reg,
            mk_red("red_assumed", p_ev_id, z_ev_id)?,
            &p_ev,
            &z_ev,
            &mk_stage("red_assumed", true, ProofGrade::Assumed),
        )
        .map_err(|ds| ds[0].headline.clone())?;
    assert_eq!(g_assumed, ProofGrade::Assumed);
    assert!(!evidence_licenses_rewrite(g_assumed));

    // 6b. Unproved stage grade MUST NOT upgrade to CheckedExhaustive:
    let (_, g_unproved) = ufc
        .register_user_reduction(
            &mut reg,
            mk_red("red_unproved", p_ev_id, z_ev_id)?,
            &p_ev,
            &z_ev,
            &mk_stage("red_unproved", true, ProofGrade::Unproved),
        )
        .map_err(|ds| ds[0].headline.clone())?;
    assert_eq!(g_unproved, ProofGrade::Unproved);
    assert!(!evidence_licenses_rewrite(g_unproved));

    // 6c. Anti-bypass: `is_evidence: false` with `Assumed` stage on `#evidence` target STILL returns Assumed:
    let (_, g_bypass) = ufc
        .register_user_reduction(
            &mut reg,
            mk_red("red_bypass", p_ev_id, z_ev_id)?,
            &p_ev,
            &z_ev,
            &mk_stage("red_bypass", false, ProofGrade::Assumed),
        )
        .map_err(|ds| ds[0].headline.clone())?;
    assert_eq!(g_bypass, ProofGrade::Assumed);
    assert!(!evidence_licenses_rewrite(g_bypass));

    // 6d. Positive controls: Proved `#evidence` -> CheckedExhaustive (licenses rewrite); `#hint` -> Proved:
    let (_, g_ok) = ufc
        .register_user_reduction(
            &mut reg,
            mk_red("red_proved", p_ev_id, z_ev_id)?,
            &p_ev,
            &z_ev,
            &mk_stage("red_proved", true, ProofGrade::Proved),
        )
        .map_err(|ds| ds[0].headline.clone())?;
    assert_eq!(g_ok, ProofGrade::CheckedExhaustive);
    assert!(evidence_licenses_rewrite(g_ok));

    let (_, g_hint) = ufc
        .register_user_reduction(
            &mut reg,
            mk_red("red_hint", p_hint_id, z_ev_id)?,
            &p_hint,
            &z_ev,
            &mk_stage("red_hint", false, ProofGrade::Proved),
        )
        .map_err(|ds| ds[0].headline.clone())?;
    assert_eq!(g_hint, ProofGrade::Proved);
    Ok(())
}
