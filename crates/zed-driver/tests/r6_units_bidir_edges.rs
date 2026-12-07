//! Exhaustive bidirectional evaluator, deep-iterative stress, surface AST
//! bridge, and user-facet edge-case tests (`R6-01a/unit-check`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::unit_check::{
    BinaryUnitOp, CmpKind, ConstNumericVal, E_UNIT_USER_FACET_LAW, FacetReadStage, GradedUnit,
    NumericKind, PolyParamSpec, PolyUnitType, PolyUnitUnifier, QuantityType, RescaleSite,
    TernaryUnitOp, UnaryUnitOp, UnitArena, UnitCheckContext, UnitCheckEnv, UnitCheckMode, UnitExpr,
    UnitExprId, UnitFnDecl, UnitFnParam, UnitFnParamDecl, UnitFnSig, UnitOrigin, UnitStructField,
    UnitStructSig, UserFacetChecker, check_ast_unit_annotations, check_unit_expr,
    check_unit_fn_decl,
};
use zed_check::{CheckerStageProfile, FiniteFacetSpec, ProofGrade};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{
    FacetArg, FacetDef, FacetDefInput, FacetKind, FacetRegistry, FacetSet, FacetTarget,
    FiniteLattice, PrintedForm, ReductionDef, ReductionDefInput, TransferClass, TypeChangeKind,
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
    num: NumericKind,
    text: &str,
) -> Result<QuantityType, Box<dyn Error>> {
    let u = env
        .resolve_unit_text(text, int, Span::synthetic())
        .map_err(|d| d.headline)?;
    Ok(QuantityType::strict(num, u, UnitOrigin::Written))
}

#[test]
fn bidir_all_variants_deep_iterative_chain_and_ast_edges() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let mut arena = UnitArena::new();
    let mut ctx = UnitCheckContext::default();

    let fn_add_b = int.intern("take_bytes");
    let p_b = int.intern("b");
    let u_b = env
        .resolve_unit_text("B", &mut int, sp)
        .map_err(|d| d.headline)?;
    let u_m = env
        .resolve_unit_text("m", &mut int, sp)
        .map_err(|d| d.headline)?;
    ctx.fns.insert(
        fn_add_b,
        UnitFnSig {
            name: fn_add_b,
            params: vec![UnitFnParam {
                name: p_b,
                numeric: NumericKind::Int,
                unit: Some(GradedUnit::assumed(u_b.clone())),
            }],
            ret_numeric: NumericKind::Int,
            ret_unit: Some(GradedUnit::assumed(u_b.clone())),
        },
    );
    let poly_id = int.intern("poly_id");
    let mut up = PolyUnitUnifier::new();
    let vi = up.fresh_var();
    let p_scheme = up
        .generalize_scheme(
            &env,
            poly_id,
            vec![PolyParamSpec {
                name: p_b,
                numeric: NumericKind::Int,
                unit: PolyUnitType::var(vi),
                assumed: false,
            }],
            NumericKind::Int,
            PolyUnitType::var(vi),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;
    ctx.poly_fns.insert(poly_id, p_scheme);

    // Exercise EVERY UnitExpr variant:
    let l16 = arena.alloc(
        UnitExpr::Lit(QuantityType::unitless_const(ConstNumericVal::Int(
            Int::from(16),
        ))),
        sp,
    );
    let bit16 = arena.alloc(
        UnitExpr::WithUnits {
            inner: l16,
            unit_text: "bit".into(),
        },
        sp,
    );
    let to_b = arena.alloc(
        UnitExpr::To {
            inner: bit16,
            target_text: "B".into(),
        },
        sp,
    );
    let wo_b = arena.alloc(
        UnitExpr::WithoutUnits {
            inner: to_b,
            unit_text: "B".into(),
        },
        sp,
    );
    let neg_e = arena.alloc(
        UnitExpr::Unary {
            op: UnaryUnitOp::Neg,
            operand: wo_b,
        },
        sp,
    );
    let add_e = arena.alloc(
        UnitExpr::Binary {
            op: BinaryUnitOp::Add,
            lhs: neg_e,
            rhs: l16,
        },
        sp,
    );
    let call_c = arena.alloc(
        UnitExpr::CallConcrete {
            callee: fn_add_b,
            args: vec![add_e],
        },
        sp,
    );
    let call_p = arena.alloc(
        UnitExpr::CallPoly {
            callee: poly_id,
            args: vec![call_c],
        },
        sp,
    );
    let cmp_e = arena.alloc(
        UnitExpr::Cmp {
            op: CmpKind::Eq,
            lhs: call_p,
            rhs: to_b,
        },
        sp,
    );
    let tern_e = arena.alloc(
        UnitExpr::Ternary {
            op: TernaryUnitOp::Clamp,
            a: call_c,
            b: l16,
            c: l16,
        },
        sp,
    );
    let rng_e = arena.alloc(
        UnitExpr::Range {
            low: l16,
            high: tern_e,
        },
        sp,
    );
    let len_e = arena.alloc(
        UnitExpr::LenRefinement {
            len_expr: rng_e,
            bound_expr: l16,
        },
        sp,
    );
    let morph_e = arena.alloc(
        UnitExpr::MorphismIndex {
            key_numeric: NumericKind::Int,
            key_unit: GradedUnit::assumed(u_b.clone()),
            key_expr: l16,
        },
        sp,
    );
    let annot_e = arena.alloc(
        UnitExpr::AnnotArg {
            expected_numeric: NumericKind::Int,
            expected_unit: GradedUnit::assumed(u_b.clone()),
            arg_expr: bit16,
        },
        sp,
    );
    let if_e = arena.alloc(
        UnitExpr::If {
            cond: cmp_e,
            then_br: morph_e,
            else_br: annot_e,
        },
        sp,
    );
    let read_u = arena.alloc(UnitExpr::ReadUnits(if_e), sp);
    let interp_u = arena.alloc(UnitExpr::Interpolate(to_b), sp);
    let let_var = int.intern("tmp");
    let var_ref = arena.alloc(UnitExpr::Var(let_var), sp);
    let inner_let = arena.alloc(
        UnitExpr::Let {
            name: let_var,
            declared_units: Some("B".into()),
            declared_assumed: None,
            init: len_e,
            body: var_ref,
        },
        sp,
    );
    let outer_let = arena.alloc(
        UnitExpr::Let {
            name: let_var,
            declared_units: None,
            declared_assumed: None,
            init: read_u,
            body: inner_let,
        },
        sp,
    );
    let _ = interp_u;

    let res_outer = check_unit_expr(
        &mut env,
        &arena,
        &ctx,
        outer_let,
        &UnitCheckMode::Synth,
        &mut int,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        env.format_unit_base(&res_outer.ty.effective_unit(), &int),
        "B"
    );
    let res_interp = check_unit_expr(
        &mut env,
        &arena,
        &ctx,
        interp_u,
        &UnitCheckMode::Synth,
        &mut int,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(res_interp.interpolations[0].1, "2 B");

    // Check mode with rescale_site = Some vs None, and missing/unbound/unknown errors:
    let check_rescale_mode = UnitCheckMode::Check {
        expected_numeric: NumericKind::Int,
        expected_unit: Some(GradedUnit::assumed(u_b.clone())),
        rescale_site: Some(RescaleSite::Parameter),
    };
    assert!(check_unit_expr(&mut env, &arena, &ctx, bit16, &check_rescale_mode, &mut int).is_ok());
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            UnitExprId(99_999),
            &UnitCheckMode::Synth,
            &mut int
        )
        .is_err()
    );
    let bad_var = arena.alloc(UnitExpr::Var(int.intern("nope")), sp);
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            bad_var,
            &UnitCheckMode::Synth,
            &mut int
        )
        .is_err()
    );
    let bad_call_c = arena.alloc(
        UnitExpr::CallConcrete {
            callee: int.intern("unknown_fn"),
            args: vec![],
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            bad_call_c,
            &UnitCheckMode::Synth,
            &mut int
        )
        .is_err()
    );
    let bad_arity_c = arena.alloc(
        UnitExpr::CallConcrete {
            callee: fn_add_b,
            args: vec![],
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            bad_arity_c,
            &UnitCheckMode::Synth,
            &mut int
        )
        .is_err()
    );
    let bad_call_p = arena.alloc(
        UnitExpr::CallPoly {
            callee: int.intern("unknown_poly"),
            args: vec![],
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            bad_call_p,
            &UnitCheckMode::Synth,
            &mut int
        )
        .is_err()
    );
    let bad_struct = arena.alloc(
        UnitExpr::StructInit {
            struct_name: int.intern("NoStruct"),
            fields: vec![],
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            bad_struct,
            &UnitCheckMode::Synth,
            &mut int
        )
        .is_err()
    );
    let s_sym = int.intern("PairS");
    let f1 = int.intern("a");
    ctx.structs.insert(
        s_sym,
        UnitStructSig {
            name: s_sym,
            fields: vec![UnitStructField {
                name: f1,
                numeric: NumericKind::Int,
                unit: None,
            }],
        },
    );
    let bad_scount = arena.alloc(
        UnitExpr::StructInit {
            struct_name: s_sym,
            fields: vec![],
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            bad_scount,
            &UnitCheckMode::Synth,
            &mut int
        )
        .is_err()
    );
    let bad_sname = arena.alloc(
        UnitExpr::StructInit {
            struct_name: s_sym,
            fields: vec![(int.intern("wrong"), l16)],
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            bad_sname,
            &UnitCheckMode::Synth,
            &mut int
        )
        .is_err()
    );

    // Valid function declaration with strict & unitless params + assumed return:
    let good_decl = UnitFnDecl {
        name: int.intern("double_len"),
        params: vec![
            UnitFnParamDecl {
                name: p_b,
                numeric: NumericKind::Int,
                units_text: None,
                assumed_units_text: Some("B"),
                span: sp,
            },
            UnitFnParamDecl {
                name: int.intern("k"),
                numeric: NumericKind::Int,
                units_text: None,
                assumed_units_text: None,
                span: sp,
            },
        ],
        ret_numeric: NumericKind::Int,
        ret_units: None,
        ret_assumed: Some("B"),
        body: arena.alloc(UnitExpr::Var(p_b), sp),
        span: sp,
    };
    let checked_fn =
        check_unit_fn_decl(&mut env, &arena, &ctx, &good_decl, &mut int).map_err(|d| d.headline)?;
    assert_eq!(checked_fn.sig.params.len(), 2);

    // Deep iterative 2,500-node chain (zero stack overflow!):
    let mut deep_arena = UnitArena::new();
    let base_m = deep_arena.alloc(
        UnitExpr::Lit(QuantityType::strict(
            NumericKind::F64,
            u_m,
            UnitOrigin::Written,
        )),
        sp,
    );
    let mut cur = base_m;
    for _ in 0..2_500 {
        cur = deep_arena.alloc(
            UnitExpr::Binary {
                op: BinaryUnitOp::Add,
                lhs: cur,
                rhs: base_m,
            },
            sp,
        );
    }
    let deep_res = check_unit_expr(
        &mut env,
        &deep_arena,
        &UnitCheckContext::default(),
        cur,
        &UnitCheckMode::Synth,
        &mut int,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        env.format_unit_base(&deep_res.ty.effective_unit(), &int),
        "m"
    );

    // Extra bidir_finish branches: numeric mismatch in check mode, (None, None), (None, Some(1)),
    // (Some(assumed), None), and Interpolate on Rat / F64 / F32 / None!
    let bare_int = arena.alloc(UnitExpr::Lit(QuantityType::unitless(NumericKind::Int)), sp);
    let bare_f64 = arena.alloc(UnitExpr::Lit(QuantityType::unitless(NumericKind::F64)), sp);
    let mode_bare_int = UnitCheckMode::Check {
        expected_numeric: NumericKind::Int,
        expected_unit: None,
        rescale_site: None,
    };
    let mode_ass_b = UnitCheckMode::Check {
        expected_numeric: NumericKind::Int,
        expected_unit: Some(GradedUnit::assumed(u_b)),
        rescale_site: None,
    };
    assert!(check_unit_expr(&mut env, &arena, &ctx, bare_int, &mode_bare_int, &mut int).is_ok());
    assert!(check_unit_expr(&mut env, &arena, &ctx, bare_f64, &mode_bare_int, &mut int).is_err());
    assert!(check_unit_expr(&mut env, &arena, &ctx, bare_int, &mode_ass_b, &mut int).is_ok());
    let m_int_e = arena.alloc(
        UnitExpr::Lit(qty(&mut env, &mut int, NumericKind::Int, "m")?),
        sp,
    );
    let one_div = arena.alloc(
        UnitExpr::Binary {
            op: BinaryUnitOp::IntDiv,
            lhs: m_int_e,
            rhs: m_int_e,
        },
        sp,
    );
    assert!(check_unit_expr(&mut env, &arena, &ctx, one_div, &mode_bare_int, &mut int).is_ok());
    for q_val in [
        QuantityType::unitless_const(ConstNumericVal::Rat(
            Rat::new(Int::from(3), Int::from(2)).unwrap_or(Rat::zero()),
        )),
        QuantityType::unitless_const(ConstNumericVal::from_f64(1.5)),
        QuantityType::unitless_const(ConstNumericVal::from_f32(2.5)),
        QuantityType::unitless(NumericKind::Int),
    ] {
        let e = arena.alloc(UnitExpr::Lit(q_val), sp);
        let ie = arena.alloc(UnitExpr::Interpolate(e), sp);
        assert_eq!(
            check_unit_expr(&mut env, &arena, &ctx, ie, &UnitCheckMode::Synth, &mut int)
                .map_err(|d| d.headline)?
                .interpolations
                .len(),
            1
        );
    }

    // Surface AST bridge extra coverage (arrows, arrays, tuples, unions, diff, struct defaults, unary, binary, calls, @assumedUnits, non-unit annots):
    let ast_src = r#"
@pure
@units(123)
@assumedUnits("B")
bad_annot(
    x: [int with units("m")],
    y: (int with assumedUnits("B")) -> int,
    z: (int with units("m"), int with units(99)),
    w: (int with units("m")) | (int with units("s")),
    d: (int with units("m")) \ (int with units("s")),
) -> { a: int with assumedUnits("B") } = {
    v: int with units("m") with units("s") = if true { -(1 with units(99)) + f(2 with units()) } else { (2 with units("m")) };
    v with other(1);
    return v;
};
struct WithDef { len: int with assumedUnits("B") = 4 with units("B"), }
@assumedUnits("B")
top_bind: int = 1;
@units("m")
top_untyped = 1;
no_ret(p) = if true { u = p; u };
type BadAlias = int with assumedUnits("B");
"#;
    let parsed = parse_module(FileId(1), ast_src, &mut int);
    assert!(
        parsed.errors.is_empty(),
        "ast_src parse errors: {:?}",
        parsed.errors
    );
    let rep = check_ast_unit_annotations(&mut env, &parsed.arena, &parsed.top_decls, &mut int);
    assert!(rep.checked_facets >= 14);
    assert!(rep.diagnostics.len() >= 6);

    // UserFacetChecker edge coverage: unknown facet, unverified facet, Assumed evidence grade, duplicate facet name, bad reduction laws, unknown reduction target:
    let mut freg = FacetRegistry::with_prelude();
    let mut ufc = UserFacetChecker::with_prelude(&freg);
    assert!(
        ufc.record(freg.id_by_name("units").ok_or("units")?)
            .is_some()
    );
    assert_eq!(
        ufc.check_read_stage(&freg, "missingFacet", FacetReadStage::CompileTime, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_USER_FACET_LAW)
    );
    assert_eq!(
        ufc.check_without_facet(
            &freg,
            &mut FacetSet::new(),
            "missingFacet",
            &FacetArg::Unit,
            false,
            sp
        )
        .err()
        .map(|d| d.code.0),
        Some(E_UNIT_USER_FACET_LAW)
    );

    let lat2 = FiniteLattice::chain(vec!["lo".into(), "hi".into()])?;
    let unverified_def = FacetDef::new(FacetDefInput {
        name: "unverifiedDirect".into(),
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        lattice: lat2.clone(),
        has_holds: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?;
    let _ = freg.register_facet(unverified_def)?;
    assert_eq!(
        ufc.check_read_stage(&freg, "unverifiedDirect", FacetReadStage::CompileTime, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_USER_FACET_LAW)
    );

    let ev_ass_def = FacetDef::new(FacetDefInput {
        name: "assumedEv".into(),
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        lattice: lat2.clone(),
        has_holds: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?;
    let ev_ass_spec = FiniteFacetSpec {
        def: ev_ass_def,
        values: vec![0_i64, 1],
        domain_complete: true,
        holds: Some(Box::new(|e, &x| if e == 0 { x == 0 } else { true })),
        eval_unary: Box::new(|_, &x| x),
        eval_binary: Box::new(|_, &x, &y| x + y),
        transfer_unary: Box::new(|_, _| 1),
        transfer_binary: Box::new(|_, _, _| 1),
        project1: None,
        project2: None,
        shares: None,
    };
    let ass_stage = CheckerStageProfile {
        name: "assumedEv".into(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Assumed,
        span: sp,
    };
    let ev_rec = ufc
        .register_user_facet(&mut freg, &ev_ass_spec, &ass_stage)
        .map_err(|d| format!("{d:?}"))?;
    assert!(!ev_rec.licenses_rewrite && ev_rec.grade == ProofGrade::Assumed);

    let hint_def = FacetDef::new(FacetDefInput {
        name: "myHint".into(),
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        lattice: lat2.clone(),
        has_holds: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?;
    let hint_spec = FiniteFacetSpec {
        def: hint_def,
        values: Vec::<i64>::new(),
        domain_complete: false,
        holds: None,
        eval_unary: Box::new(|_, &x| x),
        eval_binary: Box::new(|_, &x, &y| x + y),
        transfer_unary: Box::new(|_, _| 1),
        transfer_binary: Box::new(|_, _, _| 1),
        project1: None,
        project2: None,
        shares: None,
    };
    let h_stage = CheckerStageProfile {
        name: "myHint".into(),
        is_evidence: false,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Proved,
        span: sp,
    };
    let h_rec = ufc
        .register_user_facet(&mut freg, &hint_spec, &h_stage)
        .map_err(|d| format!("{d:?}"))?;
    assert!(!h_rec.licenses_rewrite && !h_rec.enters_value_equality);
    let dup_def = FacetDef::new(FacetDefInput {
        name: "myHint".into(),
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        lattice: lat2,
        has_holds: false,
        printed_form: PrintedForm::Annotation,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?;
    let dup_spec = FiniteFacetSpec {
        def: dup_def,
        values: Vec::<i64>::new(),
        domain_complete: false,
        holds: None,
        eval_unary: Box::new(|_, &x| x),
        eval_binary: Box::new(|_, &x, &y| x + y),
        transfer_unary: Box::new(|_, _| 1),
        transfer_binary: Box::new(|_, _, _| 1),
        project1: None,
        project2: None,
        shares: None,
    };
    assert!(
        ufc.register_user_facet(&mut freg, &dup_spec, &h_stage)
            .is_err()
    );

    let non_mono = ReductionDef::new(ReductionDefInput {
        name: "bad_non_mono".into(),
        of: h_rec.id,
        from: h_rec.id,
        of_len: 2,
        from_len: 2,
        table: vec![1, 0, 1, 1],
    })?;
    assert!(
        ufc.register_user_reduction(&mut freg, non_mono, &hint_spec, &hint_spec, &h_stage)
            .is_err()
    );
    let non_red = ReductionDef::new(ReductionDefInput {
        name: "bad_non_reductive".into(),
        of: h_rec.id,
        from: h_rec.id,
        of_len: 2,
        from_len: 2,
        table: vec![1, 1, 1, 1],
    })?;
    let nr_err = ufc
        .register_user_reduction(&mut freg, non_red, &hint_spec, &hint_spec, &h_stage)
        .err()
        .ok_or("non-reductive")?;
    assert_eq!(nr_err[0].code.0, E_UNIT_USER_FACET_LAW);
    let mut empty_reg = FacetRegistry::empty();
    let valid_red = ReductionDef::new(ReductionDefInput {
        name: "unreg_target".into(),
        of: h_rec.id,
        from: h_rec.id,
        of_len: 2,
        from_len: 2,
        table: vec![0, 0, 0, 1],
    })?;
    assert!(
        ufc.register_user_reduction(&mut empty_reg, valid_red, &hint_spec, &hint_spec, &h_stage)
            .is_err()
    );
    Ok(())
}

#[test]
fn bidir_finish_and_ast_bridge_error_propagation_edges() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();
    let mut arena = UnitArena::new();
    let mut ctx = UnitCheckContext::default();
    let u_b = env
        .resolve_unit_text("B", &mut int, sp)
        .map_err(|d| d.headline)?;
    let fn_unitless = int.intern("ret_bare");
    ctx.fns.insert(
        fn_unitless,
        UnitFnSig {
            name: fn_unitless,
            params: vec![],
            ret_numeric: NumericKind::Int,
            ret_unit: None,
        },
    );
    let call_bare = arena.alloc(
        UnitExpr::CallConcrete {
            callee: fn_unitless,
            args: vec![],
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            call_bare,
            &UnitCheckMode::Synth,
            &mut int
        )
        .map_err(|d| d.headline)?
        .ty
        .is_unitless()
    );

    // If with both branches carrying assumedUnits preserves assumed bit:
    let q_ass = QuantityType::assumed(NumericKind::Int, u_b.clone(), UnitOrigin::Derived);
    let e_a1 = arena.alloc(UnitExpr::Lit(q_ass.clone()), sp);
    let e_a2 = arena.alloc(UnitExpr::Lit(q_ass), sp);
    let e_if_ass = arena.alloc(
        UnitExpr::If {
            cond: call_bare,
            then_br: e_a1,
            else_br: e_a2,
        },
        sp,
    );
    assert!(
        check_unit_expr(
            &mut env,
            &arena,
            &ctx,
            e_if_ass,
            &UnitCheckMode::Synth,
            &mut int
        )
        .map_err(|d| d.headline)?
        .ty
        .is_assumed()
    );

    // Exercise error propagation across every post-order finish step:
    let e_m = arena.alloc(
        UnitExpr::Lit(qty(&mut env, &mut int, NumericKind::F64, "m")?),
        sp,
    );
    let e_s = arena.alloc(
        UnitExpr::Lit(qty(&mut env, &mut int, NumericKind::F64, "s")?),
        sp,
    );
    let e_c = arena.alloc(
        UnitExpr::Lit(qty(&mut env, &mut int, NumericKind::F64, "°C")?),
        sp,
    );
    let failing = [
        arena.alloc(
            UnitExpr::WithUnits {
                inner: e_m,
                unit_text: "s".into(),
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::WithoutUnits {
                inner: e_m,
                unit_text: "s".into(),
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::To {
                inner: e_m,
                target_text: "s".into(),
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::Unary {
                op: UnaryUnitOp::Neg,
                operand: e_c,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::Binary {
                op: BinaryUnitOp::Add,
                lhs: e_m,
                rhs: e_s,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::Cmp {
                op: CmpKind::Eq,
                lhs: e_m,
                rhs: e_s,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::Ternary {
                op: TernaryUnitOp::Clamp,
                a: e_m,
                b: e_s,
                c: e_m,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::Range {
                low: e_m,
                high: e_s,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::LenRefinement {
                len_expr: e_m,
                bound_expr: e_s,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::If {
                cond: call_bare,
                then_br: e_m,
                else_br: e_s,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::MorphismIndex {
                key_numeric: NumericKind::Int,
                key_unit: GradedUnit::strict(u_b.clone()),
                key_expr: e_m,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::AnnotArg {
                expected_numeric: NumericKind::Int,
                expected_unit: GradedUnit::strict(u_b),
                arg_expr: e_m,
            },
            sp,
        ),
        arena.alloc(
            UnitExpr::Let {
                name: int.intern("bad_let"),
                declared_units: None,
                declared_assumed: Some("B".into()),
                init: call_bare,
                body: call_bare,
            },
            sp,
        ),
    ];
    for bad_id in failing {
        assert!(
            check_unit_expr(
                &mut env,
                &arena,
                &ctx,
                bad_id,
                &UnitCheckMode::Synth,
                &mut int
            )
            .is_err()
        );
    }

    // Exercise ast_bridge Decl::Import, non-unit TypeFacet `with order(#asc)`, and Stmt::While:
    let extra_ast = r#"
import foo.bar;
f(x: int with order(#asc) with units("m")) -> int = {
    while true;
    x
};
"#;
    let parsed = parse_module(FileId(2), extra_ast, &mut int);
    let rep = check_ast_unit_annotations(&mut env, &parsed.arena, &parsed.top_decls, &mut int);
    assert_eq!(rep.checked_facets, 1);
    assert!(rep.diagnostics.is_empty());
    Ok(())
}
