//! End-to-end `R6-01a/unit-check` polymorphic Gaussian unification, bidirectional
//! checker, surface AST bridge, user-facet law integration (`§2.1–§2.5`), and
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::unit_check::{
    CmpKind, ConstNumericVal, E_UNIT_ASSUMED_POSITION, E_UNIT_INVALID_TEXT, E_UNIT_MISMATCH,
    E_UNIT_POLYMORPHIC_ERROR, E_UNIT_USER_FACET_LAW, FacetReadStage, GradedUnit, NumericKind,
    PolyParamSpec, PolyUnitType, PolyUnitUnifier, QuantityType, RescaleSite, UnitArena,
    UnitCheckContext, UnitCheckEnv, UnitCheckMode, UnitExpr, UnitFnDecl, UnitOrigin,
    UnitStructField, UnitStructSig, UnitTerm, UserFacetChecker, check_arg_rescale,
    check_ast_unit_annotations, check_explicit_to, check_unit_comparison, check_unit_expr,
    check_unit_fn_decl, instantiate_poly_call,
};
use zed_check::{
    AttachmentResolution, CheckerStageProfile, E_FACET_CHECKER_STAGE, E_FACET_INVALID_WITHOUT,
    E_FACET_LAW_VIOLATION, FiniteFacetSpec, ProofGrade,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::{
    FacetArg, FacetAttachment, FacetDef, FacetDefInput, FacetKind, FacetOpBinary, FacetOpUnary,
    FacetOrigin, FacetRegistry, FacetSet, FacetTarget, FiniteLattice, PrintedForm, ReductionDef,
    ReductionDefInput, TransferClass, TypeArena, TypeChangeKind,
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
    Ok(QuantityType::strict(num, u, UnitOrigin::Written).with_written(text))
}

#[test]
fn polymorphic_unit_unification_bidir_checker_and_ast_bridge() -> TestRes {
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    // 1. Polymorphic `sq(x: u) -> u^2`, `rms(x: u) -> u^(1/2)`, `id(x: u) -> u`, `add_same(a: u, b: u) -> u`.
    let sq_sym = int.intern("sq");
    let rms_sym = int.intern("rms");
    let id_sym = int.intern("id");
    let add_sym = int.intern("add_same");
    let x_sym = int.intern("x");
    let y_sym = int.intern("y");

    let mut u_sq = PolyUnitUnifier::new();
    let v_x = u_sq.fresh_var();
    let v_out = u_sq.fresh_var();
    u_sq.constrain_mul(
        UnitTerm::var(v_out),
        &UnitTerm::var(v_x),
        &UnitTerm::var(v_x),
    );
    let sq_scheme = u_sq
        .generalize_scheme(
            &env,
            sq_sym,
            vec![PolyParamSpec {
                name: x_sym,
                numeric: NumericKind::F64,
                unit: PolyUnitType::var(v_x),
                assumed: false,
            }],
            NumericKind::F64,
            PolyUnitType::var(v_out),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;

    let mut u_rms = PolyUnitUnifier::new();
    let vr_x = u_rms.fresh_var();
    let vr_out = u_rms.fresh_var();
    u_rms.constrain_sqrt(UnitTerm::var(vr_out), &UnitTerm::var(vr_x));
    let rms_scheme = u_rms
        .generalize_scheme(
            &env,
            rms_sym,
            vec![PolyParamSpec {
                name: x_sym,
                numeric: NumericKind::F64,
                unit: PolyUnitType::var(vr_x),
                assumed: false,
            }],
            NumericKind::F64,
            PolyUnitType::var(vr_out),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;

    let mut u_id = PolyUnitUnifier::new();
    let vi = u_id.fresh_var();
    let id_scheme = u_id
        .generalize_scheme(
            &env,
            id_sym,
            vec![PolyParamSpec {
                name: x_sym,
                numeric: NumericKind::F64,
                unit: PolyUnitType::var(vi),
                assumed: false,
            }],
            NumericKind::F64,
            PolyUnitType::var(vi),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;

    let mut u_add = PolyUnitUnifier::new();
    let va = u_add.fresh_var();
    let vb = u_add.fresh_var();
    u_add.constrain_eq(UnitTerm::var(va), UnitTerm::var(vb));
    let add_scheme = u_add
        .generalize_scheme(
            &env,
            add_sym,
            vec![
                PolyParamSpec {
                    name: x_sym,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::var(va),
                    assumed: false,
                },
                PolyParamSpec {
                    name: y_sym,
                    numeric: NumericKind::F64,
                    unit: PolyUnitType::var(vb),
                    assumed: false,
                },
            ],
            NumericKind::F64,
            PolyUnitType::var(va),
            false,
            &int,
            sp,
        )
        .map_err(|d| d.headline)?;

    let q_m = qty(&mut env, &mut int, NumericKind::F64, "m")?;
    let q_km = qty(&mut env, &mut int, NumericKind::F64, "km")?;
    let q_m3 = qty(&mut env, &mut int, NumericKind::F64, "m^3")?;
    let q_c = qty(&mut env, &mut int, NumericKind::F64, "°C")?;
    let q_log_m = qty(&mut env, &mut int, NumericKind::F64, "log(m)")?;

    let sq_m = instantiate_poly_call(&env, &sq_scheme, std::slice::from_ref(&q_m), &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(
        env.format_unit_base(&sq_m.result.effective_unit(), &int),
        "m^2"
    );
    let rms_m3 =
        instantiate_poly_call(&env, &rms_scheme, &[q_m3], &int, sp).map_err(|d| d.headline)?;
    assert_eq!(
        env.format_unit_base(&rms_m3.result.effective_unit(), &int),
        "m^(3/2)"
    );
    // Pass-through `id(°C)` succeeds, `sq(°C)` rejected (`§4.10.3`), `id(log(m))` rejected (`§4.12.5`)!
    let id_c = instantiate_poly_call(&env, &id_scheme, std::slice::from_ref(&q_c), &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(
        env.format_unit_base(&id_c.result.effective_unit(), &int),
        "°C"
    );
    assert_eq!(
        instantiate_poly_call(&env, &sq_scheme, &[q_c], &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_POLYMORPHIC_ERROR)
    );
    assert_eq!(
        instantiate_poly_call(&env, &id_scheme, &[q_log_m], &int, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_POLYMORPHIC_ERROR)
    );
    // `add_same(km, m)` rejected (unit variables NEVER implicitly rescale per §4.7)!
    let add_km_m = instantiate_poly_call(&env, &add_scheme, &[q_km, q_m.clone()], &int, sp)
        .err()
        .ok_or("add_same(km, m)")?;
    assert_eq!(add_km_m.code.0, E_UNIT_POLYMORPHIC_ERROR);
    assert!(
        add_km_m
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == ".to(...)")
    );

    // 2. Bidirectional expression & function declaration checker (`UnitArena`):
    let mut arena = UnitArena::new();
    let mut ctx = UnitCheckContext::default();
    ctx.poly_fns.insert(sq_sym, sq_scheme);
    let s_name = int.intern("Packet");
    let bytes_f = int.intern("bytes");
    let u_byte = env
        .resolve_unit_text("B", &mut int, sp)
        .map_err(|d| d.headline)?;
    ctx.structs.insert(
        s_name,
        UnitStructSig {
            name: s_name,
            fields: vec![UnitStructField {
                name: bytes_f,
                numeric: NumericKind::Int,
                unit: Some(GradedUnit::assumed(u_byte.clone())),
            }],
        },
    );
    let lit16 = arena.alloc(
        UnitExpr::Lit(QuantityType::unitless_const(ConstNumericVal::Int(
            Int::from(16),
        ))),
        sp,
    );
    let bit16 = arena.alloc(
        UnitExpr::WithUnits {
            inner: lit16,
            unit_text: "bit".into(),
        },
        sp,
    );
    let pkt = arena.alloc(
        UnitExpr::StructInit {
            struct_name: s_name,
            fields: vec![(bytes_f, bit16)],
        },
        sp,
    );
    let checked_pkt = check_unit_expr(&mut env, &arena, &ctx, pkt, &UnitCheckMode::Synth, &mut int)
        .map_err(|d| d.headline)?;
    assert_eq!(checked_pkt.rescales.len(), 1);
    assert_eq!(
        checked_pkt.rescales[0].1.result.const_val,
        Some(ConstNumericVal::Int(Int::from(2)))
    );

    // Return value remains STRICT (returning km from `-> f64 with units("m")` is REJECTED)!
    let km_lit = arena.alloc(
        UnitExpr::Lit(qty(&mut env, &mut int, NumericKind::F64, "km")?),
        sp,
    );
    let bad_ret_fn = UnitFnDecl {
        name: int.intern("bad_ret"),
        params: vec![],
        ret_numeric: NumericKind::F64,
        ret_units: Some("m"),
        ret_assumed: None,
        body: km_lit,
        span: sp,
    };
    let ret_err = check_unit_fn_decl(&mut env, &arena, &ctx, &bad_ret_fn, &mut int)
        .err()
        .ok_or("strict return")?;
    assert_eq!(ret_err.code.0, E_UNIT_MISMATCH);
    assert!(
        ret_err
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == ".to(\"m\")")
    );

    // 3. Surface AST unit-facet bridge over real parsed Zed source:
    let src = r#"
@units("m")
height(t: f64 with units("s")) -> f64 with units("m") = t;

struct Buffer {
    len: int with assumedUnits("B"),
}

bad_alias: int with assumedUnits("B") = 3;
bad_expr() -> int = 3 with assumedUnits("B");
"#;
    let parsed = parse_module(FileId(0), src, &mut int);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let rep = check_ast_unit_annotations(&mut env, &parsed.arena, &parsed.top_decls, &mut int);
    assert_eq!(rep.forwarded_result_units, 1);
    assert_eq!(rep.diagnostics.len(), 2);
    assert!(
        rep.diagnostics
            .iter()
            .all(|d| d.code.0 == E_UNIT_ASSUMED_POSITION)
    );
    let _ = u_byte;
    Ok(())
}

#[test]
fn user_facet_law_integration_kind_ceilings_and_without_removability() -> TestRes {
    let mut reg = FacetRegistry::with_prelude();
    let mut checker = UserFacetChecker::with_prelude(&reg);
    let sp = Span::synthetic();

    // 1. Register & verify `parity` user `#evidence` facet with `#bottom` (`0=bot, 1=even, 2=odd, 3=either`, `§2.2`).
    let meet_tbl: Vec<Option<u16>> = [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0, 1, 2, 3]
        .into_iter()
        .map(Some)
        .collect();
    let parity_lat = FiniteLattice::new(
        vec![
            "bottom".into(),
            "even".into(),
            "odd".into(),
            "either".into(),
        ],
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
    let parity_def = FacetDef::new(FacetDefInput {
        name: "parity".into(),
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        lattice: parity_lat,
        has_holds: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?;
    let parity_spec = FiniteFacetSpec {
        def: parity_def,
        values: (-4..=4_i64).collect(),
        domain_complete: false,
        holds: Some(Box::new(|e, &x| match e {
            0 => false,
            1 => x.rem_euclid(2) == 0,
            2 => x.rem_euclid(2) == 1,
            _ => true,
        })),
        eval_unary: Box::new(|op, &x| match op {
            FacetOpUnary::Neg => -x,
            FacetOpUnary::Abs => x.abs(),
            FacetOpUnary::Not => !x,
        }),
        eval_binary: Box::new(|op, &x, &y| match op {
            FacetOpBinary::Add => x + y,
            FacetOpBinary::Sub => x - y,
            FacetOpBinary::Mul => x * y,
            FacetOpBinary::Div => {
                if y == 0 {
                    0
                } else {
                    x / y
                }
            }
            FacetOpBinary::Mod => {
                if y == 0 {
                    0
                } else {
                    x.rem_euclid(y)
                }
            }
            FacetOpBinary::And => x & y,
            FacetOpBinary::Or => x | y,
        }),
        transfer_unary: Box::new(|op, a| {
            if a == 0 {
                0
            } else if op == FacetOpUnary::Not {
                match a {
                    1 => 2,
                    2 => 1,
                    _ => 3,
                }
            } else {
                a
            }
        }),
        transfer_binary: Box::new(|op, a, b| {
            if a == 0 || b == 0 {
                0
            } else {
                match op {
                    FacetOpBinary::Add | FacetOpBinary::Sub => {
                        if a == 3 || b == 3 {
                            3
                        } else if a == b {
                            1
                        } else {
                            2
                        }
                    }
                    FacetOpBinary::Mul => {
                        if a == 1 || b == 1 {
                            1
                        } else if a == 2 && b == 2 {
                            2
                        } else {
                            3
                        }
                    }
                    _ => 3,
                }
            }
        }),
        project1: None,
        project2: None,
        shares: None,
    };
    let ok_stage = CheckerStageProfile {
        name: "parity".into(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::CheckedExhaustive,
        span: sp,
    };
    let rec = checker
        .register_user_facet(&mut reg, &parity_spec, &ok_stage)
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(rec.grade, ProofGrade::Unproved);
    assert!(!rec.licenses_rewrite && !rec.enters_value_equality && rec.compile_time_only_read);

    // Runtime `::parity` read rejected; compile-time `::parity` read accepted!
    assert!(
        checker
            .check_read_stage(&reg, "parity", FacetReadStage::CompileTime, sp)
            .is_ok()
    );
    assert_eq!(
        checker
            .check_read_stage(&reg, "parity", FacetReadStage::Runtime, sp)
            .err()
            .map(|d| d.code.0),
        Some(E_UNIT_USER_FACET_LAW)
    );
    // `#semantic` kind ceiling (`units` enters equality, never licenses rewrites; `order` does not enter equality).
    let units_rec = checker
        .check_read_stage(&reg, "units", FacetReadStage::Runtime, sp)
        .map_err(|d| d.headline)?;
    assert!(units_rec.enters_value_equality && !units_rec.licenses_rewrite && units_rec.removable);
    let order_rec = checker
        .check_read_stage(&reg, "order", FacetReadStage::Runtime, sp)
        .map_err(|d| d.headline)?;
    assert!(!order_rec.enters_value_equality && !order_rec.licenses_rewrite && order_rec.removable);
    let cost_rec = checker
        .check_read_stage(&reg, "cost", FacetReadStage::Runtime, sp)
        .map_err(|d| d.headline)?;
    assert!(!cost_rec.enters_value_equality && !cost_rec.licenses_rewrite && !cost_rec.removable);

    // 2. Reject `@fuel` checker-stage violation & unsound user evidence facet & non-reductive reduction!
    let fuel_stage = CheckerStageProfile {
        uses_fuel: true,
        ..ok_stage.clone()
    };
    let fuel_errs = checker
        .register_user_facet(&mut reg, &parity_spec, &fuel_stage)
        .err()
        .ok_or("fuel")?;
    assert_eq!(fuel_errs[0].code.0, E_FACET_CHECKER_STAGE);

    let bad_lat = FiniteLattice::chain(vec!["zero".into(), "any".into()])?;
    let bad_spec = FiniteFacetSpec {
        def: FacetDef::new(FacetDefInput {
            name: "badEv".into(),
            kind: FacetKind::Evidence,
            transfer_class: TransferClass::EvidenceHint,
            lattice: bad_lat,
            has_holds: true,
            printed_form: PrintedForm::With,
            targets: FacetTarget::VALUE,
            type_change: TypeChangeKind::Identity,
            removable: false,
            repeatable: false,
        })?,
        values: vec![0_i64, 1, 2],
        domain_complete: false,
        holds: Some(Box::new(|e, &x| if e == 0 { x == 0 } else { true })),
        eval_unary: Box::new(|_, &x| x),
        eval_binary: Box::new(|_, &x, &y| x + y),
        transfer_unary: Box::new(|_, _| 0), // UNSOUND: `x = 1` maps to `#zero`!
        transfer_binary: Box::new(|_, _, _| 1),
        project1: None,
        project2: None,
        shares: None,
    };
    let law_errs = checker
        .register_user_facet(&mut reg, &bad_spec, &ok_stage)
        .err()
        .ok_or("unsound")?;
    assert_eq!(law_errs[0].code.0, E_FACET_LAW_VIOLATION);

    // Valid sound + monotone + reductive reduction (`parity` from `isZero`) + fixpoint run:
    let zero_lat = FiniteLattice::chain(vec!["zero".into(), "any".into()])?;
    let zero_def = FacetDef::new(FacetDefInput {
        name: "isZero".into(),
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        lattice: zero_lat,
        has_holds: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })?;
    let zero_spec = FiniteFacetSpec {
        def: zero_def,
        values: (-4..=4_i64).collect(),
        domain_complete: false,
        holds: Some(Box::new(|e, &x| if e == 0 { x == 0 } else { true })),
        eval_unary: Box::new(|op, &x| match op {
            FacetOpUnary::Neg => -x,
            FacetOpUnary::Abs => x.abs(),
            FacetOpUnary::Not => !x,
        }),
        eval_binary: Box::new(|op, &x, &y| match op {
            FacetOpBinary::Add => x + y,
            FacetOpBinary::Sub => x - y,
            FacetOpBinary::Mul => x * y,
            FacetOpBinary::Div => {
                if y == 0 {
                    0
                } else {
                    x / y
                }
            }
            FacetOpBinary::Mod => {
                if y == 0 {
                    0
                } else {
                    x.rem_euclid(y)
                }
            }
            FacetOpBinary::And => x & y,
            FacetOpBinary::Or => x | y,
        }),
        transfer_unary: Box::new(|op, a| {
            if matches!(op, FacetOpUnary::Neg | FacetOpUnary::Abs) {
                a
            } else {
                1
            }
        }),
        transfer_binary: Box::new(|op, a, b| {
            if op == FacetOpBinary::Mul && (a == 0 || b == 0) {
                0
            } else {
                1
            }
        }),
        project1: None,
        project2: None,
        shares: Some(Box::new(|e| (e == 0).then_some(0))),
    };
    let z_rec = checker
        .register_user_facet(&mut reg, &zero_spec, &ok_stage)
        .map_err(|d| format!("{d:?}"))?;
    // rows: parity in {0=bottom, 1=even, 2=odd, 3=either}, cols: isZero in {0=zero, 1=any}
    let red_ok = ReductionDef::new(ReductionDefInput {
        name: "parity_from_zero".into(),
        of: rec.id,
        from: z_rec.id,
        of_len: 4,
        from_len: 2,
        table: vec![0, 0, 1, 1, 0, 2, 1, 3],
    })?;
    let (_rid, rgrade) = checker
        .register_user_reduction(&mut reg, red_ok, &parity_spec, &zero_spec, &ok_stage)
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(rgrade, ProofGrade::Unproved);
    let mut init = FastHashMap::default();
    init.insert(rec.id, 3); // #either
    init.insert(z_rec.id, 0); // #zero
    let rep = checker
        .run_reductions(&reg, &init, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(rep.state.get(&rec.id), Some(&1)); // refined to #even!

    // 3. `without` removability across ALL 24 prelude facets: ONLY `units`, `names`, `order` succeed!
    let all_prelude = [
        "units",
        "assumedUnits",
        "taint",
        "inexact",
        "precision",
        "order",
        "names",
        "reducer",
        "bits",
        "endian",
        "layout",
        "store",
        "mustConsume",
        "associative",
        "commutative",
        "idempotent",
        "injective",
        "cost",
        "fused",
        "memoized",
        "memoizationArena",
        "noalloc",
        "preallocated",
        "stack",
    ];
    let mut removable_passed = Vec::new();
    for fname in all_prelude {
        let fid = reg.id_by_name(fname).ok_or(fname)?;
        let mut fset = FacetSet::new();
        let arg = FacetArg::Str("v".into());
        fset.attach(
            &reg,
            FacetAttachment {
                facet_id: fid,
                arg: arg.clone(),
                origin: FacetOrigin::Written,
                site: None,
            },
            None,
        )?;
        let res = checker.check_without_facet(&reg, &mut fset, fname, &arg, false, sp);
        if res.is_ok() {
            removable_passed.push(fname);
        } else if fname == "taint" {
            let err = res.err().ok_or("taint err")?;
            assert_eq!(err.code.0, E_FACET_INVALID_WITHOUT);
            assert!(
                err.repairs
                    .iter()
                    .any(|r| r.edits[0].replacement == "@sanitizer")
            );
        }
    }
    assert_eq!(removable_passed, vec!["units", "order", "names"]);

    // Curried function-result forwarding for `@units("m")`:
    let mut ty_arena = TypeArena::new();
    let inner_fn = ty_arena.func([ty_arena.f64_ty], ty_arena.f64_ty);
    let curried = ty_arena.func([ty_arena.f64_ty], inner_fn);
    let units_fid = reg.id_by_name("units").ok_or("units")?;
    let mut fset = FacetSet::new();
    let (att_res, _) = checker
        .check_attach_facet(
            &reg,
            &ty_arena,
            &mut fset,
            FacetAttachment {
                facet_id: units_fid,
                arg: FacetArg::Str("m".into()),
                origin: FacetOrigin::Written,
                site: None,
            },
            FacetTarget::FUNCTION,
            Some(curried),
            sp,
        )
        .map_err(|d| d.headline)?;
    assert_eq!(
        att_res,
        AttachmentResolution::ForwardedToResult {
            curried_depth: 2,
            result_type: ty_arena.f64_ty
        }
    );
    Ok(())
}

#[test]
fn r6_units_end_to_end_four_way_differential_parity() -> TestRes {
    // Verify checked compile-time unit plans match 4-way native execution bit-for-bit
    // (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, 0 compiler symbols, live_objects() == 0).
    let (mut env, mut int) = mk_env()?;
    let sp = Span::synthetic();

    let bit16 = qty(&mut env, &mut int, NumericKind::Int, "bit")?
        .with_const(ConstNumericVal::Int(Int::from(16)));
    let u_byte = env
        .resolve_unit_text("B", &mut int, sp)
        .map_err(|d| d.headline)?;
    let r16 = check_arg_rescale(
        &env,
        &bit16,
        Some(&GradedUnit::assumed(u_byte.clone())),
        NumericKind::Int,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    let gbit1 = qty(&mut env, &mut int, NumericKind::Int, "Gbit")?
        .with_const(ConstNumericVal::Int(Int::from(1)));
    let rg = check_arg_rescale(
        &env,
        &gbit1,
        Some(&GradedUnit::assumed(u_byte)),
        NumericKind::Int,
        false,
        RescaleSite::AnnotationArg,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    let bit3 = qty(&mut env, &mut int, NumericKind::Int, "bit")?
        .with_const(ConstNumericVal::Int(Int::from(3)));
    let c3 = check_explicit_to(&mut env, &bit3, "B", &mut int, sp).map_err(|d| d.headline)?;
    let bit7 = qty(&mut env, &mut int, NumericKind::Int, "bit")?
        .with_const(ConstNumericVal::Int(Int::from(7)));
    let byte1 = qty(&mut env, &mut int, NumericKind::Int, "B")?
        .with_const(ConstNumericVal::Int(Int::from(1)));
    let cmp_7_1 = check_unit_comparison(&env, &bit7, &byte1, CmpKind::Lt, &int, sp)
        .map_err(|d| d.headline)?;
    let c20 = qty(&mut env, &mut int, NumericKind::F64, "°C")?
        .with_const(ConstNumericVal::from_f64(20.0));
    let u_kel = env
        .resolve_unit_text("K", &mut int, sp)
        .map_err(|d| d.headline)?;
    let r_k = check_arg_rescale(
        &env,
        &c20,
        Some(&GradedUnit::strict(u_kel)),
        NumericKind::F64,
        false,
        RescaleSite::Parameter,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;

    assert_eq!(
        r16.result.const_val,
        Some(ConstNumericVal::Int(Int::from(2)))
    );
    assert_eq!(
        rg.result.const_val,
        Some(ConstNumericVal::Int(Int::from(125_000_000)))
    );
    assert_eq!(
        c3.result.const_val,
        Some(ConstNumericVal::Int(Int::from(1)))
    );
    assert_eq!(cmp_7_1.folded_bool, Some(true));
    assert_eq!(
        r_k.result.const_val,
        Some(ConstNumericVal::from_f64(293.15))
    );

    let src = r#"
bit_to_byte_ceil(bits: int) -> int = (bits + 7) div 8;
gbit_to_byte(gbits: int) -> int = gbits * 125000000;
bit_lt_byte(bits: int, bytes: int) -> bool = bits < bytes * 8;
celsius_to_kelvin(c: f64) -> f64 = c + 273.15;
celsius_diff(hi: f64, lo: f64) -> f64 = hi - lo;
sq_f64(x: f64) -> f64 = x * x;

main() -> (int, int, int, bool, bool, f64, f64, f64) = {
    local b16 = 16 div 8;
    local bg1 = gbit_to_byte(1);
    local b3_ceil = bit_to_byte_ceil(3);
    local lt_7_1 = bit_lt_byte(7, 1);
    local lt_8_1 = bit_lt_byte(8, 1);
    local k20 = celsius_to_kelvin(20.0);
    local dk = celsius_diff(100.0, 20.0);
    local area = sq_f64(3.5);
    (b16, bg1, b3_ceil, lt_7_1, lt_8_1, k20, dk, area)
};
"#;
    let rep = verify_differential("r6_units_4way", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(
        rep.aot_canonical
            .contains("int:2,int:125000000,int:1,bool:true,bool:false")
    );
    assert!(
        rep.aot_canonical
            .contains(&format!("f64:{:#018x}", 293.15_f64.to_bits()))
    );
    assert!(
        rep.aot_canonical
            .contains(&format!("f64:{:#018x}", 80.0_f64.to_bits()))
    );
    assert!(
        rep.aot_canonical
            .contains(&format!("f64:{:#018x}", 12.25_f64.to_bits()))
    );
    // Also check negative parse error repair code sanity:
    let bad_u = env
        .resolve_unit_text("m2", &mut int, sp)
        .err()
        .ok_or("m2")?;
    assert_eq!(bad_u.code.0, E_UNIT_INVALID_TEXT);
    assert!(
        bad_u
            .repairs
            .iter()
            .any(|r| r.edits[0].replacement == "\"m^2\"")
    );
    Ok(())
}
