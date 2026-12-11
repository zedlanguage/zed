//! Phase C Chunk 2 regression tests for all confirmed `zed-domains` fixes:
//! 1. Coupled UTVPI + non-UTVPI unsatisfiable systems fail closed (`StructuralRefusal`)
//!    instead of converging to a false fixpoint and returning `Ok(ShapeSolution)`.
//! 2. Stale `"9-entry"` refusal string updated to `"10-entry"`.
//! 3. Singleton `KeyExpr::Tuple([e])` delegates to `check_expr_for_active` and wraps
//!    collision outputs accurately.
//! 4. `KeyExpr::Div` rejects `divisor == 0` with `DomainRefusal::invalid_constraint`,
//!    keeps negative Euclidean divisors sound, and evaluates deep `KeyExpr` iteratively.
//! 5. Aliased logarithmic units emit `UnitError::LogUnitInCompound` (not `PointUnitInCompound`)
//!    and nested `log(lm)` / `log2(lm)` fails closed instead of silently dropping inner `log`.
//! 6. `is_unit_alpha` enforces exact Unicode General Category `L` (rejecting `Other_Alphabetic`
//!    marks and supplementary `Nl` numerals), and `collapse_slash_spaces` runs in linear time.
//! 7. `exact_log_base_rat` collapses perfect fractional radicals on `Int`/`Rat` natural log.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_domains::injective::{
    CatalogEntry, FacetProofGrade, InjectivityOutcome, KeyDomain, KeyExpr, PieceBranch, WitnessVal,
    check_injective,
};
use zed_domains::shapes::{ShapeError, ShapeUnifier, SizeExpr};
use zed_domains::units::{UnitDef, UnitError, UnitRegistry, parse_unit_text};
use zed_domains::units_affine::{ConversionTransform, NumericKind, plan_explicit_conversion};
use zed_domains::{CmpOp, Congruence, IntDomain, Interval, RefusalKind};
use zed_intern::Interner;
use zed_num::{Int, Rat};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn shapes_coupled_utvpi_and_linear_false_fixpoint_fails_closed() -> TestRes {
    // Mathematically UNSAT over reals and integers:
    //   x + y >= 2, y + z >= 2, z + x >= 2  =>  2(x + y + z) >= 6
    //   2x + 2y + 2z <= 5                   =>  contradiction!
    // Without feeding UTVPI constraints of mixed components into AcyclicLinearSolver,
    // both solvers stop narrowing at [0, 2]^3 on iteration 2 and return Ok(ShapeSolution).
    let mut u = ShapeUnifier::new();
    let x = u.fresh_var();
    let y = u.fresh_var();
    let z = u.fresh_var();
    let ex = SizeExpr::var(x);
    let ey = SizeExpr::var(y);
    let ez = SizeExpr::var(z);
    u.add_cmp(&ex.add_expr(&ey), CmpOp::Ge, &SizeExpr::from_usize(2))?;
    u.add_cmp(&ey.add_expr(&ez), CmpOp::Ge, &SizeExpr::from_usize(2))?;
    u.add_cmp(&ez.add_expr(&ex), CmpOp::Ge, &SizeExpr::from_usize(2))?;
    let two_sum = SizeExpr::from_usize(2)
        .mul_expr(&ex)
        .add_expr(&SizeExpr::from_usize(2).mul_expr(&ey))
        .add_expr(&SizeExpr::from_usize(2).mul_expr(&ez));
    u.add_cmp(&two_sum, CmpOp::Le, &SizeExpr::from_usize(5))?;
    assert!(matches!(
        u.solve(),
        Err(ShapeError::StructuralRefusal { .. })
    ));

    // Disjoint pure-UTVPI cyclic component + disjoint acyclic linear component still solves exactly.
    let mut u2 = ShapeUnifier::new();
    let a = u2.fresh_var();
    let b = u2.fresh_var();
    let c = u2.fresh_var();
    let p = u2.fresh_var();
    let q = u2.fresh_var();
    u2.unify_size(
        0,
        &SizeExpr::var(a).add_expr(&SizeExpr::var(b)),
        &SizeExpr::from_usize(10),
    )?;
    u2.unify_size(
        1,
        &SizeExpr::var(b).add_expr(&SizeExpr::var(c)),
        &SizeExpr::from_usize(10),
    )?;
    u2.unify_size(
        2,
        &SizeExpr::var(c).add_expr(&SizeExpr::var(a)),
        &SizeExpr::from_usize(10),
    )?;
    u2.unify_size(
        3,
        &SizeExpr::from_usize(2)
            .mul_expr(&SizeExpr::var(p))
            .add_expr(&SizeExpr::from_usize(3).mul_expr(&SizeExpr::var(q))),
        &SizeExpr::from_usize(12),
    )?;
    u2.unify_size(4, &SizeExpr::var(p), &SizeExpr::from_usize(3))?;
    let sol = u2.solve()?;
    assert_eq!(sol.resolved_const(&SizeExpr::var(a)), Some(Int::from(5)));
    assert_eq!(sol.resolved_const(&SizeExpr::var(b)), Some(Int::from(5)));
    assert_eq!(sol.resolved_const(&SizeExpr::var(c)), Some(Int::from(5)));
    assert_eq!(sol.resolved_const(&SizeExpr::var(q)), Some(Int::from(2)));

    // Mixed acyclic tree (x + y == 10, 2y + 3z == 30, x == 4 -> y == 6, z == 6) solves cleanly.
    let mut u3 = ShapeUnifier::new();
    let mx = u3.fresh_var();
    let my = u3.fresh_var();
    let mz = u3.fresh_var();
    u3.unify_size(
        0,
        &SizeExpr::var(mx).add_expr(&SizeExpr::var(my)),
        &SizeExpr::from_usize(10),
    )?;
    u3.unify_size(
        1,
        &SizeExpr::from_usize(2)
            .mul_expr(&SizeExpr::var(my))
            .add_expr(&SizeExpr::from_usize(3).mul_expr(&SizeExpr::var(mz))),
        &SizeExpr::from_usize(30),
    )?;
    u3.unify_size(2, &SizeExpr::var(mx), &SizeExpr::from_usize(4))?;
    let sol3 = u3.solve()?;
    assert_eq!(sol3.resolved_const(&SizeExpr::var(my)), Some(Int::from(6)));
    assert_eq!(sol3.resolved_const(&SizeExpr::var(mz)), Some(Int::from(6)));

    // Non-singleton mixed acyclic tree + disjoint pure-UTVPI component (eq + ineq)
    // exercises `LinearSolution::Narrowed`, re-narrowing UTVPI, and pure-UTVPI skip paths.
    let mut u4 = ShapeUnifier::new();
    let x4 = u4.fresh_var();
    let y4 = u4.fresh_var();
    let z4 = u4.fresh_var();
    let a4 = u4.fresh_var();
    let b4 = u4.fresh_var();
    u4.unify_size(
        0,
        &SizeExpr::var(x4).add_expr(&SizeExpr::var(y4)),
        &SizeExpr::from_usize(10),
    )?;
    u4.unify_size(
        1,
        &SizeExpr::from_usize(2)
            .mul_expr(&SizeExpr::var(y4))
            .add_expr(&SizeExpr::from_usize(3).mul_expr(&SizeExpr::var(z4))),
        &SizeExpr::from_usize(15),
    )?;
    u4.unify_size(
        2,
        &SizeExpr::var(a4).add_expr(&SizeExpr::var(b4)),
        &SizeExpr::from_usize(8),
    )?;
    u4.add_cmp(
        &SizeExpr::var(a4).sub_expr(&SizeExpr::var(b4)),
        CmpOp::Le,
        &SizeExpr::from_usize(4),
    )?;
    let sol4 = u4.solve()?;
    assert_eq!(sol4.bounds(y4), Some(&Interval::from_i64(0, 6)));
    assert_eq!(sol4.bounds(x4), Some(&Interval::from_i64(4, 10)));
    Ok(())
}

#[test]
fn injective_singleton_tuple_zero_div_refusal_string_and_deep_eval() -> TestRes {
    let top = KeyDomain::Int(IntDomain::top());

    // 1. Catalog refusal string reports 10-entry catalog.
    let opaque = KeyExpr::Opaque {
        depends_on_value: true,
        depends_on_coords: vec![0],
    };
    match check_injective(&opaque, std::slice::from_ref(&top)) {
        InjectivityOutcome::Refused(r) => assert!(
            r.reason.contains("10-entry"),
            "expected 10-entry refusal text, got: {}",
            r.reason
        ),
        other => return Err(format!("expected Refused, got {other:?}").into()),
    }

    // 2. Singleton Tuple([x^3]) is proven StrictMonotone; Tuple([x^2]) yields wrapped Collision.
    let tup_cube = KeyExpr::Tuple(vec![KeyExpr::IntPow { coord: 0, exp: 3 }]);
    assert!(matches!(
        check_injective(&tup_cube, std::slice::from_ref(&top)),
        InjectivityOutcome::Proven(w) if w.entry == CatalogEntry::StrictMonotone
    ));
    let tup_sq = KeyExpr::Tuple(vec![KeyExpr::Tuple(vec![KeyExpr::IntPow {
        coord: 0,
        exp: 2,
    }])]);
    match check_injective(&tup_sq, std::slice::from_ref(&top)) {
        InjectivityOutcome::Collision(col) => {
            assert_eq!(
                col.shared_output,
                WitnessVal::Tuple(vec![WitnessVal::Tuple(vec![WitnessVal::Int(Int::one())])])
            );
        }
        other => return Err(format!("expected Collision, got {other:?}").into()),
    }

    // 3. Zero divisor in KeyExpr::Div returns InvalidConstraint refusal.
    let div_zero = KeyExpr::Div {
        inner: Box::new(KeyExpr::Coord(0)),
        divisor: Int::zero(),
    };
    match check_injective(&div_zero, std::slice::from_ref(&top)) {
        InjectivityOutcome::Refused(r) => {
            assert_eq!(
                r.domain_refusal.as_ref().map(|d| d.kind),
                Some(RefusalKind::InvalidConstraint)
            );
        }
        other => return Err(format!("expected InvalidConstraint refusal, got {other:?}").into()),
    }

    // 4. Deep KeyExpr check_tagged + eval_key_expr + witness_val_eq run iteratively on a 256 KiB stack.
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            // 4,000-deep nested Mod(Tag(...Coord(0)...)) with dropped coord 1 triggers
            // `dropped_coord_collision` -> `verify_collision_pair` -> `eval_key_expr` on all 4,000 layers.
            let mut deep = KeyExpr::Coord(0);
            for i in 0..4000u32 {
                deep = KeyExpr::Tag {
                    tag_id: i,
                    inner: Box::new(deep),
                };
            }
            let deep_tuple = KeyExpr::Tuple(vec![deep, KeyExpr::ConstInt(Int::from(7))]);
            let id01 = IntDomain::reduce(Interval::from_i64(0, 1), Congruence::top(), None)
                .unwrap_or_else(IntDomain::top);
            let dom = [KeyDomain::Int(id01.clone()), KeyDomain::Int(id01)];
            let out = check_injective(&deep_tuple, &dom);
            let is_col = matches!(out, InjectivityOutcome::Collision(_));
            // Tear down deep boxed structures iteratively before asserting so Drop never recurses on 256 KiB.
            if let KeyExpr::Tuple(mut elems) = deep_tuple {
                let mut cur = elems.drain(..).next();
                while let Some(KeyExpr::Tag { inner, .. }) = cur {
                    cur = Some(*inner);
                }
            }
            if let InjectivityOutcome::Collision(col) = out {
                let mut stack = vec![col.shared_output];
                while let Some(v) = stack.pop() {
                    match v {
                        WitnessVal::Tag { payload, .. } => stack.push(*payload),
                        WitnessVal::Tuple(xs) => stack.extend(xs),
                        _ => {}
                    }
                }
            }
            assert!(is_col, "expected deep dropped-coord Collision");
        })?;
    handle.join().map_err(|_| "deep eval thread panicked")?;

    // 5. VerifiedCall opaque_is_invariant exercises witness_val_eq mismatch branches
    //    (different Tag IDs, different Tuple lengths, different scalar values) AND
    //    component-product collision lifting exercises verify_collision_pair `!eq` rejection.
    let id_neg1_pos1 = IntDomain::reduce(Interval::from_i64(-1, 1), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top);
    let dom1 = [KeyDomain::Int(id_neg1_pos1)];
    for arg_expr in [
        KeyExpr::Piecewise {
            coord: 0,
            branches: vec![
                PieceBranch {
                    domain: Interval::from_i64(-1, 0),
                    expr: KeyExpr::ConstTag(1),
                },
                PieceBranch {
                    domain: Interval::from_i64(1, 1),
                    expr: KeyExpr::ConstTag(2),
                },
            ],
        },
        KeyExpr::Piecewise {
            coord: 0,
            branches: vec![
                PieceBranch {
                    domain: Interval::from_i64(-1, 0),
                    expr: KeyExpr::Tuple(vec![KeyExpr::ConstInt(Int::zero())]),
                },
                PieceBranch {
                    domain: Interval::from_i64(1, 1),
                    expr: KeyExpr::Tuple(vec![
                        KeyExpr::ConstInt(Int::zero()),
                        KeyExpr::ConstInt(Int::one()),
                    ]),
                },
            ],
        },
        KeyExpr::Tag {
            tag_id: 9,
            inner: Box::new(KeyExpr::Coord(0)),
        },
    ] {
        let tup_vc = KeyExpr::Tuple(vec![
            KeyExpr::IntPow { coord: 0, exp: 2 },
            KeyExpr::VerifiedCall {
                target_id: 1,
                args: vec![arg_expr],
                grade: FacetProofGrade::Unknown,
                bijective: false,
            },
        ]);
        assert!(matches!(
            check_injective(&tup_vc, &dom1),
            InjectivityOutcome::Refused(_)
        ));
    }
    let id_m2_p2 = IntDomain::reduce(Interval::from_i64(-2, 2), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top);
    let tup_non_collide = KeyExpr::Tuple(vec![
        KeyExpr::IntPow { coord: 0, exp: 2 },
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::from(3),
        },
    ]);
    assert!(matches!(
        check_injective(&tup_non_collide, &[KeyDomain::Int(id_m2_p2)]),
        InjectivityOutcome::Refused(_)
    ));

    // 6. Exercise eval_key_expr fail-closed error paths via dropped-coord Tuple verification:
    //    Mod by 0, Div by 0, non-int Mod/Div, out-of-range Coord, invalid BitSwizzle coord & width.
    let id01 = IntDomain::reduce(Interval::from_i64(0, 1), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top);
    let two_dom = [KeyDomain::Int(id01.clone()), KeyDomain::Int(id01)];
    for bad_inner in [
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::Coord(0)),
            modulus: Int::zero(),
        },
        KeyExpr::Div {
            inner: Box::new(KeyExpr::Coord(0)),
            divisor: Int::zero(),
        },
        KeyExpr::Mod {
            inner: Box::new(KeyExpr::ConstTag(1)),
            modulus: Int::from(3),
        },
        KeyExpr::Div {
            inner: Box::new(KeyExpr::ConstTag(1)),
            divisor: Int::from(3),
        },
        KeyExpr::Coord(9),
        KeyExpr::BitSwizzle {
            coord: 9,
            width_bits: 4,
            basis_masks: vec![1, 2, 4, 8],
            outer_affine: None,
        },
        KeyExpr::BitSwizzle {
            coord: 0,
            width_bits: 0,
            basis_masks: Vec::new(),
            outer_affine: None,
        },
    ] {
        let tup_bad = KeyExpr::Tuple(vec![bad_inner, KeyExpr::ConstInt(Int::one())]);
        assert!(matches!(
            check_injective(&tup_bad, &two_dom),
            InjectivityOutcome::Refused(_)
        ));
    }
    Ok(())
}

#[test]
fn units_log_in_compound_nested_log_alpha_category_and_radical_log() -> TestRes {
    let mut interner = Interner::new();
    let mut reg = UnitRegistry::new();
    reg.register_def(UnitDef::base("m"))?;
    reg.register_def(UnitDef::derived("lm", "log(m)"))?;
    reg.ensure_expanded(&mut interner)?;

    // 1. Logarithmic alias in compound, power, and nested log(...) fails closed with LogUnitInCompound.
    assert!(matches!(
        reg.resolve_text("lm*m", &mut interner),
        Err(UnitError::LogUnitInCompound { ref name }) if name == "lm"
    ));
    assert!(matches!(
        reg.resolve_text("lm m", &mut interner),
        Err(UnitError::LogUnitInCompound { ref name }) if name == "lm"
    ));
    assert!(matches!(
        reg.resolve_text("lm^2", &mut interner),
        Err(UnitError::LogUnitInCompound { ref name }) if name == "lm"
    ));
    assert!(matches!(
        reg.resolve_text("log(lm)", &mut interner),
        Err(UnitError::LogUnitInCompound { ref name }) if name == "lm"
    ));
    assert!(matches!(
        reg.resolve_text("log2(lm)", &mut interner),
        Err(UnitError::LogUnitInCompound { ref name }) if name == "lm"
    ));

    // Scaled declaration over a logarithmic alias also reports LogUnitInCompound.
    let mut reg_scaled = UnitRegistry::new();
    reg_scaled.register_def(UnitDef::base("m"))?;
    reg_scaled.register_def(UnitDef::derived("lm", "log(m)"))?;
    let mut slm = UnitDef::derived("slm", "lm");
    slm.factor = Rat::from_int(Int::from(2));
    reg_scaled.register_def(slm)?;
    assert!(matches!(
        reg_scaled.ensure_expanded(&mut interner),
        Err(UnitError::LogUnitInCompound { ref name }) if name == "slm"
    ));

    // 2. Exact Unicode General Category L: reject Other_Alphabetic & supplementary Nl, accept letters.
    for non_letter in [
        "\u{0345}",  // Mn combining Greek ypogegrammeni (Other_Alphabetic)
        "\u{093E}",  // Mc Devanagari vowel sign AA (Other_Alphabetic)
        "\u{10140}", // Nl Ancient Greek Acrophonic numeral
        "\u{12400}", // Nl Cuneiform numeric sign
        "\u{1F130}", // So Squared Latin Capital Letter A (Other_Alphabetic)
        "\u{2160}",  // Nl Roman numeral I
    ] {
        assert!(
            parse_unit_text(non_letter).is_err(),
            "expected non-letter `{non_letter:?}` to be rejected"
        );
    }
    for valid_letter in ["m", "μm", "Ω", "Å", "\u{2113}", "\u{2183}"] {
        assert!(
            parse_unit_text(valid_letter).is_ok(),
            "expected General Category L letter `{valid_letter}` to parse"
        );
    }

    // 3. Slash-space repair collapses arbitrary spaces around `/` while preserving factor spaces.
    for spaced in ["kg m /    s", "kg m/    s"] {
        match parse_unit_text(spaced) {
            Err(UnitError::ParseError { repairs, .. }) => {
                assert_eq!(repairs, vec!["kg m/s".to_owned()]);
            }
            other => return Err(format!("expected ParseError with repair, got {other:?}").into()),
        }
    }

    // 4. Collapsible fractional radical in natural log succeeds identically on Int/Rat and f64:
    //    a = 4 * m^2, b = 2 * m  =>  a^(1/2) / b == 4^(1/2) / 2 == 1  =>  log(a^(1/2)) == log(b).
    let mut reg_rad = UnitRegistry::new();
    reg_rad.register_def(UnitDef::base("m"))?;
    let mut def_a = UnitDef::derived("a", "m^2");
    def_a.factor = Rat::from_int(Int::from(4));
    reg_rad.register_def(def_a)?;
    let mut def_b = UnitDef::derived("b", "m");
    def_b.factor = Rat::from_int(Int::from(2));
    reg_rad.register_def(def_b)?;
    reg_rad.ensure_expanded(&mut interner)?;

    let src_u = reg_rad.resolve_text("log(a^(1/2))", &mut interner)?;
    let dst_u = reg_rad.resolve_text("log(b)", &mut interner)?;
    for kind in [NumericKind::Int, NumericKind::Rat, NumericKind::F64] {
        let plan = plan_explicit_conversion(&reg_rad, &interner, &src_u, &dst_u, kind)?;
        assert_eq!(plan.transform, ConversionTransform::Identity);
    }
    Ok(())
}
