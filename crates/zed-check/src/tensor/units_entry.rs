//! Entrywise tensor unit equality and semantic unit-kind verification (`O(Σ k_l)`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::{Unit, UnitOp, check_unit_op};
use zed_intern::Interner;
use zed_span::Span;

use crate::unit_check::UnitCheckEnv;

use super::E_TENSOR_LEVEL_UNIT_ERROR;
use super::units::{LevelUnitMap, TensorType, unit_div, unit_mul};

/// Checks in `O(Σ k_l)` time that two same-shape tensors have identical entry
/// units (including semantic unit kinds such as `Sv` vs `Gy`, `Bq` vs `Hz`,
/// and `N*m #torque` vs `J`) at every multi-index.
pub(crate) fn check_entrywise_units_equal(
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let mut lhs_eff = lhs.leaf_unit.clone();
    let mut rhs_eff = rhs.leaf_unit.clone();
    for (l, (lm_opt, rm_opt)) in lhs.level_units.iter().zip(&rhs.level_units).enumerate() {
        let l0 = match lm_opt {
            Some(m) => m.key_units[0].clone(),
            None => Unit::one(),
        };
        let r0 = match rm_opt {
            Some(m) => m.key_units[0].clone(),
            None => Unit::one(),
        };
        lhs_eff = unit_mul(env, &lhs_eff, &l0, span)?;
        rhs_eff = unit_mul(env, &rhs_eff, &r0, span)?;
        let len = match (lm_opt, rm_opt) {
            (Some(m), _) | (None, Some(m)) => m.len(),
            (None, None) => 0,
        };
        for j in 1..len {
            let lj = match lm_opt {
                Some(m) => &m.key_units[j],
                None => &l0,
            };
            let rj = match rm_opt {
                Some(m) => &m.key_units[j],
                None => &r0,
            };
            let rel_l = unit_div(env, lj, &l0, span)?;
            let rel_r = unit_div(env, rj, &r0, span)?;
            if rel_l != rel_r {
                return Err(Box::new(DiagDoc::error(
                    E_TENSOR_LEVEL_UNIT_ERROR,
                    span,
                    format!(
                        "entrywise unit mismatch on axis {l} key {j}: relative factor `{}` vs `{}`",
                        env.format_unit_diag(&rel_l, interner),
                        env.format_unit_diag(&rel_r, interner),
                    ),
                )));
            }
        }
    }
    if lhs_eff != rhs_eff {
        return Err(Box::new(DiagDoc::error(
            E_TENSOR_LEVEL_UNIT_ERROR,
            span,
            format!(
                "entrywise unit mismatch: `{}` vs `{}`",
                env.format_unit_diag(&lhs_eff, interner),
                env.format_unit_diag(&rhs_eff, interner),
            ),
        )));
    }
    check_entrywise_axis_kinds(env, lhs, rhs, interner, span)
}

fn is_kind_neutral(u: &Unit, env: &UnitCheckEnv) -> bool {
    let ctx = env.registry().op_context();
    u.is_dimensionless_unkinded()
        || (u.is_linear() && u.vec.is_one() && ctx.ratio_kind.is_some() && u.kind == ctx.ratio_kind)
}

fn pick_neutral_indices(t: &TensorType, env: &UnitCheckEnv) -> Vec<usize> {
    t.level_units
        .iter()
        .map(|opt| match opt {
            Some(m) => m
                .key_units
                .iter()
                .position(|u| is_kind_neutral(u, env))
                .unwrap_or(0),
            None => 0,
        })
        .collect()
}

fn axis_key_unit<'a>(opt: &'a Option<LevelUnitMap>, idx: usize, one: &'a Unit) -> &'a Unit {
    match opt {
        Some(m) => &m.key_units[idx],
        None => one,
    }
}

fn mul_linear(env: &UnitCheckEnv, a: &Unit, b: &Unit) -> Unit {
    check_unit_op(&UnitOp::Mul, &[a, b], env.registry().op_context()).unwrap_or(Unit::one())
}

fn check_entrywise_axis_kinds(
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let picks_l = pick_neutral_indices(lhs, env);
    let picks_r = pick_neutral_indices(rhs, env);
    check_axis_kinds_with_picks(env, lhs, rhs, &picks_l, interner, span)?;
    if picks_r != picks_l {
        check_axis_kinds_with_picks(env, lhs, rhs, &picks_r, interner, span)?;
    }
    Ok(())
}

fn check_axis_kinds_with_picks(
    env: &UnitCheckEnv,
    lhs: &TensorType,
    rhs: &TensorType,
    picks: &[usize],
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let r = lhs.level_units.len();
    let one = Unit::one();
    let (mut pref_l, mut pref_r) = (vec![lhs.leaf_unit.clone()], vec![rhs.leaf_unit.clone()]);
    for a in 0..r {
        pref_l.push(mul_linear(
            env,
            &pref_l[a],
            axis_key_unit(&lhs.level_units[a], picks[a], &one),
        ));
        pref_r.push(mul_linear(
            env,
            &pref_r[a],
            axis_key_unit(&rhs.level_units[a], picks[a], &one),
        ));
    }
    let (mut suf_l, mut suf_r) = (vec![Unit::one(); r + 1], vec![Unit::one(); r + 1]);
    for a in (0..r).rev() {
        suf_l[a] = mul_linear(
            env,
            axis_key_unit(&lhs.level_units[a], picks[a], &one),
            &suf_l[a + 1],
        );
        suf_r[a] = mul_linear(
            env,
            axis_key_unit(&rhs.level_units[a], picks[a], &one),
            &suf_r[a + 1],
        );
    }
    for l in 0..r {
        let len = match (&lhs.level_units[l], &rhs.level_units[l]) {
            (Some(m), _) | (None, Some(m)) => m.len(),
            (None, None) => continue,
        };
        let other_l = mul_linear(env, &pref_l[l], &suf_l[l + 1]);
        let other_r = mul_linear(env, &pref_r[l], &suf_r[l + 1]);
        for j in 0..len {
            let el = mul_linear(env, &other_l, axis_key_unit(&lhs.level_units[l], j, &one));
            let er = mul_linear(env, &other_r, axis_key_unit(&rhs.level_units[l], j, &one));
            if el != er {
                return Err(Box::new(DiagDoc::error(
                    E_TENSOR_LEVEL_UNIT_ERROR,
                    span,
                    format!(
                        "entrywise unit kind mismatch on axis {l} key {j}: `{}` vs `{}`",
                        env.format_unit_diag(&el, interner),
                        env.format_unit_diag(&er, interner),
                    ),
                )));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod slice_d4_cov_tests {
    use super::*;
    use crate::tensor::ops::TensorCarrier;
    use zed_domains::shapes::{ShapeAxis, SizeExpr, TensorShape};
    use zed_intern::Interner;

    #[test]
    fn entrywise_units_one_sided_neutral_picks_and_kind_mismatch() {
        let mut interner = Interner::new();
        let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
        let sp = Span::synthetic();
        let shape =
            TensorShape::new(vec![ShapeAxis::unnamed(SizeExpr::from_usize(2))]).expect("shape");
        let one = Unit::one();
        let m_unit = env.resolve_unit_text("m", &mut interner, sp).expect("m");
        let rad = env
            .resolve_unit_text("rad", &mut interner, sp)
            .expect("rad");
        let sr = env.resolve_unit_text("sr", &mut interner, sp).expect("sr");

        let mk = |lu: Option<Vec<Unit>>| {
            TensorType::with_units(
                TensorCarrier::F64,
                shape.clone(),
                one.clone(),
                vec![lu.map(|key_units| LevelUnitMap {
                    axis_name: None,
                    key_units,
                })],
                sp,
            )
            .expect("valid tensor")
        };

        // One-sided level_units: lhs None vs rhs Some([1, 1]) -> OK
        let t_none = mk(None);
        let t_ones = mk(Some(vec![one.clone(), one.clone()]));
        assert!(check_entrywise_units_equal(&env, &t_none, &t_ones, &interner, sp).is_ok());
        assert!(check_entrywise_units_equal(&env, &t_ones, &t_none, &interner, sp).is_ok());

        // Relative factor mismatch with one-sided None
        let t_mixed = mk(Some(vec![one.clone(), m_unit.clone()]));
        assert!(check_entrywise_units_equal(&env, &t_none, &t_mixed, &interner, sp).is_err());

        // Differing neutral pick indices + kind mismatch (rad vs sr on key 1)
        let t_k1 = mk(Some(vec![one.clone(), rad.clone()]));
        let t_k2 = mk(Some(vec![sr.clone(), sr.clone()]));
        assert!(check_entrywise_units_equal(&env, &t_k1, &t_k2, &interner, sp).is_err());

        // 2D tensor where axis 0 = [m, 1] masks axis 1 = [rad, rad] vs [sr, sr] at key 0,
        // so check_entrywise_units_equal reaches check_axis_kinds_with_picks and catches rad vs sr.
        let s2 = TensorShape::new(vec![
            ShapeAxis::unnamed(SizeExpr::from_usize(2)),
            ShapeAxis::unnamed(SizeExpr::from_usize(2)),
        ])
        .expect("2d");
        let a0 = Some(LevelUnitMap {
            axis_name: None,
            key_units: vec![m_unit.clone(), one.clone()],
        });
        let t2_rad = TensorType::with_units(
            TensorCarrier::F64,
            s2.clone(),
            one.clone(),
            vec![
                a0.clone(),
                Some(LevelUnitMap {
                    axis_name: None,
                    key_units: vec![rad.clone(), rad],
                }),
            ],
            sp,
        )
        .expect("t2_rad");
        let t2_sr = TensorType::with_units(
            TensorCarrier::F64,
            s2,
            one.clone(),
            vec![
                a0,
                Some(LevelUnitMap {
                    axis_name: None,
                    key_units: vec![sr.clone(), sr.clone()],
                }),
            ],
            sp,
        )
        .expect("t2_sr");
        assert!(check_entrywise_units_equal(&env, &t2_rad, &t2_sr, &interner, sp).is_err());

        // Differing neutral picks: lhs leaf=m axis=[1, 1/m] (pick=0) vs rhs leaf=1 axis=[m, 1] (pick=1)
        let inv_m = env
            .resolve_unit_text("1/m", &mut interner, sp)
            .expect("1/m");
        let p_lhs = TensorType::with_units(
            TensorCarrier::F64,
            shape.clone(),
            m_unit.clone(),
            vec![Some(LevelUnitMap {
                axis_name: None,
                key_units: vec![one.clone(), inv_m],
            })],
            sp,
        )
        .expect("p_lhs");
        let p_rhs = TensorType::with_units(
            TensorCarrier::F64,
            shape,
            one.clone(),
            vec![Some(LevelUnitMap {
                axis_name: None,
                key_units: vec![m_unit, one],
            })],
            sp,
        )
        .expect("p_rhs");
        assert!(check_entrywise_units_equal(&env, &p_lhs, &p_rhs, &interner, sp).is_ok());
    }
}
