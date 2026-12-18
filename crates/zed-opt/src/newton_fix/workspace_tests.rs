//! Unit tests for zero-alloc [`NewtonWorkspace`], [`kleene_star_matrix_into`],
//! [`solve_newton_scc_into`], `dim <= 1` Kleene fast path, and `d == 2` / `d >= 3`
//! scratch-reusing Jacobian evaluation.

#![forbid(unsafe_code)]

use super::{NewtonWorkspace, kleene_star_matrix_into, solve_newton_scc_into};
use crate::newton_fix::{
    BoolSemiring, NewtonConfig, NewtonError, PolySystem, PolyTerm, PolyVar, TropicalI64,
    TropicalU64, kleene_star_matrix, solve_kleene_naive, solve_newton,
};

#[test]
fn kleene_star_into_matches_reference_across_dims_and_errors() {
    let mut ws = NewtonWorkspace::<TropicalU64>::with_capacity(3, 3);
    let mut empty: [TropicalU64; 0] = [];
    assert_eq!(kleene_star_matrix_into(&mut empty, 0, &mut ws), Ok(()));

    let mut d1 = [TropicalU64::Finite(4)];
    assert_eq!(kleene_star_matrix_into(&mut d1, 1, &mut ws), Ok(()));
    assert_eq!(d1[0], TropicalU64::Finite(0));

    let mut m_into = [
        TropicalU64::Inf,
        TropicalU64::Finite(2),
        TropicalU64::Inf,
        TropicalU64::Inf,
        TropicalU64::Inf,
        TropicalU64::Finite(3),
        TropicalU64::Finite(1),
        TropicalU64::Inf,
        TropicalU64::Inf,
    ];
    let mut m_ref = m_into;
    assert_eq!(kleene_star_matrix_into(&mut m_into, 3, &mut ws), Ok(()));
    assert_eq!(kleene_star_matrix(&mut m_ref, 3), Ok(()));
    assert_eq!(m_into, m_ref);

    let err = kleene_star_matrix_into(&mut m_into[..4], 3, &mut ws);
    assert_eq!(err, Err(NewtonError::MatrixDimMismatch { dim: 3, len: 4 }));

    let mut ws_i64 = NewtonWorkspace::<TropicalI64>::default();
    let mut m_i64 = [TropicalI64::Finite(2)];
    assert_eq!(kleene_star_matrix_into(&mut m_i64, 1, &mut ws_i64), Ok(()));
    assert_eq!(m_i64[0], TropicalI64::Finite(0));
}

#[test]
fn solve_newton_scc_into_covers_quadratic_cubic_and_errors() {
    // 3-var SCC with degree 0, 1, 2 (distinct + repeated), and 3 monomials.
    let mut sys = PolySystem::<TropicalU64>::with_vars(3);
    sys.push_term(PolyVar(0), PolyTerm::constant(TropicalU64::Finite(7)))
        .unwrap();
    sys.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(1)]),
    )
    .unwrap();
    sys.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(1), PolyVar(2)]),
    )
    .unwrap();
    sys.push_term(PolyVar(1), PolyTerm::constant(TropicalU64::Finite(3)))
        .unwrap();
    sys.push_term(
        PolyVar(1),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(2), PolyVar(2)]),
    )
    .unwrap();
    sys.push_term(PolyVar(2), PolyTerm::constant(TropicalU64::Finite(2)))
        .unwrap();
    sys.push_term(
        PolyVar(2),
        PolyTerm::new(
            TropicalU64::Finite(1),
            vec![PolyVar(0), PolyVar(1), PolyVar(2)],
        ),
    )
    .unwrap();

    let (exp_n, _) = solve_newton(&sys, NewtonConfig::default()).unwrap();
    let (exp_k, _) = solve_kleene_naive(&sys, 64).unwrap();
    assert_eq!(exp_n, exp_k);

    let mut ws = NewtonWorkspace::<TropicalU64>::with_capacity(3, 4);
    let mut vals = vec![TropicalU64::Inf; 3];
    let comp = [0usize, 1, 2];
    let g2l = [0u32, 1, 2];
    let (rounds, conv) = solve_newton_scc_into(
        &sys,
        &comp,
        &g2l,
        &mut vals,
        NewtonConfig::default(),
        &mut ws,
    )
    .unwrap();
    assert!(conv && rounds >= 1);
    assert_eq!(vals, exp_n);

    // Empty SCC returns (0, true).
    assert_eq!(
        solve_newton_scc_into(&sys, &[], &g2l, &mut vals, NewtonConfig::default(), &mut ws),
        Ok((0, true))
    );

    // Fail-closed error paths.
    assert!(matches!(
        solve_newton_scc_into(
            &sys,
            &comp,
            &g2l,
            &mut vals,
            NewtonConfig {
                max_rounds: 10,
                max_scc_dim: 2
            },
            &mut ws
        ),
        Err(NewtonError::SccDimExceeded { dim: 3, limit: 2 })
    ));
    assert!(matches!(
        solve_newton_scc_into(
            &sys,
            &comp,
            &g2l,
            &mut vals[..2],
            NewtonConfig::default(),
            &mut ws
        ),
        Err(NewtonError::InvalidConfig { field: "values" })
    ));
    assert!(matches!(
        solve_newton_scc_into(
            &sys,
            &[9],
            &g2l,
            &mut vals,
            NewtonConfig::default(),
            &mut ws
        ),
        Err(NewtonError::InvalidVar { num_vars: 3, .. })
    ));

    // Boolean semiring 1-round cap check.
    let mut bsys = PolySystem::<BoolSemiring>::with_vars(1);
    bsys.push_term(PolyVar(0), PolyTerm::constant(BoolSemiring(true)))
        .unwrap();
    bsys.push_term(
        PolyVar(0),
        PolyTerm::new(BoolSemiring(true), vec![PolyVar(0)]),
    )
    .unwrap();
    let mut bws = NewtonWorkspace::<BoolSemiring>::new();
    let mut bvals = [BoolSemiring(false)];
    let (_, bconv) = solve_newton_scc_into(
        &bsys,
        &[0],
        &[0],
        &mut bvals,
        NewtonConfig {
            max_rounds: 1,
            max_scc_dim: 4,
        },
        &mut bws,
    )
    .unwrap();
    assert!(bconv && bvals[0] == BoolSemiring(true));
}

#[test]
fn poly_validation_zero_short_circuit_and_cross_scc_quadratic() {
    assert!(matches!(
        NewtonConfig {
            max_rounds: 0,
            max_scc_dim: 4,
        }
        .validate(),
        Err(NewtonError::InvalidConfig {
            field: "max_rounds"
        })
    ));
    assert!(matches!(
        NewtonConfig {
            max_rounds: 4,
            max_scc_dim: 0,
        }
        .validate(),
        Err(NewtonError::InvalidConfig {
            field: "max_scc_dim"
        })
    ));

    // Monomial::eval short-circuit on zero factor.
    let mono = PolyTerm::new(TropicalU64::Finite(3), vec![PolyVar(0), PolyVar(1)]);
    assert_eq!(
        mono.eval_at(&[TropicalU64::Inf, TropicalU64::Finite(2)]),
        TropicalU64::Inf
    );

    // Out-of-bounds variable inside a term fails PolySystem::validate.
    let mut bad = PolySystem::<TropicalU64>::with_vars(1);
    bad.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(9)]),
    )
    .unwrap();
    assert!(matches!(
        bad.validate(),
        Err(NewtonError::InvalidVar {
            var: PolyVar(9),
            num_vars: 1,
        })
    ));

    // Cross-SCC quadratic partial: x0 in SCC, x1 external, and vice versa.
    let mut sys = PolySystem::<TropicalU64>::with_vars(2);
    sys.push_term(PolyVar(0), PolyTerm::constant(TropicalU64::Finite(2)))
        .unwrap();
    sys.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(0), PolyVar(1)]),
    )
    .unwrap();
    sys.push_term(
        PolyVar(0),
        PolyTerm::new(TropicalU64::Finite(1), vec![PolyVar(1), PolyVar(0)]),
    )
    .unwrap();
    let vals = [TropicalU64::Finite(3), TropicalU64::Finite(4)];
    let mut jac = vec![TropicalU64::Inf];
    let mut pref = Vec::new();
    let mut suff = Vec::new();
    sys.eval_jacobian_block_with_scratch(
        &[0],
        &[0, u32::MAX],
        &vals,
        &mut jac,
        &mut pref,
        &mut suff,
    );
    assert_eq!(jac[0], TropicalU64::Finite(5));
    // Zero-coeff and out-of-bounds eval_at short-circuits.
    assert_eq!(
        PolyTerm::new(TropicalU64::Inf, vec![PolyVar(0)]).eval_at(&[]),
        TropicalU64::Inf
    );
    assert_eq!(mono.eval_at(&[]), TropicalU64::Inf);
}
