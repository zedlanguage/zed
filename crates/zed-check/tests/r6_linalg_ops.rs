//! Unit and integration tests for `R6-02a/linalg-ops`:
//! structured matrix closure laws & dispatch planning, batched `matmul`,
//! `matvec`, `outer`, `dot`, norms, Hurwitz 3D/7D `cross`/`cross3`/`cross7`,
//! `einsum`, matrix ops (`transpose`, `trace`, `det`, `cholesky`, `solve`,
//! `inv`), and iterative exhaustive AST auditing (`check_ast_linalg`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::linalg::{
    AstLinalgType, ComplexityClass as C, E_LINALG_CARRIER_ERROR, E_LINALG_CONTRACT_INDEX,
    E_LINALG_CROSS_DIM, E_LINALG_SHAPE_MISMATCH, E_LINALG_STRUCTURE_ERROR, E_LINALG_UNIT_MISMATCH,
    EinsumSpec, FailureAtomSet, LinalgAlgorithm as A, LinalgOpKind as Op,
    StructuredMatrixKind as S, check_ast_linalg, check_batched_matmul, check_cholesky, check_det,
    check_dot_op, check_einsum, check_frobenius_norm_op, check_hurwitz_cross,
    check_hurwitz_cross_exact, check_inv_op, check_matvec, check_norm2_op, check_outer,
    check_solve_op, check_trace, check_transpose, closure_add, closure_inv, closure_matmul,
    closure_neg, closure_transpose, plan_dispatch,
};
use zed_check::tensor::{
    E_TENSOR_INVALID_DIM, E_TENSOR_SHAPE_MISMATCH, LevelUnitMap, ShapeAxis, ShapeUnifier, SizeExpr,
    TensorCarrier as Tc, TensorShape, TensorType,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_diag::DiagDoc;
use zed_domains::shapes::AffineSize;
use zed_domains::units::Unit;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_shape(dims: &[usize]) -> TensorShape {
    let axes = dims
        .iter()
        .map(|&d| ShapeAxis::unnamed(SizeExpr::from_usize(d)))
        .collect();
    TensorShape { axes }
}

fn mk_signed(dims: &[i64]) -> TensorType {
    let axes = dims
        .iter()
        .map(|&d| ShapeAxis::unnamed(SizeExpr::Affine(AffineSize::constant(Int::from(d)))))
        .collect();
    TensorType::plain(Tc::F64, TensorShape { axes })
}

fn mk_t(c: Tc, dims: &[usize]) -> TensorType {
    TensorType::plain(c, mk_shape(dims))
}

fn mk_f(dims: &[usize]) -> TensorType {
    mk_t(Tc::F64, dims)
}

fn mk_u(env: &mut UnitCheckEnv, int: &mut Interner, text: &str) -> Result<Unit, Box<dyn Error>> {
    env.resolve_unit_text(text, int, Span::synthetic())
        .map_err(|d| format!("unit `{text}`: {}", d.headline).into())
}

fn mk_map(
    env: &mut UnitCheckEnv,
    int: &mut Interner,
    texts: &[&str],
) -> Result<LevelUnitMap, Box<dyn Error>> {
    LevelUnitMap::from_unit_texts(env, texts, None, Some(texts.len()), int, Span::synthetic())
        .map_err(|d| d.headline.into())
}

fn mk_tu(
    dims: &[usize],
    leaf: Unit,
    lvls: Vec<Option<LevelUnitMap>>,
) -> Result<TensorType, Box<dyn Error>> {
    TensorType::with_units(Tc::F64, mk_shape(dims), leaf, lvls, Span::synthetic())
        .map_err(|d| d.headline.into())
}

fn err_code<T>(res: Result<T, Box<DiagDoc>>) -> Option<String> {
    res.err().map(|d| d.code.as_str().to_owned())
}

fn check_src(
    env: &mut UnitCheckEnv,
    int: &mut Interner,
    fid: u32,
    src: &str,
) -> zed_check::linalg::AstLinalgCheckReport {
    let parsed = parse_module(FileId(fid), src, int);
    assert!(
        parsed.errors.is_empty(),
        "parse errors on fid={fid}: {:?}",
        parsed.errors
    );
    check_ast_linalg(env, &parsed.arena, &parsed.top_decls, int)
}

#[test]
fn structured_matrix_closure_laws_and_predicates() {
    for name in [
        "Diagonal",
        "UpperTriangular",
        "LowerTriangular",
        "Symmetric",
        "Hermitian",
        "Orthogonal",
        "Unitary",
        "Banded",
        "Spd",
    ] {
        assert_eq!(S::from_prelude_name(name).map(S::as_str), Some(name));
    }
    assert_eq!(S::Dense.as_str(), "Dense");
    assert_eq!(S::from_prelude_name("Unknown"), None);

    let d_nz = S::Diagonal {
        nonzero_proven: true,
    };
    let d_gen = S::Diagonal {
        nonzero_proven: false,
    };
    let u_unit = S::UpperTriangular {
        unit_diag: true,
        nonzero_diag: true,
    };
    let u_nz = S::UpperTriangular {
        unit_diag: false,
        nonzero_diag: true,
    };
    let u_gen = S::UpperTriangular {
        unit_diag: false,
        nonzero_diag: false,
    };
    let l_unit = S::LowerTriangular {
        unit_diag: true,
        nonzero_diag: true,
    };
    let l_nz = S::LowerTriangular {
        unit_diag: false,
        nonzero_diag: true,
    };
    let l_gen = S::LowerTriangular {
        unit_diag: false,
        nonzero_diag: false,
    };
    let b12 = S::Banded {
        lower_bw: 1,
        upper_bw: 2,
    };
    let b21 = S::Banded {
        lower_bw: 2,
        upper_bw: 1,
    };
    let b22 = S::Banded {
        lower_bw: 2,
        upper_bw: 2,
    };
    let b33 = S::Banded {
        lower_bw: 3,
        upper_bw: 3,
    };

    for k in [
        S::Orthogonal,
        S::Unitary,
        S::Spd,
        d_nz,
        u_unit,
        u_nz,
        l_unit,
        l_nz,
    ] {
        assert!(k.is_guaranteed_nonsingular());
    }
    for k in [
        S::Dense,
        d_gen,
        u_gen,
        l_gen,
        S::Symmetric,
        S::Hermitian,
        b12,
    ] {
        assert!(!k.is_guaranteed_nonsingular());
    }
    assert!(S::Spd.is_guaranteed_spd() && !S::Symmetric.is_guaranteed_spd());
    assert!(
        !S::Dense.requires_square() && !b12.requires_square() && S::Orthogonal.requires_square()
    );

    for (a, b, want) in [
        (d_nz, d_nz, d_nz),
        (d_nz, d_gen, d_gen),
        (S::Orthogonal, S::Orthogonal, S::Orthogonal),
        (S::Unitary, S::Unitary, S::Unitary),
        (b12, b21, b33),
        (d_nz, b12, b12),
        (b12, d_nz, b12),
        (u_unit, u_unit, u_unit),
        (u_nz, u_nz, u_nz),
        (l_unit, l_unit, l_unit),
        (l_nz, l_nz, l_nz),
        (d_nz, u_unit, u_nz),
        (u_gen, d_nz, u_gen),
        (d_nz, l_unit, l_nz),
        (l_gen, d_nz, l_gen),
        (S::Symmetric, S::Symmetric, S::Dense),
        (S::Spd, S::Spd, S::Dense),
    ] {
        assert_eq!(closure_matmul(a, b), want);
    }

    for (a, b, want) in [
        (d_nz, d_nz, d_gen),
        (u_unit, u_unit, u_gen),
        (l_unit, l_unit, l_gen),
        (S::Spd, S::Spd, S::Spd),
        (S::Symmetric, S::Spd, S::Symmetric),
        (S::Symmetric, d_nz, S::Symmetric),
        (S::Hermitian, S::Spd, S::Hermitian),
        (S::Symmetric, S::Hermitian, S::Hermitian),
        (S::Hermitian, d_nz, S::Dense),
        (d_nz, S::Hermitian, S::Dense),
        (b12, b21, b22),
        (b21, b12, b22),
        (S::Orthogonal, S::Orthogonal, S::Dense),
    ] {
        assert_eq!(closure_add(a, b), want);
    }

    for (k, want) in [
        (S::Spd, S::Symmetric),
        (u_unit, u_nz),
        (u_nz, u_nz),
        (l_unit, l_nz),
        (l_nz, l_nz),
        (S::Orthogonal, S::Orthogonal),
    ] {
        assert_eq!(closure_neg(k), want);
    }

    for (k, want) in [
        (u_unit, l_unit),
        (l_unit, u_unit),
        (b12, b21),
        (S::Spd, S::Spd),
    ] {
        assert_eq!(closure_transpose(k), want);
    }

    for (k, want) in [
        (d_gen, d_nz),
        (u_unit, u_unit),
        (l_gen, l_nz),
        (b12, S::Dense),
        (S::Dense, S::Dense),
        (S::Orthogonal, S::Orthogonal),
        (S::Spd, S::Spd),
    ] {
        assert_eq!(closure_inv(k), want);
    }
}

#[test]
fn structured_dispatch_planner_and_failure_elision() {
    let d_nz = S::Diagonal {
        nonzero_proven: true,
    };
    let d_gen = S::Diagonal {
        nonzero_proven: false,
    };
    let u = S::UpperTriangular {
        unit_diag: false,
        nonzero_diag: false,
    };
    let l = S::LowerTriangular {
        unit_diag: true,
        nonzero_diag: true,
    };
    let band = S::Banded {
        lower_bw: 1,
        upper_bw: 1,
    };

    for (k, alg, cmp, inf) in [
        (d_nz, A::DiagonalScale, C::ON, true),
        (l, A::ForwardSubstitution, C::ON2, true),
        (u, A::BackSubstitution, C::ON2, false),
        (S::Orthogonal, A::OrthogonalTranspose, C::ON2, true),
        (S::Unitary, A::UnitaryConjTranspose, C::ON2, true),
        (S::Spd, A::CholeskySolve, C::ON3Third, true),
        (band, A::BandedLu, C::ONBw2, false),
        (S::Dense, A::DenseLuPartialPivot, C::ON3, false),
    ] {
        let p = plan_dispatch(Op::Solve, k, None, true);
        assert_eq!(
            (p.algorithm, p.complexity, p.failures.is_infallible()),
            (alg, cmp, inf)
        );
    }
    assert_eq!(
        plan_dispatch(Op::Solve, d_gen, None, false)
            .failures
            .atom_names(),
        vec!["#singularMatrix", "#dimensionMismatch"]
    );
    assert!(
        plan_dispatch(Op::Cholesky, S::Spd, None, true)
            .failures
            .is_infallible()
    );
    assert_eq!(
        plan_dispatch(Op::Cholesky, S::Dense, None, true)
            .failures
            .atom_names(),
        vec!["#notPositiveDefinite"]
    );
    assert_eq!(
        plan_dispatch(Op::Matmul, d_nz, Some(d_nz), true).complexity,
        C::ON
    );
    assert_eq!(
        plan_dispatch(Op::Matmul, d_nz, Some(S::Dense), true).complexity,
        C::ON2
    );

    for (op, k, rhs, ver, alg) in [
        (Op::Inv, d_gen, None, true, A::DiagonalScale),
        (Op::Inv, u, None, true, A::TriangularSolveInv),
        (Op::Inv, S::Orthogonal, None, true, A::OrthogonalTranspose),
        (Op::Inv, S::Unitary, None, true, A::UnitaryConjTranspose),
        (Op::Inv, S::Spd, None, true, A::CholeskySolve),
        (Op::Inv, band, None, true, A::DenseLuPartialPivot),
        (Op::Matmul, band, None, true, A::BandedMatmul),
        (Op::Matmul, u, Some(u), true, A::TriangularMatmul),
        (Op::Matmul, S::Dense, Some(S::Dense), true, A::DenseGemm),
        (Op::Matvec, d_nz, None, true, A::DiagonalScale),
        (Op::Matvec, band, None, true, A::BandedMatmul),
        (Op::Matvec, S::Dense, None, true, A::DenseGemv),
        (
            Op::Transpose,
            S::Symmetric,
            None,
            true,
            A::ZeroCopyTranspose,
        ),
        (Op::Transpose, u, None, true, A::DenseTranspose),
        (Op::Det, d_nz, None, false, A::DiagonalDet),
        (Op::Det, u, None, true, A::TriangularDet),
        (Op::Det, S::Dense, None, true, A::DenseLuDet),
        (Op::Trace, d_nz, None, false, A::DiagonalTrace),
        (Op::Trace, S::Dense, None, false, A::DenseTrace),
        (Op::Dot, S::Dense, None, true, A::VectorDot),
        (Op::Outer, S::Dense, None, true, A::VectorOuter),
        (Op::Cross, S::Dense, None, true, A::HurwitzCross3),
        (Op::Norm2, S::Dense, None, true, A::ScaledNorm2),
        (Op::FrobeniusNorm, S::Dense, None, true, A::ScaledFrobenius),
        (Op::Einsum, S::Dense, None, true, A::EinsumContraction),
    ] {
        assert_eq!(plan_dispatch(op, k, rhs, ver).algorithm, alg);
    }

    let all_f = FailureAtomSet {
        singular_matrix: true,
        not_positive_definite: true,
        dimension_mismatch: true,
    };
    assert_eq!(all_f.atom_names().len(), 3);
}

#[test]
fn batched_matmul_matvec_outer_dot_norms_and_hurwitz_cross() -> TestRes {
    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;
    let mut uf = ShapeUnifier::new();
    let sp = Span::synthetic();

    let u_m = mk_u(&mut env, &mut int, "m")?;
    let u_s = mk_u(&mut env, &mut int, "s")?;
    let u_ms = mk_u(&mut env, &mut int, "m s")?;
    let u_m2s2 = mk_u(&mut env, &mut int, "m^2 s^2")?;
    let u_degc = mk_u(&mut env, &mut int, "degC")?;
    let bm_l = mk_map(&mut env, &mut int, &["m", "m"])?;
    let bm_r = mk_map(&mut env, &mut int, &["s", "s"])?;
    let het_k = mk_map(&mut env, &mut int, &["m", "s"])?;

    let a = mk_tu(&[2, 3, 4], u_m, vec![Some(bm_l), None, None])?;
    let b = mk_tu(&[2, 4, 5], u_s, vec![Some(bm_r), None, None])?;
    let r = check_batched_matmul(&mut uf, &env, &a, &b, S::Dense, S::Dense, &int, sp)
        .map_err(|d| d.headline)?;
    assert_eq!(
        (&r.tensor.shape, &r.tensor.leaf_unit),
        (&mk_shape(&[2, 3, 5]), &u_ms)
    );
    assert_eq!(
        r.tensor
            .entry_unit(&[0, 0, 0], &env, sp)
            .map_err(|d| d.headline)?,
        u_m2s2
    );
    assert!(
        check_batched_matmul(
            &mut uf,
            &env,
            &mk_f(&[2, 3, 4]),
            &b,
            S::Dense,
            S::Dense,
            &int,
            sp
        )
        .is_ok()
    );
    assert!(
        check_batched_matmul(
            &mut uf,
            &env,
            &a,
            &mk_f(&[2, 4, 5]),
            S::Dense,
            S::Dense,
            &int,
            sp
        )
        .is_ok()
    );

    let m_degc = mk_tu(&[2, 2], u_degc.clone(), vec![None, None])?;
    let a_hk = mk_tu(&[2, 2], Unit::one(), vec![None, Some(het_k.clone())])?;
    let b_hk = mk_tu(&[2, 2], Unit::one(), vec![Some(het_k.clone()), None])?;
    let mut bad_lvl = mk_f(&[2, 2]);
    bad_lvl.level_units.pop();

    let mut mm = |l: &TensorType, r: &TensorType| {
        check_batched_matmul(&mut uf, &env, l, r, S::Dense, S::Dense, &int, sp)
    };
    assert_eq!(
        err_code(mm(&mk_t(Tc::F32, &[2, 2]), &mk_f(&[2, 2]))),
        Some(E_LINALG_CARRIER_ERROR.into())
    );
    assert_eq!(
        err_code(mm(&mk_f(&[3]), &mk_f(&[3, 2]))),
        Some(E_LINALG_SHAPE_MISMATCH.into())
    );
    assert_eq!(
        err_code(mm(&mk_signed(&[2, -3]), &mk_signed(&[-3, 4]))),
        Some(E_TENSOR_INVALID_DIM.into())
    );
    for (l, r) in [
        (mk_f(&[2, 3, 4]), mk_f(&[3, 4, 5])),
        (mk_f(&[2, 3, 4]), mk_f(&[2, 5, 6])),
        (bad_lvl.clone(), mk_f(&[2, 2])),
        (mk_f(&[2, 2]), bad_lvl.clone()),
        (m_degc.clone(), mk_f(&[2, 2])),
        (a_hk.clone(), b_hk),
    ] {
        assert!(mm(&l, &r).is_err());
    }

    let bw = S::Banded {
        lower_bw: 1,
        upper_bw: 1,
    };
    let mv_ok = check_matvec(
        &mut uf,
        &env,
        &mk_f(&[2, 3, 4]),
        &mk_f(&[2, 4]),
        bw,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(
        (mv_ok.tensor.shape, mv_ok.dispatch.algorithm),
        (mk_shape(&[2, 3]), A::BandedMatmul)
    );
    let mut mv =
        |m: &TensorType, v: &TensorType| check_matvec(&mut uf, &env, m, v, S::Dense, &int, sp);
    assert_eq!(
        err_code(mv(&mk_f(&[3, 4]), &mk_f(&[4, 1]))),
        Some(E_LINALG_SHAPE_MISMATCH.into())
    );
    assert_eq!(
        err_code(mv(&mk_signed(&[2, -3]), &mk_signed(&[-3]))),
        Some(E_TENSOR_INVALID_DIM.into())
    );
    let v_hk = mk_tu(&[2], Unit::one(), vec![Some(het_k)])?;
    for (m, v) in [
        (mk_t(Tc::F32, &[2, 2]), mk_f(&[2])),
        (mk_f(&[2, 3, 4]), mk_f(&[3, 4])),
        (mk_f(&[3, 4]), mk_f(&[5])),
        (bad_lvl, mk_f(&[2])),
        (m_degc, mk_f(&[2])),
        (a_hk, v_hk),
    ] {
        assert!(mv(&m, &v).is_err());
    }

    let out = check_outer(&env, &mk_f(&[3]), &mk_f(&[4]), sp).map_err(|d| d.headline)?;
    assert_eq!(out.tensor.shape, mk_shape(&[3, 4]));
    for (l, r, code) in [
        (mk_f(&[2, 2]), mk_f(&[2]), Some(E_LINALG_SHAPE_MISMATCH)),
        (
            mk_signed(&[-2]),
            mk_signed(&[3]),
            Some(E_TENSOR_INVALID_DIM),
        ),
        (mk_t(Tc::F32, &[2]), mk_f(&[2]), None),
        (mk_tu(&[2], u_degc, vec![None])?, mk_f(&[2]), None),
    ] {
        let got = err_code(check_outer(&env, &l, &r, sp));
        assert!(if let Some(c) = code {
            got.as_deref() == Some(c)
        } else {
            got.is_some()
        });
    }
    let d_ok =
        check_dot_op(&mut uf, &env, &mk_f(&[4]), &mk_f(&[4]), &int, sp).map_err(|d| d.headline)?;
    assert_eq!(d_ok.tensor.shape.rank(), 0);
    assert!(check_norm2_op(&env, &mk_f(&[5]), &int, sp).is_ok());
    assert!(check_norm2_op(&env, &mk_f(&[2, 2]), &int, sp).is_err());
    assert!(check_frobenius_norm_op(&env, &mk_f(&[2, 3]), &int, sp).is_ok());
    assert!(check_frobenius_norm_op(&env, &mk_f(&[3]), &int, sp).is_err());

    let mut cx =
        |a: &[usize], b: &[usize]| check_hurwitz_cross(&mut uf, &env, &mk_f(a), &mk_f(b), &int, sp);
    for (d, alg) in [(3, A::HurwitzCross3), (7, A::HurwitzCross7)] {
        assert_eq!(
            cx(&[d], &[d]).map_err(|e| e.headline)?.dispatch.algorithm,
            alg
        );
    }
    for dim in [0, 1, 2, 4, 5, 6, 8, 16] {
        assert_eq!(
            err_code(cx(&[dim], &[dim])).as_deref(),
            Some(E_LINALG_CROSS_DIM)
        );
    }
    assert!(cx(&[3], &[7]).is_err());

    let mut cxe = |a: &[usize], req: usize| {
        check_hurwitz_cross_exact(&mut uf, &env, &mk_f(a), &mk_f(a), req, &int, sp)
    };
    for (d, alg) in [(3, A::HurwitzCross3), (7, A::HurwitzCross7)] {
        assert_eq!(
            cxe(&[d], d).map_err(|e| e.headline)?.dispatch.algorithm,
            alg
        );
    }
    assert_eq!(err_code(cxe(&[7], 3)).as_deref(), Some(E_LINALG_CROSS_DIM));
    assert_eq!(err_code(cxe(&[3], 7)).as_deref(), Some(E_LINALG_CROSS_DIM));
    Ok(())
}

#[test]
fn einsum_parser_contractions_units_and_error_cases() -> TestRes {
    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;
    let mut uf = ShapeUnifier::new();
    let sp = Span::synthetic();

    for bad in [
        "ij,jk",
        "ij->jk->k",
        "->i",
        "i1,j->i",
        "i,j->1",
        "i,j->k",
        "ij->ii",
    ] {
        assert_eq!(
            err_code(EinsumSpec::parse(bad, sp)),
            Some(E_LINALG_CONTRACT_INDEX.into())
        );
    }

    let spec = EinsumSpec::parse("bij,bjk->bik", sp).map_err(|d| d.headline)?;
    let mb1 = mk_map(&mut env, &mut int, &["m", "m"])?;
    let mb2 = mk_map(&mut env, &mut int, &["s", "s"])?;
    let mj1 = mk_map(&mut env, &mut int, &["m", "s"])?;
    let mj2 = mk_map(&mut env, &mut int, &["s", "m"])?;
    let t1 = mk_tu(&[2, 3, 2], Unit::one(), vec![Some(mb1), None, Some(mj1)])?;
    let t2 = mk_tu(&[2, 2, 4], Unit::one(), vec![Some(mb2), Some(mj2), None])?;
    let out = check_einsum(&mut uf, &env, &spec, &[t1, t2], &int, sp).map_err(|d| d.headline)?;
    assert_eq!(out.tensor.shape, mk_shape(&[2, 3, 4]));
    assert_eq!(out.tensor.leaf_unit, mk_u(&mut env, &mut int, "m s")?);
    assert!(out.tensor.level_units[0].is_some());

    let tr_spec = EinsumSpec::parse("ii->", sp).map_err(|d| d.headline)?;
    let tp_spec = EinsumSpec::parse("ij->ji", sp).map_err(|d| d.headline)?;
    let mm_spec = EinsumSpec::parse("ij,jk->ik", sp).map_err(|d| d.headline)?;
    let mj_bad = mk_map(&mut env, &mut int, &["m", "s"])?;
    let e_u1 = mk_tu(&[2, 2], Unit::one(), vec![None, Some(mj_bad.clone())])?;
    let e_u2 = mk_tu(&[2, 2], Unit::one(), vec![Some(mj_bad), None])?;
    let mut ein =
        |s: &EinsumSpec, ops: &[TensorType]| check_einsum(&mut uf, &env, s, ops, &int, sp);
    let tr_r = ein(&tr_spec, &[mk_f(&[3, 3])]).map_err(|d| d.headline)?;
    assert_eq!(tr_r.tensor.shape.rank(), 0);
    let tp_r = ein(&tp_spec, &[mk_f(&[2, 5])]).map_err(|d| d.headline)?;
    assert_eq!(tp_r.tensor.shape, mk_shape(&[5, 2]));
    for (s, ops, code) in [
        (&spec, vec![mk_f(&[2, 3, 2])], Some(E_LINALG_CONTRACT_INDEX)),
        (
            &tp_spec,
            vec![mk_f(&[2, 3, 4])],
            Some(E_LINALG_SHAPE_MISMATCH),
        ),
        (
            &mm_spec,
            vec![mk_signed(&[2, -3]), mk_signed(&[-3, 4])],
            Some(E_TENSOR_INVALID_DIM),
        ),
        (
            &tr_spec,
            vec![mk_signed(&[-3, -3])],
            Some(E_TENSOR_INVALID_DIM),
        ),
        (&mm_spec, vec![mk_t(Tc::F32, &[2, 2]), mk_f(&[2, 2])], None),
        (&mm_spec, vec![mk_f(&[2, 3]), mk_f(&[4, 5])], None),
        (&mm_spec, vec![e_u1, e_u2], None),
    ] {
        let got = err_code(ein(s, &ops));
        assert!(if let Some(c) = code {
            got.as_deref() == Some(c)
        } else {
            got.is_some()
        });
    }
    Ok(())
}

#[test]
fn matrix_ops_transpose_trace_det_cholesky_solve_inv() -> TestRes {
    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;
    let mut uf = ShapeUnifier::new();
    let sp = Span::synthetic();

    let u_m = mk_u(&mut env, &mut int, "m")?;
    let u_m2 = mk_u(&mut env, &mut int, "m^2")?;
    let u_m3 = mk_u(&mut env, &mut int, "m^3")?;
    let u_s = mk_u(&mut env, &mut int, "s")?;
    let u_ms = mk_u(&mut env, &mut int, "m s")?;
    let u_degc = mk_u(&mut env, &mut int, "degC")?;

    let ut = S::UpperTriangular {
        unit_diag: false,
        nonzero_diag: true,
    };
    let tp = check_transpose(&mk_f(&[2, 3, 4]), ut, sp).map_err(|d| d.headline)?;
    assert_eq!(tp.tensor.shape, mk_shape(&[2, 4, 3]));
    assert!(matches!(
        tp.dispatch.result_structure,
        S::LowerTriangular { .. }
    ));
    assert!(check_transpose(&mk_f(&[4]), S::Dense, sp).is_err());

    let r_unif = mk_map(&mut env, &mut int, &["s", "s"])?;
    let r_het = mk_map(&mut env, &mut int, &["m", "s"])?;
    let c_het = mk_map(&mut env, &mut int, &["s", "m"])?;
    let sm = mk_map(&mut env, &mut int, &["m", "s"])?;

    let m_plain = mk_tu(&[2, 2], u_m.clone(), vec![None, None])?;
    let m_row = mk_tu(&[2, 2], Unit::one(), vec![Some(r_unif.clone()), None])?;
    let m_col = mk_tu(&[2, 2], Unit::one(), vec![None, Some(r_unif)])?;
    let m_dual = mk_tu(&[2, 2], Unit::one(), vec![Some(r_het.clone()), Some(c_het)])?;
    let m_bad_d = mk_tu(
        &[2, 2],
        Unit::one(),
        vec![Some(r_het.clone()), Some(r_het.clone())],
    )?;
    let m_bad_s = mk_tu(&[2, 2], Unit::one(), vec![Some(r_het), None])?;
    let m3 = mk_tu(&[3, 3], u_m.clone(), vec![None, None])?;
    let m2_lvl = mk_tu(&[2, 2], Unit::one(), vec![Some(sm.clone()), None])?;
    let m_m2 = mk_tu(&[2, 2], u_m2, vec![None, None])?;
    let m_ch_l = mk_tu(
        &[2, 2],
        Unit::one(),
        vec![Some(sm.clone()), Some(sm.clone())],
    )?;
    let m_ch_bad = mk_tu(&[2, 2], Unit::one(), vec![Some(sm), None])?;
    let m_degc = mk_tu(&[2, 2], u_degc, vec![None, None])?;

    for (m, want) in [
        (&m_plain, &u_m),
        (&m_row, &u_s),
        (&m_col, &u_s),
        (&m_dual, &u_ms),
    ] {
        let r = check_trace(&mut uf, &env, m, S::Dense, &int, sp).map_err(|d| d.headline)?;
        assert_eq!(&r.tensor.leaf_unit, want);
    }
    for bad_m in [&m_bad_d, &m_bad_s] {
        assert_eq!(
            err_code(check_trace(&mut uf, &env, bad_m, S::Dense, &int, sp)),
            Some(E_LINALG_UNIT_MISMATCH.into())
        );
    }
    assert!(check_trace(&mut uf, &env, &mk_f(&[3]), S::Dense, &int, sp).is_err());

    let d3 = check_det(&mut uf, &env, &m3, ut, sp).map_err(|d| d.headline)?;
    assert_eq!(
        (d3.tensor.leaf_unit, d3.dispatch.algorithm),
        (u_m3, A::TriangularDet)
    );
    let nv = uf.fresh_var();
    let sym_sh = TensorShape {
        axes: vec![
            ShapeAxis::unnamed(SizeExpr::var(nv)),
            ShapeAxis::unnamed(SizeExpr::var(nv)),
        ],
    };
    let sym_plain = TensorType::plain(Tc::F64, sym_sh.clone());
    let sym_dim = TensorType::with_units(Tc::F64, sym_sh, u_m.clone(), vec![None, None], sp)
        .map_err(|d| d.headline)?;
    let mut det = |m: &TensorType| check_det(&mut uf, &env, m, S::Dense, sp);
    assert_eq!(det(&m2_lvl).map_err(|d| d.headline)?.tensor.leaf_unit, u_ms);
    assert!(det(&mk_f(&[2, 3])).is_err());
    assert_eq!(
        det(&sym_plain).map_err(|d| d.headline)?.tensor.leaf_unit,
        Unit::one()
    );
    assert_eq!(
        err_code(det(&sym_dim)).as_deref(),
        Some(E_LINALG_UNIT_MISMATCH)
    );
    assert_eq!(
        err_code(det(&mk_t(Tc::Oct, &[2, 2]))).as_deref(),
        Some(E_LINALG_CARRIER_ERROR)
    );

    let ch = check_cholesky(&mut uf, &env, &m_m2, S::Spd, &int, sp).map_err(|d| d.headline)?;
    assert!(ch.tensor.leaf_unit == u_m && ch.dispatch.failures.is_infallible());
    let ch_l =
        check_cholesky(&mut uf, &env, &m_ch_l, S::Dense, &int, sp).map_err(|d| d.headline)?;
    assert!(ch_l.tensor.level_units[0].is_some() && ch_l.dispatch.failures.not_positive_definite);
    assert_eq!(
        err_code(check_cholesky(&mut uf, &env, &m_ch_bad, S::Dense, &int, sp)),
        Some(E_LINALG_UNIT_MISMATCH.into())
    );
    assert_eq!(
        err_code(check_cholesky(&mut uf, &env, &m_degc, S::Dense, &int, sp)),
        Some(E_LINALG_UNIT_MISMATCH.into())
    );
    assert_eq!(
        err_code(check_cholesky(
            &mut uf,
            &env,
            &mk_t(Tc::Int, &[2, 2]),
            S::Dense,
            &int,
            sp
        )),
        Some(E_LINALG_CARRIER_ERROR.into())
    );

    let sol = check_solve_op(
        &mut uf,
        &env,
        &mk_f(&[3, 3]),
        &mk_f(&[3]),
        S::Orthogonal,
        &int,
        sp,
    )
    .map_err(|d| d.headline)?;
    assert!(
        sol.dispatch.algorithm == A::OrthogonalTranspose && sol.dispatch.failures.is_infallible()
    );
    let iv = check_inv_op(&mut uf, &env, &mk_f(&[3, 3]), S::Spd, sp).map_err(|d| d.headline)?;
    assert_eq!(
        (iv.dispatch.algorithm, iv.dispatch.result_structure),
        (A::CholeskySolve, S::Spd)
    );
    Ok(())
}

#[test]
fn iterative_ast_linalg_checker_positive_and_negative() -> TestRes {
    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;

    let ok_src = r#"
type IgnoredAlias = int;
@checked
G = [[1.0, 0.0], [0.0, 2.0]];
T_ANN: [f64; 2, 2] = [[1.0, 0.0], [0.0, 1.0]];

demo(
    a: [f64; m, k] with units("m"), b: [f64; k, n] with assumedUnits("s"),
    ba: [f64; bsz, m, k], bb: [f64; bsz, k, n], bv: [f64; bsz, k],
    wc: [f64; _, _], nl: [f64; m * k, 2], sq: [f64; 3, 3], rhs: [f64; 3],
    u3: [f64; 3], v3: [f64; 3], u: [f64; 7], v: [f64; 7],
    q: Orthogonal, d: Diagonal, s1: Spd, s2: Spd, raw: [[f64]],
    pi: [int; 2], pr: [rat; 2], pf32: [f32; 2], pf16: [f16; 2], pbf: [bf16; 2],
    pc: [complex(f64); 2], pq: [quat(f64); 2], po: [oct(f64); 2], p_unk: [Unknown; 2],
    k_bw: int, flag: bool, rec: { x: int }
) -> f64 = {
    local c = matmul(a, b);
    local bc = matmul(ba, bb);
    local bmv = matvec(ba, bv);
    local ufcs_c = a.matmul(b);
    local ct = transpose(c);
    local x1 = solve(sq, rhs) else #singularMatrix -> [0.0, 0.0, 0.0];
    local x2 = solve(q, rhs);
    local qi = inv(q);
    local d_ctor = Diagonal(alg_tag: #diagonal, diag: [2.0, 4.0]);
    local b_ctor = Banded(lower_bw: 1, upper_bw: 1, rows: [[2.0, 1.0], [1.0, 2.0]]);
    local b_dyn = Banded(lower_bw: k_bw, upper_bw: k_bw, rows: [[1.0, 0.0], [0.0, 1.0]]);
    local b_mv = matvec(b_ctor, [1.0, 2.0]);
    local o_prod = outer([1.0, 2.0], [3.0, 4.0, 5.0]);
    local w3 = u3.cross3(v3);
    local w3_gen = cross(u3, v3);
    local w = cross7(u, v);
    local dd = dot(u, w);
    local n2 = norm2(w);
    local nf = frobeniusNorm(sq);
    local tr = trace(sq);
    local dt = det(d_ctor);
    local ch = cholesky(Spd(rows: [[4.0, 0.0], [0.0, 9.0]]));
    local ein = einsum("ij,jk->ik", [[1.0, 2.0], [3.0, 4.0]], [[5.0, 6.0], [7.0, 8.0]]);
    local s_add = s1 + s2;
    local s_sub = s1 - s2;
    local s_neg = -s1;
    local _not = !flag;
    local _arith = [1.0 + 2.0, -3.0, 2.0 * 2.0, 4.0 / 2.0];
    local picked = if flag { x1 } else { x2 };
    local no_else = if flag { c };
    local m_res = match flag {
        true where flag -> u3,
        false -> v3,
    };
    local _mc = cross3(m_res, w3);
    local s_inv = inv(4.0);
    local shadowed = { local c: [int; 2] = [1, 2]; local _e = []; c };
    local _no_tail = { local _p, _q = (1, 2); unknown_fn(1.0); };
    local _t = transpose(raw);
    local _di = inv(d);
    local _wc_t = transpose(wc);
    local _wc_s = solve(wc, [1.0, 2.0]);
    local _wc_t2 = transpose(wc);
    local _nl_t = transpose(nl);
    local _nl_mm = matmul(nl, [[1.0], [2.0]]);
    local _lam = (z: [f64; 3] = [1.0, 2.0, 3.0]) -> dot(z, z);
    local helper(z: [f64; 3]) -> f64 = norm2(z);
    @checked
    local nested_b = dot(u3, v3);
    local _misc = (
        rec.x, rec?.x, rec::meta, rec is int, 0..<3, u3[0],
        { a: 1 }, {}, { 1, 2 }, { "k" -> 1 }, "v=${k_bw}",
        rec with { x = 2 }, u3 with units("m"), [1, 2]*.push(3),
        for i in 0..<2 where flag { i }, k_bw
    );
    local _lp = loop {
        initial acc: [f64; 3] = [1.0, 2.0, 3.0];
        initial step = 0;
        initial p1, p2 = (1, 2);
        while flag;
        until !flag;
        break;
        return 0.0;
    };
    n2
};

rect_band(b: Banded, a: [f64; 2, 3], c: [f64; 4, 5]) -> f64 = {
    local _1 = matmul(a, b);
    local _2 = matmul(b, c);
    0.0
};

demo_top = dot([1.0, 2.0, 3.0], [4.0, 5.0, 6.0]);
trace([[1.0, 0.0], [0.0, 1.0]]);
"#;
    let rep = check_src(&mut env, &mut int, 1, ok_src);
    assert!(rep.diagnostics.is_empty(), "diags: {:?}", rep.diagnostics);
    assert!(rep.checked_decls >= 4 && rep.checked_calls >= 20);
    for want in [
        A::HurwitzCross7,
        A::OrthogonalTranspose,
        A::BandedMatmul,
        A::EinsumContraction,
        A::CholeskyFactor,
    ] {
        assert!(rep.dispatch_plans.values().any(|p| p.algorithm == want));
    }
    assert!(rep.expr_types.values().any(|t| t.structure == S::Symmetric));

    let bad_src = r#"
bad(
    u4: [f64; 4], v4: [f64; 4], u3: [f64; 3], v3: [f64; 3], u7: [f64; 7], v7: [f64; 7],
    bad_u: [f64; 2] with units("not_a_real_unit"), bad_d: [f64; -1],
    bad_arr_elem: [(int, int); 2], bad_nested_u: [[f64 with units("m")]],
    bad_facet_2: [f64; 2] with units("m", "s"), bad_facet_num: [f64; 2] with units(123),
    other_f: [f64; 2] with otherFacet("x"), q_sym: Orthogonal, tup_param: (int, int),
    rect_sym: [f64; n, n + 1], deg_v: [f64; 2] with units("degC")
) -> f64 = {
    local c4 = cross(u4, v4);
    local c3_on_7 = cross3(u7, v7);
    local c7_on_3 = cross7(u3, v3);
    local neg_arr_c4 = cross([-1.0, 2.0, 3.0, 4.0], [1.0, 2.0, 3.0, 4.0]);
    local neg_rag = [[1.0, 2.0], [-3.0]];
    local neg_deg = -deg_v;
    local bad_add = [[1.0, 2.0]] + [[1.0, 2.0, 3.0]];
    local mm_bad = matmul([[1.0, 2.0]], [[1.0, 2.0]]);
    local _q_ok = solve(q_sym, [1.0, 2.0, 3.0]);
    local _q_bad = solve(q_sym, u4);
    local _unk_mm = matmul(missing_a, missing_b);
    local _unk_tr = trace(missing_a);
    local _unk_d = Diagonal(diag: missing_a);
    local _unk_e1 = einsum(123, [[1.0, 2.0]]);
    local _unk_e2 = einsum("ij->ji", missing_a);
    local neg_bw = Banded(lower_bw: -1, upper_bw: -2, rows: [[1.0, 0.0], [0.0, 1.0]]);
    local bad_orth = Orthogonal(rows: [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0]]);
    local bad_orth_sym = Orthogonal(rows: rect_sym);
    local bad_diag_rank = Diagonal(diag: [[1.0, 0.0], [0.0, 1.0]]);
    local bad_orth_rank = Orthogonal(rows: [1.0, 2.0]);
    local bad_ein = einsum("ij->k", [[1.0, 2.0], [3.0, 4.0]]);
    0.0
};
"#;
    let rep_bad = check_src(&mut env, &mut int, 2, bad_src);
    let codes: Vec<&str> = rep_bad
        .diagnostics
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    for want in [
        E_LINALG_CROSS_DIM,
        E_LINALG_SHAPE_MISMATCH,
        E_LINALG_STRUCTURE_ERROR,
        E_LINALG_CONTRACT_INDEX,
        E_TENSOR_SHAPE_MISMATCH,
    ] {
        assert!(codes.contains(&want), "missing {want} in {codes:?}");
    }
    assert!(codes.iter().filter(|&&c| c == E_LINALG_CROSS_DIM).count() >= 4);
    assert!(
        codes
            .iter()
            .filter(|&&c| c == E_LINALG_STRUCTURE_ERROR)
            .count()
            >= 5
    );

    let t = AstLinalgType::dense(mk_f(&[2, 2]));
    assert_eq!(t.structure, S::Dense);
    Ok(())
}

#[test]
fn round2_p0_single_call_cross_call_and_nested_ast_regressions() -> TestRes {
    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;

    for (idx, src) in [
        "f(a: [f64; 2 * n, 3]) -> f64 = trace(a);",
        "f(a: [f64; m + 5, 2], b: [f64; 2]) -> [f64; 2] = solve(a, b);",
        "f(a: [f64; m, n], b: [f64; n + 1]) -> [f64; m] = solve(a, b);",
        "f(a: [f64; x, y], b: [f64; y, z], c: [f64; x + 1, z]) -> f64 = einsum(\"ij,jk,ki->\", a, b, c);",
        "f(a: [f64; m, k], b: [f64; n, p], c: [f64; n + 1, p]) -> f64 = { local _1 = matmul(a, b); local _2 = matmul(a, c); 0.0 };",
        "f(u: [f64; 7], v: [f64; 7]) -> [f64; 7] = u.cross3(v);",
        "f(u: [f64; 3], v: [f64; 3]) -> [f64; 3] = u.cross7(v);",
        "f(sq: [f64; 3, 3], r: [f64; 3], u: [f64; 4], v: [f64; 4]) -> [f64; 3] = solve(sq, r) else #singularMatrix -> cross(u, v);",
        "f(flag: bool, u3: [f64; 3], u4: [f64; 4]) -> [f64; 3] = match flag { true where dot(u3, u4) == 0.0 -> u3, false -> u3 };",
        "f(u: [f64; 4], v: [f64; 4]) -> f64 = { local g = () -> cross(u, v); 0.0 };",
        "f(u: [f64; 4], v: [f64; 4]) -> f64 = { local bad_inner() -> [f64; 4] = cross(u, v); 0.0 };",
        "f(u: [f64; 4], v: [f64; 4]) -> f64 = { local _ = (pick(cross(u, v)))(1); 0.0 };",
        "f(_d: [f64; p, q], y: [f64; q + 1, r], bad: [f64; 3, r + 1]) -> f64 = { local o = Orthogonal(rows: y); local _c = matmul(bad, o); 0.0 };",
    ]
    .iter()
    .enumerate()
    {
        let rep = check_src(&mut env, &mut int, 100 + u32::try_from(idx).unwrap_or(0), src);
        assert!(
            !rep.diagnostics.is_empty(),
            "case {idx} must emit diagnostic for `{src}`"
        );
    }
    let pos_orth = "f(_d: [f64; p, q], y: [f64; q + 1, r]) -> f64 = { local o = Orthogonal(rows: y); trace(o) };";
    let rep_pos = check_src(&mut env, &mut int, 200, pos_orth);
    assert!(
        rep_pos.diagnostics.is_empty(),
        "diags: {:?}",
        rep_pos.diagnostics
    );
    Ok(())
}
