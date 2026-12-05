//! End-to-end `R6-02a/linalg-ops` 4-way differential oracle & integration suite:
//! - Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`,
//!   `max_check_executions <= 1`) across `zed/prelude/linalg.zed`:
//!   - Tensor contractions (`dot`, `outer`, `matmul`, `matvec`), `transpose`,
//!     `trace`, overflow-safe `norm2` and `frobeniusNorm`,
//!   - Hurwitz 3D (`cross3`) and 7D (`cross7`) cross products verified directly
//!     against `im(alg_mul(oct(0.0, u), oct(0.0, v)))`, orthogonality,
//!     antisymmetry, and the Lagrange norm identity,
//!   - Dense Gaussian elimination with partial pivoting (`solve`, `inv`, `det`),
//!     Cholesky factorization (`cholesky`), and failure-as-data atoms
//!     (`#singularMatrix`, `#notPositiveDefinite`, `#dimensionMismatch`),
//!   - Structured matrix dispatch (`Diagonal`, `UpperTriangular`,
//!     `LowerTriangular`, `Symmetric`, `Orthogonal`, `Spd`, `Banded`),
//!   - Demand-driven prelude linking, `inv` overload coexistence with
//!     `prelude.algebras`, `local` privacy, and hygienic user shadowing.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    embedded_prelude_exports, might_reference_embedded_prelude, prepare_source_with_prelude,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want);
    Ok(())
}

#[test]
fn r6_linalg_contractions_norms_and_hurwitz_cross3_cross7_4way() -> TestRes {
    let src = r#"
near(a: f64, b: f64, eps: f64) -> bool = (if a - b < 0.0 { b - a } else { a - b }) <= eps;

vec_near(a: [f64], b: [f64], i: int, eps: f64) -> bool =
    if a.len != b.len {
        false
    } else if i >= a.len {
        true
    } else {
        local ai = a[i] else #outOfBounds -> 0.0;
        local bi = b[i] else #outOfBounds -> 0.0;
        near(ai, bi, eps) && vec_near(a, b, i + 1, eps)
    };

main() -> (bool, bool, bool, bool, bool, bool, bool, bool) = {
    local d_ok = match dot([1.0, 2.0, 3.0], [4.0, -5.0, 6.0]) {
        #dimensionMismatch -> false,
        val -> near(val, 12.0, 1.0e-12),
    };

    local o_mat = outer([2.0, -3.0], [4.0, 5.0, 6.0]);
    local r0 = o_mat[0] else #outOfBounds -> [];
    local r1 = o_mat[1] else #outOfBounds -> [];
    local outer_ok = o_mat.len == 2
        && vec_near(r0, [8.0, 10.0, 12.0], 0, 1.0e-12)
        && vec_near(r1, [-12.0, -15.0, -18.0], 0, 1.0e-12);

    local a = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]];
    local b = [[7.0, 8.0], [9.0, 10.0], [11.0, 12.0]];
    local mm_ok = match matmul(a, b) {
        #dimensionMismatch -> false,
        c -> {
            local c0 = c[0] else #outOfBounds -> [];
            local c1 = c[1] else #outOfBounds -> [];
            local ct = transpose(c);
            local ct0 = ct[0] else #outOfBounds -> [];
            local tr_c = trace(c) else #dimensionMismatch -> -1.0;
            vec_near(c0, [58.0, 64.0], 0, 1.0e-12)
                && vec_near(c1, [139.0, 154.0], 0, 1.0e-12)
                && vec_near(ct0, [58.0, 139.0], 0, 1.0e-12)
                && near(tr_c, 212.0, 1.0e-12)
        },
    };

    local mv_ok = match matvec(a, [1.0, 0.0, -1.0]) {
        #dimensionMismatch -> false,
        y -> vec_near(y, [-2.0, -2.0], 0, 1.0e-12),
    };

    local norms_ok = near(norm2([3.0, 4.0]), 5.0, 1.0e-12)
        && near(norm2([3.0e200, 4.0e200]) / 1.0e200, 5.0, 1.0e-12)
        && near(frobeniusNorm([[1.0, 2.0], [2.0, 4.0]]), 5.0, 1.0e-12);

    local u3 = [1.0, 2.0, 3.0];
    local v3 = [4.0, 5.0, 6.0];
    local c3_ok = match cross3(u3, v3) {
        #dimensionMismatch -> false,
        w -> {
            local du = dot(u3, w) else #dimensionMismatch -> 99.0;
            local dv = dot(v3, w) else #dimensionMismatch -> 99.0;
            vec_near(w, [-3.0, 6.0, -3.0], 0, 1.0e-12)
                && near(du, 0.0, 1.0e-12)
                && near(dv, 0.0, 1.0e-12)
        },
    };

    // Hurwitz 7D cross product verified against Cayley-Dickson octonion multiplication!
    local u7 = [1.0, -2.0, 3.0, 0.5, -1.5, 2.0, -1.0];
    local v7 = [2.0, 1.0, -1.0, 3.0, 0.5, -2.0, 1.5];
    local c7_ok = match cross7(u7, v7) {
        #dimensionMismatch -> false,
        w -> match cross7(v7, u7) {
            #dimensionMismatch -> false,
            w_rev -> {
                local oct_im = im(alg_mul(oct(0.0, u7), oct(0.0, v7)));
                local du = dot(u7, w) else #dimensionMismatch -> 99.0;
                local dv = dot(v7, w) else #dimensionMismatch -> 99.0;
                local uv = dot(u7, v7) else #dimensionMismatch -> 0.0;
                local nu = norm2(u7);
                local nv = norm2(v7);
                local nw = norm2(w);
                local lagrange = near(nw * nw, nu * nu * nv * nv - uv * uv, 1.0e-9);
                local w0 = w[0] else #outOfBounds -> 0.0;
                local wr0 = w_rev[0] else #outOfBounds -> 0.0;
                vec_near(w, oct_im, 0, 1.0e-12)
                    && near(du, 0.0, 1.0e-11)
                    && near(dv, 0.0, 1.0e-11)
                    && near(w0 + wr0, 0.0, 1.0e-12)
                    && lagrange
            },
        },
    };

    local bad_dim_ok = match cross3([1.0, 2.0], [3.0, 4.0]) {
        #dimensionMismatch -> true,
        _ -> false,
    } && match cross7([1.0, 2.0, 3.0, 4.0], [1.0, 2.0, 3.0, 4.0]) {
        #dimensionMismatch -> true,
        _ -> false,
    };

    (d_ok, outer_ok, mm_ok, mv_ok, norms_ok, c3_ok, c7_ok, bad_dim_ok)
};
"#;
    assert_4way(
        "r6_linalg_contractions_hurwitz",
        src,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn r6_linalg_dense_solve_inv_det_cholesky_and_failure_atoms_4way() -> TestRes {
    let src = r#"
near(a: f64, b: f64, eps: f64) -> bool = (if a - b < 0.0 { b - a } else { a - b }) <= eps;

vec_near(a: [f64], b: [f64], i: int, eps: f64) -> bool =
    if a.len != b.len {
        false
    } else if i >= a.len {
        true
    } else {
        local ai = a[i] else #outOfBounds -> 0.0;
        local bi = b[i] else #outOfBounds -> 0.0;
        near(ai, bi, eps) && vec_near(a, b, i + 1, eps)
    };

main() -> (bool, bool, bool, bool, bool, bool, bool) = {
    // Dense 3x3 requiring row pivoting (a[0][0] == 0.0).
    local a = [[0.0, 2.0, 1.0], [1.0, -2.0, -3.0], [-1.0, 1.0, 2.0]];
    local b = [-8.0, 0.0, 3.0];

    local solve_ok = match solve(a, b) {
        #singularMatrix -> false,
        #dimensionMismatch -> false,
        x -> match matvec(a, x) {
            #dimensionMismatch -> false,
            ax -> vec_near(x, [-4.0, -5.0, 2.0], 0, 1.0e-11)
                && vec_near(ax, b, 0, 1.0e-11),
        },
    };

    local inv_ok = match inv(a) {
        #singularMatrix -> false,
        #dimensionMismatch -> false,
        ai -> match matmul(a, ai) {
            #dimensionMismatch -> false,
            prod -> {
                local p0 = prod[0] else #outOfBounds -> [];
                local p1 = prod[1] else #outOfBounds -> [];
                local p2 = prod[2] else #outOfBounds -> [];
                vec_near(p0, [1.0, 0.0, 0.0], 0, 1.0e-11)
                    && vec_near(p1, [0.0, 1.0, 0.0], 0, 1.0e-11)
                    && vec_near(p2, [0.0, 0.0, 1.0], 0, 1.0e-11)
            },
        },
    };

    // det([[0, 2, 1], [1, -2, -3], [-1, 1, 2]]) = -2*(2-3) + 1*(1-2) = 2 - 1 = 1.0.
    local det_ok = match det(a) {
        #dimensionMismatch -> false,
        v -> near(v, 1.0, 1.0e-11),
    };

    // Cholesky on SPD 3x3: A = [[4, 12, -16], [12, 37, -43], [-16, -43, 98]] -> L = [[2,0,0],[6,1,0],[-8,5,3]].
    local spd_m = [[4.0, 12.0, -16.0], [12.0, 37.0, -43.0], [-16.0, -43.0, 98.0]];
    local chol_ok = match cholesky(spd_m) {
        #notPositiveDefinite -> false,
        #dimensionMismatch -> false,
        l -> match matmul(l, transpose(l)) {
            #dimensionMismatch -> false,
            rec -> {
                local r0 = rec[0] else #outOfBounds -> [];
                local r1 = rec[1] else #outOfBounds -> [];
                local r2 = rec[2] else #outOfBounds -> [];
                vec_near(r0, [4.0, 12.0, -16.0], 0, 1.0e-10)
                    && vec_near(r1, [12.0, 37.0, -43.0], 0, 1.0e-10)
                    && vec_near(r2, [-16.0, -43.0, 98.0], 0, 1.0e-10)
            },
        },
    };

    // Failure-as-data: singular matrix -> #singularMatrix (and det == 0.0).
    local sing = [[1.0, 2.0], [2.0, 4.0]];
    local sing_ok = match solve(sing, [3.0, 6.0]) {
        #singularMatrix -> true,
        _ -> false,
    } && match inv(sing) {
        #singularMatrix -> true,
        _ -> false,
    } && near(det(sing) else #dimensionMismatch -> 99.0, 0.0, 1.0e-12);

    // Failure-as-data: indefinite and asymmetric matrices -> #notPositiveDefinite.
    local indef = [[1.0, 2.0], [2.0, 1.0]];
    local asym = [[4.0, 1.0], [0.0, 4.0]];
    local npd_ok = match cholesky(indef) {
        #notPositiveDefinite -> true,
        _ -> false,
    } && match cholesky(asym) {
        #notPositiveDefinite -> true,
        _ -> false,
    };

    // Failure-as-data: non-square / mismatched dimensions -> #dimensionMismatch.
    local rect = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]];
    local dim_ok = match solve(rect, [1.0, 2.0]) {
        #dimensionMismatch -> true,
        _ -> false,
    } && match inv(rect) {
        #dimensionMismatch -> true,
        _ -> false,
    } && match trace(rect) {
        #dimensionMismatch -> true,
        _ -> false,
    };

    (solve_ok, inv_ok, det_ok, chol_ok, sing_ok, npd_ok, dim_ok)
};
"#;
    assert_4way(
        "r6_linalg_dense_ops_and_failures",
        src,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn r6_linalg_structured_matrix_dispatch_4way() -> TestRes {
    let src = r#"
near(a: f64, b: f64, eps: f64) -> bool = (if a - b < 0.0 { b - a } else { a - b }) <= eps;

vec_near(a: [f64], b: [f64], i: int, eps: f64) -> bool =
    if a.len != b.len {
        false
    } else if i >= a.len {
        true
    } else {
        local ai = a[i] else #outOfBounds -> 0.0;
        local bi = b[i] else #outOfBounds -> 0.0;
        near(ai, bi, eps) && vec_near(a, b, i + 1, eps)
    };

main() -> (bool, bool, bool, bool, bool, bool, bool) = {
    // 1. Diagonal O(n) solve, inv, matmul, matvec, det, trace + singular check.
    local d = Diagonal(diag: [2.0, 4.0, 5.0]);
    local diag_ok = match solve(d, [6.0, 12.0, 25.0]) {
        #singularMatrix -> false,
        #dimensionMismatch -> false,
        x -> match inv(d) {
            #singularMatrix -> false,
            di -> match matmul(d, di) {
                #dimensionMismatch -> false,
                eye -> vec_near(x, [3.0, 3.0, 5.0], 0, 1.0e-12)
                    && vec_near(eye.diag, [1.0, 1.0, 1.0], 0, 1.0e-12)
                    && near(det(d), 40.0, 1.0e-12)
                    && near(trace(d), 11.0, 1.0e-12),
            },
        },
    } && match inv(Diagonal(diag: [2.0, 0.0, 5.0])) {
        #singularMatrix -> true,
        _ -> false,
    };

    // 2. UpperTriangular back-substitution, inv, transpose -> LowerTriangular, det.
    local u = UpperTriangular(rows: [[2.0, 1.0, 3.0], [0.0, 4.0, 2.0], [0.0, 0.0, 5.0]]);
    local upper_ok = match solve(u, [13.0, 14.0, 15.0]) {
        #singularMatrix -> false,
        #dimensionMismatch -> false,
        x -> match inv(u) {
            #singularMatrix -> false,
            #dimensionMismatch -> false,
            ui -> match matmul(u, ui) {
                #dimensionMismatch -> false,
                eye -> {
                    local e0 = eye.rows[0] else #outOfBounds -> [];
                    local lt = transpose(u);
                    local lt_det = det(lt) else #dimensionMismatch -> 0.0;
                    vec_near(x, [1.0, 2.0, 3.0], 0, 1.0e-12)
                        && vec_near(e0, [1.0, 0.0, 0.0], 0, 1.0e-12)
                        && near(det(u) else #dimensionMismatch -> 0.0, 40.0, 1.0e-12)
                        && near(lt_det, 40.0, 1.0e-12)
                },
            },
        },
    };

    // 3. LowerTriangular forward-substitution, inv, matvec.
    local l = LowerTriangular(rows: [[2.0, 0.0, 0.0], [3.0, 4.0, 0.0], [1.0, -2.0, 5.0]]);
    local lower_ok = match solve(l, [2.0, 11.0, 12.0]) {
        #singularMatrix -> false,
        #dimensionMismatch -> false,
        x -> match matvec(l, x) {
            #dimensionMismatch -> false,
            lx -> match inv(l) {
                #singularMatrix -> false,
                #dimensionMismatch -> false,
                li -> match matmul(l, li) {
                    #dimensionMismatch -> false,
                    eye -> {
                        local e2 = eye.rows[2] else #outOfBounds -> [];
                        vec_near(x, [1.0, 2.0, 3.0], 0, 1.0e-12)
                            && vec_near(lx, [2.0, 11.0, 12.0], 0, 1.0e-12)
                            && vec_near(e2, [0.0, 0.0, 1.0], 0, 1.0e-12)
                    },
                },
            },
        },
    };

    // 4. Orthogonal Q^T solve and inv (exact 3-4-5 Givens rotation, no #singularMatrix!).
    local q = Orthogonal(rows: [[0.6, -0.8], [0.8, 0.6]]);
    local orth_ok = match solve(q, [1.0, 2.0]) {
        #dimensionMismatch -> false,
        x -> {
            local qi = inv(q);
            match matmul(q, qi) {
                #dimensionMismatch -> false,
                eye -> {
                    local e0 = eye.rows[0] else #outOfBounds -> [];
                    local e1 = eye.rows[1] else #outOfBounds -> [];
                    vec_near(x, [2.2, 0.4], 0, 1.0e-12)
                        && vec_near(e0, [1.0, 0.0], 0, 1.0e-12)
                        && vec_near(e1, [0.0, 1.0], 0, 1.0e-12)
                },
            }
        },
    };

    // 5. SPD Cholesky solve, inv, and cholesky returning LowerTriangular.
    local s = Spd(rows: [[4.0, 2.0], [2.0, 5.0]]);
    local spd_ok = match solve(s, [8.0, 12.0]) {
        #notPositiveDefinite -> false,
        #dimensionMismatch -> false,
        x -> match inv(s) {
            #notPositiveDefinite -> false,
            #dimensionMismatch -> false,
            si -> match matmul(s.rows, si.rows) {
                #dimensionMismatch -> false,
                eye -> {
                    local e0 = eye[0] else #outOfBounds -> [];
                    vec_near(x, [1.0, 2.0], 0, 1.0e-11)
                        && vec_near(e0, [1.0, 0.0], 0, 1.0e-11)
                },
            },
        },
    };

    // 6. Banded tridiagonal solve, matvec, matmul.
    local tridiag = Banded(
        lower_bw: 1,
        upper_bw: 1,
        rows: [
            [2.0, -1.0, 0.0, 0.0],
            [-1.0, 2.0, -1.0, 0.0],
            [0.0, -1.0, 2.0, -1.0],
            [0.0, 0.0, -1.0, 2.0]
        ]
    );
    local band_ok = match solve(tridiag, [0.0, 0.0, 0.0, 5.0]) {
        #singularMatrix -> false,
        #dimensionMismatch -> false,
        x -> match matvec(tridiag, x) {
            #dimensionMismatch -> false,
            ax -> vec_near(x, [1.0, 2.0, 3.0, 4.0], 0, 1.0e-11)
                && vec_near(ax, [0.0, 0.0, 0.0, 5.0], 0, 1.0e-11),
        },
    };

    // 7. Coexistence of `inv` across `prelude.algebras` (`ComplexF64`) and `prelude.linalg` (`Diagonal`).
    local z_inv = inv(complex(3.0, 4.0));
    local coex_ok = near(re(z_inv), 0.12, 1.0e-12) && near(im(z_inv), -0.16, 1.0e-12);

    (diag_ok, upper_ok, lower_ok, orth_ok, spd_ok, band_ok, coex_ok)
};
"#;
    assert_4way(
        "r6_linalg_structured_dispatch",
        src,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn r6_linalg_prelude_linking_hygiene_privacy_and_shadowing() -> TestRes {
    let exports = embedded_prelude_exports();
    for sym in [
        "Diagonal",
        "UpperTriangular",
        "LowerTriangular",
        "Symmetric",
        "Hermitian",
        "Orthogonal",
        "Unitary",
        "Banded",
        "Spd",
        "LinalgError",
        "dot",
        "outer",
        "matmul",
        "matvec",
        "transpose",
        "trace",
        "norm2",
        "frobeniusNorm",
        "cross3",
        "cross7",
        "solve",
        "inv",
        "cholesky",
        "det",
    ] {
        assert!(exports.binary_search(&sym).is_ok(), "missing export {sym}");
    }

    // Demand-driven linking: pure arithmetic pulls zero prelude.linalg source,
    // while `norm2` pulls mangled `__zed_prel_la_sqrt`.
    assert!(!might_reference_embedded_prelude(
        "main() -> int = 1 + 2;\n"
    ));
    let plain_prep = prepare_source_with_prelude("main() -> int = 1 + 2;\n", true);
    assert!(!plain_prep.prelude_used);
    assert!(!plain_prep.source.contains("la_gauss_fwd"));
    let norm_prep = prepare_source_with_prelude("main() -> f64 = norm2([3.0, 4.0]);\n", true);
    assert!(norm_prep.prelude_used);
    assert!(norm_prep.source.contains("__zed_prel_la_sqrt"));

    // Private `local la_sqrt` helper is strictly invisible to user code.
    let priv_u = compile_source(
        "r6_linalg_private_helper.zed",
        "main() -> f64 = la_sqrt(4.0);\n",
        CompileConfig::default(),
    )?;
    assert!(
        priv_u.has_errors(),
        "local helper `la_sqrt` must not be callable"
    );

    // Disabling prelude rejects `dot` cleanly on exact user line.
    let no_prel = compile_source(
        "no_linalg_prel.zed",
        "ok() -> int = 1;\nbad() -> f64 | #dimensionMismatch = dot([1.0], [2.0]);\n",
        CompileConfig {
            use_prelude: false,
            ..CompileConfig::default()
        },
    )?;
    assert!(no_prel.has_errors() && !no_prel.prelude_used);
    assert!(
        no_prel
            .render_diagnostics(DiagFormat::Plain)
            .contains("no_linalg_prel.zed:2:")
    );

    // Hygienic user shadowing of `dot` overrides `prelude.linalg`.
    let shadow_src = "dot(a: int, b: int) -> int = a * b + 100;\nmain() -> int = dot(3, 4);\n";
    assert_4way("r6_linalg_shadow_dot", shadow_src, "int:112")
}

#[test]
fn r6_linalg_nan_propagation_and_empty_diagonal_4way() -> TestRes {
    let src = r#"
is_nan(x: f64) -> bool = x != x;

main() -> (bool, bool, bool, bool, bool, bool, bool, bool) = {
    local nan = 0.0 / 0.0;
    local n2_nan = is_nan(norm2([nan])) && is_nan(norm2([3.0, nan])) && is_nan(norm2([nan, 3.0]));
    local frob_nan = is_nan(frobeniusNorm([[1.0, nan], [2.0, 3.0]]));
    local det1_nan = match det([[nan]]) {
        #dimensionMismatch -> false,
        v -> is_nan(v),
    };
    local det2_nan = match det([[1.0, nan], [0.0, 1.0]]) {
        #dimensionMismatch -> false,
        v -> is_nan(v),
    };
    local chol_nan = match cholesky([[nan, 0.0], [0.0, 1.0]]) {
        #notPositiveDefinite -> true,
        _ -> false,
    };
    local solve_nan = match solve([[0.0, nan], [0.0, 0.0]], [1.0, 2.0]) {
        #singularMatrix -> true,
        _ -> false,
    } && match inv([[0.0, nan], [0.0, 0.0]]) {
        #singularMatrix -> true,
        _ -> false,
    };
    local empty_d = Diagonal(diag: []);
    local empty_solve = match solve(empty_d, []) {
        #singularMatrix -> false,
        #dimensionMismatch -> false,
        x -> x.len == 0,
    };
    local empty_inv_det = match inv(empty_d) {
        #singularMatrix -> false,
        di -> di.diag.len == 0 && det(empty_d) == 1.0,
    };
    (n2_nan, frob_nan, det1_nan, det2_nan, chol_nan, solve_nan, empty_solve, empty_inv_det)
};
"#;
    assert_4way(
        "r6_linalg_nan_and_empty_diag",
        src,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}
