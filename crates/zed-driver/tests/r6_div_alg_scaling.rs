//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `R6-02a/div-alg`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`):
//! 1. `r6_div_alg_ast_check_64_to_512`: iterative `O(|AST|)` `check_ast_algebras`
//!    over complex/quaternion/octonion expressions, C99 elementary calls, and
//!    exact integer roots/logs (`<= 9.0x` work & bytes, `MustAllocate`).
//! 2. `r6_div_alg_cayley_dickson_oct_128_to_1024`: flat non-recursive Cayley-Dickson
//!    exact `CdInt` octonion and `CdRat` quaternion products + inverses + Hurwitz
//!    checks (`<= 9.0x` work & bytes, `MustAllocate`).
//! 3. `r6_div_alg_exact_int_roots_128_to_1024`: exact arbitrary-precision `isqrt`,
//!    `iroot`, `ilog2`, `ilog` over 90-bit integers (`<= 9.0x` work & bytes, `MustAllocate`).
//! 4. `r6_div_alg_flags_and_laws_zero_alloc_1024_to_8192`: `O(1)` `algebra_flags`,
//!    `embed_same_carrier`, `check_reassociation_allowed`, and `check_reduction_op`
//!    (`<= 9.0x` work, **`ExpectZero` `0 -> 0 B`**).
//! 5. Quadratic & `ExpectZero` allocating negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_check::algebras::{
    AlgebraType, CdInt, CdRat, DivisionAlgebraKind, ReductionKind, ReductionOp, ScalarCarrier,
    algebra_flags, check_ast_algebras, check_reassociation_allowed, check_reduction_op,
    embed_same_carrier, exact_ilog, exact_ilog2, exact_iroot, exact_isqrt, verify_hurwitz_int,
    verify_hurwitz_rat,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_rat(n: i64, d: i64) -> Rat {
    Rat::new(Int::from(n), Int::from(d)).unwrap_or_else(|_| Rat::zero())
}

fn assert_linear_alloc(report: &ScalingReport) {
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below 4.0x",
        report.name,
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must record heap allocations",
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(!report.above_preferred, "{} above preferred", report.name);
}

fn log_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

fn build_algebra_program(n: usize) -> String {
    let mut src = String::with_capacity(n * 180 + 256);
    src.push_str("bench_alg(z0: complex(f64), q0: quat(f64), o0: oct(f64)) -> f64 = {\n");
    for i in 0..n {
        let k = (i % 7) + 2;
        let v = (i + 1) * 17;
        let _ = writeln!(
            src,
            "    local z_{i} = csqrt(z0 + complex(1.0, 2.0));\n    local q_{i} = q0 * inv(q0);\n    local o_{i} = conj(o0) + o0;\n    local h_{i} = hypot(re(z_{i}), normSq(q_{i})) + normSq(o_{i});\n    local r_{i} = isqrt({v}) + iroot({k}, {v}) + ilog2({v}) + ilog(2, {v});"
        );
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(src, "    h_{last}\n}};\n");
    src
}

fn alg_plain(kind: DivisionAlgebraKind, carrier: ScalarCarrier) -> AlgebraType {
    match kind {
        DivisionAlgebraKind::Real => AlgebraType::real(carrier),
        DivisionAlgebraKind::Complex => AlgebraType::complex(carrier),
        DivisionAlgebraKind::Quat => AlgebraType::quat(carrier),
        DivisionAlgebraKind::Oct => AlgebraType::oct(carrier),
    }
}

#[test]
fn r6_div_alg_pmu_scaling_and_negative_controls() -> TestRes {
    let sp = Span::synthetic();
    let mut base_int = Interner::new();
    let base_env = UnitCheckEnv::with_prelude(&mut base_int)?;

    // 1. Iterative `O(|AST|)` `check_ast_algebras` (64 -> 512, MustAllocate).
    let ast_rep = check_scaling_allocating(
        "r6_div_alg_ast_check_64_to_512",
        64,
        5,
        |n| {
            let src = build_algebra_program(n);
            let mut int = base_int.clone();
            let parsed = parse_module(FileId(0), &src, &mut int);
            assert!(parsed.errors.is_empty(), "bench program must parse cleanly");
            (
                parsed.arena,
                parsed.top_decls,
                RefCell::new((base_env.clone(), int)),
            )
        },
        |(arena, top_decls, cell)| {
            let mut guard = cell.borrow_mut();
            let (env, int) = &mut *guard;
            let res = check_ast_algebras(env, arena, top_decls, int);
            black_box(res.expr_types.len() + res.diagnostics.len());
        },
    )?;
    log_report(&ast_rep);
    assert_linear_alloc(&ast_rep);

    // 2. Flat Cayley-Dickson `CdInt` octonion + `CdRat` quaternion ops & Hurwitz checks (128 -> 1,024, MustAllocate).
    let cd_rep = check_scaling_allocating(
        "r6_div_alg_cayley_dickson_oct_128_to_1024",
        128,
        5,
        |n| {
            let mut octs = Vec::with_capacity(n);
            let mut quats = Vec::with_capacity(n);
            for i in 0..n {
                let k = (i as i64) + 1;
                let a = CdInt::Oct([k, k + 1, -k, 2, 3, -1, k + 2, 1].map(Int::from));
                let b = CdInt::Oct([2, -k, 1, k + 3, -2, 1, -1, k].map(Int::from));
                octs.push((a, b));
                let qa = CdRat::Quat([mk_rat(k, 3), mk_rat(-1, 2), mk_rat(k + 2, 5), mk_rat(1, 7)]);
                let qb = CdRat::Quat([mk_rat(2, 3), mk_rat(k, 5), mk_rat(-3, 4), mk_rat(1, 2)]);
                quats.push((qa, qb));
            }
            (octs, quats)
        },
        |(octs, quats)| {
            let mut acc = 0usize;
            for ((oa, ob), (qa, qb)) in octs.iter().zip(quats.iter()) {
                let hi = verify_hurwitz_int(oa, ob);
                acc += usize::from(hi.conj_anti_homomorphism && hi.norm_multiplicative);
                let hr = verify_hurwitz_rat(qa, qb);
                acc += usize::from(hr.conj_anti_homomorphism && hr.norm_multiplicative);
                if let Some(qi) = qa.inv() {
                    let prod = qa.mul(&qi);
                    acc += usize::from(prod.components()[0] == Rat::one());
                }
            }
            black_box(acc);
        },
    )?;
    log_report(&cd_rep);
    assert_linear_alloc(&cd_rep);

    // 3. Exact arbitrary-precision `isqrt`, `iroot`, `ilog2`, `ilog` (128 -> 1,024, MustAllocate).
    let roots_rep = check_scaling_allocating(
        "r6_div_alg_exact_int_roots_128_to_1024",
        128,
        5,
        |n| {
            let base = Int::from(1_000_000_000_i64);
            let big = base.mul(&base).mul(&base);
            let mut vals = Vec::with_capacity(n);
            for i in 0..n {
                vals.push(big.add(&Int::from((i as i64) * 7_919 + 17)));
            }
            (vals, Int::from(10))
        },
        |(vals, b10)| {
            let mut acc = 0u64;
            for v in vals {
                let s = exact_isqrt(v);
                acc = acc.wrapping_add(s.to_u64().unwrap_or(0));
                let r = exact_iroot(3, v);
                acc = acc.wrapping_add(r.to_u64().unwrap_or(0));
                acc = acc.wrapping_add(exact_ilog2(v));
                acc = acc.wrapping_add(exact_ilog(b10, v));
            }
            black_box(acc);
        },
    )?;
    log_report(&roots_rep);
    assert_linear_alloc(&roots_rep);

    // 4. Zero-allocation `O(1)` algebra flags, embeddings, reassociation & reduction checks (1,024 -> 8,192, ExpectZero).
    let kinds = [
        DivisionAlgebraKind::Real,
        DivisionAlgebraKind::Complex,
        DivisionAlgebraKind::Quat,
        DivisionAlgebraKind::Oct,
    ];
    let carriers = [
        ScalarCarrier::Int,
        ScalarCarrier::Rat,
        ScalarCarrier::F16,
        ScalarCarrier::Bf16,
        ScalarCarrier::F32,
        ScalarCarrier::F64,
    ];
    let zero_rep = check_scaling(
        "r6_div_alg_flags_and_laws_zero_alloc_1024_to_8192",
        1_024,
        7,
        |n| {
            let mut items = Vec::with_capacity(n);
            for i in 0..n {
                let k1 = kinds[i % kinds.len()];
                let k2 = kinds[(i / 4) % kinds.len()];
                let c = carriers[(i / 16) % carriers.len()];
                items.push((k1, k2, c));
            }
            items
        },
        |items| {
            let mut hits = 0usize;
            for &(k1, k2, c) in items {
                let f = algebra_flags(k1, c);
                hits += usize::from(f.licenses_mul_reassociation(false));
                hits += usize::from(f.licenses_mul_commutation(false));
                hits += usize::from(f.requires_ordered_mul_reduction());
                hits += usize::from(f.rejects_unordered_mul_reduction());
                let t1 = alg_plain(k1, c);
                let t2 = alg_plain(k2, c);
                if let Ok((merged, _)) = embed_same_carrier(&t1, &t2, sp) {
                    hits += usize::from(merged.dimension());
                }
                let exact_ty = alg_plain(k1, ScalarCarrier::Rat);
                hits += usize::from(
                    check_reassociation_allowed(&exact_ty, ReductionOp::Add, false, sp).is_ok(),
                );
                let red_kind = if k1 == DivisionAlgebraKind::Oct {
                    ReductionKind::OrderedFoldL
                } else {
                    ReductionKind::UnorderedReduce
                };
                hits += usize::from(
                    check_reduction_op(&t1, red_kind, ReductionOp::Mul, false, sp).is_ok(),
                );
            }
            black_box(hits);
        },
    )?;
    log_report(&zero_rep);
    assert!(
        zero_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(zero_rep.work_ratio <= PREFERRED_RATIO);
    assert!(
        zero_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "flags & law checks must allocate 0 bytes, got {} -> {}",
        zero_rep.bytes_small,
        zero_rep.bytes_large
    );

    // 5a. Quadratic negative control MUST fail with `WorkLimitExceeded`.
    let quad_neg = check_scaling(
        "r6_div_alg_quadratic_negative_control",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) as u64).wrapping_mul(31));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_neg, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_neg:?}"
    );

    // 5b. `ExpectZero` negative control MUST fail when allocations happen.
    let alloc_neg = check_scaling(
        "r6_div_alg_expect_zero_negative_control",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must reject allocating closure"
    );
    Ok(())
}
