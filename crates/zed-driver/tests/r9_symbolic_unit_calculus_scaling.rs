//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for
//! `R9-04/symbolic-surface-and-unit-calculus`:
//!
//! 1. Polynomial `integral` (`N = 32 -> 256` terms): `O(N log N)` work & heap bytes.
//! 2. Boolean `nnf` & `collect` (`N = 32 -> 256` clauses): linear work & heap bytes.
//! 3. Dimensional-unit calculus derivation (`N = 16 -> 128` chained `derivative`/`integral`
//!    sites in one module): linear work & heap bytes.
//! 4. Explicit negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation`
//!    fail closed under `ZED_BENCH_REQUIRE_PMU=1`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_opt::symbolic::{
    BinderAssumptions, BinderSpec, SymArena, SymCarrier, WorkBudget, collect, integral, nnf,
};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r9_symbolic_unit_calculus_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    min_work: f64,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_poly_sum(n: usize) -> (SymArena, zed_opt::symbolic::SymId, BinderAssumptions) {
    let mut a = SymArena::new();
    let x = a.var(0, SymCarrier::Rat);
    let mut acc = a.rat(Rat::from_int(Int::from(1)));
    let mut xpow = x;
    for k in 1..=n {
        let c = a.rat(Rat::from_int(Int::from((k as i64) + 1)));
        let term = a.mul(c, xpow);
        acc = a.add(acc, term);
        xpow = a.mul(xpow, x);
    }
    let mut ass = BinderAssumptions::new();
    ass.push(BinderSpec::new(SymCarrier::Rat));
    (a, acc, ass)
}

fn build_bool_chain(n: usize) -> (SymArena, zed_opt::symbolic::SymId, BinderAssumptions) {
    let mut a = SymArena::new();
    let pivot = a.var(0, SymCarrier::Bool);
    let mut ass = BinderAssumptions::new();
    ass.push(BinderSpec::new(SymCarrier::Bool));
    let not_p = a.not(pivot);
    let mut acc = a.and(pivot, not_p);
    for i in 1..=n {
        let vi = a.var(i as u32, SymCarrier::Bool);
        ass.push(BinderSpec::new(SymCarrier::Bool));
        let conj = a.and(pivot, vi);
        let neg_c = a.not(conj);
        acc = a.or(acc, neg_c);
    }
    (a, acc, ass)
}

fn build_unit_calculus_module(n: usize) -> String {
    let mut s = String::from(
        "main() -> f64 with units(\"m\") {\n\
         \x20\x20\x20\x20t0 = 2.0 with units(\"s\");\n\
         \x20\x20\x20\x20c0 = 1.0 with units(\"m\");\n",
    );
    for i in 0..n {
        let _ = writeln!(
            s,
            "    p{i} = (t: f64 with units(\"s\")) -> ({}.0 with units(\"m s^-2\")) * t * t;",
            i + 1
        );
        let _ = writeln!(s, "    v{i} = derivative(p{i});");
        let _ = writeln!(s, "    b{i} = integral(v{i});");
        let _ = writeln!(s, "    r{i} = b{i}(t0, c0);");
    }
    let _ = write!(s, "    r0");
    for i in 1..n {
        let _ = write!(s, " + r{i}");
    }
    s.push_str("\n}\n");
    s
}

#[test]
fn scaling_integral_and_bool_normal_forms_linear() -> TestRes {
    let rep_int = check_scaling_fresh(
        "r9_sym_integral_poly_32_to_256",
        32,
        5,
        build_poly_sum,
        |(mut a, root, ass)| {
            let res = integral(&mut a, root, 0, 1, &ass, WorkBudget::new(8192));
            assert!(res.is_ok(), "integral failed: {:?}", res.err());
            let id = res.map(|r| r.expr.0).unwrap_or(0);
            black_box((a, id))
        },
    )?;
    assert_linear(
        &rep_int,
        BytesExpectation::MustAllocate,
        6.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let rep_bool = check_scaling_fresh(
        "r9_sym_nnf_collect_32_to_256",
        32,
        5,
        build_bool_chain,
        |(mut a, root, ass)| {
            let n = nnf(&mut a, root, WorkBudget::new(16384)).ok();
            let c = n.and_then(|r| collect(&mut a, r.expr, &ass, WorkBudget::new(16384)).ok());
            assert!(c.is_some());
            let id = c.map(|r| r.expr.0).unwrap_or(0);
            black_box((a, id))
        },
    )?;
    assert_linear(
        &rep_bool,
        BytesExpectation::MustAllocate,
        6.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_unit_calculus_module_check_linear() -> TestRes {
    let rep = check_scaling(
        "r9_unit_calculus_check_64_to_512",
        64,
        5,
        build_unit_calculus_module,
        |src| {
            let mut int = Interner::new();
            let (_, _, typed) =
                check_module_source_with_config(FileId(0), src, &mut int, CheckConfig::DOT_ASSIGN);
            assert!(!typed.has_errors(), "{:?}", typed.diags);
            black_box(typed.expr_types.len())
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_negative_controls_prove_checks_fail() -> TestRes {
    let quad = check_scaling(
        "r9_sym_neg_quad_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "r9_sym_neg_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    log_report(&alloc_rep);
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
    assert!(
        matches!(
            alloc_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );
    Ok(())
}
