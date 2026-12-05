//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for `zed-domains::units`
//! (`R6-01a/unit-algebra`):
//! 1. `units_parse_and_expand_128_to_1024`: `<= 9.0x` work & bytes (`MustAllocate`).
//! 2. `units_whole_name_lookup_zero_alloc_1024_to_8192`: `<= 9.0x` work, **`ExpectZero` (`0 -> 0 B`)**.
//! 3. `units_gaussian_chain_inference_64_to_512`: `<= 9.0x` work & bytes (`MustAllocate`).
//! 4. Quadratic & `ExpectZero` negative controls proving every check can fail.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_domains::units::{
    UnitAxisId, UnitDef, UnitInferSolver, UnitRegistry, UnitTerm, UnitVarId, UnitVec,
    build_prelude_registry, parse_unit_text,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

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

#[test]
fn units_algebra_pmu_scaling_and_negative_controls() {
    // 1. Parse + memoized DFS alias expansion scaling (128 -> 1,024).
    let parse_expand_rep = check_scaling_allocating(
        "units_parse_and_expand_128_to_1024",
        128,
        5,
        |n| {
            let mut defs = Vec::with_capacity(n + 2);
            defs.push(UnitDef::base("m"));
            defs.push(UnitDef::base("s"));
            for i in 0..n {
                let expr = if i == 0 {
                    "m/s".to_owned()
                } else {
                    format!("u{} m/s", i - 1)
                };
                defs.push(UnitDef::derived(format!("u{i}"), expr));
            }
            let texts: Vec<String> = (0..n).map(|i| format!("u{i}^(3/2)/s")).collect();
            (defs, texts)
        },
        |(defs, texts)| {
            let mut int = Interner::new();
            let mut reg = UnitRegistry::new();
            for d in defs {
                let _ = reg.register_def(d.clone());
            }
            let _ = reg.ensure_expanded(&mut int);
            let mut total_axes = 0usize;
            for t in texts {
                if let Ok(p) = parse_unit_text(t) {
                    black_box(p);
                }
                if let Ok(u) = reg.resolve_text(t, &mut int) {
                    total_axes += u.vec.len();
                }
            }
            black_box(total_axes);
        },
    )
    .expect("units_parse_and_expand_128_to_1024 benchmark must run");
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        parse_expand_rep.name,
        parse_expand_rep.work_ratio,
        parse_expand_rep.work_small,
        parse_expand_rep.work_large,
        parse_expand_rep.bytes_ratio,
        parse_expand_rep.bytes_small,
        parse_expand_rep.bytes_large,
        parse_expand_rep.metric,
    );
    assert_linear_alloc(&parse_expand_rep);

    // 2. Whole-name lookup zero-allocation scaling (1,024 -> 8,192, ExpectZero: 0 -> 0 B).
    let mut int = Interner::new();
    let (prelude, _ids) = build_prelude_registry(&mut int).expect("prelude must build");
    let lookup_keys: &[&str] = &[
        "m",
        "km",
        "μm",
        "micron",
        "kg",
        "ms",
        "Hz",
        "kHz",
        "N",
        "Pa",
        "J",
        "W",
        "kΩ",
        "kilohm",
        "°C",
        "degC",
        "min",
        "h",
        "°",
        "KiB",
        "Mbit",
        "B",
        "bit",
        "char16",
        "codepoint",
        "eV",
        "pc",
        "Å",
        "Ang",
        "mL",
        "mℓ",
        "kBq",
    ];
    let lookup_rep = check_scaling(
        "units_whole_name_lookup_zero_alloc_1024_to_8192",
        1_024,
        5,
        |n| {
            let mut queries = Vec::with_capacity(n);
            for i in 0..n {
                queries.push(lookup_keys[i % lookup_keys.len()]);
            }
            queries
        },
        |queries| {
            let mut hits = 0usize;
            for &q in queries.iter() {
                if prelude.lookup_name(q).is_some() {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )
    .expect("units_whole_name_lookup_zero_alloc_1024_to_8192 benchmark must run");
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        lookup_rep.name,
        lookup_rep.work_ratio,
        lookup_rep.work_small,
        lookup_rep.work_large,
        lookup_rep.bytes_ratio,
        lookup_rep.bytes_small,
        lookup_rep.bytes_large,
        lookup_rep.metric,
    );
    assert!(
        lookup_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(lookup_rep.work_ratio <= PREFERRED_RATIO);
    assert!(
        lookup_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_ok(),
        "whole-name lookup must allocate 0 bytes: ({} -> {})",
        lookup_rep.bytes_small,
        lookup_rep.bytes_large
    );

    // 3. Sparse Gaussian elimination chain inference scaling (64 -> 512).
    let gauss_rep = check_scaling_allocating(
        "units_gaussian_chain_inference_64_to_512",
        64,
        5,
        |n| {
            let m = UnitAxisId(0);
            let s = UnitAxisId(1);
            let tm = UnitTerm::known(UnitVec::from_axis(m));
            let ts = UnitTerm::known(UnitVec::from_axis(s));
            let two = Rat::from_int(Int::from(2));
            let mut solver = UnitInferSolver::new();
            solver.ensure_vars(n as u32);
            // Reverse-ordered rational banded chain (`v_{n-1} = m/s`, alternating
            // `v_{2j}^2 / v_{2j+1} = m` and `v_{2j+1} / v_{2j+2}^2 = m` so exponents
            // stay exact half-integers while exercising non-unit pivots & back-sub).
            solver.add_eq(UnitTerm::var(UnitVarId((n - 1) as u32)), tm.div(&ts));
            for k in 0..(n - 1) {
                let vk = UnitTerm::var(UnitVarId(k as u32));
                let vk1 = UnitTerm::var(UnitVarId((k + 1) as u32));
                if k % 2 == 0 {
                    solver.add_eq(vk.pow(&two).div(&vk1), tm.clone());
                } else {
                    solver.add_eq(vk.div(&vk1.pow(&two)), tm.clone());
                }
            }
            solver
        },
        |solver| {
            let sol = solver.solve().expect("chain system must be satisfiable");
            black_box(sol.subst.len());
        },
    )
    .expect("units_gaussian_chain_inference_64_to_512 benchmark must run");
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        gauss_rep.name,
        gauss_rep.work_ratio,
        gauss_rep.work_small,
        gauss_rep.work_large,
        gauss_rep.bytes_ratio,
        gauss_rep.bytes_small,
        gauss_rep.bytes_large,
        gauss_rep.metric,
    );
    assert_linear_alloc(&gauss_rep);

    // 4a. Negative control: quadratic O(n^2) work must be rejected!
    let quad_err = check_scaling(
        "units_quadratic_negative_control",
        64,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs.iter() {
                for &b in xs.iter() {
                    acc = acc.wrapping_add(a.wrapping_mul(b).wrapping_add(1));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail WorkLimitExceeded, got {quad_err:?}"
    );
    println!("quadratic negative control rejected as expected: {quad_err:?}");

    // 4b. Negative control: ExpectZero must reject a deliberately allocating workload!
    let alloc_rep = check_scaling_allocating(
        "units_expect_zero_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )
    .expect("negative-control allocating benchmark must run");
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "ExpectZero negative control must reject allocating closure"
    );
    println!("ExpectZero negative control rejected as expected");
}
