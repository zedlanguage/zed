//! Hardware-PMU `1x -> 8x` scaling benchmarks & negative controls for
//! `R5-03/ddg-static-gen-b` (`F-09`–`F-12`):
//! 1. `F-09` whitelist polarity `fix_check` (`64 -> 512` loops),
//! 2. `F-10` multi-var binary-search / conditional variant & all-scope descent (`64 -> 512` functions),
//! 3. `F-12` surface `.patch` / `.splice` type-checking & ZIR+Kernel lowering (`32 -> 256` functions),
//! 4. `F-11` zero-allocation `check_port_purity_with_key_witness` (`1,024 -> 8,192` checks, `ExpectZero`),
//! 5. Explicit quadratic (`WorkLimitExceeded`) and `ExpectZero` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_check::ports::check_port_purity_with_key_witness;
use zed_check::{
    Commutes, PortCommitStrength, PortDirection, PortFailureAction, PortKind, PortSpec,
    PureRegionKind, check_module_source, elaborate_unit_checked,
};
use zed_intern::Interner;
use zed_span::{FileId, Span};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn gen_f09_fix_polarity_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 210);
    src.push_str("@monotone add_true(s: Set(bool)) -> Set(bool) = s.union({ true });\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "fix_{i}(k: int, v: int) {{ local r1 = loop {{ initial s: Set(bool) = Set(); s' = if s.contains(true) {{ s.union(add_true(s)) }} else {{ s }}; until s' == s; }}; local r2 = loop {{ initial m: Map(int, int) = Map(); m' = if k in m {{ m }} else {{ m.set(k, v) }}; until m' == m; }}; (r1, r2) }}"
        );
    }
    src
}

fn gen_f10_multi_var_descent_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 256);
    for i in 0..n {
        let _ = writeln!(
            src,
            "@total bs_{i}(xs: [int], target: int) -> int {{ local r = loop {{ initial lo = 0; initial hi = xs.len(); while lo < hi; local mid = (lo + hi) div 2; lo' = if (xs[mid] else #outOfBounds -> 0) < target {{ mid + 1 }} else {{ lo }}; hi' = if (xs[mid] else #outOfBounds -> 0) < target {{ hi }} else {{ mid }}; }}; r.lo }}"
        );
    }
    src
}

fn gen_f12_patch_splice_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 192);
    for i in 0..n {
        let _ = writeln!(
            src,
            "ps_{i}(m: Map(int, int)) = (m.patch({{ 1 -> #set({i}), 2 -> #insert({i}) }}), [1, 2, 3].patch({{ 0 -> #set({i}) }}), [1, 2, 3].splice({{ 1 -> [#set({i}), #insert(7)] }}));"
        );
    }
    src
}

fn gen_f11_unit_ports_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 210);
    src.push_str("release_h(x: int) -> int = x;\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "port_{i}(raw: int) -> int | #ioError {{ local p = raw with commutes(#distinctKeys); for k in 0..<3 {{ p[k + 1] <- k; }}; local h = 1 with mustConsume(by: [release_h], else: \"close\"); release_h(h) }}"
        );
    }
    src
}

fn assert_linear_alloc(rep: &ScalingReport) -> TestRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {br:.2}x > {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn scaling_f09_f10_f11_f12_and_negative_controls() -> TestRes {
    // 1. F-09 whitelist polarity `fix_check` scaling (`64 -> 512`, 1x -> 8x).
    let rep_f09 = check_scaling_allocating(
        "zed_check_f09_fix_polarity_64_to_512",
        64,
        3,
        gen_f09_fix_polarity_source,
        |src| {
            let mut interner = Interner::new();
            let (_, _, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(!typed.has_errors());
            black_box((typed, interner))
        },
    )?;
    assert_linear_alloc(&rep_f09)?;

    // 2. F-10 multi-var binary-search variant + all-scope descent (`64 -> 512`, 1x -> 8x).
    let rep_f10 = check_scaling_allocating(
        "zed_check_f10_multi_var_descent_64_to_512",
        64,
        3,
        gen_f10_multi_var_descent_source,
        |src| {
            let mut interner = Interner::new();
            let (_, _, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(!typed.has_errors());
            black_box((typed, interner))
        },
    )?;
    assert_linear_alloc(&rep_f10)?;

    // 3. F-12 `.patch` / `.splice` typecheck + ZIR + Kernel lowering (`32 -> 256`, 1x -> 8x).
    let rep_f12 = check_scaling_allocating(
        "zed_check_f12_patch_splice_elab_32_to_256",
        32,
        3,
        gen_f12_patch_splice_source,
        |src| {
            let mut interner = Interner::new();
            let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
            assert!(!t.has_errors());
            let elab = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner);
            assert!(elab.is_ok());
            black_box((elab, p, r, t, interner))
        },
    )?;
    assert_linear_alloc(&rep_f12)?;

    // 4. F-11 zero-allocation `check_port_purity_with_key_witness` (`1,024 -> 8,192`, `ExpectZero`).
    let stack = [PureRegionKind::Fam];
    let rep_f11 = check_scaling(
        "zed_check_f11_port_purity_zero_alloc_1024_to_8192",
        1024,
        5,
        |n| {
            let mut interner = Interner::new();
            let spec = PortSpec {
                name: interner.intern("kv"),
                direction: PortDirection::OutStream,
                kind: PortKind::Output,
                commit_strength: PortCommitStrength::Transactional,
                commutes: Commutes::DistinctKeys,
                overflow: None,
                bound: None,
                has_coalesce: false,
                has_timeout: false,
                nonblocking: false,
                failure_action: PortFailureAction::Bubble,
                is_log: false,
                span: Span::synthetic(),
            };
            (n, spec, interner)
        },
        |(n, spec, interner)| {
            let mut ok = 0usize;
            for _ in 0..*n {
                if check_port_purity_with_key_witness(
                    spec,
                    &stack,
                    true,
                    true,
                    Span::synthetic(),
                    interner,
                )
                .is_ok()
                {
                    ok += 1;
                }
            }
            black_box(ok)
        },
    )?;
    log_report(&rep_f11);
    rep_f11.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_f11.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_f11.work_ratio <= PREFERRED_RATIO,
        "F-11 purity work {:.2}x > {PREFERRED_RATIO:.1}x",
        rep_f11.work_ratio
    );

    // 4b. F-11 unit-wide lexical-scoped `check_unit_ports` (`64 -> 512`, 1x -> 8x).
    let rep_f11_unit = check_scaling_allocating(
        "zed_check_f11_check_unit_ports_64_to_512",
        64,
        3,
        gen_f11_unit_ports_source,
        |src| {
            let mut interner = Interner::new();
            let (_, _, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(!typed.has_errors());
            black_box((typed, interner))
        },
    )?;
    assert_linear_alloc(&rep_f11_unit)?;

    // 5. Explicit quadratic negative control proving `> 10.5x` work fails with `WorkLimitExceeded`.
    let quad_err = check_scaling(
        "zed_check_ddg_gen_b_quadratic_negative_control",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(black_box(x ^ y));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_err:?}"
    );

    // 6. Explicit `ExpectZero` negative control proving unexpected allocation is rejected.
    let alloc_neg = check_scaling(
        "zed_check_ddg_gen_b_expect_zero_negative_control",
        256,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating closure must fail BytesExpectation::ExpectZero"
    );
    Ok(())
}
