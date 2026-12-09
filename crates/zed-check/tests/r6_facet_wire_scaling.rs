//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for the
//! `R6-01b` facet wiring (`design/04-04 §4`, `§6`, `§7.3`, `§8.4`):
//! 1. Facet prescan `scan_facet_use` (`<= 9.0x`, `ExpectZero`).
//! 2. Unit-body lowering + checking `check_unit_bodies` (`<= 9.0x`, `MustAllocate`).
//! 3. Call-site tensor shapes `check_call_shapes` (`<= 9.0x`, `MustAllocate`),
//!    once over many callees and once with rank `D` and call count `C` growing
//!    `8x` together on one argument (uncached cost `O(C * D)` would be `64x`).
//! 4. Full `check_unit` with taint and `@cryptosafe` secret-index rejection
//!    (`<= 9.0x`, `MustAllocate`).
//! 5. Negative controls: quadratic work, uncached `O(C * D)` shape checks, and
//!    `ExpectZero` allocation.
//!
//! Parsing, resolution, and environment construction happen in setup closures;
//! consumed inputs are returned so they drop outside the measured region.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::facet_wire::{check_call_shapes, check_unit_bodies, scan_facet_use};
use zed_check::unit_check::UnitCheckEnv;
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_diag::DiagBag;
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn report(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > {PREFERRED_RATIO}x",
            rep.name, rep.work_ratio
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!("{} bytes ratio {br:.2}x > {PREFERRED_RATIO}x", rep.name).into());
    }
    Ok(())
}

/// `n` unit-annotated functions, each with a block, a call, and a comparison.
fn units_src(n: usize) -> String {
    let mut s = String::new();
    for i in 0..n {
        let _ = writeln!(
            s,
            "f{i}(d: f64 with units(\"m\"), t: f64 with units(\"s\")) -> f64 with units(\"m/s\") = {{ local v = d / t; if d > d {{ v }} else {{ v + v }} }};\n\
             g{i}(x: f64 with units(\"m\"), y: f64 with units(\"s\")) -> f64 with units(\"m/s\") = f{i}(x, y) - f{i}(x, y);"
        );
    }
    s
}

/// `n` shaped callees, each called once with a mismatched and once with a matching shape.
fn shapes_src(n: usize) -> String {
    let mut s = String::new();
    for i in 0..n {
        let _ = writeln!(
            s,
            "p{i}(a: [f64; 2, 3]) -> f64 = 1.0;\n\
             q{i}(b: [f64; 3, 2], c: [f64; 2, 3]) -> f64 = p{i}(b) + p{i}(c);"
        );
    }
    s
}

/// One rank-`n` callee and one rank-`n` argument whose last axis conflicts,
/// passed in `calls` calls.
fn rank_src(n: usize, calls: usize) -> String {
    let dims = |last: &str| {
        let mut d = "2, ".repeat(n - 1);
        d.push_str(last);
        d
    };
    let mut s = format!(
        "p(a: [f64; {}]) -> f64 = 1.0;\nq(b: [f64; {}]) -> int = {{\n",
        dims("2"),
        dims("3")
    );
    for i in 0..calls {
        let _ = writeln!(s, "  local _c{i} = p(b);");
    }
    s.push_str("  0\n};\n");
    s
}

fn call_shapes(interner: &Interner, parsed: &ParseOutput, resolved: &ResolvedUnit) -> DiagBag {
    let mut diags = DiagBag::new();
    check_call_shapes(
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        interner,
        &mut diags,
    );
    diags
}

/// `n` `@cryptosafe` lookups with a secret index and `n` taint-checked renders.
fn crypto_src(n: usize) -> String {
    let mut s = String::new();
    for i in 0..n {
        let _ = writeln!(
            s,
            "@cryptosafe\nlk{i}(tbl: [int], k: int with taint(#secret)) -> int = tbl[k] else #outOfBounds -> 0;\n\
             r{i}(q: Utf8String with taint(#untrusted)) -> Utf8String with taint(#clean) = q;"
        );
    }
    s
}

/// `n` nested RHS bindings inside one `@cryptosafe` function propagating one
/// secret parameter outward (`v0 = { v1 = { ... v_{n-1} = k; ... }; v1 }`).
/// Naive per-binding RHS walks are `O(n^2)`; `rhs_owners` makes it `O(n)`.
fn nested_secret_src(n: usize) -> String {
    let mut s =
        String::from("@cryptosafe\nchain(tbl: [int], k: int with taint(#secret)) -> int = { ");
    for i in 0..n {
        let _ = write!(s, "local v{i} = ");
        if i + 1 < n {
            s.push_str("{ ");
        } else {
            s.push_str("k; ");
        }
    }
    for i in (1..n).rev() {
        let _ = write!(s, "v{i} }}; ");
    }
    s.push_str("tbl[v0] else #outOfBounds -> 0 };\n");
    s
}

fn parse_resolve(src: &str) -> (Interner, ParseOutput, ResolvedUnit) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (interner, parsed, resolved)
}

#[test]
fn r6_facet_wire_pmu_scaling_prescan_and_unit_bodies() -> TestRes {
    // 1. Prescan (1,024 -> 8,192 functions), zero allocation.
    let scan = check_scaling(
        "r6_facet_wire_prescan_1024_to_8192",
        1_024,
        3,
        |n| parse_resolve(&units_src(n)),
        |(interner, parsed, _)| black_box(scan_facet_use(&parsed.arena, interner)),
    )?;
    report(&scan, BytesExpectation::ExpectZero)?;

    // 2. Unit-body lowering and checking (256 -> 2,048 function pairs).
    let units = check_scaling_fresh(
        "r6_facet_wire_unit_bodies_256_to_2048",
        256,
        3,
        |n| {
            let (mut interner, parsed, resolved) = parse_resolve(&units_src(n));
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
            );
            let env = UnitCheckEnv::with_prelude(&mut interner).ok();
            (interner, parsed, resolved, typed, env)
        },
        |(mut interner, parsed, resolved, mut typed, mut env)| {
            let diags = env.as_mut().map(|env| {
                check_unit_bodies(
                    env,
                    &parsed.arena,
                    &parsed.top_decls,
                    &resolved,
                    &mut typed,
                    &mut interner,
                )
            });
            // Returned so the inputs drop after the counters are read.
            black_box((diags, interner, parsed, resolved, typed, env))
        },
    )?;
    report(&units, BytesExpectation::MustAllocate)
}

#[test]
fn r6_facet_wire_pmu_scaling_call_shapes() -> TestRes {
    // 3. Call-site tensor shapes (256 -> 2,048 callee pairs), one mismatch per pair.
    let shapes = check_scaling(
        "r6_facet_wire_call_shapes_256_to_2048",
        256,
        3,
        |n| parse_resolve(&shapes_src(n)),
        |(interner, parsed, resolved)| black_box(call_shapes(interner, parsed, resolved)),
    )?;
    report(&shapes, BytesExpectation::MustAllocate)?;

    // 3b. Rank `D` and call count `C` grow together (128 -> 1,024 each).
    let rank = check_scaling(
        "r6_facet_wire_call_shapes_rank_and_calls_128_to_1024",
        128,
        3,
        |n| {
            let (interner, parsed, resolved) = parse_resolve(&rank_src(n, n));
            let found = call_shapes(&interner, &parsed, &resolved).as_slice().len();
            assert_eq!(found, n, "every call reports the conflicting last axis");
            (interner, parsed, resolved)
        },
        |(interner, parsed, resolved)| black_box(call_shapes(interner, parsed, resolved)),
    )?;
    report(&rank, BytesExpectation::MustAllocate)?;
    uncached_shapes_control()
}

#[test]
fn r6_facet_wire_pmu_scaling_check_unit_taint_cryptosafe() -> TestRes {
    // 4. Full `check_unit` with taint and `@cryptosafe` leak rejection (64 -> 512).
    let crypto = check_scaling_fresh(
        "r6_facet_wire_check_unit_taint_cryptosafe_64_to_512",
        64,
        3,
        |n| parse_resolve(&crypto_src(n)),
        |(mut interner, parsed, resolved)| {
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
            );
            black_box((typed, interner, parsed, resolved))
        },
    )?;
    report(&crypto, BytesExpectation::MustAllocate)?;

    // 4b. Nested block bindings inside `@cryptosafe` (32 -> 256 nesting depth).
    let nested = check_scaling_fresh(
        "r6_facet_wire_cryptosafe_nested_secrets_32_to_256",
        32,
        3,
        |n| parse_resolve(&nested_secret_src(n)),
        |(mut interner, parsed, resolved)| {
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
            );
            black_box((typed, interner, parsed, resolved))
        },
    )?;
    report(&nested, BytesExpectation::MustAllocate)?;

    // 4c. Multi-branch `with { ... }` struct-update chain under real taint (8 -> 64):
    // exact De Morgan prefix-set intersection collapses the `2^F` subset powerset to O(N).
    let with_chain = check_scaling_fresh(
        "r6_facet_wire_taint_with_branch_demorgan_8_to_64",
        8,
        3,
        |n| parse_resolve(&with_branch_taint_src(n)),
        |(mut interner, parsed, resolved)| {
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
            );
            black_box((typed, interner, parsed, resolved))
        },
    )?;
    report(&with_chain, BytesExpectation::MustAllocate)
}

fn with_branch_taint_src(steps: usize) -> String {
    let mut s = String::from(
        "struct St { f0: int, f1: int, f2: int, f3: int, f4: int, f5: int, f6: int, f7: int, cb: (Utf8String) -> Utf8String }\n\
         id_s(x: Utf8String) -> Utf8String = x;\n\
         step(st: St, k: int) -> St = if k == 0 { st with { f0 = st.f0 + 1 } } else { st with { f1 = st.f1 + 1 } };\n",
    );
    for i in 0..steps {
        let f_a = i % 8;
        let f_b = (i + 1) % 8;
        let _ = writeln!(
            s,
            "b_{i}(st: St, flag: bool, u: Utf8String with taint(#untrusted)) -> St = {{\n\
             local s1 = if flag {{ st with {{ f{f_a} = {i} }} }} else {{ st with {{ f{f_b} = {i} }} }};\n\
             local _ = (s1.cb)(u);\n\
             s1\n\
             }};"
        );
    }
    let _ = writeln!(
        s,
        "driver(u: Utf8String with taint(#untrusted)) -> St = b_0(St(f0: 0, f1: 0, f2: 0, f3: 0, f4: 0, f5: 0, f6: 0, f7: 0, cb: id_s), true, u);"
    );
    s
}

#[test]
fn r6_facet_wire_pmu_scaling_negative_controls() -> TestRes {
    // 5a. Negative control: quadratic work MUST be rejected.
    let quad = check_scaling(
        "r6_facet_wire_neg_control_quadratic",
        128,
        2,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    sum = sum.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(sum)
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[scaling] quadratic negative control rejected at {ratio:.2}x");
        }
        Ok(rep) => {
            return Err(format!("quadratic control passed at {:.2}x", rep.work_ratio).into());
        }
        Err(other) => return Err(other.into()),
    }

    // 5c. Negative control: allocation under `ExpectZero` MUST be rejected.
    let alloc = check_scaling(
        "r6_facet_wire_neg_control_expect_zero_alloc",
        128,
        2,
        |n| n,
        |&n| black_box((0..n).collect::<Vec<usize>>()),
    )?;
    if alloc.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("ExpectZero negative control passed despite allocating".into());
    }
    Ok(())
}

fn uncached_shapes_control() -> TestRes {
    // 5b. Negative control: re-checking one rank-`D` call `C` times (64 -> 512), with no
    // verdict shared between checks, is `O(C * D)` (`64x`) and MUST be rejected.
    let uncached = check_scaling(
        "r6_facet_wire_neg_control_uncached_rank_calls",
        64,
        3,
        |n| (n, parse_resolve(&rank_src(n, 1))),
        |(n, (interner, parsed, resolved))| {
            for _ in 0..*n {
                black_box(call_shapes(interner, parsed, resolved));
            }
        },
    );
    match uncached {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[scaling] uncached rank-calls negative control rejected at {ratio:.2}x");
        }
        Ok(rep) => {
            return Err(format!("uncached control passed at {:.2}x", rep.work_ratio).into());
        }
        Err(other) => return Err(other.into()),
    }
    Ok(())
}
