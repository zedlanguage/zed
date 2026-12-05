//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`:
//! `RetiredInstructions` and heap bytes `<= 9.0x` preferred) and negative
//! controls for `R45-CHK-CONV`:
//! 1. `O(w log w)` interval-vs-residue modular sweep (`w = 512 -> 4,096`),
//! 2. `O(w)` modulus-diversity fail-closed guard (`128 -> 1,024` distinct moduli),
//! 3. `O(w log w)` block-exit deferred 1D & 2D per-family piecewise `IndexedDef`
//!    checking (`128 -> 1,024` statements in one block),
//! 4. `O(|body|)` SCC-topological & worklist loop-carrier fixpoint pre-convergence
//!    (`128 -> 1,024` chained & cyclic carriers),
//! 5. Explicit quadratic `WorkLimitExceeded` and `ExpectZero` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::fix_check::{E_FIX_NON_MONOTONE, FixDomainKind, IterationOrder};
use zed_check::gen_check::disjoint::{
    DisjointnessProof, ExclusiveArm, PiecewiseDomain, check_piecewise_disjointness,
};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_preferred(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[r45_chk_conv_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !rep.above_preferred,
        "{} exceeded preferred {:.1}x",
        rep.name, PREFERRED_RATIO
    );
    Ok(())
}

fn sp(i: usize) -> Span {
    let u = u32::try_from(i).unwrap_or(u32::MAX - 1);
    Span::new(FileId(0), BytePos(u), BytePos(u + 1))
}

struct PreparedUnit {
    src: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare_unit(src: String) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    PreparedUnit {
        src,
        parsed,
        resolved,
        interner,
    }
}

fn build_odd_singletons_even_residues(w: usize) -> Vec<PiecewiseDomain> {
    let half = w / 2;
    let mut out = Vec::with_capacity(w);
    for i in 0..half {
        let perm = ((i.wrapping_mul(2_654_435_761)) % half) as i64;
        out.push(PiecewiseDomain::Interval {
            lo: 2 * perm + 1,
            hi: 2 * perm + 1,
            span: sp(i),
            arm: None,
        });
        out.push(PiecewiseDomain::Residue {
            modulus: 2,
            rem: 0,
            lo: Some(2 * perm),
            hi: Some(2 * perm),
            span: sp(half + i),
            arm: None,
        });
    }
    out
}

fn build_exclusive_interval_vs_residue(w: usize) -> Vec<PiecewiseDomain> {
    let half = w / 2;
    let mut out = Vec::with_capacity(w);
    for i in 0..half {
        let arm_iv = u32::try_from(i).unwrap_or(0);
        let arm_re = u32::try_from(half + i).unwrap_or(0);
        out.push(PiecewiseDomain::Interval {
            lo: 0,
            hi: 100,
            span: sp(i),
            arm: Some(ExclusiveArm {
                branch_id: 17,
                arm_idx: arm_iv,
            }),
        });
        out.push(PiecewiseDomain::Residue {
            modulus: 8,
            rem: i64::try_from(i % 8).unwrap_or(0),
            lo: Some(0),
            hi: Some(100),
            span: sp(half + i),
            arm: Some(ExclusiveArm {
                branch_id: 17,
                arm_idx: arm_re,
            }),
        });
    }
    out
}

fn build_distinct_moduli_fixture(n: usize) -> Vec<PiecewiseDomain> {
    let mut out = Vec::with_capacity(n + 1);
    for i in 0..n {
        let m = i64::try_from(2 * i + 3).unwrap_or(3);
        let arm = u32::try_from(i).unwrap_or(0);
        out.push(PiecewiseDomain::Residue {
            modulus: m,
            rem: 1,
            lo: Some(0),
            hi: Some(10_000),
            span: sp(i),
            arm: Some(ExclusiveArm {
                branch_id: 55,
                arm_idx: arm,
            }),
        });
    }
    out
}

fn build_piecewise_1d_block_fixture(w: usize) -> PreparedUnit {
    let mut src = String::with_capacity(w * 28 + 64);
    src.push_str("pw_1d() = {\n");
    for i in 0..w {
        let lo = i * 2;
        let hi = lo + 1;
        let _ = writeln!(src, "\tlocal a[k in {lo}..={hi}] = k;");
    }
    src.push_str("\ta\n};\n");
    prepare_unit(src)
}

fn build_piecewise_2d_block_fixture(w: usize) -> PreparedUnit {
    let cols = w.isqrt().max(1);
    let mut src = String::with_capacity(w * 44 + 64);
    src.push_str("pw_2d() = {\n");
    for i in 0..w {
        let r = (i / cols) * 2;
        let c = (i % cols) * 2;
        let _ = writeln!(src, "\tlocal g[x in {r}..={r}][y in {c}..={c}] = x + y;");
    }
    src.push_str("\tg\n};\n");
    prepare_unit(src)
}

fn build_carrier_chain_fixture(n: usize, reverse: bool) -> PreparedUnit {
    let mut src = String::with_capacity(n * 38 + 128);
    src.push_str("chain() = {\n\tlocal sim = loop t {\n\t\twhile t < 4;\n");
    for i in 0..n {
        let _ = writeln!(src, "\t\tinitial v{i} = 0;");
    }
    if reverse {
        for i in (1..n).rev() {
            let prev = i - 1;
            let _ = writeln!(src, "\t\tv{i}' = v{prev};");
        }
        src.push_str("\t\tv0' = true;\n");
    } else {
        src.push_str("\t\tv0' = true;\n");
        for i in 1..n {
            let prev = i - 1;
            let _ = writeln!(src, "\t\tv{i}' = v{prev};");
        }
    }
    let last = n - 1;
    let _ = write!(src, "\t}};\n\tsim.v{last}\n}};\n");
    prepare_unit(src)
}

fn build_carrier_ring_fixture(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 42 + 160);
    src.push_str("ring() = {\n\tlocal sim = loop t {\n\t\twhile t < 4;\n");
    for i in 0..n {
        let _ = writeln!(src, "\t\tinitial v{i} = 0;");
    }
    let last = n - 1;
    let _ = writeln!(src, "\t\tv0' = if t == 0 {{ true }} else {{ v{last} }};");
    for i in 1..n {
        let prev = i - 1;
        let _ = writeln!(src, "\t\tv{i}' = v{prev};");
    }
    let _ = write!(src, "\t}};\n\tsim.v{last}\n}};\n");
    prepare_unit(src)
}

fn build_reverse_monotone_chain_fixture(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 54 + 160);
    for i in 0..n.saturating_sub(1) {
        let next = i + 1;
        let _ = writeln!(
            src,
            "@monotone m{i}(x: Set(bool)) -> Set(bool) = m{next}(x);"
        );
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(
        src,
        "@monotone m{last}(x: Set(bool)) -> Set(bool) = x.union({{ true }});"
    );
    src.push_str(
        "run() = loop {\n\tinitial s: Set(bool) = Set();\n\ts' = s.union(m0(s));\n\tuntil s' == s;\n};\n",
    );
    prepare_unit(src)
}

fn build_user_fn_loop_calls_fixture(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 80 + 256);
    for i in 0..n {
        let _ = writeln!(src, "u{i}(x: int[0..=15]) -> int[0..=15] = x;");
    }
    src.push_str("run() = loop {\n");
    for i in 0..n {
        let _ = writeln!(src, "\tinitial x{i}: int[0..=15] = 0;");
    }
    for i in 0..n {
        let _ = writeln!(src, "\tx{i}' = bitOr(x{i}, u{i}(x{i}));");
    }
    src.push_str("\tuntil x0' == x0;\n};\n");
    prepare_unit(src)
}

#[test]
fn interval_vs_residue_and_modulus_diversity_pmu_scaling() -> TestRes {
    let r1 = check_scaling(
        "interval_vs_residue_odd_singletons_even_residues_512_to_4096",
        512,
        3,
        build_odd_singletons_even_residues,
        |pieces| {
            let proof = check_piecewise_disjointness(pieces, false);
            assert_eq!(proof, DisjointnessProof::Disjoint);
            black_box(proof)
        },
    )?;
    assert_preferred(&r1)?;

    let r2 = check_scaling(
        "interval_vs_residue_exclusive_arms_512_to_4096",
        512,
        3,
        build_exclusive_interval_vs_residue,
        |pieces| {
            let proof = check_piecewise_disjointness(pieces, false);
            assert_eq!(proof, DisjointnessProof::Disjoint);
            black_box(proof)
        },
    )?;
    assert_preferred(&r2)?;

    let r3 = check_scaling(
        "modulus_diversity_guard_128_to_1024_distinct_moduli",
        128,
        3,
        build_distinct_moduli_fixture,
        |pieces| {
            let proof = check_piecewise_disjointness(pieces, false);
            assert_eq!(proof, DisjointnessProof::Disjoint);
            black_box(proof)
        },
    )?;
    assert_preferred(&r3)?;
    Ok(())
}

#[test]
fn block_exit_piecewise_1d_and_2d_pmu_scaling() -> TestRes {
    let r1 = check_scaling_fresh(
        "piecewise_1d_block_exit_128_to_1024_stmts",
        128,
        3,
        build_piecewise_1d_block_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r1)?;

    let r2 = check_scaling_fresh(
        "piecewise_2d_block_exit_128_to_1024_stmts",
        128,
        3,
        build_piecewise_2d_block_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r2)?;
    Ok(())
}

#[test]
fn loop_carrier_chain_and_ring_pmu_scaling() -> TestRes {
    let r_fwd = check_scaling_fresh(
        "loop_carrier_chain_forward_128_to_1024",
        128,
        3,
        |n| build_carrier_chain_fixture(n, false),
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r_fwd)?;

    let r_rev = check_scaling_fresh(
        "loop_carrier_chain_reverse_128_to_1024",
        128,
        3,
        |n| build_carrier_chain_fixture(n, true),
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r_rev)?;

    let r_ring = check_scaling_fresh(
        "loop_carrier_cyclic_ring_128_to_1024",
        128,
        3,
        build_carrier_ring_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r_ring)?;

    // `R4-R4-U3` (`C1`): `n` independent self-dependent cyclic carriers must scale linearly
    // in both instructions and heap bytes (shared per-loop `SccScratch`).
    let r_indep_cyclic = check_scaling_fresh(
        "loop_independent_cyclic_carriers_256_to_2048",
        256,
        3,
        build_independent_cyclic_carriers_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r_indep_cyclic)?;

    // `R4-R4-U3` (`O-B4`): `n` statements reading `sim::frames[t - 1].v{i}` AND whole-frame
    // `sim::frames[t - 1]` routed via synthetic `frame_hub` must scale linearly (`<= 9.0x`).
    let r_frames_field = check_scaling_fresh(
        "loop_frames_field_lookback_128_to_1024",
        128,
        3,
        |n| build_frames_lookback_fixture(n, false),
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r_frames_field)?;

    let r_frames_whole = check_scaling_fresh(
        "loop_frames_whole_hub_lookback_128_to_1024",
        128,
        3,
        |n| build_frames_lookback_fixture(n, true),
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r_frames_whole)?;
    Ok(())
}

fn build_independent_cyclic_carriers_fixture(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 42 + 128);
    src.push_str("indep_cyc() = {\n\tlocal sim = loop t {\n\t\twhile t < 4;\n");
    for i in 0..n {
        let _ = writeln!(src, "\t\tinitial v{i} = 1;");
    }
    for i in 0..n {
        let _ = writeln!(src, "\t\tv{i}' = v{i} * 2;");
    }
    let last = n - 1;
    let _ = write!(src, "\t}};\n\tsim.v{last}\n}};\n");
    prepare_unit(src)
}

fn build_frames_lookback_fixture(n: usize, whole_frame: bool) -> PreparedUnit {
    let mut src = String::with_capacity(n * 64 + 160);
    src.push_str("lb_frames() = {\n\tlocal sim = loop t {\n\t\twhile t < 4;\n");
    for i in 0..n {
        let _ = writeln!(src, "\t\tinitial v{i} = 1;");
    }
    for i in 0..n {
        if whole_frame {
            let _ = writeln!(src, "\t\tlocal f{i} = sim::frames[t - 1];");
            let _ = writeln!(src, "\t\tv{i}' = v{i} + f{i}.v{i};");
        } else {
            let _ = writeln!(src, "\t\tv{i}' = v{i} + sim::frames[t - 1].v{i};");
        }
    }
    let last = n - 1;
    let _ = write!(src, "\t}};\n\tsim.v{last}\n}};\n");
    prepare_unit(src)
}

#[test]
fn monotone_reverse_chain_and_user_calls_pmu_scaling() -> TestRes {
    let r_chain = check_scaling_fresh(
        "monotone_reverse_chain_128_to_1024",
        128,
        3,
        build_reverse_monotone_chain_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(
                !typed.has_errors()
                    && !typed
                        .diags
                        .as_slice()
                        .iter()
                        .any(|d| d.code == E_FIX_NON_MONOTONE),
                "{:?}",
                typed.diags.as_slice()
            );
            assert_eq!(typed.fix_classifications().len(), 1);
            assert!(
                typed
                    .fix_classifications()
                    .values()
                    .all(|c| c.order == IterationOrder::Fix(FixDomainKind::Lattice))
            );
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r_chain)?;

    let r_calls = check_scaling_fresh(
        "monotone_user_fn_loop_calls_128_to_1024",
        128,
        3,
        build_user_fn_loop_calls_fixture,
        |mut fx| {
            let typed = check_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut fx.interner,
                Some(&fx.src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            assert_eq!(typed.fix_classifications().len(), 1);
            assert!(
                typed
                    .fix_classifications()
                    .values()
                    .all(|c| c.order == IterationOrder::Gen)
            );
            black_box((fx, typed))
        },
    )?;
    assert_preferred(&r_calls)?;
    Ok(())
}

#[test]
fn scaling_negative_controls_catch_quadratic_work_and_unexpected_alloc() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_r45_chk_conv",
        128,
        2,
        |n| vec![5u64; n],
        |xs| {
            let mut acc = 0u64;
            for i in 0..xs.len() {
                for &v in xs {
                    acc = acc.wrapping_add(v.wrapping_mul(i as u64 + 1));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must return WorkLimitExceeded, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc_r45_chk_conv",
        128,
        2,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control must reject allocating closure, got {alloc_err:?}"
    );
    Ok(())
}
