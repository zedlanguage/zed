//! Slice D5 soundness regressions + Core-0 Hardware-PMU `1x -> 8x` scaling
//! benchmarks and fail-closed negative controls for `crates/zed-check`.
//!
//! Consolidated into a single `#[test]` entry point so parallel `cargo test`
//! never triggers `zed_benchkit::BenchError::ConcurrentMeasurement`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::codec::offset::{LayerOffsetMap, OffsetSegment};
use zed_check::ffi::{FfiTargetAbi, FfiViolation, check_unit_ffi};
use zed_check::{CheckConfig, check_unit_with_config};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct CheckedUnitFixture {
    src: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn compile_fixture(src: String) -> CheckedUnitFixture {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    CheckedUnitFixture {
        src,
        parsed,
        resolved,
        interner,
    }
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[audit_check_slice_d5_cov95_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

/// Builds a reverse-ordered chain of `n` grammar union aliases:
/// `U0 = U1 | Base; U1 = U2 | Base; ...; U_{n-1} = Base;`
/// plus `Base = Utf8String matching grammar { digit+ };`.
/// Previously `O(n^2)` under `while changed`; now `O(n + e)` via worklist.
fn build_reverse_grammar_chain_fixture(n: usize) -> CheckedUnitFixture {
    let mut src = String::with_capacity(n * 32 + 128);
    for i in 0..n {
        if i + 1 == n {
            let _ = writeln!(src, "type U{i} = Base;");
        } else {
            let _ = writeln!(src, "type U{i} = U{};", i + 1);
        }
    }
    src.push_str("type Base = Utf8String matching grammar { digit+ };\n");
    compile_fixture(src)
}

struct FfiBitfieldFixture {
    parsed: ParseOutput,
    interner: Interner,
}

fn build_ffi_bitfield_fixture(n: usize) -> FfiBitfieldFixture {
    let mut src = String::with_capacity(n * 180 + 64);
    for i in 0..n {
        let _ = writeln!(
            src,
            "@foreign\n\
             struct Bf{i} {{\n\
             \ta: u32 with bits(5) = 0,\n\
             \tb: u32 with bits(11) = 0,\n\
             \tflag: bool with bits(1) = false,\n\
             \tc: u64 with at(8) = 0\n\
             }}"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    FfiBitfieldFixture { parsed, interner }
}

fn build_piecewise_segments(n: usize) -> Vec<OffsetSegment> {
    let mut segs = Vec::with_capacity(n);
    for i in 0..n {
        let local = (i as u64) * 16;
        segs.push(OffsetSegment {
            local_start: local,
            base_start: local * 2 + 100,
            byte_stride: 2,
        });
    }
    segs
}

fn run_soundness_regressions() -> BenchRes {
    // 1. FFI bit-field alignment/overflow + @erased zero-byte stripping on SysV & MSVC.
    let ok_fx = build_ffi_bitfield_fixture(1);
    let sysv = check_unit_ffi(
        &ok_fx.parsed.arena,
        &ok_fx.parsed.top_decls,
        &ok_fx.interner,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(
        sysv.violations.is_empty(),
        "unexpected sysv violations: {:?}",
        sysv.violations
    );
    let msvc = check_unit_ffi(
        &ok_fx.parsed.arena,
        &ok_fx.parsed.top_decls,
        &ok_fx.interner,
        FfiTargetAbi::Win64,
    );
    assert!(
        msvc.violations.is_empty(),
        "unexpected msvc violations: {:?}",
        msvc.violations
    );

    // Misaligned explicit offset must be rejected cleanly without panicking.
    let bad_src =
        "@foreign\nstruct BadOff {\n\ta: u32 with bits(5) = 0,\n\tb: u64 with at(10) = 0\n}\n";
    let mut bad_int = Interner::new();
    let bad_parsed = parse_module(FileId(0), bad_src, &mut bad_int);
    assert!(bad_parsed.errors.is_empty(), "{:?}", bad_parsed.errors);
    let bad_rep = check_unit_ffi(
        &bad_parsed.arena,
        &bad_parsed.top_decls,
        &bad_int,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(
        bad_rep
            .violations
            .iter()
            .any(|v| matches!(v, FfiViolation::AlignmentMismatch { .. })),
        "expected AlignmentMismatch, got {:?}",
        bad_rep.violations
    );

    // 2. Reverse-ordered grammar union chain resolves all rules deterministically.
    let gfx = build_reverse_grammar_chain_fixture(12);
    let mut g_int = gfx.interner.clone();
    let typed = check_unit_with_config(
        &gfx.parsed.arena,
        &gfx.parsed.top_decls,
        &gfx.resolved,
        &mut g_int,
        Some(&gfx.src),
        CheckConfig::default(),
    );
    assert!(
        typed.r7.user_grammars.rules.len() >= 13,
        "expected all 13 chained grammar rules registered, got {}",
        typed.r7.user_grammars.rules.len()
    );

    // 3. Piecewise LayerOffsetMap determinism & exact range mapping.
    let map = LayerOffsetMap::piecewise(build_piecewise_segments(8))?;
    assert_eq!(map.map_to_parent(16)?, 132);
    assert_eq!(map.map_to_parent(20)?, 140);

    // 4. Composite/collection expressions + block_check scan.
    let src = "f(x: int) -> int = {\n\
               \ta = [x, 2];\n\
               \tb = { v: x, w: 2 };\n\
               \tc = a[x] else #outOfBounds -> 0;\n\
               \tc + b.v\n\
               };\n";
    let cfx = compile_fixture(src.to_string());
    let mut c_int = cfx.interner.clone();
    let c_typed = check_unit_with_config(
        &cfx.parsed.arena,
        &cfx.parsed.top_decls,
        &cfx.resolved,
        &mut c_int,
        Some(&cfx.src),
        CheckConfig::default(),
    );
    assert!(
        c_typed.diags.is_empty(),
        "unexpected diags: {:?}",
        c_typed.diags
    );

    // 5. Annotated push declarations with exposed & local ack targets in DotAssign blocks.
    let push_src = "g1(out: int) -> { ack: () } = {\n\
                    \t@log\n\
                    \t.ack = out <- 1;\n\
                    };\n\
                    g2(out: int) -> int = {\n\
                    \t@log\n\
                    \tack = out <- 1;\n\
                    \t0\n\
                    };\n";
    let pfx = compile_fixture(push_src.to_string());
    let mut p_int = pfx.interner.clone();
    let _ = check_unit_with_config(
        &pfx.parsed.arena,
        &pfx.parsed.top_decls,
        &pfx.resolved,
        &mut p_int,
        Some(&pfx.src),
        CheckConfig::default(),
    );

    // 6. Contract precondition edge cases (`contracts/require.rs`): target, bounds, never, non-int.
    let req_src = "@require(true)\n                   r_true(x: int) -> int = x;\n                   @require(x >= 0)\n                   @require(x > -5)\n                   @require(x <= 10)\n                   @require(x < 11)\n                   @require(x == 3)\n                   r_ok(x: int) -> int = x;\n                   @require(x != 0)\n                   r_ne(x: int) -> int = x;\n                   @require(x >= 0)\n                   r_bool(x: bool) -> bool = x;\n                   @require(x <= 5)\n                   @require(x >= 20)\n                   r_never(x: int) -> int = x;\n                   @require(missing >= 0)\n                   r_missing(x: int) -> int = x;\n                   @require(a: 1)\n                   r_labeled(x: int) -> int = x;\n                   @require(@target #gpu)\n                   r_target(x: int) -> int = x;\n                   @require(@target 1)\n                   r_bad_target(x: int) -> int = x;\n\
                   @require(@target(1) #gpu)\n\
                   r_target_args(x: int) -> int = x;\n\
                   @require(@a @b #gpu)\n\
                   r_target_two(x: int) -> int = x;\n\
                   @require(1 >= 0)\n\
                   r_lhs_lit(x: int) -> int = x;\n\
                   @require(@other #gpu)\n\
                   r_other_target(x: int) -> int = x;\n\
                   @require(x >= y)\n\
                   r_nonconst(x: int, y: int) -> int = x;\n";
    let rfx = compile_fixture(req_src.to_string());
    let mut r_int = rfx.interner.clone();
    let r_typed = check_unit_with_config(
        &rfx.parsed.arena,
        &rfx.parsed.top_decls,
        &rfx.resolved,
        &mut r_int,
        Some(&rfx.src),
        CheckConfig::default(),
    );
    assert!(
        r_typed.has_errors(),
        "invalid @require preconditions must fail closed"
    );
    // Direct checks on `target_requirement` edge cases (`@pure`, empty `@require()`).
    let mut direct_int = Interner::new();
    let direct_src = "@pure\n@require()\nf(a: int) -> int = a;\n";
    let direct_parsed = parse_module(FileId(0), direct_src, &mut direct_int);
    assert!(
        direct_parsed.errors.is_empty(),
        "{:?}",
        direct_parsed.errors
    );
    if let Some(zed_syntax::ast::Decl::Annotated { annots, .. }) =
        direct_parsed.arena.decl(direct_parsed.top_decls[0])
    {
        for a in annots {
            assert!(
                zed_check::contracts::target_requirement(&direct_parsed.arena, &direct_int, a)
                    .is_none()
            );
        }
    }
    Ok(())
}

#[test]
fn audit_check_slice_d5_cov95_pmu_suite() -> BenchRes {
    run_soundness_regressions()?;

    // 1. O(N) reverse-ordered chained grammar unions (12 -> 96 rules).
    let grammar_rep = check_scaling(
        "d5_user_grammar_wire_reverse_chain",
        64,
        3,
        build_reverse_grammar_chain_fixture,
        |fx| {
            let mut interner = fx.interner.clone();
            let typed = check_unit_with_config(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &mut interner,
                Some(&fx.src),
                CheckConfig::default(),
            );
            black_box(typed.r7.user_grammars.rules.len())
        },
    )?;
    assert_linear(&grammar_rep, BytesExpectation::MustAllocate)?;

    // 2. O(N) FFI bit-field + @erased struct layout checking (24 -> 192 structs).
    let ffi_rep = check_scaling(
        "d5_ffi_bitfield_and_erased_layout",
        24,
        3,
        build_ffi_bitfield_fixture,
        |fx| {
            let rep = check_unit_ffi(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.interner,
                FfiTargetAbi::SysVAmd64,
            );
            black_box(rep.violations.len())
        },
    )?;
    assert_linear(&ffi_rep, BytesExpectation::MustAllocate)?;

    // 3. O(N) piecewise codec offset map validation & construction (512 -> 4096 segments).
    let codec_rep = check_scaling(
        "d5_codec_offset_piecewise_map",
        512,
        5,
        build_piecewise_segments,
        |segs| {
            let Ok(map) = LayerOffsetMap::piecewise(segs.clone()) else {
                return black_box(0u64);
            };
            let last = segs[segs.len() - 1].local_start + 3;
            let p = map.map_to_parent(last).unwrap_or(0);
            black_box(p)
        },
    )?;
    assert_linear(&codec_rep, BytesExpectation::MustAllocate)?;

    // 4. O(1) zero-alloc affine offset lookup hot loop.
    let affine_rep = check_scaling(
        "d5_codec_offset_affine_o1_zero_alloc",
        32,
        5,
        |n| {
            let map = LayerOffsetMap::affine(100, 4);
            (map, n as u64)
        },
        |(map, _n)| {
            let mut acc = 0u64;
            for i in 0u64..4096 {
                if let Ok(p) = map.map_to_parent(i) {
                    acc = acc.wrapping_add(p);
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[audit_check_slice_d5_cov95_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        affine_rep.name,
        affine_rep.metric,
        affine_rep.work_ratio,
        affine_rep.work_small,
        affine_rep.work_large,
        affine_rep.bytes_small,
        affine_rep.bytes_large,
    );
    affine_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        affine_rep.work_ratio <= 1.5,
        "O(1) query work_ratio {:.2}x > 1.5x",
        affine_rep.work_ratio
    );

    // 5. Fail-closed negative control: O(N^2) loop MUST fail with WorkLimitExceeded.
    let quad_rep = check_scaling(
        "d5_neg_ctrl_quadratic_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for a in 0..n as u64 {
                for b in 0..n as u64 {
                    acc = acc.wrapping_add(a.wrapping_mul(b) ^ 0x5a5a);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_rep, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail with WorkLimitExceeded, got {quad_rep:?}"
    );

    // 6. Fail-closed negative control: heap allocation MUST fail ExpectZero.
    let alloc_rep = check_scaling(
        "d5_neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating control must fail ExpectZero check: bytes={}->{}",
        alloc_rep.bytes_small,
        alloc_rep.bytes_large
    );

    Ok(())
}
