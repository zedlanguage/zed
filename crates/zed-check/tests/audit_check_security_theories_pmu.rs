//! Hardware-PMU `1x -> 8x` scaling benchmarks for `crates/zed-check` Slice A
//! (`taint`, `ffi`, `contracts`, `obligations`, `theories`).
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
use zed_check::ffi::{FfiTargetAbi, FfiUnitReport, check_unit_ffi, is_c_abi_scalar_prim};
use zed_check::{CheckConfig, check_unit_with_config};
use zed_intern::{Interner, SymId};
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};
use zed_types::{TypeArena, TypeId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[audit_check_security_theories_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

struct CheckedUnitFixture {
    src: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn build_taint_fixture(n: usize) -> CheckedUnitFixture {
    let mut src = String::with_capacity(n * 160 + 128);
    src.push_str("@sink(taint: #sql)\nexec_sql(q: Utf8String) -> () = ();\n");
    src.push_str("@sanitizer(clears: #sql)\nescape_sql(q: Utf8String) -> Utf8String = q;\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "fn_{i}(flag: bool, raw: Utf8String with taint(#sql)) -> () = {{\n\
             \tlet q = if flag {{ escape_sql(raw) }} else {{ \"ok\" }};\n\
             \texec_sql(q)\n\
             }};"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    CheckedUnitFixture {
        src,
        parsed,
        resolved,
        interner,
    }
}

struct FfiUnitFixture {
    parsed: ParseOutput,
    interner: Interner,
}

fn build_ffi_fixture(n: usize) -> FfiUnitFixture {
    let mut src = String::with_capacity(n * 180 + 64);
    src.push_str("@foreign\nstruct H {}\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "@foreign\nstruct S{i} {{ tag: u8, val: u64, fd: Fd }}\n\
             @foreign(\"c\", \"imp_{i}\")\nimp_{i}: (h: Ptr(H), s: S{i}) -> i32 | #lost;\n\
             @export(\"c\")\nexp_{i}(a: i32, b: u64) -> u64 = b;"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    FfiUnitFixture { parsed, interner }
}

fn build_contracts_fixture(n: usize) -> CheckedUnitFixture {
    let mut src = String::with_capacity(n * 140 + 64);
    for i in 0..n {
        let _ = writeln!(
            src,
            "@require(x >= 0)\n@ensure(x >= 0)\nfn_c_{i}(x: int) -> int = x + 1;"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    CheckedUnitFixture {
        src,
        parsed,
        resolved,
        interner,
    }
}

struct O1QueryFixture {
    report: FfiUnitReport,
    arena: TypeArena,
    prim_ids: [TypeId; 4],
    struct_syms: Vec<SymId>,
}

fn build_o1_fixture(n: usize) -> O1QueryFixture {
    let mut fx = build_ffi_fixture(n);
    let report = check_unit_ffi(
        &fx.parsed.arena,
        &fx.parsed.top_decls,
        &fx.interner,
        FfiTargetAbi::SysVAmd64,
    );
    let mut struct_syms = Vec::with_capacity(64);
    for i in 0..64 {
        let idx = (i * 17) % n;
        struct_syms.push(fx.interner.intern(&format!("S{idx}")));
    }
    let arena = TypeArena::new();
    let prim_ids = [arena.bool_ty, arena.f64_ty, arena.int_ty, arena.rat_ty];
    O1QueryFixture {
        report,
        arena,
        prim_ids,
        struct_syms,
    }
}

#[test]
fn audit_check_security_theories_pmu_scaling_suite() -> BenchRes {
    // 1. O(N) taint + type-checking scaling (16 -> 128 functions).
    let taint_rep = check_scaling(
        "slice_a_taint_unit_check",
        16,
        3,
        build_taint_fixture,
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
            black_box(typed.diags.len())
        },
    )?;
    assert_linear(&taint_rep, BytesExpectation::MustAllocate)?;

    // 2. O(N) FFI unit audit scaling (64 -> 512 struct/import/export groups).
    let ffi_rep = check_scaling("slice_a_ffi_unit_check", 64, 3, build_ffi_fixture, |fx| {
        let rep = check_unit_ffi(
            &fx.parsed.arena,
            &fx.parsed.top_decls,
            &fx.interner,
            FfiTargetAbi::SysVAmd64,
        );
        black_box(rep.violations.len())
    })?;
    assert_linear(&ffi_rep, BytesExpectation::MustAllocate)?;

    // 3. O(N) contracts + obligations scaling (32 -> 256 annotated functions).
    let contracts_rep = check_scaling(
        "slice_a_contracts_obligations_check",
        32,
        3,
        build_contracts_fixture,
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
            black_box(typed.diags.len())
        },
    )?;
    assert_linear(&contracts_rep, BytesExpectation::MustAllocate)?;

    // 4. O(1) zero-allocation FFI report + prim lookup (128 -> 1,024 structs).
    let o1_rep = check_scaling("slice_a_ffi_query_o1", 128, 3, build_o1_fixture, |fx| {
        let mut acc = 0u64;
        for (i, &sym) in fx.struct_syms.iter().enumerate() {
            let (sz, al) = fx.report.struct_size_align(sym).unwrap_or((0, 0));
            let sc = is_c_abi_scalar_prim(&fx.arena, fx.prim_ids[i % fx.prim_ids.len()]);
            acc = acc.wrapping_add(sz + al + u64::from(sc));
        }
        black_box(acc)
    })?;
    eprintln!(
        "[audit_check_security_theories_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        o1_rep.name,
        o1_rep.metric,
        o1_rep.work_ratio,
        o1_rep.work_small,
        o1_rep.work_large,
        o1_rep.bytes_small,
        o1_rep.bytes_large,
    );
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        o1_rep.work_ratio <= 1.5,
        "O(1) query work_ratio {:.2}x > 1.5x",
        o1_rep.work_ratio
    );

    // 5. Fail-closed quadratic O(n^2) negative control.
    let quad_rep = check_scaling(
        "slice_a_negative_quadratic",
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

    // 6. Fail-closed unexpected-allocation ExpectZero negative control.
    let alloc_rep = check_scaling(
        "slice_a_negative_unexpected_alloc",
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
