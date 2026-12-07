#![forbid(unsafe_code)]
//! Dedicated Round-7 (`R7-CONV-DRV`) pinned hardware-PMU `1x -> 8x` scaling
//! benchmarks (`#1077`):
//! - `pun_direct_calls_128_to_1024` (`R7-A05` / `R7-O1`): cached punned
//!   call-arg & record-field resolution across wide top-level method chains.
//! - `errs_norm_nested_non_identity_64_to_512` (`R7-A03`): single-pass `O(n)`
//!   stack parsing on deeply nested non-identity `#errs(map:{...})`.
//! - `errs_norm_nested_identity_64_to_512` (`R7-A03`): single-pass `O(n)`
//!   tail-shift-free rewriting on deeply nested identity `#errs(map:{...})`.
//! - `wire_norm_nested_multi_arg_atom_64_to_512` (`R7-A02`): single-pass `O(n)`
//!   arity-precomputed wire normalization on nested multi-arg atoms with tuple arg 0.
//! - Mandatory quadratic and unexpected-allocation negative controls.

use std::fmt::Write as _;
use std::fs;
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling_allocating,
};
use zed_driver::oracle::{normalize_errs_set_canonical, verify_kernel_wire_parity_typed};
use zed_driver::{
    LoadedWorkspace, PackageConfig, link_workspace_to_source, load_workspace_from_file,
};
use zed_intern::Interner;
use zed_types::{TypeArena, TypeId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_linear_scaling(report: &ScalingReport) {
    println!(
        "{}: metric={:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below linear min 4.0x: {report:?}",
        report.name,
        report.work_ratio
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must record heap allocations: {report:?}",
        report.name
    );
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work scaling exceeded preferred {:.1}x: {:.2}x ({:?}: {} -> {})",
        report.name,
        PREFERRED_RATIO,
        report.work_ratio,
        report.metric,
        report.work_small,
        report.work_large
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} byte scaling exceeded preferred {:.1}x: {:.2}x ({} -> {})",
            report.name,
            PREFERRED_RATIO,
            br,
            report.bytes_small,
            report.bytes_large
        );
    }
}

static PUN_SCALE_SEQ: AtomicU64 = AtomicU64::new(0);

fn build_pun_wide_overload_workspace(n: usize) -> Option<LoadedWorkspace> {
    let seq = PUN_SCALE_SEQ.fetch_add(1, Ordering::Relaxed);
    let root =
        std::env::temp_dir().join(format!("zed-r7-pun-scale-{n}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    assert!(fs::create_dir_all(&root).is_ok());
    assert!(fs::write(root.join("zed.manifest"), "version = \"0.1.0\";\n").is_ok());

    let mut helper = String::with_capacity(n * 120 + 256);
    for i in 0..n {
        let _ = writeln!(helper, "type T{i} = #t{i};\ncb(v: T{i}) -> int = {i};");
    }
    assert!(fs::write(root.join("helper.zed"), helper).is_ok());

    let mut main_src = String::with_capacity(n * 96 + 256);
    let _ = writeln!(main_src, "import helper.{{T0, cb}};");
    let _ = writeln!(main_src, "take_fn(cb: (T0) -> int) -> int = cb(#t0);");
    let _ = writeln!(main_src, "take_rec(r: {{ cb: (T0) -> int }}) -> int = 1;");
    let _ = writeln!(main_src, "main() -> int = {{");
    for i in 0..n {
        let _ = writeln!(main_src, "    _r{i} = take_fn(cb:) + take_rec({{ cb: }});");
    }
    let _ = writeln!(main_src, "    0\n}};");
    let main_path = root.join("main.zed");
    assert!(fs::write(&main_path, main_src).is_ok());

    let loaded = load_workspace_from_file(&main_path, &PackageConfig::default()).ok();
    let _ = fs::remove_dir_all(&root);
    assert!(
        loaded.as_ref().is_some_and(|w| !w.has_errors()),
        "loaded workspace must have 0 errors"
    );
    loaded
}

fn bench_pun_direct_calls_128_to_1024() -> Result<(), BenchError> {
    let pre = build_pun_wide_overload_workspace(4)
        .as_ref()
        .map(link_workspace_to_source)
        .unwrap_or_default();
    assert!(
        pre.contains("cb: __zed_u") && pre.contains("take_fn(cb: __zed_u"),
        "expected punned record/call edits in linked source:\n{pre}"
    );
    let report = check_scaling_allocating(
        "pun_direct_calls_128_to_1024",
        128,
        3,
        build_pun_wide_overload_workspace,
        |ws| black_box(black_box(ws).as_ref().map(link_workspace_to_source)),
    )?;
    assert_linear_scaling(&report);
    Ok(())
}

fn build_nested_non_identity_errs(depth: usize) -> String {
    let mut s = String::with_capacity(depth * 24 + 16);
    for _ in 0..depth {
        s.push_str("atom:9(map:{atom:1=>");
    }
    s.push_str("int:0");
    for _ in 0..depth {
        s.push_str("})");
    }
    s
}

fn build_nested_identity_errs(depth: usize) -> String {
    let mut s = String::with_capacity(depth * 42 + 16);
    for _ in 0..depth {
        s.push_str("tuple:(atom:9(map:{atom:1=>atom:1}),");
    }
    s.push_str("int:0");
    for _ in 0..depth {
        s.push(')');
    }
    s
}

fn bench_errs_norm_nested_64_to_512() -> Result<(), BenchError> {
    let sample_non_id = build_nested_non_identity_errs(4);
    assert_eq!(
        normalize_errs_set_canonical(&sample_non_id, 9),
        sample_non_id
    );

    let r_non_id = check_scaling_allocating(
        "errs_norm_nested_non_identity_64_to_512",
        64,
        3,
        build_nested_non_identity_errs,
        |canon| black_box(normalize_errs_set_canonical(black_box(canon), 9)),
    )?;
    assert_linear_scaling(&r_non_id);

    let sample_id = build_nested_identity_errs(4);
    let norm_id = normalize_errs_set_canonical(&sample_id, 9);
    assert!(!norm_id.contains("map:{"), "all identity maps must rewrite");
    assert_eq!(norm_id.matches("atom:9(set:{atom:1})").count(), 4);

    let r_id = check_scaling_allocating(
        "errs_norm_nested_identity_64_to_512",
        64,
        3,
        build_nested_identity_errs,
        |canon| black_box(normalize_errs_set_canonical(black_box(canon), 9)),
    )?;
    assert_linear_scaling(&r_id);
    Ok(())
}

struct NestedAtomCase {
    arena: TypeArena,
    ret_ty: TypeId,
    errs_id: u32,
    k_canon: String,
    p_canon: String,
    p_forged: String,
}

fn build_nested_multi_arg_atom_case(depth: usize) -> NestedAtomCase {
    let mut interner = Interner::new();
    let ok_sym = interner.intern("ok");
    let errs_sym = interner.intern("errs");
    let e_sym = interner.intern("e");

    let mut arena = TypeArena::new();
    let e_atom = arena.atom(e_sym);
    let e_map = arena.map(e_atom, e_atom);
    let errs_map = arena.atom_payload(errs_sym, e_map);
    let mut cur_ty = arena.tuple([arena.any, errs_map]);

    let ok_prefix = format!("atom:{}(tuple:(", ok_sym.0);
    let leaf_k = format!(
        "tuple:(tuple:(int:1),atom:{}(map:{{atom:{}=>atom:{}}}))",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let leaf_p = format!(
        "tuple:(array:[int:1],atom:{}(map:{{atom:{}=>atom:{}}}))",
        errs_sym.0, e_sym.0, e_sym.0
    );
    let leaf_forged = format!(
        "tuple:(array:[int:1],atom:{}(set:{{atom:{}}}))",
        errs_sym.0, e_sym.0
    );

    let mut prefix = String::with_capacity(depth * ok_prefix.len());
    let mut suffix = String::with_capacity(depth * 18);
    for k in 1..=depth {
        let tup = arena.tuple([cur_ty, arena.int_ty]);
        let pair = arena.tuple([tup, arena.int_ty]);
        cur_ty = arena.atom_payload(ok_sym, pair);
        prefix.push_str(&ok_prefix);
        let _ = write!(suffix, ",int:0),int:{k})");
    }

    let k_canon = format!("{prefix}{leaf_k}{suffix}");
    let p_canon = format!("{prefix}{leaf_p}{suffix}");
    let p_forged = format!("{prefix}{leaf_forged}{suffix}");
    NestedAtomCase {
        arena,
        ret_ty: cur_ty,
        errs_id: errs_sym.0,
        k_canon,
        p_canon,
        p_forged,
    }
}

fn bench_wire_norm_nested_multi_arg_atom_64_to_512() -> Result<(), BenchError> {
    let sample = build_nested_multi_arg_atom_case(4);
    assert!(
        verify_kernel_wire_parity_typed(
            sample.errs_id,
            &sample.k_canon,
            &sample.p_canon,
            false,
            Some(sample.ret_ty),
            &sample.arena,
        )
        .is_ok(),
        "valid nested multi-arg atom must pass parity"
    );
    assert!(
        verify_kernel_wire_parity_typed(
            sample.errs_id,
            &sample.k_canon,
            &sample.p_forged,
            false,
            Some(sample.ret_ty),
            &sample.arena,
        )
        .is_err(),
        "forged set in exact leaf slot inside nested multi-arg atom must fail parity"
    );

    let report = check_scaling_allocating(
        "wire_norm_nested_multi_arg_atom_64_to_512",
        64,
        3,
        build_nested_multi_arg_atom_case,
        |case| {
            let c = black_box(case);
            let res = verify_kernel_wire_parity_typed(
                c.errs_id,
                &c.k_canon,
                &c.p_canon,
                false,
                Some(c.ret_ty),
                &c.arena,
            );
            assert!(res.is_ok(), "nested multi-arg atom parity failed: {res:?}");
            black_box(res)
        },
    )?;
    assert_linear_scaling(&report);
    Ok(())
}

#[test]
fn r7_conv_drv_pmu_scaling_suite() -> Result<(), BenchError> {
    bench_pun_direct_calls_128_to_1024()?;
    bench_errs_norm_nested_64_to_512()?;
    bench_wire_norm_nested_multi_arg_atom_64_to_512()?;

    // Negative control 1: quadratic work must be rejected by hardware PMU harness.
    let neg_quad = check_scaling_allocating(
        "r7_drv_quadratic_negative_control",
        64,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let xs = black_box(xs);
            let mut acc = 0u64;
            let mut out = Vec::with_capacity(xs.len());
            for &a in xs {
                let mut sum = 0u64;
                for &b in xs {
                    sum = sum.wrapping_add(a.wrapping_mul(b ^ 0x517C_C1B7));
                }
                out.push(sum);
                acc = acc.wrapping_add(sum);
            }
            black_box((acc, out))
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg_quad:?}"
    );

    // Negative control 2: unexpected heap allocation under `ExpectZero` must fail.
    let neg_alloc_rep = check_scaling_allocating(
        "r7_drv_expect_zero_negative_control",
        64,
        3,
        build_nested_identity_errs,
        |canon| black_box(normalize_errs_set_canonical(black_box(canon), 9)),
    )?;
    let neg_alloc = neg_alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "allocating closure under ExpectZero must fail with UnexpectedAllocation, got {neg_alloc:?}"
    );
    Ok(())
}
