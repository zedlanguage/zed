//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for flat N-ary `NodeKind::ParBool`
//! validation, α-invariant hashing, binary/text codecs, Perceus RC, and `SharePlan`.

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp, RegionKind, ShareRoots,
    ZirError, ZirModule, ZirType, alpha_hash_module, analyze_share, decode_binary, encode_binary,
    plan_module_rc, validate_module, verify_rc_balance, verify_share_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_wide_par_bool(n: usize) -> Result<(ZirModule, Interner), ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let (fid, body, ps) = b.begin_function(
        interner.intern("wide_pb"),
        &[ParamSpec::new(f_str)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let s_outer = ps[0];
    let (_, zero) = b.emit_const(body, ConstVal::Int(Int::from(0i64)), f_int.clone(), sp)?;
    let mut branches = Vec::with_capacity(n);
    for _ in 0..n {
        let (br, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, l) = b.emit_prim(br, PrimOp::ArrayLen, &[s_outer], f_int.clone(), sp)?;
        let (_, c) = b.emit_prim(br, PrimOp::Ge, &[l, zero], f_bool.clone(), sp)?;
        b.set_region_results(br, &[c])?;
        branches.push(br);
    }
    let (_, out) = b.emit_par_bool(body, ParBoolOp::And, false, &[], &branches, f_bool, sp)?;
    b.emit_return(body, &[out], sp)?;
    b.set_region_results(body, &[out])?;
    Ok((b.finish(), interner))
}

fn assert_linear(report: &ScalingReport) {
    eprintln!(
        "[r6_par_bool_zir_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "MustAllocate failed for `{}`: {report:?}",
        report.name
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {PREFERRED_RATIO}x in `{}`",
        report.work_ratio,
        report.name
    );
    assert!(
        report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "bytes ratio {:?} > {PREFERRED_RATIO}x in `{}`",
        report.bytes_ratio,
        report.name
    );
}

#[test]
fn r6_par_bool_zir_pipeline_pmu_scaling_and_negative_controls() {
    let roots = ShareRoots::new();

    // 1. O(N) validate + alpha_hash + binary round-trip over N-branch flat ParBool (N = 64 -> 512).
    let r_val_hash = check_scaling(
        "par_bool_zir_validate_hash_codec_on",
        64,
        3,
        |n| build_wide_par_bool(n).expect("build"),
        |(m, interner)| {
            validate_module(m).expect("validate");
            let d = alpha_hash_module(m, interner).expect("hash");
            let bytes = encode_binary(m, interner).expect("enc");
            let mut dec_int = Interner::new();
            let dm = decode_binary(&bytes, &mut dec_int).expect("dec");
            std::hint::black_box((d, bytes, dec_int, dm))
        },
    )
    .expect("par_bool_zir_validate_hash_codec_on");
    assert_linear(&r_val_hash);

    // 2. O(N) SharePlan + verify_share_plan + Perceus RC + verify_rc_balance (N = 64 -> 512).
    let r_rc_share = check_scaling(
        "par_bool_zir_share_and_rc_verify_on",
        64,
        3,
        |n| build_wide_par_bool(n).expect("build"),
        |(m, _interner)| {
            let sp = analyze_share(m, &roots).expect("share");
            verify_share_plan(m, &roots, &sp).expect("verify share");
            let rc = plan_module_rc(m).expect("rc");
            verify_rc_balance(m, &rc).expect("verify rc");
            std::hint::black_box((sp, rc))
        },
    )
    .expect("par_bool_zir_share_and_rc_verify_on");
    assert_linear(&r_rc_share);

    // 3. Negative controls: quadratic work and ExpectZero mismatch MUST fail.
    let r_quad = check_scaling(
        "par_bool_zir_negative_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(std::hint::black_box(a) ^ b);
                }
            }
            std::hint::black_box(acc)
        },
    );
    assert!(
        r_quad.is_err(),
        "quadratic negative control must be rejected by check_scaling, got {r_quad:?}"
    );
    eprintln!("[r6_par_bool_zir_scaling] negative_control_quadratic rejected: {r_quad:?}");
    assert!(
        r_rc_share
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating RC+share pass must fail ExpectZero"
    );
}
