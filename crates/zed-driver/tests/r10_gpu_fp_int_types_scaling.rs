//! Pinned Core-0 hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for Step 9A (`docs/TODO.md §6.1` full GPU/CPU FP & sub-byte integer
//! type family):
//! 1. Low-bit / OCP-MX / FNUZ / TF32 / F128 bulk software round-trip (`O(n)`, `ExpectZero`, `<= 9.0x`).
//! 2. Sub-byte packed integer (`i1` XNOR-popcount + `t1_58` ternary dot, `O(n)`, `ExpectZero`, `<= 9.0x`).
//! 3. Sub-byte packed buffer encoding (`i4` + `t1_58` base-3 + `f6e2m3` pack/unpack, `O(n)`, `MustAllocate`, `<= 9.0x`).
//! 4. `O(1)` format descriptor + Universal PE `TargetSpec` lowering lookup (`ExpectZero`, `<= 1.5x`).
//! 5. End-to-end Zed compiler check + elaboration over scaling multi-function numeric modules (`O(n log n)`, `MustAllocate`, `<= 9.0x`).
//! 6. Mandatory negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, `ZeroAllocationWhenExpected`, and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, keep,
};
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::low_float_emit::{
    GpuArchProfile, eval_gpu_sw_decode_f32_bits, eval_gpu_sw_encode_f32_bits,
    eval_gpu_sw_pack_sub_byte, eval_gpu_sw_unpack_sub_byte, plan_float_lowering,
    plan_float_lowering_for_gpu, plan_int_lowering, plan_int_lowering_for_gpu,
};
use zed_codegen::strategy::{ALL_TARGETS, TargetKind};
use zed_intern::Interner;
use zed_num::{
    CanonF128, FloatFormat, IntWidth, OverflowMode, dot_t1_58_2bit, pack_fp6_slice,
    pack_i1_bipolar, pack_i4_slice, pack_t1_58_2bit, pack_t1_58_base3, unpack_fp6_slice,
    unpack_i4_slice, unpack_t1_58_base3, xnor_popcount_dot_i1,
};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r10_gpu_fp_int_types_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[test]
fn low_float_bulk_ocp_mx_and_f128_linear_zero_alloc_scaling() -> TestRes {
    let rep = check_scaling(
        "low_float_bulk_ocp_mx_f128_o_n",
        2_048,
        5,
        |n| {
            (0..n)
                .map(|i| (((i % 251) as f64) - 125.0) * 0.125)
                .collect::<Vec<f64>>()
        },
        |vals| {
            let mut acc = 0.0_f64;
            let mut f128_acc = CanonF128::POS_ZERO;
            let fmts = [
                FloatFormat::F8E4M3Fn,
                FloatFormat::F8E4M3Fnuz,
                FloatFormat::F8E5M2,
                FloatFormat::F6E2M3,
                FloatFormat::F4E2M1,
                FloatFormat::Tf32,
            ];
            for (idx, &v) in vals.iter().enumerate() {
                let fmt = fmts[idx % fmts.len()];
                let r = fmt.round_f64(black_box(v), OverflowMode::Saturate);
                acc += r;
                if (idx & 7) == 0 {
                    f128_acc = f128_acc + CanonF128::from_f64(r);
                }
            }
            keep(vals);
            black_box(acc + f128_acc.to_f64())
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {:.2}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn sub_byte_xnor_popcount_and_ternary_dot_zero_alloc_scaling() -> TestRes {
    let rep = check_scaling(
        "sub_byte_i1_xnor_and_t1_58_dot_o_n",
        4_096,
        5,
        |n| {
            let a_bits: Vec<i8> = (0..n).map(|i| if (i & 1) == 0 { 1 } else { -1 }).collect();
            let b_bits: Vec<i8> = (0..n).map(|i| if (i % 3) == 0 { 1 } else { -1 }).collect();
            let trits: Vec<i8> = (0..n).map(|i| ((i % 3) as i8) - 1).collect();
            let acts: Vec<i32> = (0..n).map(|i| ((i % 17) as i32) - 8).collect();
            let pa = pack_i1_bipolar(&a_bits).unwrap_or_default();
            let pb = pack_i1_bipolar(&b_bits).unwrap_or_default();
            let pt = pack_t1_58_2bit(&trits).unwrap_or_default();
            (pa, pb, pt, acts, n)
        },
        |(pa, pb, pt, acts, n)| {
            let d1 = xnor_popcount_dot_i1(black_box(pa), black_box(pb), *n).unwrap_or(0);
            let dt = dot_t1_58_2bit(black_box(pt), black_box(acts)).unwrap_or(0);
            keep(pa);
            keep(pt);
            black_box(d1 + dt)
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {:.2}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn sub_byte_pack_unpack_buffer_linear_alloc_scaling() -> TestRes {
    let rep = check_scaling(
        "sub_byte_i4_t158_fp6_pack_unpack_o_n",
        2_048,
        5,
        |n| {
            let i4s: Vec<i8> = (0..n).map(|i| ((i % 16) as i8) - 8).collect();
            let trits: Vec<i8> = (0..n).map(|i| ((i % 3) as i8) - 1).collect();
            let fp6: Vec<u8> = (0..n).map(|i| (i % 64) as u8).collect();
            (i4s, trits, fp6, n)
        },
        |(i4s, trits, fp6, n)| {
            let p4 = pack_i4_slice(black_box(i4s)).unwrap_or_default();
            let u4 = unpack_i4_slice(&p4, *n).unwrap_or_default();
            let pt = pack_t1_58_base3(black_box(trits)).unwrap_or_default();
            let ut = unpack_t1_58_base3(&pt, *n).unwrap_or_default();
            let p6 = pack_fp6_slice(black_box(fp6)).unwrap_or_default();
            let u6 = unpack_fp6_slice(&p6, *n).unwrap_or_default();
            black_box(u4.len() + ut.len() + u6.len())
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {:.2}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes ratio {br:.2}x > {PREFERRED_RATIO:.2}x"
        );
    }
    Ok(())
}

#[test]
fn target_spec_numeric_descriptor_lookup_o1_zero_alloc_scaling() -> TestRes {
    let rep = check_scaling(
        "target_spec_numeric_descriptor_lookup_o1",
        1_024,
        7,
        |n| n,
        |n| {
            let mut sum = 0u64;
            for k in 0..64usize {
                let idx = (black_box(*n) + k) % (ALL_TARGETS.len() * FloatFormat::ALL.len());
                let t = ALL_TARGETS[idx % ALL_TARGETS.len()];
                let f = FloatFormat::ALL[idx % FloatFormat::ALL.len()];
                let w = IntWidth::NAMED_STANDARD[idx % IntWidth::NAMED_STANDARD.len()];
                let fp = plan_float_lowering(t, f);
                let ip = plan_int_lowering(t, w);
                sum = sum.wrapping_add(
                    u64::from(fp.format.spec().total_bits) + u64::from(ip.width.layout().bit_width),
                );
            }
            black_box(sum)
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn compiler_check_and_elaborate_gpu_fp_int_programs_nlogn_scaling() -> TestRes {
    let rep = check_scaling(
        "compiler_check_elab_gpu_fp_int_nlogn",
        24,
        5,
        |n| {
            let mut src = String::with_capacity(n * 160);
            for i in 0..n {
                src.push_str(&format!(
                    "f_{i}(a: i4, b: u4, t: t1_58, x: f64) -> (int, f32) = (a + b + t, f8e4m3fn(x) + f4e2m1(2.5));\n"
                ));
            }
            src.push_str("main() -> int { (v, _) = f_0(3, 5, -1, 12.5); v }\n");
            src
        },
        |src| {
            let mut interner = Interner::new();
            let (parsed, resolved, typed) = check_module_source_with_config(
                FileId(0),
                black_box(src.as_str()),
                &mut interner,
                CheckConfig::DOT_ASSIGN,
            );
            assert!(
                parsed.errors.is_empty() && !typed.has_errors(),
                "parse={:?} type={:?}",
                parsed.errors,
                typed.diags
            );
            let elab = elaborate_unit_checked(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            black_box(elab.map_or(0, |e| e.module.nodes.len()))
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {:.2}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes ratio {br:.2}x > {PREFERRED_RATIO:.2}x"
        );
    }
    Ok(())
}

#[test]
fn gpu_cap_mask_profile_planner_o1_zero_alloc_scaling() -> TestRes {
    let rep = check_scaling(
        "gpu_cap_mask_profile_planner_o1",
        1_024,
        7,
        |n| n,
        |n| {
            let mut sum = 0u64;
            for k in 0..64usize {
                let idx = black_box(*n) + k;
                let prof = GpuArchProfile::ALL[idx % GpuArchProfile::ALL.len()];
                let fmt = FloatFormat::ALL[idx % FloatFormat::ALL.len()];
                let width = IntWidth::NAMED_STANDARD[idx % IntWidth::NAMED_STANDARD.len()];
                let fp = plan_float_lowering_for_gpu(TargetKind::GpuCuda, prof, fmt);
                let ip = plan_int_lowering_for_gpu(TargetKind::GpuCuda, prof, width);
                let exts = prof.required_spirv_extensions();
                let ext_cnt = exts.iter().filter(|e| e.is_some()).count() as u64;
                sum = sum.wrapping_add(
                    u64::from(prof.caps.bits())
                        + u64::from(fp.format.spec().total_bits)
                        + u64::from(ip.width.layout().bit_width)
                        + ext_cnt,
                );
            }
            black_box(sum)
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn gpu_sw_batch_decode_encode_linear_zero_alloc_scaling() -> TestRes {
    let rep = check_scaling(
        "gpu_sw_batch_decode_encode_o_n",
        2_048,
        5,
        |n| {
            (0..n)
                .map(|i| (((i as u32).wrapping_mul(2654435761)) >> 16) & 0xffff)
                .collect::<Vec<u32>>()
        },
        |raws| {
            let fmts = [
                FloatFormat::F16,
                FloatFormat::Bf16,
                FloatFormat::Tf32,
                FloatFormat::F8E4M3,
                FloatFormat::F8E4M3Fn,
                FloatFormat::F8E4M3Fnuz,
                FloatFormat::F8E5M2,
                FloatFormat::F8E5M2Fnuz,
                FloatFormat::F6E2M3,
                FloatFormat::F6E3M2,
                FloatFormat::F4E2M1,
                FloatFormat::E8M0,
            ];
            let sub_widths = [
                IntWidth::Signed(1),
                IntWidth::Signed(2),
                IntWidth::Signed(4),
                IntWidth::TernaryT158,
            ];
            let mut acc = 0u64;
            for (idx, &raw) in raws.iter().enumerate() {
                let fmt = fmts[idx % fmts.len()];
                let f32_bits = eval_gpu_sw_decode_f32_bits(fmt, black_box(raw)).unwrap_or(0);
                let sat = (idx & 1) != 0;
                let re = eval_gpu_sw_encode_f32_bits(fmt, f32_bits, sat).unwrap_or(0);
                let w = sub_widths[idx % sub_widths.len()];
                let u = eval_gpu_sw_unpack_sub_byte(w, raw, (idx & 7) as u32).unwrap_or(0);
                let p = eval_gpu_sw_pack_sub_byte(w, u, (idx & 7) as u32).unwrap_or(0);
                acc = acc.wrapping_add(u64::from(re ^ p));
            }
            keep(raws);
            black_box(acc)
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {:.2}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn negative_controls_prove_scaling_and_allocation_checks_fail_closed() -> TestRes {
    // 1. Quadratic O(n^2) workload must be rejected by default O(n log n) ceiling.
    let quad = check_scaling(
        "neg_ctrl_quadratic_low_float",
        64,
        3,
        |n| (0..n).map(|i| (i % 16) as u8).collect::<Vec<u8>>(),
        |codes| {
            let mut acc = 0.0_f64;
            for &a in codes {
                for &b in codes {
                    acc += FloatFormat::F4E2M1.decode_bits_to_f64(u128::from(a ^ b));
                }
            }
            keep(codes);
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Unexpected heap allocation under ExpectZero must fail closed.
    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| vec![0i8; n],
        |vals| {
            let p = pack_i4_slice(black_box(vals)).unwrap_or_default();
            black_box(p.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // 3. Zero allocation under MustAllocate must fail closed AND linear work fails Sublinear.
    let zero_rep = check_scaling(
        "neg_ctrl_missing_alloc_and_sublinear",
        1_024,
        3,
        |n| n,
        |&n| {
            let mut s = 0u128;
            for i in 0..n {
                s = s.wrapping_add(FloatFormat::F4E2M1.total_order_key((i % 16) as u128));
            }
            black_box(s)
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "expected MustAllocate failure on zero-alloc workload"
    );
    assert!(
        matches!(
            zero_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );

    // 4. Negative control for GpuCapMask planner O(1) bound: linear loop over `n` must fail Sublinear.
    let gpu_lin_rep = check_scaling(
        "neg_ctrl_gpu_planner_non_o1",
        512,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                let prof = GpuArchProfile::ALL[i % GpuArchProfile::ALL.len()];
                let fmt = FloatFormat::ALL[i % FloatFormat::ALL.len()];
                let p = plan_float_lowering_for_gpu(TargetKind::GpuCuda, prof, fmt);
                acc = acc.wrapping_add(u64::from(p.format.spec().total_bits));
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            gpu_lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded for O(n) GPU planner loop"
    );
    Ok(())
}
