//! Hardware-PMU (`RetiredInstructions`) & heap-allocation `1x -> 8x` scaling
//! benchmarks (`<= 9.0x` preferred / `< 10.5x` hard cap, `<= 1.5x` for `O(1)`)
//! for `zed-zir` Slice B (`ad_jvp`, `ad_vjp`, `codec_bin`, `codec_text`,
//! `patch_*`) plus fail-closed quadratic and allocation negative controls.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_intern::{Interner, SymId};
use zed_num::CanonF64;
use zed_span::Span;
use zed_zir::{
    BINARY_FLAGS_FULL, BINARY_MAGIC, BINARY_VERSION, ConstVal, EdgeFact, JvpConfig, ModuleBuilder,
    ParamSpec, PatchDomainPrune, PatchEditSpec, PatchEvalAtoms, PatchEvalInput, PatchEvalVal,
    PatchKeyPresence, PatchOpKind, PatchPlan, PatchTargetKind, PatchUpdateOp, PrimOp, VjpConfig,
    ZirModule, ZirType, decode_binary, decode_text, encode_binary, encode_text, eval_patch_plan,
    jvp_module, lower_patch_plan_to_zir, validate_patch_plan, vjp_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_scaling(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    work_exp: WorkExpectation,
    max_work: f64,
) -> BenchRes {
    eprintln!(
        "[audit_zir_slice_b_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_work,
            "{} bytes {:.2}x > {:.2}x",
            rep.name,
            br,
            max_work
        );
    }
    Ok(())
}

fn build_ad_dag_module(n: usize) -> (ZirModule, Interner, SymId) {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let fname = interner.intern("dag_f");
    let sp = Span::synthetic();
    let f64_fact = EdgeFact::typed(ZirType::F64);
    let mut mb = ModuleBuilder::new();
    let Ok((fid, b, p)) = mb.begin_function(
        fname,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    ) else {
        return (ZirModule::new(), interner, nd);
    };
    let Ok((_, c)) = mb.emit_const(b, ConstVal::F64(CanonF64::new(0.25)), f64_fact.clone(), sp)
    else {
        return (ZirModule::new(), interner, nd);
    };
    let mut prev = p[0];
    let mut acc = p[1];
    for i in 0..n {
        let op = if i % 2 == 0 { PrimOp::Mul } else { PrimOp::Add };
        let Ok((_, next)) = mb.emit_prim(b, op, &[prev, acc], f64_fact.clone(), sp) else {
            return (ZirModule::new(), interner, nd);
        };
        let Ok((_, shifted)) = mb.emit_prim(b, PrimOp::Add, &[next, c], f64_fact.clone(), sp)
        else {
            return (ZirModule::new(), interner, nd);
        };
        prev = acc;
        acc = shifted;
    }
    let _ = mb.set_region_results(b, &[acc]);
    mb.set_entry(fid);
    (mb.finish(), interner, nd)
}

fn build_patch_plan(n: usize) -> (PatchPlan, PatchEvalInput) {
    let interner = Interner::new();
    let mut edits = Vec::with_capacity(n);
    let mut base = BTreeMap::new();
    for i in 0..n {
        let slot = u32::try_from(i).unwrap_or(u32::MAX);
        let key = i as i64 * 2;
        base.insert(key, PatchEvalVal::Int(key));
        let e = match i % 4 {
            0 => PatchEditSpec::set(slot, key, 0, key + 1, PatchKeyPresence::Dynamic),
            1 => PatchEditSpec::insert(slot, key + 1, 0, key + 2, PatchKeyPresence::Dynamic),
            2 => PatchEditSpec::delete(slot, key, 0, PatchKeyPresence::Dynamic),
            _ => PatchEditSpec::update(
                slot,
                key,
                0,
                PatchUpdateOp::AddConst(3),
                PatchKeyPresence::Dynamic,
            ),
        };
        edits.push(e);
    }
    let plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        edits,
        None,
        Span::synthetic(),
        &interner,
    );
    (plan, PatchEvalInput::Map(base))
}

fn build_dos_header(n: usize) -> Vec<u8> {
    let mut buf = Vec::with_capacity(16 + n);
    buf.extend_from_slice(&BINARY_MAGIC);
    buf.extend_from_slice(&BINARY_VERSION.to_le_bytes());
    buf.extend_from_slice(&BINARY_FLAGS_FULL.to_le_bytes());
    buf.extend_from_slice(&u32::MAX.to_le_bytes());
    buf.resize(16 + n, 0u8);
    buf
}

#[test]
fn audit_zir_slice_b_hardware_pmu_scaling_suite() -> BenchRes {
    // 1. Forward AD JVP `1x -> 8x` (`64 -> 512` DAG stages).
    let rep_jvp = check_scaling(
        "ad_jvp_module_64_to_512",
        64,
        3,
        |n| {
            let (m, _, nd) = build_ad_dag_module(n);
            (m, JvpConfig::strict_ieee(nd))
        },
        |(m, cfg)| {
            let res = jvp_module(m, cfg);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_scaling(
        &rep_jvp,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 2. Reverse AD VJP `1x -> 8x` (`64 -> 512` fan-out DAG stages).
    let rep_vjp = check_scaling(
        "ad_vjp_module_64_to_512",
        64,
        3,
        |n| {
            let (m, _, nd) = build_ad_dag_module(n);
            (m, VjpConfig::strict_ieee(nd))
        },
        |(m, cfg)| {
            let res = vjp_module(m, cfg);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_scaling(
        &rep_vjp,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 3. Binary ZIR codec round-trip `1x -> 8x` (`64 -> 512` stages).
    let rep_bin = check_scaling(
        "codec_bin_roundtrip_64_to_512",
        64,
        3,
        |n| {
            let (m, i, _) = build_ad_dag_module(n);
            (m, i)
        },
        |(m, i)| {
            let bytes = encode_binary(m, i);
            let ok = bytes.as_ref().is_ok_and(|b| {
                let mut di = Interner::new();
                decode_binary(b, &mut di).is_ok()
            });
            assert!(ok);
            black_box((bytes, ok))
        },
    )?;
    assert_scaling(
        &rep_bin,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 4. Text ZIR codec round-trip `1x -> 8x` (`64 -> 512` stages).
    let rep_txt = check_scaling(
        "codec_text_roundtrip_64_to_512",
        64,
        3,
        |n| {
            let (m, i, _) = build_ad_dag_module(n);
            (m, i)
        },
        |(m, i)| {
            let text = encode_text(m, i);
            let ok = text.as_ref().is_ok_and(|t| {
                let mut di = Interner::new();
                decode_text(t, &mut di).is_ok()
            });
            assert!(ok);
            black_box((text, ok))
        },
    )?;
    assert_scaling(
        &rep_txt,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 5. O(1) fail-closed OOM-DoS header refusal (`ExpectZero` heap bytes, `<= 1.5x` work).
    let rep_dos = check_scaling_fresh(
        "codec_bin_oom_dos_refusal_o1",
        64,
        3,
        |n| (build_dos_header(n), Interner::new()),
        |(buf, mut di)| {
            let err = decode_binary(&buf, &mut di);
            assert!(err.is_err());
            black_box((err, buf, di))
        },
    )?;
    assert_scaling(
        &rep_dos,
        BytesExpectation::ExpectZero,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        1.5,
    )?;

    // 6. Live-Patch validate + eval + lower `1x -> 8x` (`64 -> 512` edits).
    let atoms = PatchEvalAtoms::canonical();
    let rep_patch = check_scaling(
        "patch_validate_eval_lower_64_to_512",
        64,
        3,
        build_patch_plan,
        |(plan, input)| {
            let v = validate_patch_plan(plan);
            let e = eval_patch_plan(plan, input, atoms);
            let mut m = ZirModule::new();
            let mut li = Interner::new();
            let l = lower_patch_plan_to_zir(&mut m, plan, &mut li);
            assert!(v.is_ok() && e.is_ok() && l.is_ok());
            black_box((v, e, l, m, li))
        },
    )?;
    assert_scaling(
        &rep_patch,
        BytesExpectation::MustAllocate,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    )?;

    // 7. Fail-closed negative control A: quadratic O(n^2) must trigger WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            black_box(acc)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[audit_zir_slice_b_pmu] neg_ctrl_quadratic: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 8. Fail-closed negative control B: unexpected heap alloc under ExpectZero.
    let rep_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![black_box(1u8); n];
            black_box(v)
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    eprintln!("[audit_zir_slice_b_pmu] neg_ctrl_unexpected_alloc: rejected UnexpectedAllocation");
    Ok(())
}
