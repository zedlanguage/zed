//! Rust oracle and fail-closed PMU negative-control helpers for `port_suite_zir_codec_verify_pmu`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, ScalingReport, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating, keep,
};
use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearWitness, RewriteStep,
    StepJustification, VarDomain, VerifyCert, encode_verify_cert, replay_linear_witnesses,
    validate_verify_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, TreeShakeRoots, ZirType,
    alpha_hash_module, decode_binary, encode_binary, encode_text, tree_shake_module,
};

pub type OracleBundle = (Vec<u8>, [u8; 32], [u8; 32], Vec<u8>);

pub fn run_pmu_negative_controls(rep_zlin: &ScalingReport) -> Result<(), Box<dyn Error>> {
    let quad = check_scaling(
        "neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let bad = check_scaling_allocating("neg_alloc", 128, 5, |n| n, |&n| keep(&vec![1_u64; n]))?;
    let e0 = bad.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(e0, Err(BenchError::UnexpectedAllocation { .. })));
    let e1 = rep_zlin.assert_bytes(BytesExpectation::MustAllocate);
    assert!(matches!(e1, Err(BenchError::UnexpectedZeroBytes { .. })));

    let sub = check_scaling(
        "neg_sublinear_lcg",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = 1_u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    let e2 = sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 });
    assert!(matches!(e2, Err(BenchError::SublinearLimitExceeded { .. })));
    Ok(())
}

pub fn build_rust_oracle() -> Result<OracleBundle, Box<dyn Error>> {
    let mut it = Interner::new();
    let (sl, sd, sm) = (
        it.intern("live_leaf"),
        it.intern("dead_leaf"),
        it.intern("entry_main"),
    );
    let (sp, fi) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let mut b = ModuleBuilder::new();
    let (fl, rl, _) = b.begin_function(sl, &[], false, sp)?;
    let (_, vc) = b.emit_const(rl, ConstVal::Int(Int::from(17)), fi.clone(), sp)?;
    b.set_region_results(rl, &[vc])?;
    let (_, rd, _) = b.begin_function(sd, &[], false, sp)?;
    let (_, vd) = b.emit_const(rd, ConstVal::Int(Int::from(999)), fi.clone(), sp)?;
    b.set_region_results(rd, &[vd])?;
    let (fm, rm, _) = b.begin_function(sm, &[ParamSpec::new(fi.clone())], true, sp)?;
    let (_, outs) = b.emit_apply(
        rm,
        ApplyTarget::Direct(fl),
        &[],
        std::slice::from_ref(&fi),
        sp,
    )?;
    let (_, va) = b.emit_prim(rm, PrimOp::Add, &[outs[0], outs[0]], fi, sp)?;
    b.set_region_results(rm, &[va])?;
    b.set_entry(fm);
    let m = b.finish();

    let bin = encode_binary(&m, &it)?;
    assert!(!encode_text(&m, &it)?.is_empty());
    let mut dec_it = Interner::new();
    let dig = alpha_hash_module(&m, &it)?;
    assert_eq!(
        dig,
        alpha_hash_module(&decode_binary(&bin, &mut dec_it)?, &dec_it)?
    );
    let (shaken, st) = tree_shake_module(&m, &TreeShakeRoots::EntryAndExported)?;
    assert_eq!((st.funcs_before, st.funcs_after), (3, 2));
    let sdig = alpha_hash_module(&shaken, &it)?;

    let (d0, d1) = (
        ContentAddress::from_bytes([1u8; 32]),
        ContentAddress::from_bytes([2u8; 32]),
    );
    let problem = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 1)], 5),
            LinearIneq::from_pairs(&[(0, -1)], -6),
        ],
        goal: None,
    };
    let cert_f = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::Premise(1),
            FarkasStep::add_scaled(Int::from(1), 0, Int::from(1), 1),
        ],
    };
    let just = StepJustification::Law {
        law: AlgebraLawId::IdentityReindex,
        side: Some(LinearWitness {
            problem,
            cert: cert_f,
        }),
    };
    let cert = VerifyCert {
        initial: d0,
        final_addr: d1,
        steps: vec![RewriteStep {
            before: d0,
            after: d1,
            matched: vec![0],
            justification: just,
        }],
    };
    validate_verify_cert(&cert)?;
    replay_linear_witnesses(&cert)?;
    Ok((
        bin,
        *dig.as_bytes(),
        *sdig.as_bytes(),
        encode_verify_cert(&cert),
    ))
}
