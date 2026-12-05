//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R5-01a/port-types`:
//! 1. `O(V + E)` linear `mustConsume(by:, else:)` + `onAbort` ZIR verification (`256 -> 2,048` stages),
//! 2. `O(N)` static port descriptor, purity-region, and unread ack validation (`256 -> 2,048` ports),
//! 3. Explicit quadratic (`WorkLimitExceeded`) and `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_check::{
    Commutes, MustConsumeDecl, PortCommitStrength, PortDirection, PortFailureAction, PortKind,
    PortOverflowPolicy, PortSpec, PureRegionKind, PushAckCheck, check_port_descriptor,
    check_port_purity, check_push_ack_bubbling, check_zir_must_consume,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::validate::validate_module;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule,
    ZirType,
};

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

fn build_linear_must_consume_module(
    stages: usize,
) -> Result<(ZirModule, MustConsumeDecl, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let tag = interner.intern("StoreTxn");
    let commit_sym = interner.intern("commit");
    let rollback_sym = interner.intern("rollback");
    let sp = Span::synthetic();
    let txn_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let gen_fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::State(tag)],
    });
    let mut b = ModuleBuilder::new();
    let (f_begin, r_begin, p_begin) = b.begin_function(
        interner.intern("beginTxn"),
        &[
            ParamSpec::new(gen_fn_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, dummy) = b.emit_apply(
        r_begin,
        ApplyTarget::Indirect,
        &[p_begin[0], p_begin[1]],
        std::slice::from_ref(&txn_f),
        sp,
    )?;
    b.set_region_results(r_begin, &[dummy[0]])?;

    let (f_commit, r_commit, _) =
        b.begin_function(commit_sym, &[ParamSpec::new(txn_f.clone())], false, sp)?;
    let (_, c1) = b.emit_const(r_commit, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b.set_region_results(r_commit, &[c1])?;

    let (f_rollback, r_rb, _) =
        b.begin_function(rollback_sym, &[ParamSpec::new(txn_f.clone())], false, sp)?;
    let (_, c0) = b.emit_const(r_rb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(r_rb, &[c0])?;

    let (f_main, r_main, pm) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(bool_f), ParamSpec::new(gen_fn_f)],
        true,
        sp,
    )?;
    b.set_entry(f_main);
    let (_, mut acc) = b.emit_const(r_main, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    for idx in 0..stages {
        let (_, k) = b.emit_const(
            r_main,
            ConstVal::Int(Int::from(idx as i64)),
            int_f.clone(),
            sp,
        )?;
        let (_, tx) = b.emit_apply(
            r_main,
            ApplyTarget::Direct(f_begin),
            &[pm[1], k],
            std::slice::from_ref(&txn_f),
            sp,
        )?;
        let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, o0) = b.emit_apply(
            br0,
            ApplyTarget::Direct(f_commit),
            &[tx[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(br0, &[o0[0]])?;
        let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, o1) = b.emit_apply(
            br1,
            ApplyTarget::Direct(f_rollback),
            &[tx[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(br1, &[o1[0]])?;
        let (_, g) = b.emit_gamma(
            r_main,
            pm[0],
            &[],
            &[br0, br1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        let (_, next_acc) = b.emit_prim(r_main, PrimOp::Add, &[acc, g[0]], int_f.clone(), sp)?;
        acc = next_acc;
    }
    b.set_region_results(r_main, &[acc])?;
    let module = b.finish();
    validate_module(&module)?;
    let decl = MustConsumeDecl {
        resource_tag: tag,
        consumers: vec![commit_sym, rollback_sym],
        else_msg: "call commit(tx) or rollback(tx)".to_owned(),
        on_abort: Some(rollback_sym),
        decl_span: sp,
    };
    Ok((module, decl, interner))
}

fn build_port_specs(count: usize) -> (Vec<PortSpec>, Interner) {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut specs = Vec::with_capacity(count);
    for i in 0..count {
        specs.push(PortSpec {
            name: interner.intern(&format!("port_{i}")),
            direction: PortDirection::OutStream,
            kind: PortKind::Output,
            commit_strength: PortCommitStrength::Transactional,
            commutes: Commutes::All,
            overflow: Some(PortOverflowPolicy::Full),
            bound: Some(16),
            has_coalesce: false,
            has_timeout: true,
            nonblocking: true,
            failure_action: PortFailureAction::AbortWave,
            is_log: false,
            span: sp,
        });
    }
    (specs, interner)
}

#[test]
fn ports_r5_must_consume_and_purity_scale_linearly_with_negative_controls() -> TestRes {
    // 1. `O(V + E)` linear `mustConsume` + `onAbort` ZIR verification (`256 -> 2,048` stages).
    let mc_rep = check_scaling_allocating(
        "zed_check_ports_r5_must_consume_linear_256_to_2048",
        256,
        5,
        |n| build_linear_must_consume_module(n).expect("build linear mustConsume ZIR"),
        |(module, decl, interner)| {
            let diags =
                check_zir_must_consume(module, std::slice::from_ref(decl), interner, None, |_| {
                    Some("tx")
                });
            assert!(diags.is_empty(), "valid linear chain must pass");
            black_box(diags)
        },
    )?;
    log_report(&mc_rep);
    mc_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    mc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        mc_rep.work_ratio <= PREFERRED_RATIO,
        "mustConsume work {:.2}x > {PREFERRED_RATIO:.1}x",
        mc_rep.work_ratio
    );
    if let Some(br) = mc_rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "mustConsume bytes {br:.2}x > 9.0x");
    }

    // 2. `O(N)` static port descriptor + purity-region + push-ack check (`256 -> 2,048` ports).
    let pure_stack = [PureRegionKind::Fam, PureRegionKind::Fold];
    let port_rep = check_scaling_fresh(
        "zed_check_ports_r5_purity_and_descriptor_256_to_2048",
        256,
        5,
        |n| {
            let (specs, interner) = build_port_specs(n);
            let mut ack_interner = Interner::new();
            let _ = ack_interner.intern("ioError");
            let _ = ack_interner.intern("timeout");
            let _ = ack_interner.intern("full");
            (specs, interner, ack_interner)
        },
        |(specs, interner, mut ack_interner)| {
            let mut results = Vec::with_capacity(specs.len());
            for spec in &specs {
                let d = check_port_descriptor(spec, true, &interner);
                assert!(d.is_empty());
                let p = check_port_purity(spec, &pure_stack, true, Span::synthetic(), &interner);
                assert!(p.is_ok());
                let acks = check_push_ack_bubbling(
                    &PushAckCheck {
                        port: *spec,
                        ack_is_read: true,
                        handled_atoms: Vec::new(),
                        declared_return_atoms: Vec::new(),
                        push_span: Span::synthetic(),
                    },
                    &mut ack_interner,
                )
                .expect("bound ack returns possible failure atoms");
                results.push((d, acks));
            }
            black_box((results, specs, interner, ack_interner))
        },
    )?;
    log_report(&port_rep);
    port_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    port_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        port_rep.work_ratio <= PREFERRED_RATIO,
        "port check work {:.2}x > {PREFERRED_RATIO:.1}x",
        port_rep.work_ratio
    );
    if let Some(br) = port_rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "port check bytes {br:.2}x > 9.0x");
    }

    // 3. Explicit quadratic negative control proving `> 10.5x` work fails with `WorkLimitExceeded`.
    let quad = check_scaling(
        "zed_check_ports_r5_quadratic_negative_control",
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
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );

    // 4. Explicit `ExpectZero` negative control proving unexpected allocation is rejected.
    let alloc_neg = check_scaling(
        "zed_check_ports_r5_expect_zero_negative_control",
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
