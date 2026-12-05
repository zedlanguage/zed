//! Strict `O(n log n)` 1x-vs-8x scaling tests for `contify-zir` using `zed-benchkit`.
//!
//! Asserts `!rep.above_preferred` (`<= 9.0x` CPU `RetiredInstructions` AND
//! allocated heap bytes) across:
//! 1. Deep tail-lambda chain (`L_0 <- L_1 <- ... <- L_{n-1}`)
//! 2. `n`-arm `Gamma` dispatching to a shared join-point lambda (L2.9a)
//! 3. `n`-stage diamond join chain (with and without `mod_has_state == true`)
//! 4. `n`-node mutually tail-recursive SCC ring (`L_0 -> L_1 -> ... -> L_{n-1} -> L_0`)
//! 5. `n` chained exit-branch self-recursive loops (`R10-U5`, with and without state)
//! 6. Quadratic negative control proving the PMU scaling harness can fail

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{BenchError, CountingAllocator, ScalingReport, check_scaling};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PortOp, PrimOp,
    RegionKind, ZirError, ZirModule, ZirType, contify_module, plan_module_rc, validate_module,
    verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_preferred(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: n={}..{} metric={:?} work_ratio={:.2}x ({}->{}) bytes_ratio={:.2}x ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        !rep.above_preferred,
        "{} exceeded 9.0x preferred ceiling: work={:.2}x, bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
}

fn build_deep_tail_chain_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("chain"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (base_r, bp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_const(base_r, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, sum) = b.emit_prim(base_r, PrimOp::Add, &[bp[0], c1], int_f.clone(), syn)?;
    b.set_region_results(base_r, &[sum])?;
    let (_, mut prev) = b.emit_lambda(r0, base_r, 1, 1, &[], fn_f.clone(), syn)?;

    for step in 1..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f.clone())],
        )?;
        let (_, cs) = b.emit_const(
            lr,
            ConstVal::Int(Int::from(step as i64)),
            int_f.clone(),
            syn,
        )?;
        let (_, inc) = b.emit_prim(lr, PrimOp::Add, &[lp[0], cs], int_f.clone(), syn)?;
        let (_, out) = b.emit_apply(
            lr,
            ApplyTarget::Indirect,
            &[lp[1], inc],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(lr, &out)?;
        let (_, lv) = b.emit_lambda(r0, lr, 1, 1, &[prev], fn_f.clone(), syn)?;
        prev = lv;
    }

    let (_, call) = b.emit_apply(r0, ApplyTarget::Indirect, &[prev, ps[0]], &[int_f], syn)?;
    b.set_region_results(r0, &call)?;
    Ok(b.finish())
}

fn build_n_arm_gamma_join_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("n_arm_join"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // Non-trivial join body to prove O(1) emission (not duplicated per arm).
    let (jr, jp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let mut cur = jp[0];
    for step in 0..8i64 {
        let (_, c) = b.emit_const(jr, ConstVal::Int(Int::from(step + 1)), int_f.clone(), syn)?;
        let (_, nxt) = b.emit_prim(jr, PrimOp::Add, &[cur, c], int_f.clone(), syn)?;
        cur = nxt;
    }
    b.set_region_results(jr, &[cur])?;
    let (_, join_v) = b.emit_lambda(r0, jr, 1, 1, &[], fn_f, syn)?;

    let mut brs = Vec::with_capacity(n);
    for arm in 0..n {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ca) = b.emit_const(br, ConstVal::Int(Int::from(arm as i64)), int_f.clone(), syn)?;
        let (_, arg) = b.emit_prim(br, PrimOp::Add, &[ps[1], ca], int_f.clone(), syn)?;
        let (_, out) = b.emit_apply(
            br,
            ApplyTarget::Indirect,
            &[join_v, arg],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(br, &out)?;
        brs.push(br);
    }
    let (_, gam) = b.emit_gamma(r0, ps[0], &[], &brs, &[int_f], syn)?;
    b.set_region_results(r0, &gam)?;
    Ok(b.finish())
}

fn build_diamond_join_chain_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("diamond_chain"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (base_r, bp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(base_r, &[bp[0]])?;
    let (_, mut next_v) = b.emit_lambda(r0, base_r, 1, 1, &[], fn_f.clone(), syn)?;

    for _ in 1..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(fn_f.clone()),
            ],
        )?;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(b0, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
        let (_, a0) = b.emit_prim(b0, PrimOp::Add, &[lp[0], c1], int_f.clone(), syn)?;
        let (_, r_b0) = b.emit_apply(
            b0,
            ApplyTarget::Indirect,
            &[lp[2], a0],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(b0, &r_b0)?;

        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c2) = b.emit_const(b1, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
        let (_, a1) = b.emit_prim(b1, PrimOp::Add, &[lp[0], c2], int_f.clone(), syn)?;
        let (_, r_b1) = b.emit_apply(
            b1,
            ApplyTarget::Indirect,
            &[lp[2], a1],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(b1, &r_b1)?;

        let (_, g) = b.emit_gamma(lr, lp[1], &[], &[b0, b1], std::slice::from_ref(&int_f), syn)?;
        b.set_region_results(lr, &g)?;
        let (_, lv) = b.emit_lambda(r0, lr, 1, 1, &[ps[0], next_v], fn_f.clone(), syn)?;
        next_v = lv;
    }

    let (_, call) = b.emit_apply(r0, ApplyTarget::Indirect, &[next_v, ps[1]], &[int_f], syn)?;
    b.set_region_results(r0, &call)?;
    Ok(b.finish())
}

/// Builds an `n`-lambda cyclic mutually tail-recursive ring SCC:
/// `L_0(last, k) -> last(last, k - 1)` and `L_i(last, k) [L_{i-1}] -> L_{i-1}(last, k - 1)`.
/// Only ONE closure parameter (`last = L_{n-1}`) is passed around, keeping IR size strictly `O(n)`!
fn build_mutual_scc_ring_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("scc_ring"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // L_0(last_fn, k): if k == 0 { 0 } else { last_fn(last_fn, k - 1) }
    let (r_first, fp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, fz) = b.emit_const(r_first, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, feq) = b.emit_prim(r_first, PrimOp::Eq, &[fp[1], fz], bool_f.clone(), syn)?;
    let (f_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, f1) = b.emit_const(f_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, fk1) = b.emit_prim(f_rec, PrimOp::Sub, &[fp[1], f1], int_f.clone(), syn)?;
    let (_, f_call) = b.emit_apply(
        f_rec,
        ApplyTarget::Indirect,
        &[fp[0], fp[0], fk1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(f_rec, &f_call)?;
    let (f_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(f_base, &[fz])?;
    let (_, fg) = b.emit_gamma(
        r_first,
        feq,
        &[],
        &[f_rec, f_base],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(r_first, &fg)?;
    let (_, mut prev_v) = b.emit_lambda(r0, r_first, 2, 1, &[], unk_f.clone(), syn)?;

    // L_i(last_fn, k) [L_{i-1}]: if k == 0 { i } else { L_{i-1}(last_fn, k - 1) }
    for idx in 1..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(unk_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(unk_f.clone()),
            ],
        )?;
        let (_, z) = b.emit_const(lr, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
        let (_, eq) = b.emit_prim(lr, PrimOp::Eq, &[lp[1], z], bool_f.clone(), syn)?;
        let (b_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(b_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
        let (_, k1) = b.emit_prim(b_rec, PrimOp::Sub, &[lp[1], c1], int_f.clone(), syn)?;
        let (_, call) = b.emit_apply(
            b_rec,
            ApplyTarget::Indirect,
            &[lp[2], lp[0], k1],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(b_rec, &call)?;
        let (b_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ci) = b.emit_const(
            b_base,
            ConstVal::Int(Int::from(idx as i64)),
            int_f.clone(),
            syn,
        )?;
        b.set_region_results(b_base, &[ci])?;
        let (_, g) = b.emit_gamma(
            lr,
            eq,
            &[],
            &[b_rec, b_base],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(lr, &g)?;
        let (_, lv) = b.emit_lambda(r0, lr, 2, 1, &[prev_v], unk_f.clone(), syn)?;
        prev_v = lv;
    }

    let (_, entry_call) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[prev_v, prev_v, ps[0]],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r0, &entry_call)?;
    Ok(b.finish())
}

fn add_state_helper(b: &mut ModuleBuilder, interner: &mut Interner) -> Result<(), ZirError> {
    let syn = Span::synthetic();
    let io = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, sr, sp) = b.begin_function(
        interner.intern("state_side"),
        &[ParamSpec::new(st_f.clone())],
        false,
        syn,
    )?;
    let (_, c1) = b.emit_const(sr, ConstVal::Int(Int::from(1)), int_f, syn)?;
    let (_, out) = b.emit_port_call(
        sr,
        io,
        PortOp::Push,
        &[sp[0], c1],
        std::slice::from_ref(&st_f),
        syn,
    )?;
    b.set_region_results(sr, &out)?;
    Ok(())
}

/// Builds `n` sequential self-recursive loops `L_0 -> L_1 -> ... -> L_{n-1}` where `L_{k+1}`
/// is defined in, and tail-called from, the exit branch of `L_k` (`R10-U5` / `R10-E2`).
fn build_chained_exit_loops_res(n: usize, with_state: bool) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::unknown();

    let mut b = ModuleBuilder::new();
    if with_state {
        add_state_helper(&mut b, &mut interner)?;
    }
    let (fid, r0, ps) = b.begin_function(
        interner.intern("chained_exit_loops"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let mut host = r0;
    let mut cur_arg = ps[1];
    let mut stages = Vec::with_capacity(n);
    for _ in 0..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
        )?;
        let (b_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(b_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
        let (_, inc) = b.emit_prim(b_rec, PrimOp::Add, &[lp[1], c1], int_f.clone(), syn)?;
        let (_, rc) = b.emit_apply(
            b_rec,
            ApplyTarget::Indirect,
            &[lp[0], lp[0], inc],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(b_rec, &rc)?;
        let (b_exit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        stages.push((host, cur_arg, lr, b_rec, b_exit));
        host = b_exit;
        cur_arg = lp[1];
    }
    b.set_region_results(host, &[cur_arg])?;

    for &(host_r, arg_v, lr, b_rec, b_exit) in stages.iter().rev() {
        let (_, g) = b.emit_gamma(
            lr,
            ps[0],
            &[],
            &[b_rec, b_exit],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(lr, &g)?;
        let (_, lv) = b.emit_lambda(host_r, lr, 2, 1, &[], unk_f.clone(), syn)?;
        let (_, entry) = b.emit_apply(
            host_r,
            ApplyTarget::Indirect,
            &[lv, lv, arg_v],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(host_r, &entry)?;
    }
    Ok(b.finish())
}

fn build_diamond_join_with_state_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    add_state_helper(&mut b, &mut interner)?;
    let (fid, r0, ps) = b.begin_function(
        interner.intern("diamond_state_chain"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);
    let (base_r, bp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(base_r, &[bp[0]])?;
    let (_, mut next_v) = b.emit_lambda(r0, base_r, 1, 1, &[], fn_f.clone(), syn)?;
    for _ in 1..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(fn_f.clone()),
            ],
        )?;
        let mut brs = Vec::with_capacity(2);
        for k in 1..=2i64 {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, ck) = b.emit_const(br, ConstVal::Int(Int::from(k)), int_f.clone(), syn)?;
            let (_, ak) = b.emit_prim(br, PrimOp::Add, &[lp[0], ck], int_f.clone(), syn)?;
            let (_, rk) = b.emit_apply(
                br,
                ApplyTarget::Indirect,
                &[lp[2], ak],
                std::slice::from_ref(&int_f),
                syn,
            )?;
            b.set_region_results(br, &rk)?;
            brs.push(br);
        }
        let (_, g) = b.emit_gamma(lr, lp[1], &[], &brs, std::slice::from_ref(&int_f), syn)?;
        b.set_region_results(lr, &g)?;
        let (_, lv) = b.emit_lambda(r0, lr, 1, 1, &[ps[0], next_v], fn_f.clone(), syn)?;
        next_v = lv;
    }
    let (_, call) = b.emit_apply(r0, ApplyTarget::Indirect, &[next_v, ps[1]], &[int_f], syn)?;
    b.set_region_results(r0, &call)?;
    Ok(b.finish())
}

fn unwrap_mod(res: Result<ZirModule, ZirError>) -> ZirModule {
    assert!(res.is_ok());
    res.unwrap_or_else(|_| ZirModule::new())
}

fn run_and_check(module: &ZirModule, expect_theta: usize) {
    let res = contify_module(module);
    assert!(res.is_ok());
    if let Ok((after, stats)) = res {
        assert_eq!(stats.lambdas_kept, 0);
        assert_eq!(stats.theta_loops_created, expect_theta);
        assert_eq!(
            after
                .nodes
                .iter_enumerated()
                .filter(|(_, n)| matches!(n.kind, NodeKind::Lambda { .. }))
                .count(),
            0
        );
        assert!(validate_module(&after).is_ok());
        let rc = plan_module_rc(&after);
        assert!(rc.is_ok());
        if let Ok(plan) = rc {
            assert!(verify_rc_balance(&after, &plan).is_ok());
            black_box(plan.op_counts());
        }
        black_box(after.nodes.len());
    }
}

#[test]
fn zir_contify_scaling_suite() -> TestRes {
    let rep_chain = check_scaling(
        "zir_contify_deep_tail_chain",
        150,
        3,
        |n| unwrap_mod(build_deep_tail_chain_res(n)),
        |m| run_and_check(m, 0),
    )?;
    assert_preferred(&rep_chain);

    let rep_arms = check_scaling(
        "zir_contify_n_arm_gamma_join",
        100,
        3,
        |n| unwrap_mod(build_n_arm_gamma_join_res(n)),
        |m| run_and_check(m, 0),
    )?;
    assert_preferred(&rep_arms);

    let rep_diamond = check_scaling(
        "zir_contify_diamond_join_chain",
        100,
        3,
        |n| unwrap_mod(build_diamond_join_chain_res(n)),
        |m| run_and_check(m, 0),
    )?;
    assert_preferred(&rep_diamond);

    let rep_scc = check_scaling(
        "zir_contify_mutual_scc_ring",
        60,
        3,
        |n| unwrap_mod(build_mutual_scc_ring_res(n)),
        |m| run_and_check(m, 1),
    )?;
    assert_preferred(&rep_scc);

    let rep_chained = check_scaling(
        "zir_contify_chained_exit_loops",
        60,
        3,
        |n| (n, unwrap_mod(build_chained_exit_loops_res(n, false))),
        |(n, m)| run_and_check(m, *n),
    )?;
    assert_preferred(&rep_chained);

    let rep_chained_state = check_scaling(
        "zir_contify_chained_exit_loops_with_state",
        60,
        3,
        |n| (n, unwrap_mod(build_chained_exit_loops_res(n, true))),
        |(n, m)| run_and_check(m, *n),
    )?;
    assert_preferred(&rep_chained_state);

    let rep_diamond_state = check_scaling(
        "zir_contify_diamond_join_with_state",
        100,
        3,
        |n| unwrap_mod(build_diamond_join_with_state_res(n)),
        |m| run_and_check(m, 0),
    )?;
    assert_preferred(&rep_diamond_state);

    let neg = check_scaling(
        "zir_contify_quad_neg_ctrl",
        60,
        3,
        |n| (n, unwrap_mod(build_deep_tail_chain_res(n))),
        |(n, m)| {
            for _ in 0..(*n / 15) {
                run_and_check(m, 0);
            }
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must exceed PMU hard cap, got {neg:?}"
    );
    Ok(())
}
