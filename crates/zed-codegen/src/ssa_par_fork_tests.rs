//! Targeted unit & negative-control tests for `ssa_par_fork`,
//! `ssa_lower_par_bool*`, and `ssa_par_fold` covering `@cryptosafe` isolation,
//! static absorbing-prefix & single-lane `ParBool` inline fast paths,
//! register-only `ParFold` array folding, sub-quantum `RangeMake` serial
//! routing, 4-worker parity, and fail-closed divergence checks.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::SymId;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::par_fold_flags::{self, ParFoldFlags};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ForkMode, FuncId, JoinMode, ModuleBuilder, ParBoolOp,
    ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, WorkQuantum, ZirModule, ZirType,
    plan_module_rc,
};

use super::{
    ExpectedWorkerParity, audit_module_par_forks, build_diamond_dag_plan,
    check_cryptosafe_par_fork, eval_dag_serial_ref, run_worker_parity_round,
    verify_par_fork_worker_parity,
};
use crate::ssa_vec_backends::BackendKernelBundle;
use crate::strategy::TargetKind;
use crate::{
    AotConfig, AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif,
    emit_module_object_with_backends,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_spec_select_mod(
    fork_mode: ForkMode,
    mask: u32,
    cs: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, body, _) = b.begin_function(SymId(1), &[], true, sp)?;
    b.set_entry(fid);
    let (r_cond, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, vc) = b.emit_const(
        r_cond,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(r_cond, &[vc])?;
    let (r_a, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, va) = b.emit_const(
        r_a,
        ConstVal::Int(Int::from(10)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(r_a, &[va])?;
    let (r_b, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, vb) = b.emit_const(
        r_b,
        ConstVal::Int(Int::from(20)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(r_b, &[vb])?;
    let q = WorkQuantum::constant(200, 200, 0);
    let (_nid, outs) = b.emit_par_fork(
        body,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode,
            spec_arm_mask: mask,
            guard: None,
            forwarded_inputs: &[],
            branches: &[r_cond, r_a, r_b],
            branch_quanta: vec![q; 3],
            out_facts: &[EdgeFact::typed(ZirType::Int)],
            spec_mem_headroom_pct: 25,
            cryptosafe: cs,
        },
        sp,
    )?;
    b.set_region_results(body, &[outs[0]])?;
    let mut m = b.finish();
    if cs {
        m.cryptosafe_funcs.push(fid);
    }
    Ok(m)
}

#[test]
fn ssa_par_fork_cryptosafe_inline_mask_always_downgrade_and_missing_plan() -> TestRes {
    assert!(
        check_cryptosafe_par_fork(
            zed_zir::NodeId(0),
            JoinMode::SpeculativeSelect,
            ForkMode::Inline,
            1,
            true,
        )
        .is_err()
    );
    assert!(
        check_cryptosafe_par_fork(
            zed_zir::NodeId(0),
            JoinMode::SpeculativeSelect,
            ForkMode::Inline,
            0,
            true,
        )
        .is_ok()
    );
    let mut m_cs_ok = build_spec_select_mod(ForkMode::Inline, 0, false)?;
    let rc_cs_ok = plan_module_rc(&m_cs_ok)?;
    let _jit_inline = JitModule::compile(&m_cs_ok, &rc_cs_ok, JitConfig::default())?;

    m_cs_ok.cryptosafe_funcs.push(FuncId(0));
    m_cs_ok.cryptosafe_funcs.push(FuncId(0));
    m_cs_ok.cryptosafe_funcs.push(FuncId(999));
    if let Some(fdef) = m_cs_ok.funcs.get(FuncId(0))
        && let Some(reg) = m_cs_ok.regions.get_mut(fdef.body)
    {
        reg.nodes.push(zed_zir::NodeId(999));
    }
    let sum = audit_module_par_forks(&m_cs_ok, TargetKind::X86_64Avx2, false)?;
    assert_eq!(sum.total_par_forks, 1);

    let m_always = build_spec_select_mod(ForkMode::Always, 0b10, false)?;
    let rc_a = plan_module_rc(&m_always)?;
    let b_nospec = BackendKernelBundle {
        no_speculate: true,
        ..BackendKernelBundle::default()
    };
    let _jit_dn =
        JitModule::compile_with_backends(&m_always, &rc_a, JitConfig::default(), &b_nospec)?;
    let aot_no_dwarf = AotConfig {
        emit_dwarf: false,
        ..AotConfig::default()
    };
    let (_obj_dn, _) =
        emit_module_object_with_backends(&m_always, &rc_a, None, None, &aot_no_dwarf, &b_nospec)?;
    Ok(())
}

#[test]
fn ssa_par_fork_worker_parity_four_workers_and_divergence_negative_controls() -> TestRes {
    let rep = verify_par_fork_worker_parity(&[1, 4], 4, 2)?;
    assert_eq!(rep.worker_counts, vec![1, 4]);

    let dag_plan = build_diamond_dag_plan(4)?;
    let expected_dag = eval_dag_serial_ref(&dag_plan)?;
    let base = ExpectedWorkerParity {
        all: rep.par_all_values.as_slice(),
        and_res: rep.cancel_on_false,
        or_res: rep.cancel_on_true,
        spec: rep.spec_selected_value,
        dag: expected_dag,
    };

    let mut bad_all_vec = rep.par_all_values.clone();
    bad_all_vec[0] += 1;
    let bad_all = ExpectedWorkerParity {
        all: bad_all_vec.as_slice(),
        ..base
    };
    assert!(run_worker_parity_round(1, 4, 2, bad_all, &dag_plan).is_err());

    let bad_cancel = ExpectedWorkerParity {
        and_res: !base.and_res,
        ..base
    };
    assert!(run_worker_parity_round(1, 4, 2, bad_cancel, &dag_plan).is_err());

    let bad_dag = ExpectedWorkerParity {
        dag: base.dag + 1,
        ..base
    };
    assert!(run_worker_parity_round(1, 4, 2, bad_dag, &dag_plan).is_err());
    Ok(())
}

#[test]
fn par_bool_static_absorbing_single_lane_and_cryptosafe_inline_zero_thunks() -> TestRes {
    let sp = Span::synthetic();
    let bf = EdgeFact::typed(ZirType::Bool);
    let inf = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();

    // Helper callee so branch 1 is an Apply (BoxedWord output, not UnboxedBool).
    let (callee_id, cb, cp) =
        b.begin_function(SymId(10), &[ParamSpec::new(inf.clone())], true, sp)?;
    let (_, z0) = b.emit_const(cb, ConstVal::Int(Int::from(0)), inf.clone(), sp)?;
    let (_, gt0) = b.emit_prim(cb, PrimOp::Gt, &[cp[0], z0], bf.clone(), sp)?;
    b.set_region_results(cb, &[gt0])?;

    // 1. `false &&& callee(x)` -> static absorbing prefix folds to `false` with zero thunks.
    let (_, r1, p1) = b.begin_function(SymId(11), &[ParamSpec::new(inf.clone())], true, sp)?;
    let (b1a, _) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(inf.clone())])?;
    let (_, f_val) = b.emit_const(b1a, ConstVal::Bool(false), bf.clone(), sp)?;
    b.set_region_results(b1a, &[f_val])?;
    let (b1b, bp1b) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(inf.clone())])?;
    let (_, call1) = b.emit_apply(
        b1b,
        ApplyTarget::Direct(callee_id),
        &[bp1b[0]],
        std::slice::from_ref(&bf),
        sp,
    )?;
    b.set_region_results(b1b, &[call1[0]])?;
    let (_, out1) = b.emit_par_bool(
        r1,
        ParBoolOp::And,
        false,
        &[p1[0]],
        &[b1a, b1b],
        unk.clone(),
        sp,
    )?;
    b.set_region_results(r1, &[out1])?;

    // 2. `true &&& callee(x)` -> single non-identity lane lowers inline without thunks.
    let (_, r2, p2) = b.begin_function(SymId(12), &[ParamSpec::new(inf.clone())], true, sp)?;
    let (b2a, _) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(inf.clone())])?;
    let (_, t_val) = b.emit_const(b2a, ConstVal::Bool(true), bf.clone(), sp)?;
    b.set_region_results(b2a, &[t_val])?;
    let (b2b, bp2b) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(inf.clone())])?;
    let (_, call2) = b.emit_apply(
        b2b,
        ApplyTarget::Direct(callee_id),
        &[bp2b[0]],
        std::slice::from_ref(&bf),
        sp,
    )?;
    b.set_region_results(b2b, &[call2[0]])?;
    let (_, out2) = b.emit_par_bool(
        r2,
        ParBoolOp::And,
        false,
        &[p2[0]],
        &[b2a, b2b],
        unk.clone(),
        sp,
    )?;
    b.set_region_results(r2, &[out2])?;

    // 3. `true &&& true` -> all-identity constants fold directly to `true`.
    let (_, r3, _) = b.begin_function(SymId(13), &[], true, sp)?;
    let (b3a, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t3a) = b.emit_const(b3a, ConstVal::Bool(true), bf.clone(), sp)?;
    b.set_region_results(b3a, &[t3a])?;
    let (b3b, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, t3b) = b.emit_const(b3b, ConstVal::Bool(true), bf.clone(), sp)?;
    b.set_region_results(b3b, &[t3b])?;
    let (_, out3) =
        b.emit_par_bool(r3, ParBoolOp::And, false, &[], &[b3a, b3b], unk.clone(), sp)?;
    b.set_region_results(r3, &[out3])?;

    // 4. `@cryptosafe` function with `full_scan: false` forced inline branch-free.
    let (cs_fid, r4, p4) = b.begin_function(SymId(14), &[ParamSpec::new(inf.clone())], true, sp)?;
    let (b4a, bp4a) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(inf.clone())])?;
    let (_, c4a) = b.emit_apply(
        b4a,
        ApplyTarget::Direct(callee_id),
        &[bp4a[0]],
        std::slice::from_ref(&bf),
        sp,
    )?;
    b.set_region_results(b4a, &[c4a[0]])?;
    let (b4b, bp4b) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(inf.clone())])?;
    let (_, c4b) = b.emit_apply(
        b4b,
        ApplyTarget::Direct(callee_id),
        &[bp4b[0]],
        std::slice::from_ref(&bf),
        sp,
    )?;
    b.set_region_results(b4b, &[c4b[0]])?;
    let (_, out4) = b.emit_par_bool(r4, ParBoolOp::Or, false, &[p4[0]], &[b4a, b4b], unk, sp)?;
    b.set_region_results(r4, &[out4])?;

    let mut m = b.finish();
    m.cryptosafe_funcs.push(cs_fid);
    let rc = plan_module_rc(&m)?;
    let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    assert!(
        !clif.contains("zed_par_bool_"),
        "sub-tau_fork / @cryptosafe ParBool must emit zero thunks:\n{clif}"
    );
    let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    let mut ctx = RtContext::new(64);
    {
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(SymId(11), &mut ctx, &[&OwnedWord::int(5)])?
                .as_raw_word(),
            Word::bool(false)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(SymId(12), &mut ctx, &[&OwnedWord::int(5)])?
                .as_raw_word(),
            Word::bool(true)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(SymId(12), &mut ctx, &[&OwnedWord::int(-1)])?
                .as_raw_word(),
            Word::bool(false)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(SymId(13), &mut ctx, &[])?
                .as_raw_word(),
            Word::bool(true)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(SymId(14), &mut ctx, &[&OwnedWord::int(3)])?
                .as_raw_word(),
            Word::bool(true)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn par_fold_inline_register_and_sub_quantum_range_serial_paths() -> TestRes {
    let sp = Span::synthetic();
    let inf = EdgeFact::typed(ZirType::Int);
    let bf = EdgeFact::typed(ZirType::Bool);
    let arr_i = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let arr_b = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();

    // 1. Inline register Bool AND/OR over ArrayMake.
    let (_, r_b, p_b) = b.begin_function(
        SymId(20),
        &[ParamSpec::new(bf.clone()), ParamSpec::new(bf.clone())],
        true,
        sp,
    )?;
    let (_, ba) = b.emit_prim(r_b, PrimOp::ArrayMake, &[p_b[0], p_b[1]], arr_b, sp)?;
    let f_and = ParFoldFlags {
        op: par_fold_flags::op::AND,
        policy: par_fold_flags::policy::CANONICAL_TREE,
        carrier: par_fold_flags::carrier::BOOL,
        empty_returns_atom: false,
    };
    let (_, fa_v) = b.emit_const(
        r_b,
        ConstVal::Int(Int::from(f_and.encode())),
        inf.clone(),
        sp,
    )?;
    let (_, out_b) = b.emit_prim(r_b, PrimOp::ParFold, &[ba, fa_v], bf.clone(), sp)?;
    b.set_region_results(r_b, &[out_b])?;

    // 2. Inline register Int BIT_AND / BIT_OR / BIT_XOR / MIN / MAX over ArrayMake.
    let ops = [
        (SymId(21), par_fold_flags::op::BIT_AND),
        (SymId(22), par_fold_flags::op::BIT_OR),
        (SymId(23), par_fold_flags::op::BIT_XOR),
        (SymId(24), par_fold_flags::op::MIN),
        (SymId(25), par_fold_flags::op::MAX),
    ];
    for (sym, op_code) in ops {
        let (_, r, p) = b.begin_function(
            sym,
            &[ParamSpec::new(inf.clone()), ParamSpec::new(inf.clone())],
            true,
            sp,
        )?;
        let (_, ia) = b.emit_prim(r, PrimOp::ArrayMake, &[p[0], p[1]], arr_i.clone(), sp)?;
        let flg = ParFoldFlags {
            op: op_code,
            policy: par_fold_flags::policy::CANONICAL_TREE,
            carrier: par_fold_flags::carrier::INT,
            empty_returns_atom: false,
        };
        let (_, fv) = b.emit_const(r, ConstVal::Int(Int::from(flg.encode())), inf.clone(), sp)?;
        let (_, res) = b.emit_prim(r, PrimOp::ParFold, &[ia, fv], inf.clone(), sp)?;
        b.set_region_results(r, &[res])?;
    }

    // 3. Sub-quantum RangeMake(0..=10) ADD routes to `zed_rt_fold_seq_serial`.
    let (_, r_rng, _) = b.begin_function(SymId(26), &[], true, sp)?;
    let (_, lo) = b.emit_const(r_rng, ConstVal::Int(Int::from(1)), inf.clone(), sp)?;
    let (_, hi) = b.emit_const(r_rng, ConstVal::Int(Int::from(10)), inf.clone(), sp)?;
    let (_, rng) = b.emit_prim(
        r_rng,
        PrimOp::RangeMake { inclusive: true },
        &[lo, hi],
        rng_f,
        sp,
    )?;
    let f_add = ParFoldFlags {
        op: par_fold_flags::op::ADD,
        policy: par_fold_flags::policy::CANONICAL_TREE,
        carrier: par_fold_flags::carrier::INT,
        empty_returns_atom: false,
    };
    let (_, fadd_v) = b.emit_const(
        r_rng,
        ConstVal::Int(Int::from(f_add.encode())),
        inf.clone(),
        sp,
    )?;
    let (_, rsum) = b.emit_prim(r_rng, PrimOp::ParFold, &[rng, fadd_v], inf, sp)?;
    b.set_region_results(r_rng, &[rsum])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    let mut ctx = RtContext::new(64);
    {
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(
                SymId(20),
                &mut ctx,
                &[&OwnedWord::bool(true), &OwnedWord::bool(false)]
            )?
            .as_raw_word(),
            Word::bool(false)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(
                SymId(21),
                &mut ctx,
                &[&OwnedWord::int(6), &OwnedWord::int(3)]
            )?
            .as_raw_word(),
            Word::int(2)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(
                SymId(22),
                &mut ctx,
                &[&OwnedWord::int(6), &OwnedWord::int(3)]
            )?
            .as_raw_word(),
            Word::int(7)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(
                SymId(23),
                &mut ctx,
                &[&OwnedWord::int(6), &OwnedWord::int(3)]
            )?
            .as_raw_word(),
            Word::int(5)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(
                SymId(24),
                &mut ctx,
                &[&OwnedWord::int(6), &OwnedWord::int(3)]
            )?
            .as_raw_word(),
            Word::int(3)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(
                SymId(25),
                &mut ctx,
                &[&OwnedWord::int(6), &OwnedWord::int(3)]
            )?
            .as_raw_word(),
            Word::int(6)
        );
        // SAFETY: JIT functions and scalar Word arguments are valid in this test context.
        assert_eq!(
            jit.call_by_name_owned(SymId(26), &mut ctx, &[])?
                .as_raw_word(),
            Word::int(55)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
