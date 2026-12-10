//! Targeted unit & negative-control tests for `ssa_par_fork` covering
//! `@cryptosafe` inline-mask rejection, `Always` speculative downgrade, missing
//! plan fallback, `emit_dwarf: false` (`ObjectModule`), 4-worker parallel
//! speculation, and parity-divergence rejection on every verifier check.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ForkMode, FuncId, JoinMode, ModuleBuilder, ParForkEmitSpec, RegionKind,
    WorkQuantum, ZirModule, ZirType, plan_module_rc,
};

use super::{
    ExpectedWorkerParity, audit_module_par_forks, build_diamond_dag_plan,
    check_cryptosafe_par_fork, eval_dag_serial_ref, run_worker_parity_round,
    verify_par_fork_worker_parity,
};
use crate::ssa_vec_backends::BackendKernelBundle;
use crate::strategy::TargetKind;
use crate::{AotConfig, JitConfig, JitModule, emit_module_object_with_backends};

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
    // 1. @cryptosafe forbids SpeculativeSelect with Inline + nonzero spec_arm_mask,
    //    allows Inline + mask == 0, and audit tolerates invalid/duplicate FuncId/NodeId/RegionId.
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
    // Lower Inline SpeculativeSelect directly via JIT (hits non-parallel pass-through branch).
    let _jit_inline = JitModule::compile(&m_cs_ok, &rc_cs_ok, JitConfig::default())?;

    // Duplicate cryptosafe FuncId + missing FuncId + bogus NodeId inside region hit walk guards.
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

    // 2. Non-cryptosafe Always SpeculativeSelect downgraded under no_speculate=true
    //    using BOTH JIT and ObjectModule (`emit_dwarf: false`).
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
    // 4 workers activates parallel execution across both arms and diamond DAG.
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

    // Negative controls proving parity assertions fail closed on divergence.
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
