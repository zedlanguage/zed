//! Adversarial Wave 6 — 4-Way SMT Differential Fuzzer & Core-0 Hardware-PMU Suite
//! targeting newly landed compiler passes `#73`–`#87`:
//! 1. Symbolic Loop BCE (`#73`, `90b7d4a71`) — 24 programs
//! 2. Scalar `ParFork::All` / `DagSchedule` Elision (`#78`, `679ff077a`) — 20 programs
//! 3. Iterative Tarjan SCC Stack-Guard & Return-ABI Unboxing (`#79`, `370bb2f20`) — 20 programs
//! 4. Hardware `vsqrtsd`/`fsqrt` & Prelude `floor`/`ceil`/`trunc` (`#81`, `d1369b205`) — 24 programs
//! 5. UMP-3A Loop-Carried Record SROA (`#82`, `286bda3da`) — 20 programs
//! 6. Algebraic-Union Record-Tree Reuse Pool (`#83`, `1d0276ad4`) — 20 programs
//! 7. Dual-Layer `OWN`/`DEMAND` CSR CoW Perceus `rc_borrow` (`#84`, `97f3511db`) — 20 programs
//! 8. `SpecFanoutGate` Multi-Dispatch (`#86`, `c53f6fdb3`) & ML Pushdown (`#87`, `d9d053815`) — 20 programs
//!
//! Total: 168 deterministic seeded programs verified 4-way
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! plus Core-0 hardware-PMU `1x -> 8x` scaling and fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "audit_wave6_recent_opts_smt_fuzz/gen_bce_parfork.rs"]
mod gen_bce_parfork;
#[path = "audit_wave6_recent_opts_smt_fuzz/gen_fanout_ml_pmu.rs"]
mod gen_fanout_ml_pmu;
#[path = "audit_wave6_recent_opts_smt_fuzz/gen_sroa_tree_borrow.rs"]
mod gen_sroa_tree_borrow;
#[path = "audit_wave6_recent_opts_smt_fuzz/gen_tarjan_math.rs"]
mod gen_tarjan_math;
#[path = "audit_wave6_recent_opts_smt_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use prng::{FamilySummary, TestRes};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn report_family(label: &str, s: &FamilySummary, expected: usize) {
    assert_eq!(s.passed, expected, "{label}: unexpected program count");
    eprintln!(
        "[wave6_fuzz] {label}: {}/{} 4-way PASS (stripped ELF {}..{} B)",
        s.passed, expected, s.min_elf_bytes, s.max_elf_bytes
    );
}

#[test]
fn wave6_family1_symbolic_loop_bce_24_programs() -> TestRes {
    let s = gen_bce_parfork::run_family_1_bce()?;
    report_family("F1_symbolic_loop_bce", &s, 24);
    Ok(())
}

#[test]
fn wave6_family2_parfork_dag_elision_20_programs() -> TestRes {
    let s = gen_bce_parfork::run_family_2_parfork()?;
    report_family("F2_parfork_dag_elision", &s, 20);
    Ok(())
}

#[test]
fn wave6_family3_tarjan_scc_unbox_20_programs() -> TestRes {
    let s = gen_tarjan_math::run_family_3_tarjan_scc()?;
    report_family("F3_tarjan_scc_unbox", &s, 20);
    Ok(())
}

#[test]
fn wave6_family4_hw_sqrt_floor_ceil_trunc_24_programs() -> TestRes {
    let s = gen_tarjan_math::run_family_4_math_hw()?;
    report_family("F4_hw_sqrt_floor_ceil_trunc", &s, 24);
    Ok(())
}

#[test]
fn wave6_family5_ump3a_loop_record_sroa_20_programs() -> TestRes {
    let s = gen_sroa_tree_borrow::run_family_5_sroa()?;
    report_family("F5_ump3a_record_sroa", &s, 20);
    Ok(())
}

#[test]
fn wave6_family6_tree_reuse_pool_20_programs() -> TestRes {
    let s = gen_sroa_tree_borrow::run_family_6_tree_reuse()?;
    report_family("F6_tree_reuse_pool", &s, 20);
    Ok(())
}

#[test]
fn wave6_family7_rc_borrow_cow_20_programs() -> TestRes {
    let s = gen_sroa_tree_borrow::run_family_7_rc_borrow()?;
    report_family("F7_rc_borrow_cow", &s, 20);
    Ok(())
}

#[test]
fn wave6_family8_spec_fanout_and_ml_pushdown_20_programs() -> TestRes {
    let s = gen_fanout_ml_pmu::run_family_8_fanout_ml()?;
    report_family("F8_spec_fanout_ml_pushdown", &s, 20);
    Ok(())
}

#[test]
fn wave6_core0_pmu_scaling_and_negative_controls() -> TestRes {
    gen_fanout_ml_pmu::run_wave6_pmu_and_negative_controls()
}
