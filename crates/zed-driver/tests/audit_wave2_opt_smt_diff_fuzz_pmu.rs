//! Wave 2 Adversarial 4-Way Differential SMT Fuzzer & Core-0 Hardware-PMU Suite.
//!
//! Stress-tests 132 deterministic seeded programs across the 6 newest compiler
//! and runtime waves (`#57` FlatSlab borrowed retain, `#58` strict-IEEE SLP
//! SIMD, `#63` 4x inner-`Theta` unrolling & guarded load auto-vectorization,
//! `#64` register-packed `<= 14 B` `SmallBytes` `struct ... grammar` &
//! per-caller loop-hotness leaf inlining, `#65` AD loop-interior scalar
//! `grad`/`vjp`/`jvp` inlining & bit-exact CSE, `#69`/`#70` `zed-rt` R1/R2A).

#![forbid(unsafe_code)]

use zed_benchkit::CountingAllocator;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[path = "audit_wave2_opt_smt_diff_fuzz/gen_ad_cse_cryptosafe.rs"]
mod gen_ad_cse_cryptosafe;
#[path = "audit_wave2_opt_smt_diff_fuzz/gen_flatslab_rt_soundness.rs"]
mod gen_flatslab_rt_soundness;
#[path = "audit_wave2_opt_smt_diff_fuzz/gen_guarded_load_bounds.rs"]
mod gen_guarded_load_bounds;
#[path = "audit_wave2_opt_smt_diff_fuzz/gen_mega_and_pmu.rs"]
mod gen_mega_and_pmu;
#[path = "audit_wave2_opt_smt_diff_fuzz/gen_slp_unroll_ieee.rs"]
mod gen_slp_unroll_ieee;
#[path = "audit_wave2_opt_smt_diff_fuzz/gen_smallbytes_grammar.rs"]
mod gen_smallbytes_grammar;
#[path = "audit_wave2_opt_smt_diff_fuzz/harness.rs"]
mod harness;

use harness::{SeededRng, TestRes};

#[test]
fn family_a_strict_ieee_slp_and_unroll4_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(0x57A2_0001_51B5_1EEEu64);
    let summary = gen_slp_unroll_ieee::run_family_a(&mut rng)?;
    assert_eq!(summary.passed, 24);
    eprintln!(
        "[Family A Strict-IEEE SLP + Unroll4] {}/24 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_b_smallbytes_grammar_and_hot_leaf_inline_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(0x57A2_0002_14B0_6AA0u64);
    let summary = gen_smallbytes_grammar::run_family_b(&mut rng)?;
    assert_eq!(summary.passed, 24);
    eprintln!(
        "[Family B SmallBytes <=14B Grammar + Hot Leaf Inline] {}/24 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_c_ad_loop_grad_vjp_cse_cryptosafe_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(0x57A2_0003_AD65_C5E0u64);
    let summary = gen_ad_cse_cryptosafe::run_family_c(&mut rng)?;
    assert_eq!(summary.passed, 24);
    eprintln!(
        "[Family C AD Loop Grad/Vjp/Jvp + CSE + @cryptosafe] {}/24 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_d_flatslab_borrowed_retain_and_rt_soundness_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(0x57A2_0004_F1A7_51ABu64);
    let summary = gen_flatslab_rt_soundness::run_family_d(&mut rng)?;
    assert_eq!(summary.passed, 24);
    eprintln!(
        "[Family D FlatSlab Borrowed Retain + RT R1/R2A] {}/24 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_e_guarded_load_vec_and_bytes_str_bounds_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(0x57A2_0005_B00D_5EEDu64);
    let summary = gen_guarded_load_bounds::run_family_e(&mut rng)?;
    assert_eq!(summary.passed, 24);
    eprintln!(
        "[Family E Guarded Load Vec + BytesGet/StrByteAt Bounds] {}/24 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_f_mega_wave2_combined_6pass_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(0x57A2_0006_6E6A_F00Du64);
    let summary = gen_mega_and_pmu::run_family_f(&mut rng)?;
    assert_eq!(summary.passed, 12);
    eprintln!(
        "[Family F Mega Wave2 Combined 6-Pass] {}/12 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn core0_hw_pmu_wave2_scaling_and_negative_controls() -> TestRes {
    gen_mega_and_pmu::run_core0_hw_pmu_suite()
}

#[test]
fn confirmed_bug_w2_01_unroll4_tail_rc_leak_reproducer() -> TestRes {
    gen_flatslab_rt_soundness::run_bug_w2_01_reproducer()
}
