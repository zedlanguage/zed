//! Adversarial 6-Pass Interaction Torture & 4-Way Differential SMT Fuzz Suite
//! (`>= 120` deterministic seeded programs: 132 total across 6 families) + Core-0
//! Hardware-PMU `1x -> 8x` scaling and fail-closed negative controls.
//!
//! Exercises simultaneous interactions across:
//! 1. Direct-to-CLIF `ZUG1` struct grammars (`d22cdb761`)
//! 2. Wave P1 nested `Gamma` tree tuple scalarization & arity-64 joins (`71fd0bff5`)
//! 3. Lemire 2-instruction `fastmod` + `bv_peephole` + small-int fast paths (`2bbf3ec6b`)
//! 4. `DropResidual` flattened-to-direct bitmask RC-leak fix + UMP-6 firewall (`ce54cf96f`)
//! 5. AD tuple scalarization & strict-IEEE identities (`492f32a92`)
//! 6. Wave P2 guarded `FusedElse`, loop-hot helpers, flat chains & `BytesBuf` (`713f51c09`)

#![forbid(unsafe_code)]

mod audit_pre_v001_smt_diff_fuzz {
    pub mod gen_ad_cryptosafe;
    pub mod gen_bytes_zug1;
    pub mod gen_combined_6pass;
    pub mod gen_drop_residual;
    pub mod gen_fused_else_chains;
    pub mod gen_gamma_fastmod;
    pub mod prng;
}

use audit_pre_v001_smt_diff_fuzz::gen_ad_cryptosafe::run_family_e;
use audit_pre_v001_smt_diff_fuzz::gen_bytes_zug1::run_family_c;
use audit_pre_v001_smt_diff_fuzz::gen_combined_6pass::{
    run_family_f, run_pmu_scaling_and_negative_controls,
};
use audit_pre_v001_smt_diff_fuzz::gen_drop_residual::run_family_d;
use audit_pre_v001_smt_diff_fuzz::gen_fused_else_chains::run_family_b;
use audit_pre_v001_smt_diff_fuzz::gen_gamma_fastmod::run_family_a;
use audit_pre_v001_smt_diff_fuzz::prng::TestRes;
use zed_benchkit::CountingAllocator;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn fuzz_family_a_nested_gamma_fastmod_bv_peephole_24_4way() -> TestRes {
    let s = run_family_a()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[6pass_fuzz] Family A (Gamma+fastmod+bv_peephole): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn fuzz_family_b_fused_else_flat_chains_cow_dup_24_4way() -> TestRes {
    let s = run_family_b()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[6pass_fuzz] Family B (FusedElse+FlatChains+CoW): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn fuzz_family_c_bytes_buf_slice_small_zug1_24_4way() -> TestRes {
    let s = run_family_c()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[6pass_fuzz] Family C (BytesBuf+ZUG1): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn fuzz_family_d_drop_residual_dismantle_unions_24_4way() -> TestRes {
    let s = run_family_d()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[6pass_fuzz] Family D (DropResidual+DismantleTake): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn fuzz_family_e_ad_strict_ieee_and_cryptosafe_24_4way() -> TestRes {
    let s = run_family_e()?;
    assert_eq!(s.passed, 24);
    eprintln!(
        "[6pass_fuzz] Family E (AD IEEE + @cryptosafe): {}/24 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn fuzz_family_f_combined_6pass_mega_interactions_12_4way() -> TestRes {
    let s = run_family_f()?;
    assert_eq!(s.passed, 12);
    eprintln!(
        "[6pass_fuzz] Family F (Combined 6-Pass Mega): {}/12 4-way PASS, ELF {}..{} B",
        s.passed, s.min_elf_bytes, s.max_elf_bytes
    );
    Ok(())
}

#[test]
fn pmu_6pass_linear_o1_scaling_and_fail_closed_negative_controls() -> TestRes {
    run_pmu_scaling_and_negative_controls()
}
