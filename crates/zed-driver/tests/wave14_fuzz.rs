//! Wave 14 Adversarial 160-Program 4-Way SMT Differential Fuzzer
//! (`ssa_prim_int_fast`, `cse_record_len`, `bv_peephole` + `int_interval_prop`,
//! `theta_licm` on 0-trip/guarded loops, `loop_record_sroa` + `interproc_sroa`,
//! multi-stage `codec_fuse`, `slp_vec` IEEE-754 edge cases, `closure_defunc` +
//! `contify_scc`) + Core-0 Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler
//! symbols, `0` debug bytes, `0` RPATHs, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave14_fuzz/gen_bv_licm.rs"]
mod gen_bv_licm;
#[path = "wave14_fuzz/gen_int_cse.rs"]
mod gen_int_cse;
#[path = "wave14_fuzz/gen_slp_contify.rs"]
mod gen_slp_contify;
#[path = "wave14_fuzz/gen_sroa_codec.rs"]
mod gen_sroa_codec;
#[path = "wave14_fuzz/harness.rs"]
mod harness;
#[path = "wave14_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave14_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_1401;

#[test]
fn wave14_fam1_i64_overflow_shift_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_int_cse::generate_i64_overflow_shift_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("fam1_i64_overflow_shift", &progs)?;
    Ok(())
}

#[test]
fn wave14_fam2_cse_record_len_mutation_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_int_cse::generate_cse_record_len_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("fam2_cse_record_len_mutation", &progs)?;
    Ok(())
}

#[test]
fn wave14_fam3_bv_peephole_interval_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_bv_licm::generate_bv_peephole_interval_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("fam3_bv_peephole_interval", &progs)?;
    Ok(())
}

#[test]
fn wave14_fam4_theta_licm_zero_trip_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_bv_licm::generate_theta_licm_zero_trip_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("fam4_theta_licm_zero_trip", &progs)?;
    Ok(())
}

#[test]
fn wave14_fam5_nested_loop_sroa_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_sroa_codec::generate_nested_loop_sroa_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("fam5_nested_loop_sroa", &progs)?;
    Ok(())
}

#[test]
fn wave14_fam6_codec_fuse_truncated_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_sroa_codec::generate_codec_fuse_truncated_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("fam6_codec_fuse_truncated", &progs)?;
    Ok(())
}

#[test]
fn wave14_fam7_slp_vec_ieee754_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    let progs = gen_slp_contify::generate_slp_vec_ieee754_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("fam7_slp_vec_ieee754", &progs)?;
    Ok(())
}

#[test]
fn wave14_fam8_closure_defunc_contify_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_slp_contify::generate_closure_defunc_contify_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("fam8_closure_defunc_contify", &progs)?;
    Ok(())
}

#[test]
fn wave14_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
