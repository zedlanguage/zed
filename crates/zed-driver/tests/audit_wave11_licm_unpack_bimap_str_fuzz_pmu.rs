//! Wave 11 Adversarial 160-Program 4-Way SMT Differential Fuzzer (Optimizations `#129`-`#143`)
//! + Core-0 Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Hammers every optimization landed in `#129`-`#143`:
//! 1. Safe SWAR text codecs & slicing-by-8 CRC32/DEFLATE/GZIP/TAR/ZIP archives
//! 2. `@cryptosafe` hoisted lengths & SWAR `AsciiOnly` scan across Small/Heap/UTF-8/OOB
//! 3. Inner-loop LICM + affine IV strength reduction + 2D vector/SLP + RC rollback guard
//! 4. Multi-level `Theta` state unpacking + LICM + `@cryptosafe`/`@fuel`/`else` trap barriers
//! 5. Direct-array `StrJoin` (`SeqOrderedValues`-free) + streaming `rope_split_inner`
//! 6. `BiMap` `.inv` involution, UFCS, constant-folding, and `Map.inverse`
//! 7. `FlatMap`/`PMap`/`PVec`/`PAM` unique-owner fast paths vs shared-owner CoW aliasing
//! 8. Composed multi-feature adversarial kitchen-sink pipelines
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATHs, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave11_fuzz/gen_licm_unpack.rs"]
mod gen_licm_unpack;
#[path = "wave11_fuzz/gen_maps_pvec.rs"]
mod gen_maps_pvec;
#[path = "wave11_fuzz/gen_str_bimap.rs"]
mod gen_str_bimap;
#[path = "wave11_fuzz/gen_swar_codecs.rs"]
mod gen_swar_codecs;
#[path = "wave11_fuzz/harness.rs"]
mod harness;
#[path = "wave11_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave11_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_1101;

#[test]
fn wave11_cat1_swar_crc_deflate_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_swar_codecs::generate_swar_crc_deflate_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_swar_crc_deflate", &progs)?;
    Ok(())
}

#[test]
fn wave11_cat2_cryptosafe_hoist_swar_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_swar_codecs::generate_cryptosafe_hoist_swar_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_cryptosafe_hoist_swar", &progs)?;
    Ok(())
}

#[test]
fn wave11_cat3_inner_licm_iv_sr_slp_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_licm_unpack::generate_inner_licm_iv_sr_slp_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_inner_licm_iv_sr_slp", &progs)?;
    Ok(())
}

#[test]
fn wave11_cat4_multilevel_theta_unpack_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_licm_unpack::generate_multilevel_theta_unpack_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_multilevel_theta_unpack", &progs)?;
    Ok(())
}

#[test]
fn wave11_cat5_str_join_split_stream_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_str_bimap::generate_str_join_split_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_str_join_split_stream", &progs)?;
    Ok(())
}

#[test]
fn wave11_cat6_bimap_inv_ufcs_fold_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_str_bimap::generate_bimap_inv_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_bimap_inv_ufcs_fold", &progs)?;
    Ok(())
}

#[test]
fn wave11_cat7_maps_pvec_pam_unique_shared_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    let progs = gen_maps_pvec::generate_maps_pvec_pam_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat7_maps_pvec_pam_unique_shared", &progs)?;
    Ok(())
}

#[test]
fn wave11_cat8_composed_adversarial_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_maps_pvec::generate_composed_adversarial_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat8_composed_adversarial", &progs)?;
    Ok(())
}

#[test]
fn wave11_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
