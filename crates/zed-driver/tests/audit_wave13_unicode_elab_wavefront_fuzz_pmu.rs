//! Wave 13 Adversarial 160-Program 4-Way SMT Differential Fuzzer
//! (`::chars`/`::nfc`/`::nfd`/`::nfkc`/`::nfkd`, `CustomFn` Remaps, Block-Local `Method`,
//! Total Singleton Maps, 2D Wavefront DP, and `zed/selfhost/domains` Solver Probes)
//! + Core-0 Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATHs, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave13_fuzz/gen_remap_method.rs"]
mod gen_remap_method;
#[path = "wave13_fuzz/gen_total_const_maps.rs"]
mod gen_total_const_maps;
#[path = "wave13_fuzz/gen_unicode_facets.rs"]
mod gen_unicode_facets;
#[path = "wave13_fuzz/gen_wavefront_domains.rs"]
mod gen_wavefront_domains;
#[path = "wave13_fuzz/harness.rs"]
mod harness;
#[path = "wave13_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave13_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_1301;

#[test]
fn wave13_cat1_unicode_uax15_facets_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_unicode_facets::generate_unicode_uax15_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_unicode_uax15_facets", &progs)?;
    Ok(())
}

#[test]
fn wave13_cat2_unicode_ascii_fastpath_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_unicode_facets::generate_unicode_ascii_fastpath_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_unicode_ascii_fastpath", &progs)?;
    Ok(())
}

#[test]
fn wave13_cat3_custom_fn_remaps_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_remap_method::generate_custom_fn_remap_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_custom_fn_remaps", &progs)?;
    Ok(())
}

#[test]
fn wave13_cat4_block_local_methods_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_remap_method::generate_block_local_method_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_block_local_methods", &progs)?;
    Ok(())
}

#[test]
fn wave13_cat5_total_singleton_maps_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_total_const_maps::generate_total_singleton_map_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_total_singleton_maps", &progs)?;
    Ok(())
}

#[test]
fn wave13_cat6_wider_key_notfound_fallback_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_total_const_maps::generate_wider_key_fallback_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_wider_key_notfound_fallback", &progs)?;
    Ok(())
}

#[test]
fn wave13_cat7_wavefront_2d_dp_levenshtein_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    let progs = gen_wavefront_domains::generate_wavefront_dp_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat7_wavefront_2d_dp_levenshtein", &progs)?;
    Ok(())
}

#[test]
fn wave13_cat8_selfhost_domains_solvers_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_wavefront_domains::generate_selfhost_domains_programs(&mut rng)?;
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat8_selfhost_domains_solvers", &progs)?;
    Ok(())
}

#[test]
fn wave13_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
