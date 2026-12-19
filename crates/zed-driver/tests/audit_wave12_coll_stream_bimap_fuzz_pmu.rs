//! Wave 12 Adversarial 160-Program 4-Way SMT Differential Fuzzer (`#142`-`#149`)
//! + Core-0 Hardware-PMU `1x -> 8x` Scaling & Fail-Closed Negative Controls.
//!
//! Hammers every optimization landed in `#142`-`#149`:
//! 1. `FlatMap`/`PMap` unique-owner (`RC=1`) vs aliased persistent (`RC>=2`) CoW stress (`#142`)
//! 2. `PVec`/`PAM` radix-32 & ordered `Set`/`Map` unique vs aliased CoW stress (`#142`)
//! 3. `BiMap` `.inv` UFCS non-shadowing, `m.inv.inv`, const-fold vs dynamic & `BiMap | #none` (`#143`)
//! 4. `zed-resolve` scope shadowing, nested blocks, and local overloads (`#145`)
//! 5. Direct-array `first`/`last`/`sum`/`fold`/`foldr`/`reduce`/`min`/`max`/`minMax`/`find*`/`topK`/`toArray` vs `Set`/`Map` fallback (`#144`)
//! 6. Pure `[T]` `O(N)` `flatMap` vs fallible `[T] | #err` vs `Set`-returning `flatMap` (`#144`)
//! 7. Multi-stage `.where`/`.whereMap`/`.map`/`.takeWhile`/`.any`/`.all`/`.find`/`.fold` (`stream_fuse`)
//! 8. `zed/selfhost/rt` DBSP monotonic maps, `CancelGroup`, `HeartbeatDeque`, and `WAL` parity (`#147`)
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATHs, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave12_fuzz/gen_bimap_inv.rs"]
mod gen_bimap_inv;
#[path = "wave12_fuzz/gen_direct_array_flatmap.rs"]
mod gen_direct_array_flatmap;
#[path = "wave12_fuzz/gen_maps_cow.rs"]
mod gen_maps_cow;
#[path = "wave12_fuzz/gen_stream_selfhost.rs"]
mod gen_stream_selfhost;
#[path = "wave12_fuzz/harness.rs"]
mod harness;
#[path = "wave12_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave12_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_1201;

#[test]
fn wave12_cat1_flatmap_pmap_rc1_vs_cow_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_maps_cow::generate_flatmap_pmap_cow_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_flatmap_pmap_rc1_vs_cow", &progs)?;
    Ok(())
}

#[test]
fn wave12_cat2_pvec_pam_rc1_vs_cow_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_maps_cow::generate_pvec_pam_cow_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_pvec_pam_rc1_vs_cow", &progs)?;
    Ok(())
}

#[test]
fn wave12_cat3_bimap_inv_ufcs_union_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_bimap_inv::generate_bimap_inv_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_bimap_inv_ufcs_union", &progs)?;
    Ok(())
}

#[test]
fn wave12_cat4_resolve_scopes_shadowing_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_bimap_inv::generate_resolve_scope_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_resolve_scopes_shadowing", &progs)?;
    Ok(())
}

#[test]
fn wave12_cat5_direct_array_ops_vs_fallback_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_direct_array_flatmap::generate_direct_array_ops_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_direct_array_ops_vs_fallback", &progs)?;
    Ok(())
}

#[test]
fn wave12_cat6_flatmap_pure_fallible_set_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_direct_array_flatmap::generate_flatmap_variants_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_flatmap_pure_fallible_set", &progs)?;
    Ok(())
}

#[test]
fn wave12_cat7_stream_fuse_pipelines_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    let progs = gen_stream_selfhost::generate_stream_fuse_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat7_stream_fuse_pipelines", &progs)?;
    Ok(())
}

#[test]
fn wave12_cat8_selfhost_rt_dbsp_cancel_deque_wal_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_stream_selfhost::generate_selfhost_rt_programs(&mut rng)?;
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat8_selfhost_rt_dbsp_cancel_deque_wal", &progs)?;
    Ok(())
}

#[test]
fn wave12_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
