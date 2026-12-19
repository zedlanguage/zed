//! Wave 26 Adversarial 120-Program 4-Way Differential & Poisoned-Heap Fuzzer:
//! Generalized `else _ -> xs` Outcome-Disjoint Restitution (`rc_outcomes_join.rs`,
//! `rc_restitute_else.rs`, `rc_verify_ext.rs`) + Core-0 Hardware-PMU `1x -> 8x` Scaling
//! & Fail-Closed Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, `0` RPATHs, `unique_poison_trips() == 0`, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "wave26_fuzz/gen_aliased_rc.rs"]
mod gen_aliased_rc;
#[path = "wave26_fuzz/gen_else_loops.rs"]
mod gen_else_loops;
#[path = "wave26_fuzz/gen_nested_mixed.rs"]
mod gen_nested_mixed;
#[path = "wave26_fuzz/harness.rs"]
mod harness;
#[path = "wave26_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "wave26_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_2601;

#[test]
fn wave26_cat1_tight_loop_else_set_and_wildcard_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_else_loops::generate_tight_loop_else_set_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_tight_loop_else_set_wildcard", &progs)?;
    Ok(())
}

#[test]
fn wave26_cat2_wildcard_default_arms_and_pop_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_else_loops::generate_wildcard_default_and_pop_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_wildcard_default_arms_and_pop", &progs)?;
    Ok(())
}

#[test]
fn wave26_cat3_nested_else_mixed_touched_untouched_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_nested_mixed::generate_nested_mixed_error_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_nested_else_mixed_touched_untouched", &progs)?;
    Ok(())
}

#[test]
fn wave26_cat4_multi_param_and_adversarial_edges_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_nested_mixed::generate_multi_param_edge_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_multi_param_and_adversarial_edges", &progs)?;
    Ok(())
}

#[test]
fn wave26_cat5_aliased_rc2_outer_bindings_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_aliased_rc::generate_aliased_rc2_outer_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_aliased_rc2_outer_bindings", &progs)?;
    Ok(())
}

#[test]
fn wave26_cat6_mixed_unique_shared_refcounted_elems_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_aliased_rc::generate_mixed_unique_shared_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_mixed_unique_shared_refcounted_elems", &progs)?;
    Ok(())
}

#[test]
fn wave26_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
