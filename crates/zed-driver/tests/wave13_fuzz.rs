//! Wave 13 Adversarial 4-Way Differential SMT Fuzzer & Core-0 Hardware-PMU Suite.
//!
//! Stress-tests 160 deterministic seeded programs across 8 targeted generator
//! families (20 programs each) attacking every optimization landed in `#142`–`#156`
//! and incoming codegen passes:
//! 1. Multi-stage `stream_fuse` push-pull & short-circuit early exit
//! 2. Direct-array `ArrayPush` `flatMap` & `first`/`last`/`fold`
//! 3. `BiMap` (`{ k <-> v }`) & `.inv` dense vs sparse lookups
//! 4. Loop bounds elimination (`while i < arr.len`) & dynamic mutation
//! 5. Floating-point NaN canonicalization sinking & signed zero (`-0.0`/`+0.0`)
//! 6. Bounded inliner, mutual/deep call graphs & `ScopeStack` shadowing
//! 7. Unique-owner fast paths (`FlatMap`/`PMap`/`PVec`/`PAM`) under aliasing
//! 8. Record field aliasing, SROA & per-field atom taint

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_benchkit::CountingAllocator;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[path = "wave13b_fuzz/fam1_stream_fuse.rs"]
mod fam1_stream_fuse;
#[path = "wave13b_fuzz/fam2_direct_array.rs"]
mod fam2_direct_array;
#[path = "wave13b_fuzz/fam3_bimap_inv.rs"]
mod fam3_bimap_inv;
#[path = "wave13b_fuzz/fam4_loop_bce.rs"]
mod fam4_loop_bce;
#[path = "wave13b_fuzz/fam5_nan_sinking.rs"]
mod fam5_nan_sinking;
#[path = "wave13b_fuzz/fam6_inliner_scope.rs"]
mod fam6_inliner_scope;
#[path = "wave13b_fuzz/fam7_unique_owner.rs"]
mod fam7_unique_owner;
#[path = "wave13b_fuzz/fam8_record_sroa.rs"]
mod fam8_record_sroa;
#[path = "wave13b_fuzz/harness.rs"]
mod harness;
#[path = "wave13b_fuzz/pmu_and_neg_ctrl.rs"]
mod pmu_and_neg_ctrl;

use harness::{SeededRng, TestRes};

const SEED_F1: u64 = 0x5713_0001_57AE_A101;
const SEED_F2: u64 = 0x5713_0002_A22A_7F02;
const SEED_F3: u64 = 0x5713_0003_B1AA_9103;
const SEED_F4: u64 = 0x5713_0004_BCE0_1004;
const SEED_F5: u64 = 0x5713_0005_7A75_1705;
const SEED_F6: u64 = 0x5713_0006_171E_5C06;
const SEED_F7: u64 = 0x5713_0007_0710_AE07;
const SEED_F8: u64 = 0x5713_0008_520A_F108;

#[test]
fn family_1_stream_fuse_push_pull_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(SEED_F1);
    let summary = fam1_stream_fuse::run_family_1(&mut rng)?;
    assert_eq!(summary.passed, 20);
    eprintln!(
        "[Wave13 F1 stream_fuse] {}/20 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_2_direct_array_flatmap_first_last_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(SEED_F2);
    let summary = fam2_direct_array::run_family_2(&mut rng)?;
    assert_eq!(summary.passed, 20);
    eprintln!(
        "[Wave13 F2 direct-array flatMap] {}/20 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_3_bimap_inv_dense_sparse_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(SEED_F3);
    let summary = fam3_bimap_inv::run_family_3(&mut rng)?;
    assert_eq!(summary.passed, 20);
    eprintln!(
        "[Wave13 F3 BiMap & .inv] {}/20 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_4_loop_bounds_elim_and_mutation_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(SEED_F4);
    let summary = fam4_loop_bce::run_family_4(&mut rng)?;
    assert_eq!(summary.passed, 20);
    eprintln!(
        "[Wave13 F4 loop BCE & mutation] {}/20 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_5_f64_nan_sink_and_signed_zero_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(SEED_F5);
    let summary = fam5_nan_sinking::run_family_5(&mut rng)?;
    assert_eq!(summary.passed, 20);
    eprintln!(
        "[Wave13 F5 NaN sink & -0.0/+0.0] {}/20 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_6_inliner_call_graph_scope_stack_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(SEED_F6);
    let summary = fam6_inliner_scope::run_family_6(&mut rng)?;
    assert_eq!(summary.passed, 20);
    eprintln!(
        "[Wave13 F6 inliner & ScopeStack] {}/20 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_7_unique_owner_aliasing_assert_unique_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(SEED_F7);
    let summary = fam7_unique_owner::run_family_7(&mut rng)?;
    assert_eq!(summary.passed, 20);
    eprintln!(
        "[Wave13 F7 unique-owner aliasing] {}/20 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn family_8_record_sroa_field_taint_4way_parity() -> TestRes {
    let mut rng = SeededRng::new(SEED_F8);
    let summary = fam8_record_sroa::run_family_8(&mut rng)?;
    assert_eq!(summary.passed, 20);
    eprintln!(
        "[Wave13 F8 record SROA & taint] {}/20 4-way PASS, ELF {}..{} B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn core0_hw_pmu_wave13_scaling_and_negative_controls() -> TestRes {
    pmu_and_neg_ctrl::run_core0_hw_pmu_suite()
}

#[test]
fn wave13_generator_determinism_and_uniqueness_invariants() -> TestRes {
    let mut all_tags = BTreeSet::new();
    let mut all_srcs = BTreeSet::new();
    let suites: [Vec<(String, String)>; 8] = [
        fam1_stream_fuse::generate_family_1(&mut SeededRng::new(SEED_F1)),
        fam2_direct_array::generate_family_2(&mut SeededRng::new(SEED_F2)),
        fam3_bimap_inv::generate_family_3(&mut SeededRng::new(SEED_F3)),
        fam4_loop_bce::generate_family_4(&mut SeededRng::new(SEED_F4)),
        fam5_nan_sinking::generate_family_5(&mut SeededRng::new(SEED_F5)),
        fam6_inliner_scope::generate_family_6(&mut SeededRng::new(SEED_F6)),
        fam7_unique_owner::generate_family_7(&mut SeededRng::new(SEED_F7)),
        fam8_record_sroa::generate_family_8(&mut SeededRng::new(SEED_F8)),
    ];
    for suite in &suites {
        assert_eq!(suite.len(), 20);
        for (tag, src) in suite {
            assert!(all_tags.insert(tag.clone()), "duplicate tag {tag}");
            assert!(all_srcs.insert(src.clone()), "duplicate source in {tag}");
            assert!(src.contains("main() -> "), "{tag} missing main()");
        }
    }
    assert_eq!(all_tags.len(), 160);
    assert_eq!(all_srcs.len(), 160);
    harness::assert_planted_divergence_fails()
}
