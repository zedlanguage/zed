//! Wave 5 Adversarial 4-Way Differential Fuzzer & Core-0 Hardware-PMU Audit
//! for `BiMap`, `.where`/`.whereMap`/`.any`/`.all`/`.none`/`.find`/`.fold`,
//! and `ParBool` (`&&&`/`|||`).
//!
//! Covers 160 deterministic seeded programs across 4 orthogonal families:
//! - Family A (`40` programs): `.where`, `.whereMap`, `for ... where match`,
//!   `.any`, `.all`, `.none`, `.count`, `.find`, `.findLast`, `.findKey`,
//!   `.findEntry`, `.findMap`, `.fold`, `.foldr` over empty/singleton/large
//!   arrays, maps, sets, ranges, and strings, plus `@sequential` vs parallel.
//! - Family B (`40` programs): temporal short-circuiting `&&&` and `|||`,
//!   pure vs fallible `else` atoms, lowest-index error precedence,
//!   `>< (&&&)` / `>< (|||) `, `@cryptosafe` isolation, and `O(1)` short-circuit.
//! - Family C (`40` programs): first-class `BiMap` (`{ #a <-> 1 }`, `.inv`,
//!   `.inv.inv`), total singleton-key constant maps (`{ #a -> 1 }`),
//!   constant-map bijections with `.inverse` involution, `.keys`/`.values`/`.len`,
//!   `in`/`not in`, dynamic `.inverse else #collision`, and `BiMap` static
//!   duplicate rejection (`E_DUP_BIMAP_KEY`, `E_DUP_BIMAP_VAL`).
//! - Family D (`40` programs): chained `.where().whereMap().fold()` pipelines,
//!   nested `ElseHandle` error restitution under `ZED_RT_ASSERT_UNIQUE=1`,
//!   and combined cross-feature programs.
//!
//! Every generated program is verified for 4-way bit-exact parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! `0` compiler symbols, `0` debug bytes, `0` RPATHs, and `live_objects() == 0`.
//!
//! Core-0 Hardware-PMU (`ZED_BENCH_REQUIRE_PMU=1`) verifies `1x -> 8x` scaling
//! (`linear scan <= 9.0x`, `O(1)` early `&&&`/`|||` short-circuit `<= 1.5x`)
//! plus fail-closed `WorkLimitExceeded` and `UnexpectedAllocation` controls.

#![forbid(unsafe_code)]

#[global_allocator]
static ALLOC: zed_benchkit::CountingAllocator = zed_benchkit::CountingAllocator;

#[path = "audit_wave5_bimap_where_parbool_fuzz/gen_bimap_constmap.rs"]
mod gen_bimap_constmap;
#[path = "audit_wave5_bimap_where_parbool_fuzz/gen_chains_else.rs"]
mod gen_chains_else;
#[path = "audit_wave5_bimap_where_parbool_fuzz/gen_parbool.rs"]
mod gen_parbool;
#[path = "audit_wave5_bimap_where_parbool_fuzz/gen_where_queries.rs"]
mod gen_where_queries;
#[path = "audit_wave5_bimap_where_parbool_fuzz/pmu_scaling.rs"]
mod pmu_scaling;
#[path = "audit_wave5_bimap_where_parbool_fuzz/prng.rs"]
mod prng;

use prng::TestRes;

#[test]
fn wave5_family_a_where_queries_4way_fuzz() -> TestRes {
    let summary = gen_where_queries::run_family_a()?;
    assert_eq!(summary.passed, 40, "expected 40 Family A programs");
    eprintln!(
        "[WAVE5-FAMILY-A] passed={} elf_min={}B elf_max={}B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn wave5_family_b_parbool_4way_fuzz() -> TestRes {
    let summary = gen_parbool::run_family_b()?;
    assert_eq!(summary.passed, 40, "expected 40 Family B programs");
    eprintln!(
        "[WAVE5-FAMILY-B] passed={} elf_min={}B elf_max={}B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn wave5_family_c_bimap_constmap_4way_fuzz() -> TestRes {
    let summary = gen_bimap_constmap::run_family_c()?;
    assert_eq!(summary.passed, 40, "expected 40 Family C programs");
    eprintln!(
        "[WAVE5-FAMILY-C] passed={} elf_min={}B elf_max={}B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn wave5_family_d_chains_else_4way_fuzz() -> TestRes {
    let summary = gen_chains_else::run_family_d()?;
    assert_eq!(summary.passed, 40, "expected 40 Family D programs");
    eprintln!(
        "[WAVE5-FAMILY-D] passed={} elf_min={}B elf_max={}B",
        summary.passed, summary.min_elf_bytes, summary.max_elf_bytes
    );
    Ok(())
}

#[test]
fn wave5_core0_pmu_scaling_and_negative_controls() -> TestRes {
    pmu_scaling::run_pmu_suite()
}

/// Regression & bug-reproducer checks uncovered by this Wave 5 fuzzer:
/// 1. `DeadPruning` certificate replay on `.where().whereMap().fold()` when
///    the intermediate sequence evaluates to empty (fixed in incremental
///    keypath drop handling; guarded here with 4-way differential parity).
/// 2. `BiMap.inv` UFCS shadowing & `DisplayExpr::BiMap` ZIR elaboration
///    (fixed upstream in `45235dc2`, guarded here with 4-way differential parity).
#[test]
fn wave5_discovered_compiler_bugs_reproducers() -> TestRes {
    let bug1_src = r#"
main() -> int = {
    xs: [int] = [];
    xs.where(v -> v >= 10)
        .whereMap(v -> if (v mod 2) == 0 { v * 5 + 9 } else { #none })
        .fold(0, (acc, x) -> acc + x)
};
"#;
    prng::assert_4way_program("wave5_bug1_dead_pruning_empty_chain", bug1_src)?;
    eprintln!("[WAVE5-REG-DEAD-PRUNING] 4-way PASS");

    let bimap_inv_src = r#"
main() -> bool = {
    bm = { #a <-> 1, #b <-> 2 };
    bm.inv[1] == #a
};
"#;
    prng::assert_4way_program("wave5_reg_bimap_inv_ufcs_fixed", bimap_inv_src)?;
    eprintln!("[WAVE5-REG-BIMAP-INV] 4-way PASS (fixed in 45235dc2)");

    let bimap_fwd_src = r#"
main() -> int = {
    bm = { #a <-> 1, #b <-> 2 };
    bm[#a] + bm.inv.inv[#b]
};
"#;
    prng::assert_4way_program("wave5_reg_bimap_zir_elab_fixed", bimap_fwd_src)?;
    eprintln!("[WAVE5-REG-BIMAP-ELAB] 4-way PASS (fixed in 45235dc2)");
    Ok(())
}
