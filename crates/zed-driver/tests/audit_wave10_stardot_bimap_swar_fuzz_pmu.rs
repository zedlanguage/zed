//! Wave 10 Adversarial 4-Way SMT Differential Fuzzer (`#122`–`#129` Features) +
//! Core-0 Hardware-PMU `1x -> 8x` Scaling Audit.
//!
//! Exercises 160 deterministic seeded Zed programs (8 families x 20 programs) across
//! full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug bytes,
//! `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`) plus static diagnostic gates and
//! Core-0 Hardware-PMU scaling with fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "audit_wave10_stardot_bimap_swar_fuzz/gen_bimap.rs"]
mod gen_bimap;
#[path = "audit_wave10_stardot_bimap_swar_fuzz/gen_dbsp_replay.rs"]
mod gen_dbsp_replay;
#[path = "audit_wave10_stardot_bimap_swar_fuzz/gen_stardot.rs"]
mod gen_stardot;
#[path = "audit_wave10_stardot_bimap_swar_fuzz/gen_swar_archive.rs"]
mod gen_swar_archive;
#[path = "audit_wave10_stardot_bimap_swar_fuzz/gen_swar_text.rs"]
mod gen_swar_text;
#[path = "audit_wave10_stardot_bimap_swar_fuzz/harness.rs"]
mod harness;
#[path = "audit_wave10_stardot_bimap_swar_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "audit_wave10_stardot_bimap_swar_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use crate::harness::{TestRes, verify_batch};
use crate::prng::{MASTER_SEED, Rng};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn wave10_01_f1_stardot_loops_and_form2_form3_4way() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x01);
    let progs = gen_stardot::gen_family1_stardot_loops(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("f1_stardot_loops", &progs)?;
    gen_stardot::verify_stardot_unused_value_diagnostics()?;
    Ok(())
}

#[test]
fn wave10_02_f2_stardot_nested_paths_4way() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x02);
    let progs = gen_stardot::gen_family2_stardot_nested(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("f2_stardot_nested", &progs)?;
    Ok(())
}

#[test]
fn wave10_03_f3_bimap_bijection_and_dup_diagnostics_4way() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x03);
    let progs = gen_bimap::gen_family3_bimap_bijection(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("f3_bimap_bijection", &progs)?;
    gen_bimap::verify_bimap_duplicate_diagnostics()?;
    Ok(())
}

#[test]
fn wave10_04_f4_dbsp_memo_replay_merkle_4way() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x04);
    let progs = gen_dbsp_replay::gen_family4_dbsp_memo_merkle(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("f4_dbsp_memo_merkle", &progs)?;
    gen_dbsp_replay::verify_rt_dbsp_memo_replay_merkle()?;
    Ok(())
}

#[test]
fn wave10_05_f5_swar_csv_tsv_boundaries_4way() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x05);
    let progs = gen_swar_text::gen_family5_swar_csv_tsv(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("f5_swar_csv_tsv", &progs)?;
    Ok(())
}

#[test]
fn wave10_06_f6_swar_escape_lines_utf8_4way() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x06);
    let progs = gen_swar_text::gen_family6_swar_esc_lines_utf8(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("f6_swar_esc_lines_utf8", &progs)?;
    Ok(())
}

#[test]
fn wave10_07_f7_swar_crc32_lengths_0_to_65_4way() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x07);
    let progs = gen_swar_archive::gen_family7_swar_crc32_lengths(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("f7_swar_crc32_lengths", &progs)?;
    Ok(())
}

#[test]
fn wave10_08_f8_swar_deflate_gzip_zip_tar_lz77_4way() -> TestRes {
    let mut rng = Rng::new(MASTER_SEED ^ 0x08);
    let progs = gen_swar_archive::gen_family8_swar_archive_roundtrips(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("f8_swar_deflate_gzip_zip_tar", &progs)?;
    gen_swar_archive::verify_rt_swar_archive_exhaustively()?;
    Ok(())
}

#[test]
fn wave10_09_core0_pmu_scaling_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
