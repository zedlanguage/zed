//! Wave 4 Adversarial 4-Way Codec, Protobuf, `struct ... grammar`, `SmallBytes` & UTF-8 Fuzzer
//! (160 deterministic seeded programs) + Core-0 Hardware-PMU `1x -> 8x` Scaling & Negative Controls.
//!
//! Verifies every program under `ZED_RT_ASSERT_UNIQUE=1` for 4-way bit-exact parity:
//! `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `0` debug bytes, and `live_objects() == 0`.

#![forbid(unsafe_code)]

#[path = "audit_wave4_codecs_grammar_fuzz/gen_bytes_slice.rs"]
mod gen_bytes_slice;
#[path = "audit_wave4_codecs_grammar_fuzz/gen_grammar.rs"]
mod gen_grammar;
#[path = "audit_wave4_codecs_grammar_fuzz/gen_utf8_restitution.rs"]
mod gen_utf8_restitution;
#[path = "audit_wave4_codecs_grammar_fuzz/gen_varint_proto.rs"]
mod gen_varint_proto;
#[path = "audit_wave4_codecs_grammar_fuzz/harness.rs"]
mod harness;
#[path = "audit_wave4_codecs_grammar_fuzz/pmu_bench.rs"]
mod pmu_bench;
#[path = "audit_wave4_codecs_grammar_fuzz/prng.rs"]
mod prng;

use zed_benchkit::CountingAllocator;

use harness::{TestRes, verify_batch};
use prng::SeedRng;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5A45_4450_4C57_3401;

#[test]
fn wave4_cat1_binary_grammar_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x101);
    let progs = gen_grammar::generate_binary_grammar_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat1_binary_grammar", &progs)?;
    Ok(())
}

#[test]
fn wave4_cat2_text_grammar_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x202);
    let progs = gen_grammar::generate_text_grammar_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat2_text_grammar", &progs)?;
    Ok(())
}

#[test]
fn wave4_cat3_smallbytes_0_to_32_boundary_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x303);
    let progs = gen_bytes_slice::generate_smallbytes_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat3_smallbytes_0_to_32", &progs)?;
    Ok(())
}

#[test]
fn wave4_cat4_bytes_slice_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x404);
    let progs = gen_bytes_slice::generate_bytes_slice_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat4_bytes_slice", &progs)?;
    Ok(())
}

#[test]
fn wave4_cat5_varint_protobuf_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x505);
    let progs = gen_varint_proto::generate_varint_proto_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat5_varint_protobuf", &progs)?;
    Ok(())
}

#[test]
fn wave4_cat6_rope_concat_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x606);
    let progs = gen_varint_proto::generate_rope_concat_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat6_rope_concat", &progs)?;
    Ok(())
}

#[test]
fn wave4_cat7_utf8_invalid_rejection_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x707);
    let progs = gen_utf8_restitution::generate_utf8_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat7_utf8_validation", &progs)?;
    Ok(())
}

#[test]
fn wave4_cat8_composed_codecs_else_restitution_20_programs_4way_parity() -> TestRes {
    let mut rng = SeedRng::new(BASE_SEED ^ 0x808);
    let progs = gen_utf8_restitution::generate_composed_restitution_programs(&mut rng);
    assert_eq!(progs.len(), 20);
    let _ = verify_batch("cat8_composed_restitution", &progs)?;
    Ok(())
}

#[test]
fn wave4_pmu_core0_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    pmu_bench::run_pmu_scaling_and_negative_controls()
}
