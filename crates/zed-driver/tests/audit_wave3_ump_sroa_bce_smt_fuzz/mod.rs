//! Wave 3 adversarial 4-way SMT differential fuzzer submodules attacking
//! `#72` (SoA BCE), `#73` (Symbolic Loop BCE + 4x unroll + `ElseHandle` `+1`),
//! `#78` (ParFork scalar elision), `#79` (Tarjan SCC stack-guard unboxing +
//! depth `15/16/17`), `#81` (HW `sqrt`/`floor`/`ceil`/`trunc` IEEE-754 edges),
//! `#82` (UMP-3A loop-carried record SROA), and `rc_reuse`/`rc_borrow` aliasing.

pub mod gen_bce_sroa;
pub mod gen_kitchen_sink;
pub mod gen_parfork_tarjan;
pub mod gen_rc_aliasing;
pub mod oracle;

/// Deterministic SplitMix64 PRNG for reproducible fuzz-corpus generation.
#[derive(Clone, Debug)]
pub struct Rng {
    state: u64,
}

impl Rng {
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn range(&mut self, lo: i64, hi_inclusive: i64) -> i64 {
        let span = (hi_inclusive - lo).unsigned_abs().saturating_add(1);
        lo + (self.next_u64() % span) as i64
    }

    pub fn usize_range(&mut self, lo: usize, hi_inclusive: usize) -> usize {
        let span = (hi_inclusive - lo).saturating_add(1) as u64;
        lo + (self.next_u64() % span) as usize
    }

    pub fn choose<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        let idx = (self.next_u64() as usize) % items.len();
        &items[idx]
    }

    pub fn coin(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// One generated adversarial Zed program in the Wave 3 fuzz corpus.
#[derive(Clone, Debug)]
pub struct FuzzCase {
    pub seed: u64,
    pub family: &'static str,
    pub name: String,
    pub source: String,
}

/// Generates the full deterministic 160-program Wave 3 adversarial corpus
/// (8 simultaneous-interaction families x 20 seeded programs each).
pub fn generate_full_corpus(base_seed: u64) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(160);
    out.extend(gen_bce_sroa::generate_soa_bce_sroa_math(
        base_seed ^ 0x1111_0001,
        20,
    ));
    out.extend(gen_bce_sroa::generate_sym_bce_unroll4_else_sroa(
        base_seed ^ 0x2222_0002,
        20,
    ));
    out.extend(gen_parfork_tarjan::generate_parfork_sroa_math_bce(
        base_seed ^ 0x3333_0003,
        20,
    ));
    out.extend(gen_parfork_tarjan::generate_tarjan_depth_15_16_17_sroa(
        base_seed ^ 0x4444_0004,
        20,
    ));
    out.extend(gen_rc_aliasing::generate_rc_reuse_tree_sroa_parfork(
        base_seed ^ 0x5555_0005,
        20,
    ));
    out.extend(gen_rc_aliasing::generate_rc_borrow_struct_soa_bce(
        base_seed ^ 0x6666_0006,
        20,
    ));
    out.extend(gen_kitchen_sink::generate_all_waves_simultaneous_int(
        base_seed ^ 0x7777_0007,
        20,
    ));
    out.extend(gen_kitchen_sink::generate_all_waves_ieee754_cryptosafe(
        base_seed ^ 0x8888_0008,
        20,
    ));
    out
}
