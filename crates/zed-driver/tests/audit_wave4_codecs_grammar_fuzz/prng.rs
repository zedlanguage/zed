//! Deterministic SplitMix64 PRNG and program descriptor for the Wave 4 codec & grammar fuzzer.

/// Deterministic 64-bit SplitMix64 PRNG (zero external RNG dependencies).
#[derive(Clone, Debug)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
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

    pub fn range_u64(&mut self, lo: u64, hi_incl: u64) -> u64 {
        if hi_incl <= lo {
            return lo;
        }
        let span = hi_incl - lo + 1;
        lo + (self.next_u64() % span)
    }

    pub fn range_usize(&mut self, lo: usize, hi_incl: usize) -> usize {
        self.range_u64(lo as u64, hi_incl as u64) as usize
    }

    pub fn next_byte(&mut self) -> u8 {
        (self.next_u64() & 0xFF) as u8
    }

    pub fn bytes_vec(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.next_byte());
        }
        out
    }

    pub fn ascii_word(&mut self, len: usize) -> String {
        const ALPHABET: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789";
        let mut out = String::with_capacity(len);
        for _ in 0..len {
            let idx = (self.next_u64() as usize) % ALPHABET.len();
            out.push(ALPHABET[idx] as char);
        }
        out
    }
    pub fn bytes_vec_range(&mut self, lo: usize, hi_incl: usize) -> Vec<u8> {
        let len = self.range_usize(lo, hi_incl);
        self.bytes_vec(len)
    }

    pub fn ascii_word_range(&mut self, lo: usize, hi_incl: usize) -> String {
        let len = self.range_usize(lo, hi_incl);
        self.ascii_word(len)
    }
}

/// One generated adversarial Zed program paired with its category metadata.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub audit_elf_deep: bool,
}

/// Formats a byte slice as a Zed `Bytes(...)` constructor literal.
pub fn fmt_bytes_lit(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 5 + 8);
    out.push_str("Bytes(");
    for (idx, b) in bytes.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&b.to_string());
    }
    out.push(')');
    out
}
