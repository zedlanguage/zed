//! Deterministic SplitMix64 PRNG and program descriptor for Wave 10 adversarial fuzzer.

/// Fixed master seed for 100% deterministic, reproducible 160-program generation.
pub const MASTER_SEED: u64 = 0x5A45_4457_4156_4531;

/// SplitMix64 deterministic PRNG.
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

    pub fn gen_i64_range(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        let span = (hi as i128 - lo as i128) as u128;
        let off = (self.next_u64() as u128) % span;
        (lo as i128 + off as i128) as i64
    }

    pub fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// One generated adversarial Zed program targeted at 4-way differential parity.
#[derive(Clone, Debug)]
pub struct FuzzProgram {
    pub tag: String,
    pub category: &'static str,
    pub source: String,
    pub audit_elf_deep: bool,
    pub expected_canonical: Option<String>,
}

/// Formats a byte slice as a Zed `Bytes(b0, b1, ...)` constructor expression.
pub fn fmt_bytes_expr(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "Bytes()".to_owned();
    }
    let mut out = String::with_capacity(bytes.len() * 4 + 8);
    out.push_str("Bytes(");
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = std::fmt::Write::write_fmt(&mut out, format_args!("{b}"));
    }
    out.push(')');
    out
}

/// Formats a byte slice as a Zed `[int]` array literal.
pub fn fmt_int_array(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 4 + 4);
    out.push('[');
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = std::fmt::Write::write_fmt(&mut out, format_args!("{b}"));
    }
    out.push(']');
    out
}

/// Formats a Rust string as a valid Zed string literal using `\u{HEX}` escapes.
pub fn fmt_zed_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || (c as u32) == 0x7F => {
                let _ =
                    std::fmt::Write::write_fmt(&mut out, format_args!("\\u{{{:02x}}}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
