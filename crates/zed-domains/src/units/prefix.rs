//! Normative SI decimal and IEC 80000-13 binary prefix table and spelling
//! generation helpers (`§4.4`).

use zed_num::{Int, Rat};

/// One normative SI decimal or IEC 80000-13 binary prefix (`§4.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrefixDef {
    /// Primary prefix symbol (`"y"`..`"Y"`, `"Ki"`..`"Ei"`, with `"μ"` U+03BC for micro).
    pub symbol: &'static str,
    /// Optional ASCII symbol (`Some("u")` for micro).
    pub ascii: Option<&'static str>,
    /// Lowercase prefix word (`"yocto"`, `"micro"`, `"kilo"`, `"kibi"`, ...).
    pub name: &'static str,
    /// Decimal exponent `p` (`10^p`) for SI prefixes, or `None` for IEC binary prefixes.
    pub pow10: Option<i32>,
    /// Binary exponent `p` (`2^p`) for IEC prefixes, or `None` for SI prefixes.
    pub pow2: Option<u32>,
}

macro_rules! si {
    ($symbol:expr, $ascii:expr, $name:expr, $p:expr) => {
        PrefixDef {
            symbol: $symbol,
            ascii: $ascii,
            name: $name,
            pow10: Some($p),
            pow2: None,
        }
    };
}

macro_rules! iec {
    ($symbol:expr, $name:expr, $p:expr) => {
        PrefixDef {
            symbol: $symbol,
            ascii: None,
            name: $name,
            pow10: None,
            pow2: Some($p),
        }
    };
}

pub(crate) fn rat_pow_base(base: i64, exp: i32) -> Rat {
    let mut mag = Int::one();
    let b = Int::from(base);
    for _ in 0..exp.unsigned_abs() {
        mag = mag.mul(&b);
    }
    if exp >= 0 {
        Rat::from_int(mag)
    } else {
        Rat::new(Int::one(), mag).unwrap_or(Rat::one())
    }
}

impl PrefixDef {
    /// Exact rational scale factor of this prefix (`10^p` or `2^p`).
    #[must_use]
    pub fn factor(&self) -> Rat {
        if let Some(p) = self.pow10 {
            return rat_pow_base(10, p);
        }
        rat_pow_base(2, self.pow2.unwrap_or(0) as i32)
    }
}

/// Complete normative SI + IEC 80000-13 prefix table (`§4.4`: yocto–yotta step `10^3`
/// plus centi/deci, excluding deca/hecto/ronna/ronto/quetta/quecto, plus `Ki`–`Ei`).
pub const SI_IEC_PREFIXES: &[PrefixDef] = &[
    si!("y", None, "yocto", -24),
    si!("z", None, "zepto", -21),
    si!("a", None, "atto", -18),
    si!("f", None, "femto", -15),
    si!("p", None, "pico", -12),
    si!("n", None, "nano", -9),
    si!("μ", Some("u"), "micro", -6),
    si!("m", None, "milli", -3),
    si!("c", None, "centi", -2),
    si!("d", None, "deci", -1),
    si!("k", None, "kilo", 3),
    si!("M", None, "mega", 6),
    si!("G", None, "giga", 9),
    si!("T", None, "tera", 12),
    si!("P", None, "peta", 15),
    si!("E", None, "exa", 18),
    si!("Z", None, "zetta", 21),
    si!("Y", None, "yotta", 24),
    iec!("Ki", "kibi", 10),
    iec!("Mi", "mebi", 20),
    iec!("Gi", "gibi", 30),
    iec!("Ti", "tebi", 40),
    iec!("Pi", "pebi", 50),
    iec!("Ei", "exbi", 60),
];

/// Looks up a normative prefix by symbol (accepting `μ`, `µ`, and `u` for micro).
#[must_use]
pub fn lookup_prefix(sym: &str) -> Option<&'static PrefixDef> {
    let norm = if sym == "µ" || sym == "u" { "μ" } else { sym };
    SI_IEC_PREFIXES.iter().find(|p| p.symbol == norm)
}

pub(crate) fn collect_prefix_spellings(
    pdef: &PrefixDef,
    base_syms: &[String],
    words: &[String],
) -> Vec<String> {
    let mut out = Vec::new();
    let p_syms: &[&str] = if pdef.symbol == "μ" {
        &["μ", "µ", "u"]
    } else {
        &[pdef.symbol]
    };
    for &ps in p_syms {
        for bs in base_syms {
            out.push(format!("{ps}{bs}"));
        }
    }
    for w in words {
        out.push(format!("{}{w}", pdef.name));
        let cap_w = capitalize_first(w);
        if cap_w != *w {
            out.push(format!("{}{cap_w}", pdef.name));
        }
    }
    out
}

fn capitalize_first(w: &str) -> String {
    let mut out = String::with_capacity(w.len() + 2);
    for (i, ch) in w.chars().enumerate() {
        if i == 0 {
            for up in ch.to_uppercase() {
                out.push(up);
            }
        } else {
            out.push(ch);
        }
    }
    out
}
