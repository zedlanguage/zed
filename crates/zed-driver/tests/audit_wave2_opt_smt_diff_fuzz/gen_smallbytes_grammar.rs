//! Family B (24 seeded programs): Register-Packed `<= 14 B` `SmallBytes`
//! `struct ... grammar` (`#64`) + Per-Caller Loop-Hotness Leaf Inlining (`#64`)
//! across boundary sizes `1, 2, 6, 7, 8, 13, 14` B (inline) and `15, 16, 24` B
//! (heap fallback), LE/BE endianness, high-bit `u64` (`>= 2^63` BigInt fallback
//! vs `< 2^63`), truncated/oversized `#syntaxError`, and 85 cold sibling fns.

use std::fmt::Write as _;

use super::harness::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

struct GrammarSpec {
    size_bytes: usize,
    fields_decl: &'static str,
    ctor_expr: &'static str,
    fallback_expr: &'static str,
    extract_expr: &'static str,
    trunc_bytes: &'static str,
    over_bytes: &'static str,
}

const SPECS: &[GrammarSpec] = &[
    GrammarSpec {
        size_bytes: 1,
        fields_decl: "a: u8",
        ctor_expr: "Pkt(a: (i * 17 + 3) mod 251)",
        fallback_expr: "Pkt(a: 7)",
        extract_expr: "p.a",
        trunc_bytes: "Bytes()",
        over_bytes: "Bytes(0x01, 0x02)",
    },
    GrammarSpec {
        size_bytes: 2,
        fields_decl: "a: u16 with endian(#big)",
        ctor_expr: "Pkt(a: (i * 257 + 19) mod 65521)",
        fallback_expr: "Pkt(a: 11)",
        extract_expr: "p.a",
        trunc_bytes: "Bytes(0x5A)",
        over_bytes: "Bytes(0x5A, 0x4C, 0xFF)",
    },
    GrammarSpec {
        size_bytes: 6,
        fields_decl: "a: u16 with endian(#little)\n  b: u32 with endian(#big)",
        ctor_expr: "Pkt(a: (i + 5) mod 60000, b: i * 100003 + 7)",
        fallback_expr: "Pkt(a: 3, b: 9)",
        extract_expr: "p.a + (p.b mod 997)",
        trunc_bytes: "Bytes(0x01, 0x02, 0x03)",
        over_bytes: "Bytes(0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07)",
    },
    GrammarSpec {
        size_bytes: 7,
        fields_decl: "a: u8\n  b: u16 with endian(#big)\n  c: u32 with endian(#little)",
        ctor_expr: "Pkt(a: i mod 255, b: i * 31 + 1, c: i * 65537 + 13)",
        fallback_expr: "Pkt(a: 1, b: 2, c: 3)",
        extract_expr: "p.a + p.b + (p.c mod 1009)",
        trunc_bytes: "Bytes(0x01, 0x02, 0x03, 0x04, 0x05, 0x06)",
        over_bytes: "Bytes(0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08)",
    },
    GrammarSpec {
        size_bytes: 8,
        fields_decl: "ts: u64 with endian(#big)",
        ctor_expr: "Pkt(ts: 9223372036854775808 + i * 7)",
        fallback_expr: "Pkt(ts: 19)",
        extract_expr: "p.ts mod 1000003",
        trunc_bytes: "Bytes(0x80, 0x00, 0x00, 0x01)",
        over_bytes: "Bytes(0x80, 0, 0, 0, 0, 0, 0, 1, 0xFF)",
    },
    GrammarSpec {
        size_bytes: 13,
        fields_decl: "tag: u8\n  val: u32 with endian(#little)\n  ts: u64 with endian(#big)",
        ctor_expr: "Pkt(tag: i mod 200, val: i * 97 + 5, ts: 9223372036854775809 + i)",
        fallback_expr: "Pkt(tag: 2, val: 4, ts: 6)",
        extract_expr: "p.tag + p.val + (p.ts mod 997)",
        trunc_bytes: "Bytes(0x01, 0x02, 0x03, 0x04, 0x05, 0x06)",
        over_bytes: "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)",
    },
    GrammarSpec {
        size_bytes: 14,
        fields_decl: concat!(
            "magic: u16 with endian(#big)\n",
            "  val: u32 with endian(#little)\n",
            "  ts: u64 with endian(#big)"
        ),
        ctor_expr: "Pkt(magic: 0x5A4C, val: i * 13 + 1, ts: i * 1000000007 + 9)",
        fallback_expr: "Pkt(magic: 9, val: 8, ts: 7)",
        extract_expr: "(p.magic mod 257) + p.val + (p.ts mod 997)",
        trunc_bytes: "Bytes(0x5A, 0x4C, 0x01, 0x02, 0x03)",
        over_bytes: "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)",
    },
    GrammarSpec {
        size_bytes: 15,
        fields_decl: concat!(
            "k: u8\n",
            "  m: u16 with endian(#little)\n",
            "  v: u32 with endian(#big)\n",
            "  t: u64 with endian(#little)"
        ),
        ctor_expr: "Pkt(k: i mod 251, m: i * 7 + 3, v: i * 19 + 11, t: 9223372036854775815 + i)",
        fallback_expr: "Pkt(k: 5, m: 6, v: 7, t: 8)",
        extract_expr: "p.k + p.m + (p.v mod 509) + (p.t mod 997)",
        trunc_bytes: "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)",
        over_bytes: "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)",
    },
    GrammarSpec {
        size_bytes: 16,
        fields_decl: "lo: u64 with endian(#little)\n  hi: u64 with endian(#big)",
        ctor_expr: "Pkt(lo: i * 100003 + 1, hi: 9223372036854775808 + i * 3)",
        fallback_expr: "Pkt(lo: 13, hi: 17)",
        extract_expr: "(p.lo mod 997) + (p.hi mod 991)",
        trunc_bytes: "Bytes(1, 2, 3, 4, 5, 6, 7, 8)",
        over_bytes: "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17)",
    },
    GrammarSpec {
        size_bytes: 24,
        fields_decl: "a: u64 with endian(#big)\n  b: u64 with endian(#little)\n  c: u64 with endian(#big)",
        ctor_expr: "Pkt(a: i * 7 + 1, b: 9223372036854775820 + i, c: i * 11 + 3)",
        fallback_expr: "Pkt(a: 1, b: 2, c: 3)",
        extract_expr: "(p.a mod 997) + (p.b mod 991) + (p.c mod 983)",
        trunc_bytes: "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)",
        over_bytes: concat!(
            "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, ",
            "14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25)"
        ),
    },
];

fn build_grammar_program(spec: &GrammarSpec, iters: usize, cold_fns: usize) -> String {
    let mut s = String::with_capacity(cold_fns * 80 + 1200);
    for c in 0..cold_fns {
        let _ = writeln!(
            s,
            "cold_sib_{c}(x: int) -> int {{ t = x * 3 + {c}; (t + 7) mod 997 }}"
        );
    }
    let _ = writeln!(
        s,
        r#"
struct Pkt grammar {{
  {fields}
}}

hot_leaf(x: int, y: int) -> int {{
  a = x + y;
  b = a * 3 + 1;
  c = b - (x mod 7);
  if c > 500 {{ c - 499 }} else {{ c + 13 }}
}}

run_loop(n: int) -> int = loop i {{
  initial .acc = 0;
  while i < n;
  raw = {ctor}.serializeBytes;
  p = Pkt.parseBytes(raw) else #syntaxError(_) -> {fb};
  h = hot_leaf(i, {ext});
  acc' = (acc + h + raw.len) mod 1000003;
}}.acc;

check_edges() -> int {{
  p1 = Pkt.parseBytes({trunc}) else #syntaxError(_) -> {fb};
  p2 = Pkt.parseBytes({over}) else #syntaxError(_) -> {fb};
  ({ext1}) * 100 + ({ext2}) + {sz}
}}

main() -> int = run_loop({iters}) + check_edges();"#,
        fields = spec.fields_decl,
        ctor = spec.ctor_expr,
        fb = spec.fallback_expr,
        ext = spec.extract_expr,
        trunc = spec.trunc_bytes,
        over = spec.over_bytes,
        ext1 = spec.extract_expr.replace("p.", "p1."),
        ext2 = spec.extract_expr.replace("p.", "p2."),
        sz = spec.size_bytes,
    );
    s
}

/// Runs 24 deterministic seeded Family B programs covering all 10 boundary sizes
/// (`1..=24` B), high-bit `u64` BigInt fallbacks, `#syntaxError` edges, and 85 cold fns.
pub fn run_family_b(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut summary = FamilySummary::default();
    for idx in 0..24 {
        let tag = format!("wave2_fam_b_{idx:02}");
        let spec = SPECS.get(idx).unwrap_or_else(|| rng.pick(SPECS));
        let iters = 8 + (idx % 5) * 4;
        // Exercise the 85-cold-sibling threshold on 4 cases (including 14B and 15B)
        let cold_fns = if idx == 6 || idx == 7 || idx == 14 || idx == 23 {
            85
        } else {
            0
        };
        let src = build_grammar_program(spec, iters, cold_fns);
        let rep = assert_4way_program(&tag, &src)?;
        let elf_bytes = if idx % 6 == 0 || cold_fns == 85 {
            assert_elf_and_zero_leaks(&tag, &src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf_bytes);
    }
    Ok(summary)
}
