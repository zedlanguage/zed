//! Family E (24 seeded programs): Guarded Load Auto-Vectorization (`#63`) +
//! `BytesGet` / `StrByteAt` / `ArrayGet` Bounds Edges at exact boundaries
//! (`i = -1, 0, len - 1, len`), multi-byte UTF-8, and mixed `SmallBytes`
//! (`<= 14 B`) / `HeapBytes` (`> 14 B`).

use std::fmt::Write as _;

use super::harness::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

const UTF8_SAMPLES: &[&str] = &[
    "abc",
    "é🚀αβγZed",
    "日本語_UTF8_✓",
    "",
    "0123456789abcdef_long_utf8_🔥",
];

fn build_bytes_and_str_bounds(
    bytes_lit: &str,
    utf8_lit: &str,
    arr_len: usize,
    start_offset: i64,
    extra_past: usize,
) -> String {
    let mut s = String::with_capacity(1400);
    let _ = writeln!(
        s,
        r#"
make_arr(n: int) -> [int] = loop i {{
    initial .xs: [int] = [];
    while i < n;
    xs' = xs.push(i * 7 + 3);
}}.xs;

scan_guarded(arr: [int], bs: Bytes, s: Utf8String, n: int) -> int = loop i {{
    initial .acc = 0;
    while i < n;
    idx = i + ({start_offset});
    av = arr[idx] else #outOfBounds -> 11;
    bv = bs[idx] else #outOfBounds -> 13;
    sv = s.byte_at(idx) else #outOfBounds -> 17;
    acc' = (acc + av + bv + sv) mod 1000003;
}}.acc;

main() -> int {{
    arr = make_arr({arr_len});
    bs = {bytes_lit};
    s = "{utf8_lit}";
    b_neg = bs[-1] else #outOfBounds -> 29;
    b_end = bs[bs.len] else #outOfBounds -> 31;
    s_neg = s.byte_at(-1) else #outOfBounds -> 37;
    s_end = s.byte_at(s.len) else #outOfBounds -> 41;
    a_neg = arr[-1] else #outOfBounds -> 43;
    a_end = arr[arr.len] else #outOfBounds -> 47;
    scan_guarded(arr, bs, s, {arr_len} + {extra_past}) + b_neg + b_end + s_neg + s_end + a_neg + a_end
}}"#
    );
    s
}

fn build_mixed_small_heap_bytes_loop(n: usize, seed: usize) -> String {
    let mut s = String::with_capacity(1300);
    let _ = writeln!(
        s,
        r#"
sum_bytes(bs: Bytes, limit: int) -> int = loop i {{
    initial .acc = 0;
    while i < limit;
    v = bs[i] else #outOfBounds -> 5;
    acc' = acc + v;
}}.acc;

main() -> int {{
    small14 = Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14);
    heap18 = Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18);
    empty_b = Bytes();
    loop i {{
        initial .acc = {seed};
        while i < {n};
        b = if (i mod 3) == 0 then small14 else if (i mod 3) == 1 then heap18 else empty_b;
        acc' = acc + sum_bytes(b, 20);
    }}.acc
}}"#
    );
    s
}

/// Runs 24 deterministic seeded Family E programs verifying guarded load
/// auto-vectorization and `ArrayGet`/`BytesGet`/`StrByteAt` boundary edges.
pub fn run_family_e(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let byte_lits = [
        "Bytes()",
        "Bytes(0x41)",
        "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)",
        "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)",
        "Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20)",
    ];
    let mut summary = FamilySummary::default();
    for idx in 0..24 {
        let tag = format!("wave2_fam_e_{idx:02}");
        let src = if idx < 18 {
            let bl = byte_lits[idx % byte_lits.len()];
            let ul = UTF8_SAMPLES[idx % UTF8_SAMPLES.len()];
            let arr_len = [0, 1, 4, 7, 8, 15, 16, 17][idx % 8];
            let start_offset = if idx % 3 == 0 { -1 } else { 0 };
            let extra_past = 1 + rng.gen_range(4);
            build_bytes_and_str_bounds(bl, ul, arr_len, start_offset, extra_past)
        } else {
            build_mixed_small_heap_bytes_loop(4 + (idx % 5) * 3, 1 + rng.gen_range(50))
        };
        let rep = assert_4way_program(&tag, &src)?;
        let elf_bytes = if idx % 6 == 0 {
            assert_elf_and_zero_leaks(&tag, &src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf_bytes);
    }
    Ok(summary)
}
