//! End-to-end `R9-04/string-char-primitives` integration & 4-way differential
//! verification suite (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
//!
//! Covers:
//! 1. All 7 `Utf8String` primitives (`from_codepoint`, `char_at`, `slice`,
//!    `byte_at`, `.len`/`.count`/`.byte_len`, `.bytes()`, `str_from_bytes`)
//!    across ASCII and 2/3/4-byte UTF-8, clamping, `#outOfBounds`, `#badEncoding`.
//! 2. Compile-time Unicode scalar rejection (`-1`, surrogates, `> 0x10FFFF`, unbounded `int`).
//! 3. Static totality on constant string literals (`"0123456789abcdef".char_at(n)`).
//! 4. Bitwise/shift interval transfer (`bitAnd`, `shr`, `shl`) and wildcard-free
//!    exhaustive bounded `match` on `int[0..=15]`.
//! 5. Embedded `zed/prelude/text.zed` helpers + tightened `core.zed` bounds,
//!    plus `SyntaxMode::DotAssign` compilation & JIT execution.
//! 6. M3 live-eval parity and pure-Zed selfhost mirrors (`zed/compiler/str_prims.zed`
//!    and `zed/bootstrap_full/compiler/str_prims.zed`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    compile_source_with_mode, embedded_prelude_exports, format_source_verified_with_mode,
    might_reference_embedded_prelude, prepare_source_with_prelude, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map_or_else(|| PathBuf::from("."), PathBuf::from)
}

fn detect_external_mode(src: &str) -> SyntaxMode {
    if src.contains("initial .") {
        return SyntaxMode::DotAssign;
    }
    let mut i = Interner::new();
    let p = parse_module_with_mode(FileId(0), src, &mut i, SyntaxMode::DotAssign);
    if p.errors.is_empty() && !src.contains("\n    local ") && !src.contains("\n  local ") {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

fn assert_4way(name: &str, src: &str, expect_exact: &str) -> TestRes {
    assert_4way_with_mode(name, src, expect_exact, SyntaxMode::Legacy)
}

fn assert_4way_with_mode(name: &str, src: &str, expect_exact: &str, mode: SyntaxMode) -> TestRes {
    let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{name}: AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.kernel_canonical, expect_exact,
        "{name}: canonical mismatch"
    );
    Ok(())
}

#[test]
fn str_primitives_4way_differential_unicode_and_errors() -> TestRes {
    let src = r#"
main() -> (Utf8String, int, int, int, Utf8String, Utf8String, Utf8String, int, int, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {
    local s = from_codepoint(97)
        ++ from_codepoint(233)
        ++ from_codepoint(20013)
        ++ from_codepoint(128640);
    local clen = s.len;
    local blen = s.byte_len;
    local plen = len(s);
    local c1 = s.char_at(1) else #outOfBounds -> "bad";
    local c_neg = s.char_at(-1) else #outOfBounds -> "neg_oob";
    local c_hi = s.char_at(4) else #outOfBounds -> "hi_oob";
    local b1 = s.byte_at(1) else #outOfBounds -> -1;
    local b_hi = s.byte_at(10) else #outOfBounds -> -2;
    local sl_mid = s.slice(1, 3);
    local sl_clamp = s.slice(-5, 99);
    local sl_empty = s.slice(3, 1);
    local bs = s.bytes();
    local rt = str_from_bytes(bs) else #badEncoding -> "err";
    local bad_utf8 = str_from_bytes(Bytes(97, 255, 254)) else #badEncoding -> "bad_utf8";
    (s, clen, blen, plen, c1, c_neg, c_hi, b1, b_hi, sl_mid, sl_clamp, sl_empty, rt, bad_utf8)
};
"#;
    assert_4way(
        "str_prims_unicode_4way",
        src,
        "tuple:(str:\"aé中🚀\",int:4,int:10,int:4,str:\"é\",str:\"neg_oob\",str:\"hi_oob\",int:195,int:-2,str:\"é中\",str:\"aé中🚀\",str:\"\",str:\"aé中🚀\",str:\"bad_utf8\")",
    )
}

#[test]
fn from_codepoint_type_checking_accepts_scalars_and_rejects_surrogates() -> TestRes {
    let valid_src = r#"
f_ascii(b: int[0..=127]) -> Utf8String = from_codepoint(b);
f_digit(d: int[48..=57]) -> Utf8String = from_codepoint(d);
f_hex(n: int[0..=15]) -> Utf8String = from_codepoint(if n < 10 { 48 + n } else { 87 + n });
f_edges() -> (Utf8String, Utf8String, Utf8String, Utf8String) = (
    from_codepoint(0),
    from_codepoint(55295),
    from_codepoint(57344),
    from_codepoint(1114111),
);
main() -> (Utf8String, Utf8String, Utf8String, int) = {
    local e = f_edges();
    (f_ascii(65), f_digit(53), f_hex(12), e[0].byte_len + e[1].byte_len + e[2].byte_len + e[3].byte_len)
};
"#;
    assert_4way(
        "from_codepoint_valid_4way",
        valid_src,
        "tuple:(str:\"A\",str:\"5\",str:\"c\",int:11)",
    )?;

    let invalid_cases = [
        ("neg", "main() -> Utf8String = from_codepoint(-1);\n"),
        (
            "surrogate_lo",
            "main() -> Utf8String = from_codepoint(55296);\n",
        ),
        (
            "surrogate_hi",
            "main() -> Utf8String = from_codepoint(57343);\n",
        ),
        (
            "above_max",
            "main() -> Utf8String = from_codepoint(1114112);\n",
        ),
        (
            "spans_surrogate",
            "f(x: int[0..=1114111]) -> Utf8String = from_codepoint(x);\n",
        ),
        (
            "unbounded",
            "f(x: int) -> Utf8String = from_codepoint(x);\n",
        ),
    ];
    for (tag, bad) in invalid_cases {
        let unit = compile_source(tag, bad, CompileConfig::default())?;
        assert!(
            unit.has_errors(),
            "case `{tag}` must fail compile-time Unicode scalar check"
        );
    }
    Ok(())
}

#[test]
fn constant_string_literal_static_totality_and_fallibility() -> TestRes {
    let total_src = r#"
hex_lit(n: int[0..=15]) -> Utf8String = "0123456789abcdef".char_at(n);
mb_char(i: int[0..=3]) -> Utf8String = "aé中🚀".char_at(i);
mb_byte(i: int[0..=9]) -> int[0..=255] = "aé中🚀".byte_at(i);
main() -> (Utf8String, Utf8String, int) = (hex_lit(15), mb_char(3), mb_byte(0) + mb_byte(1));
"#;
    assert_4way(
        "str_literal_static_total_4way",
        total_src,
        "tuple:(str:\"f\",str:\"🚀\",int:292)",
    )?;

    let unhandled_cases = [
        (
            "lit_char_oob",
            "f(n: int[0..=16]) -> Utf8String = \"0123456789abcdef\".char_at(n);\n",
        ),
        (
            "mb_char_oob",
            "f(i: int[0..=4]) -> Utf8String = \"aé中🚀\".char_at(i);\n",
        ),
        (
            "mb_byte_oob",
            "f(i: int[0..=10]) -> int[0..=255] = \"aé中🚀\".byte_at(i);\n",
        ),
        ("empty_lit", "f() -> Utf8String = \"\".char_at(0);\n"),
        (
            "dynamic_str",
            "f(s: Utf8String) -> Utf8String = s.char_at(0);\n",
        ),
    ];
    for (tag, src) in unhandled_cases {
        let unit = compile_source(tag, src, CompileConfig::default())?;
        assert!(
            unit.has_errors(),
            "case `{tag}` must require handling `#outOfBounds`"
        );
    }
    Ok(())
}

#[test]
fn bitwise_shift_narrowing_and_wildcard_free_bounded_match() -> TestRes {
    let src = r#"
nib_match(n: int[0..=15]) -> Utf8String = match n {
    0 -> "0",
    1 -> "1",
    2 -> "2",
    3 -> "3",
    4 -> "4",
    5 -> "5",
    6 -> "6",
    7 -> "7",
    8 -> "8",
    9 -> "9",
    10 -> "a",
    11 -> "b",
    12 -> "c",
    13 -> "d",
    14 -> "e",
    15 -> "f",
};
low_nib(v: int) -> int[0..=15] = bitAnd(v, 15);
low_byte(v: int) -> int[0..=255] = bitAnd(v, 255);
low_ascii(v: int) -> int[0..=127] = bitAnd(v, 127);
hi_nib(b: int[0..=255]) -> int[0..=15] = shr(b, 4);
shl_nib(n: int[0..=15]) -> int[0..=240] = shl(n, 4);
main() -> (Utf8String, Utf8String, int, int, int) = {
    local a = nib_match(low_nib(-1));
    local b = nib_match(hi_nib(low_byte(-6)));
    (a, b, low_ascii(-1), shl_nib(15), low_byte(-1))
};
"#;
    assert_4way(
        "bitwise_narrow_and_match_4way",
        src,
        "tuple:(str:\"f\",str:\"f\",int:127,int:240,int:255)",
    )?;

    let missing_arm = r#"
bad(n: int[0..=15]) -> Utf8String = match n {
    0 -> "0", 1 -> "1", 2 -> "2", 3 -> "3", 4 -> "4", 5 -> "5", 6 -> "6", 7 -> "7",
    8 -> "8", 9 -> "9", 10 -> "a", 11 -> "b", 12 -> "c", 13 -> "d", 14 -> "e",
};
"#;
    let miss_unit = compile_source("missing_arm", missing_arm, CompileConfig::default())?;
    assert!(
        miss_unit.has_errors(),
        "missing arm 15 in bounded int[0..=15] match must fail"
    );

    let redundant_wild = r#"
warn_me(n: int[0..=3]) -> Utf8String = match n {
    0 -> "0", 1 -> "1", 2 -> "2", 3 -> "3", _ -> "dead",
};
"#;
    let warn_unit = compile_source("redundant_wild", redundant_wild, CompileConfig::default())?;
    assert!(
        warn_unit.has_errors()
            && warn_unit
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == "E_UNREACHABLE_MATCH_ARM"),
        "redundant `_ ->` arm after exhaustive int[0..=3] match must emit E_UNREACHABLE_MATCH_ARM"
    );
    Ok(())
}

#[test]
fn embedded_text_prelude_and_dot_assign_mode_parity() -> TestRes {
    for exp in [
        "ascii_str",
        "byte_to_hex",
        "bytes_to_hex",
        "dec_digit",
        "hex_nibble",
        "hex_nibble_upper",
        "int_to_dec",
    ] {
        assert!(
            embedded_prelude_exports().binary_search(&exp).is_ok(),
            "missing embedded text prelude export `{exp}`"
        );
    }
    let src = r#"
main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, int) = {
    local h1 = hex_nibble(10) ++ hex_nibble_upper(15);
    local d = dec_digit(7);
    local a = ascii_str(65);
    local bh = byte_to_hex(250);
    local dec0 = int_to_dec(0);
    local dec_pos = int_to_dec(12345);
    local dec_neg = int_to_dec(-908);
    local dec_min = int_to_dec(-9223372036854775808);
    local bhex = bytes_to_hex(Bytes(0, 15, 16, 255));
    local ord_sum: int = ordering_to_int(compare(1, 2)) + popcount(255) + clz(0) + ctz(0);
    (h1, d, a, bh, dec0, dec_pos, dec_neg, dec_min, bhex, ord_sum)
};
"#;
    assert!(might_reference_embedded_prelude(src));
    let prep = prepare_source_with_prelude(src, true);
    assert!(prep.prelude_used);
    assert_4way(
        "embedded_text_prelude_4way",
        src,
        "tuple:(str:\"aF\",str:\"7\",str:\"A\",str:\"fa\",str:\"0\",str:\"12345\",str:\"-908\",str:\"-9223372036854775808\",str:\"000f10ff\",int:135)",
    )?;

    // DotAssign syntax mode (`if ... then ... else ...`) using compiler string primitives.
    let dot_src = r#"
hex_nib(n: int[0..=15]) -> Utf8String =
    from_codepoint(if n < 10 then 48 + n else 87 + n);
byte_hex(b: int[0..=255]) -> Utf8String =
    hex_nib(shr(b, 4)) ++ hex_nib(bitAnd(b, 15));
lit_nib(n: int[0..=15]) -> Utf8String = "0123456789abcdef".char_at(n);
main() -> Utf8String = {
    s = "aé🚀";
    rt = str_from_bytes(s.bytes()) else #badEncoding -> "";
    byte_hex(202) ++ ":" ++ lit_nib(14) ++ ":" ++ rt.slice(1, 3)
};
"#;
    let compiled = compile_source_with_mode(
        "str_prims_dot_assign.zed",
        dot_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !compiled.has_errors(),
        "DotAssign string primitives failed: {}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(out.canonical, "str:\"ca:e:é🚀\"");
    assert_eq!(out.live_objects, 0);
    Ok(())
}

#[test]
fn pure_zed_selfhost_mirrors_format_and_pass_4way_parity() -> TestRes {
    let root = repo_root();
    for (label, rel, entry_call) in [
        (
            "selfhost_compiler_str_prims",
            "zed/compiler/str_prims.zed",
            "main() -> int = sp_self_check();\n",
        ),
        (
            "selfhost_bootstrap_str_prims",
            "zed/bootstrap_full/compiler/str_prims.zed",
            "main() -> int = bs_sp_self_check();\n",
        ),
    ] {
        let path = root.join(rel);
        let src = fs::read_to_string(&path)?;
        assert!(src.lines().count() <= 500, "{rel} exceeds 500 LOC");
        for (idx, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel}:{} exceeds 110 cols ({})",
                idx + 1,
                line.chars().count()
            );
        }
        let mode = detect_external_mode(&src);
        let _ = format_source_verified_with_mode(rel, &src, mode)?;
        let combined = format!("{src}\n{entry_call}");
        assert_4way_with_mode(label, &combined, "int:1", mode)?;
    }
    Ok(())
}

#[test]
fn preallocated_rejects_heap_allocating_str_prims_and_accepts_non_allocating() -> TestRes {
    for (label, src) in [
        (
            "bad_cp",
            "@preallocated bad_cp(cp: int[0..=127]) -> Utf8String = from_codepoint(cp);",
        ),
        (
            "bad_bs",
            "@preallocated bad_bs(bs: Bytes) -> Utf8String | #badEncoding = str_from_bytes(bs);",
        ),
        (
            "bad_cp_method",
            "@preallocated bad_cp_m(cp: int[0..=127]) -> Utf8String = cp.from_codepoint();",
        ),
        (
            "bad_bs_method",
            "@preallocated bad_bs_m(bs: Bytes) -> Utf8String | #badEncoding = bs.str_from_bytes();",
        ),
        (
            "bad_cp_field",
            "@preallocated bad_field(cp: int[0..=127]) -> Utf8String = cp.from_codepoint;",
        ),
        (
            "bad_bs_field",
            "@preallocated bad_bs_field(bs: Bytes) -> Utf8String | #badEncoding = bs.str_from_bytes;",
        ),
        (
            "bad_hex",
            "@preallocated bad_hex(n: int[0..=15]) -> Utf8String = hex_nibble(n);",
        ),
        (
            "bad_hex_field",
            "@preallocated bad_hex_f(n: int[0..=15]) -> Utf8String = n.hex_nibble;",
        ),
        (
            "bad_bytes_method",
            "@preallocated bad_bytes_m(s: Utf8String) -> Bytes = s.bytes();",
        ),
        (
            "bad_keys_field",
            "@preallocated bad_keys(m: Map(int, int)) -> [int] = m.keys;",
        ),
    ] {
        let unit = compile_source(&format!("{label}.zed"), src, CompileConfig::default())?;
        assert!(
            unit.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == "E_PREALLOCATED_UNBOUNDED"),
            "{label} must emit E_PREALLOCATED_UNBOUNDED, got: {}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }

    let ok_src = r#"
@preallocated ok_byte(s: Utf8String) -> int[0..=255] | #outOfBounds = s.byte_at(0);
@preallocated ok_len(s: Utf8String) -> int = s.len;
@preallocated ok_byte_len(s: Utf8String) -> int = s.byte_len;
"#;
    let ok_unit = compile_source("ok_prealloc_str.zed", ok_src, CompileConfig::default())?;
    assert!(
        !ok_unit.has_errors(),
        "non-allocating @preallocated string ops failed: {}",
        ok_unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    Ok(())
}
