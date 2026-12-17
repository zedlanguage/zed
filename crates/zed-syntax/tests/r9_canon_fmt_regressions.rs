//! Regression tests for two canonical-formatter defects surfaced while
//! formatting fenced `zed` blocks across `design/**/*.md`:
//!
//! 1. Annotated block statements (`@after(n) _ = e;`) under
//!    [`SyntaxMode::DotAssign`] printed the retired `local` keyword, so the
//!    re-parse failed with `RetiredLocalBinding`.
//! 2. Compact multi-interval refinements (`int[0..=0xD7FF, 0xE000..=0x10FFFF]`)
//!    and single-point refinements (`int[92]`) printed in their desugared
//!    `int[a..=b] | int[c..=d]` / `int[k..=k]` forms, inserting extra anchor
//!    tokens and relocating every later comment (`CommentRelocated`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    CANON_LINE_WIDTH, CanonicalFormatError, SyntaxMode, check_modules_structurally_equal_with_mode,
    format_module_with_mode, format_source_canonical, format_source_canonical_with_mode,
    format_type, parse_module_with_mode, parse_type,
};

type TestRes = Result<(), Box<dyn Error>>;

/// Verbatim `design/05-compilation-and-runtime/06-ffi-and-interoperability.md` §3.1 block.
const FFI_RING_SRC: &str = r#"@foreign struct Ring {}
@foreign struct Page { bytes: [u8] with length(4096) }

@foreign("uringshim", "ring_exit")
ringExit: (ring: Ptr(Ring) with consumes()) -> #ok | #lost;

@foreign("uringshim", "ring_cancel_all")
cancelAll: (ring: Ptr(Ring)) -> i32 | #lost;

@foreign("uringshim", "ring_init")
ringInit: (entries: u32) -> Ptr(Ring) | #none
  with release(ring -> {
    n = cancelAll(ring) else #lost -> 0;
    @after(n) _ = ringExit(ring) else #lost -> #ok;
    #ok
  });

@foreign("uringshim", "submit_read")
submitRead: (
  ring: Ptr(Ring),
  fd: i32,
  offset: u64,
  page: Ptr(Page) with held(by: ring, aligned: 4096),
) -> i32 | #lost;

@foreign("uringshim", "wait_read")
waitRead: (ring: Ptr(Ring))
  -> (i32, Ptr(Page) | #none with arg(1) with handedBack()) | #lost;

@foreign("uringshim", "unregister_pages")
unregisterPages: (ring: Ptr(Ring) with dropsHeld()) -> i32 | #lost;
"#;

/// Verbatim `design/ZED_AUTHORING_PROMPT.md` bounded-domain block.
const PROMPT_DOMAIN_SRC: &str = r"// Exact bounded domain aliases (zero sentinel values; compile-time range enforcement).
type Nibble = int[0..=15];
type Byte = int[0..=255];
type Scalar = int[0..=0xD7FF, 0xE000..=0x10FFFF];

// Structural record with one unit-private field (`local`) and two statically bounded fields.
struct Config { local secret_tag: int, port: int[1..=65535], retries: int[0..=10] }

// Multi-range membership set folded at compile time into bitmasks / binary search.
ESCAPE_SET = IntervalSet([0..<32, 92, 127, 128..=159]);

needs_escape(cp: Scalar) -> bool = cp is int[0..<32, 92, 127, 128..=159];

in_escape_set(cp: int) -> bool = cp in ESCAPE_SET;

// Bounded domain `Nibble` lets arithmetic map 0..=15 to lowercase ASCII hex byte without catch-alls.
nibble_to_ascii(n: Nibble) -> Byte = if n < 10 then 48 + n else 87 + n;

// Bind bounded field into a local so occurrence narrowing proves `r + 1` stays within `0..=10`.
bump_retries(c: Config) -> Config {
  r = c.retries;
  if r < 10 then c with { retries = r + 1 } else c
}

main() -> int {
  cfg = bump_retries(Config(secret_tag: 7, port: 8080, retries: 2));
  c1 = if needs_escape(92) && in_escape_set(10) && 65 not in ESCAPE_SET then 1 else 0;
  c1 + nibble_to_ascii(10) + cfg.retries
}
";

/// Canonically formats `src` under `mode`, then proves idempotency, the 110-column
/// limit, and fail-closed structural AST equality of the plain formatter output.
fn canon_ok(src: &str, mode: SyntaxMode) -> Result<String, Box<dyn Error>> {
    let first = format_source_canonical_with_mode(FileId(0), src, mode)
        .map_err(|e| format!("canonical format failed on `{src}`: {e:?}"))?;
    let second = format_source_canonical_with_mode(FileId(0), &first.formatted, mode)
        .map_err(|e| format!("canonical re-format failed: {e:?}"))?;
    assert!(!second.changed, "not idempotent:\n{}", first.formatted);
    assert_eq!(second.formatted, first.formatted);
    for line in first.formatted.lines() {
        assert!(
            line.chars().count() <= CANON_LINE_WIDTH,
            "line > 110 cols: `{line}`"
        );
    }
    plain_fmt_roundtrip(src, mode)?;
    Ok(first.formatted)
}

/// Formats with the minimal-parentheses plain formatter and proves a clean,
/// structurally identical re-parse; returns the plain output.
fn plain_fmt_roundtrip(src: &str, mode: SyntaxMode) -> Result<String, Box<dyn Error>> {
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut i1, mode);
    if !p1.errors.is_empty() {
        return Err(format!("parse failed on `{src}`: {:?}", p1.errors).into());
    }
    let plain = format_module_with_mode(&p1.arena, &i1, &p1.top_decls, mode);
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(0), &plain, &mut i2, mode);
    if !p2.errors.is_empty() {
        return Err(format!("plain re-parse failed on `{plain}`: {:?}", p2.errors).into());
    }
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &i1,
        &p1.top_decls,
        &p2.arena,
        &i2,
        &p2.top_decls,
        mode,
    )
    .map_err(|m| format!("plain AST mismatch on `{plain}`: {m:?}"))?;
    Ok(plain)
}

#[test]
fn ffi_ring_reproducer_formats_without_retired_local() -> TestRes {
    let out = canon_ok(FFI_RING_SRC, SyntaxMode::DotAssign)?;
    assert!(!out.contains("local "), "retired `local` emitted:\n{out}");
    assert!(
        out.contains("    @after(n)\n    _ = ringExit(ring) else #lost -> #ok;\n"),
        "{out}"
    );
    let plain = plain_fmt_roundtrip(FFI_RING_SRC, SyntaxMode::DotAssign)?;
    assert!(
        !plain.contains("local "),
        "plain formatter emitted `local`:\n{plain}"
    );
    Ok(())
}

#[test]
fn prompt_domain_reproducer_keeps_compact_intervals_and_comment_anchors() -> TestRes {
    let out = canon_ok(PROMPT_DOMAIN_SRC, SyntaxMode::DotAssign)?;
    assert!(
        out.contains("type Scalar = int[0..=0xD7FF, 0xE000..=0x10FFFF];\n"),
        "{out}"
    );
    assert!(
        out.contains("cp is int[0..<32, 92, 127, 128..=159];\n"),
        "{out}"
    );
    assert!(
        !out.contains(" | int["),
        "desugared interval union leaked:\n{out}"
    );
    assert!(!out.contains("92..=92"), "point range expanded:\n{out}");
    for comment in PROMPT_DOMAIN_SRC.lines().filter(|l| l.starts_with("//")) {
        assert!(out.contains(comment), "comment lost or moved: `{comment}`");
    }
    let plain = plain_fmt_roundtrip(PROMPT_DOMAIN_SRC, SyntaxMode::DotAssign)?;
    assert!(
        plain.contains("int[0..=0xD7FF, 0xE000..=0x10FFFF]"),
        "{plain}"
    );
    assert!(plain.contains("int[0..<32, 92, 127, 128..=159]"), "{plain}");
    Ok(())
}

#[test]
fn annotated_block_bindings_of_every_shape_drop_local_under_dot_assign() -> TestRes {
    let cases: [(&str, &str); 5] = [
        (
            "f(n: int) {\n  @after(n) x = 1;\n  x\n}\n",
            "  @after(n)\n  x = 1;\n",
        ),
        (
            "f(n: int, p: (int, int)) {\n  @after(n) (a, b) = p;\n  a + b\n}\n",
            "  @after(n)\n  (a, b) = p;\n",
        ),
        (
            "f(n: int, r: { a: int, b: int }) {\n  @after(n) { a, b } = r;\n  a + b\n}\n",
            "  @after(n)\n  { a, b } = r;\n",
        ),
        (
            "f(n: int) {\n  @after(n) dp[i in 0..<3] = i;\n  dp\n}\n",
            "  @after(n)\n  dp[i in 0..<3] = i;\n",
        ),
        (
            "f(n: int) {\n  @after(n) .x = 1;\n}\n",
            "  @after(n)\n  .x = 1;\n",
        ),
    ];
    for (src, want) in cases {
        let out = canon_ok(src, SyntaxMode::DotAssign)?;
        assert!(out.contains(want), "expected `{want}` in:\n{out}");
        assert!(!out.contains("local "), "retired `local` emitted:\n{out}");
        let plain = plain_fmt_roundtrip(src, SyntaxMode::DotAssign)?;
        assert!(
            !plain.contains("local "),
            "plain formatter emitted `local`:\n{plain}"
        );
    }
    Ok(())
}

#[test]
fn nested_annotations_and_lambda_blocks_drop_local_under_dot_assign() -> TestRes {
    let src = "g(n: int) = (k -> {\n  @after(n) @after(k) _ = k + n;\n  k\n})(1);\n";
    let out = canon_ok(src, SyntaxMode::DotAssign)?;
    assert!(out.contains("@after(n)\n"), "{out}");
    assert!(out.contains("@after(k)\n"), "{out}");
    assert!(out.contains("_ = k + n;"), "{out}");
    assert!(!out.contains("local "), "retired `local` emitted:\n{out}");
    Ok(())
}

#[test]
fn unit_top_level_local_bindings_keep_local_under_dot_assign() -> TestRes {
    let src = "local k = 1;\nlocal (a, b) = (1, 2);\n@after(k) local m = a + b;\n";
    let out = canon_ok(src, SyntaxMode::DotAssign)?;
    assert!(out.contains("local k = 1;\n"), "{out}");
    assert!(out.contains("local (a, b) = (1, 2);\n"), "{out}");
    assert!(out.contains("@after(k)\nlocal m = a + b;\n"), "{out}");
    let plain = plain_fmt_roundtrip(src, SyntaxMode::DotAssign)?;
    assert!(plain.contains("local k = 1;"), "{plain}");
    assert!(plain.contains("local (a, b) = (1, 2);"), "{plain}");
    Ok(())
}

#[test]
fn legacy_annotated_block_locals_keep_local_negative_control() -> TestRes {
    let src = "f(n) {\n  @after(n) local x = 1;\n  @after(x) local dp[i in 0..<3] = i;\n  x\n}\n";
    let out = canon_ok(src, SyntaxMode::Legacy)?;
    assert!(out.contains("@after(n)\n  local x = 1;\n"), "{out}");
    assert!(
        out.contains("@after(x)\n  local dp[i in 0..<3] = i;\n"),
        "{out}"
    );
    let plain = plain_fmt_roundtrip(src, SyntaxMode::Legacy)?;
    assert!(plain.contains("local x = 1;"), "{plain}");
    assert!(plain.contains("local dp[i in 0..<3] = i;"), "{plain}");
    let dot_default = format_source_canonical(FileId(0), src);
    assert!(
        matches!(dot_default, Err(CanonicalFormatError::ParseFailed(_))),
        "default DotAssign mode must reject retired block `local`: {dot_default:?}"
    );
    Ok(())
}

#[test]
fn retired_local_in_dot_assign_block_still_fails_closed() {
    let src = "f(n: int) {\n  @after(n) local x = 1;\n  x\n}\n";
    let res = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign);
    assert!(
        matches!(res, Err(CanonicalFormatError::ParseFailed(_))),
        "{res:?}"
    );
}

fn type_roundtrip(src: &str) -> Result<String, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (arena, id, errors) = parse_type(FileId(0), src, &mut interner);
    if !errors.is_empty() {
        return Err(format!("type parse failed on `{src}`: {errors:?}").into());
    }
    Ok(format_type(&arena, &interner, id))
}

#[test]
fn compact_interval_and_point_refinements_print_as_written() -> TestRes {
    let cases: [(&str, &str); 10] = [
        ("int[5]", "int[5]"),
        ("int[5..=5]", "int[5..=5]"),
        ("int[1, 3]", "int[1, 3]"),
        ("int[0..<2, 5..]", "int[0..<2, 5..]"),
        ("int[_..=0, 9, 20..<30]", "int[_..=0, 9, 20..<30]"),
        ("!int[1, 3]", "!int[1, 3]"),
        ("[int[1, 3]]", "[int[1, 3]]"),
        ("int[0..=1] | int[3..=4]", "int[0..=1] | int[3..=4]"),
        ("int[1, 2][0..=1]", "int[1, 2][0..=1]"),
        (
            "(int[1] with units(\"m\")) | int[3]",
            "(int[1] with units(\"m\")) | int[3]",
        ),
    ];
    for (src, want) in cases {
        assert_eq!(type_roundtrip(src)?, want, "type `{src}`");
    }
    Ok(())
}

#[test]
fn compact_intervals_in_every_type_position_roundtrip_canonically() -> TestRes {
    let src = "\
type A = int[1, 3] with units(\"m\");
type B = (int[1, 3], int[7]) -> int[0, 2..=4];
type C = { lo: int[0, 1], hi: int[8..<10, 12] } | #none;
f(x: int[1, 3], y: int[4]) -> int[1, 3, 4] = if x is int[1, 2] then y else x;
";
    let out = canon_ok(src, SyntaxMode::DotAssign)?;
    assert!(
        out.contains("type A = int[1, 3] with units(\"m\");"),
        "{out}"
    );
    assert!(
        out.contains("(int[1, 3], int[7]) -> int[0, 2..=4]"),
        "{out}"
    );
    assert!(
        out.contains("{ lo: int[0, 1], hi: int[8..<10, 12] } | #none"),
        "{out}"
    );
    assert!(
        out.contains("f(x: int[1, 3], y: int[4]) -> int[1, 3, 4]"),
        "{out}"
    );
    assert!(out.contains("x is int[1, 2]"), "{out}");
    let legacy = canon_ok(src, SyntaxMode::Legacy)?;
    assert_eq!(legacy, out);
    Ok(())
}

#[test]
fn comments_after_intervals_and_points_stay_anchored() -> TestRes {
    let src = "\
type S = int[0..=9, 20..=29]; // two decades
type P = int[42]; // single point
// standalone note after points
q(x: int[1, 2, 3]) -> bool = x is int[2]; /* trailing block */
";
    let out = canon_ok(src, SyntaxMode::DotAssign)?;
    assert!(
        out.contains("type S = int[0..=9, 20..=29];  // two decades\n"),
        "{out}"
    );
    assert!(
        out.contains("type P = int[42];  // single point\n"),
        "{out}"
    );
    assert!(out.contains("// standalone note after points\n"), "{out}");
    assert!(out.contains("x is int[2];  /* trailing block */"), "{out}");
    Ok(())
}

#[test]
fn consecutive_imports_pack_without_blank_lines() -> TestRes {
    let src = "\
import a.{x};

import b.{y};  // keep trailing note

import c.{z};

struct S { v: int }

f() -> int = 1;
";
    let out = canon_ok(src, SyntaxMode::DotAssign)?;
    assert_eq!(
        out,
        "\
import a.{x};
import b.{y};  // keep trailing note
import c.{z};

struct S { v: int }

f() -> int = 1;
"
    );
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let direct = format_module_with_mode(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        SyntaxMode::DotAssign,
    );
    assert_eq!(
        direct,
        "\
import a.{x};
import b.{y};
import c.{z};

struct S { v: int }

f() -> int = 1;
"
    );
    Ok(())
}
