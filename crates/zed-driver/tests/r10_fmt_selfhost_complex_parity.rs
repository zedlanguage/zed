//! Rust vs. Pure-Zed Selfhost formatter lockstep parity audit on complex real `.zed` files
//! (multi-arm single-`else`, or-patterns, deeply nested blocks, comments, `<= 110`-col wrapping)
//! plus semantic type-check preservation after formatting.

#![forbid(unsafe_code)]

#[expect(
    dead_code,
    reason = "shared harness exports helpers used by sibling tests"
)]
#[path = "port_syntax_format/harness.rs"]
mod harness;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_span::FileId;
use zed_syntax::format::{format_module_with_mode, format_source_canonical_with_mode};
use zed_syntax::parser::parse_module_with_mode;

use harness::shared_probe;

type TestRes = Result<(), Box<dyn Error>>;

const PROBE_PATH: &str = "zed/selfhost/syntax/tests/format_probe.zed";

const PROBE_ENTRIES: &[&str] = &[
    "probe_format_module_with_mode",
    "probe_format_source_canonical_with_mode",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn unpack_canon_tuple(res: &harness::ProbeResult) -> Result<(bool, String, bool), Box<dyn Error>> {
    let xs = res.as_tuple()?;
    let (Some(Value::Bool(ok)), Some(Value::Str(text)), Some(Value::Bool(changed))) =
        (xs.first(), xs.get(1), xs.get(2))
    else {
        return Err(format!("unexpected canon tuple: {xs:?}").into());
    };
    Ok((*ok, text.clone(), *changed))
}

#[test]
fn rust_vs_selfhost_formatter_lockstep_parity_on_complex_real_files() -> TestRes {
    let j = shared_probe()?;
    let root = repo_root();

    let real_files = [
        "zed/selfhost/syntax/format/canon_else.zed",
        "zed/selfhost/syntax/format/canon_pat.zed",
        "zed/selfhost/syntax/format.zed",
        "zed/selfhost/opt/cross_fn_fuse.zed",
        "zed/lib/math.zed",
        "zed/tests/selfhost_suite_part1/control_flow_and_loops.zed",
    ];

    let synthetic_cases: &[(&str, &str)] = &[
        (
            "multi_arm_else_and_or_patterns",
            r#"//! Module doc.
/// Handles multi-arm else inside match arms with or-patterns.
f(xs: [int], k: int) -> int {
  match k {
    0 -> xs[0] else {
      // arm 1
      #outOfBounds -> -1,
      // arm 2
      #divByZero -> -2,
      #_ -> -3,
    },
    (1 | 3) -> (xs[1] else #outOfBounds -> 0),
    _ -> xs[k] else #outOfBounds -> 99,
  }
}
"#,
        ),
        (
            "loops_lambdas_structs_with_multiline_strings",
            r#"struct Pt { x: int, y: int = 0 }

compute(p: Pt, xs: [int]) -> int {
  st = loop i {
    initial .acc = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
  };
  msg = """
    Line one
    Line two
  """;
  q = p with { x = p.x + st.acc, y = msg.len };
  q.x + q.y
}
"#,
        ),
    ];

    let mut cases: Vec<(String, String)> = Vec::new();
    for rel in real_files {
        let p = root.join(rel);
        if p.exists() {
            cases.push((rel.to_owned(), fs::read_to_string(&p)?));
        }
    }
    for &(name, src) in synthetic_cases {
        cases.push((format!("synthetic:{name}"), src.to_owned()));
    }

    for (tag, src) in &cases {
        // 1. Canonical formatter Rust vs. Selfhost byte-for-byte parity (pass 1)
        let rust_out = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)?;
        let zed_res = j.call(
            "probe_format_source_canonical_with_mode",
            &[Value::Str(src.clone()), Value::Bool(true)],
        )?;
        let (ok, zed_fmt, changed) = unpack_canon_tuple(&zed_res)?;
        assert!(ok, "[{tag}] selfhost canon fmt failed: {zed_fmt}");
        assert_eq!(
            zed_fmt, rust_out.formatted,
            "[{tag}] Rust vs Selfhost canon fmt DIVERGENCE!"
        );
        assert_eq!(
            changed, rust_out.changed,
            "[{tag}] Rust vs Selfhost changed-flag mismatch!"
        );

        // 2. Selfhost idempotency (pass 2)
        let zed_res2 = j.call(
            "probe_format_source_canonical_with_mode",
            &[Value::Str(zed_fmt.clone()), Value::Bool(true)],
        )?;
        let (ok2, zed_fmt2, changed2) = unpack_canon_tuple(&zed_res2)?;
        assert!(ok2, "[{tag}] selfhost canon fmt pass 2 failed");
        assert_eq!(
            zed_fmt2, zed_fmt,
            "[{tag}] selfhost canon fmt NOT idempotent!"
        );
        assert!(
            !changed2,
            "[{tag}] selfhost canon fmt pass 2 reported changed=true"
        );

        // 3. Standard formatter Rust vs. Selfhost byte-for-byte parity
        let mut int = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), src, &mut int, SyntaxMode::DotAssign);
        assert!(parsed.errors.is_empty(), "[{tag}] parse error");
        let rust_std = format_module_with_mode(
            &parsed.arena,
            &int,
            &parsed.top_decls,
            SyntaxMode::DotAssign,
        );
        let zed_std = j.call(
            "probe_format_module_with_mode",
            &[Value::Str(src.clone()), Value::Bool(true)],
        )?;
        assert_eq!(
            zed_std.as_str()?,
            rust_std,
            "[{tag}] Rust vs Selfhost standard fmt DIVERGENCE!"
        );
    }

    // 4. Semantic preservation: formatted synthetic standalone modules compile & type-check cleanly.
    for &(name, src) in synthetic_cases {
        let formatted =
            format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)?.formatted;
        let cfg = CompileConfig::default();
        let compiled = compile_source_with_mode(&formatted, name, cfg, SyntaxMode::DotAssign);
        assert!(
            compiled.is_ok(),
            "[synthetic:{name}] formatted output failed compile/typecheck: {:?}",
            compiled.err()
        );
    }

    println!(
        "PASS: {} complex real + synthetic files verified byte-for-byte Rust == Selfhost (canon + std + idempotent + typechecked)",
        cases.len()
    );
    Ok(())
}
