//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`) and exact-span negative controls for normative
//! triple-quoted string dedent (`design/02-01 §6.2`) and string interpolation
//! desugaring (`design/02-01 §6.4`).

use std::error::Error;

use zed_codegen::OptLevel;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_syntax::ast::{Decl, Expr};
use zed_syntax::parser::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way_parity(name: &str, src: &str, expected_canonical: &str) -> TestRes {
    let compiled = compile_source(&format!("{name}.zed"), src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "unexpected diagnostics for {name}:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(
        jit_out.live_objects, 0,
        "heap leak detected in {name}: live_objects={}",
        jit_out.live_objects
    );

    let speed = verify_differential(name, src, &OracleConfig::default())?;
    let fast = verify_differential(
        &format!("{name}_fast"),
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(speed.max_check_executions, 1);
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(speed.kernel_canonical, expected_canonical);
    assert_eq!(speed.jit_pre_pe_canonical, expected_canonical);
    assert_eq!(speed.jit_post_pe_canonical, expected_canonical);
    assert_eq!(speed.aot_canonical, expected_canonical);
    assert_eq!(fast.kernel_canonical, expected_canonical);
    assert_eq!(fast.aot_canonical, expected_canonical);
    Ok(())
}

#[test]
fn triple_string_dedent_and_escapes_4way_differential_parity() -> TestRes {
    let src = concat!(
        "lf_dedent() -> Utf8String = \"\"\"\n",
        "    line1\n",
        "      indented\n",
        "\n",
        "        \n",
        "    line2\n",
        "    \"\"\";\n",
        "crlf_dedent() -> Utf8String = \"\"\"\r\n",
        "    alpha\r\n",
        "    beta\r\n",
        "    \"\"\";\n",
        "empty_prefix() -> Utf8String = \"\"\"\n",
        "top\n",
        "bottom\n",
        "\"\"\";\n",
        "empty_dedent() -> Utf8String = \"\"\"\n",
        "    \"\"\";\n",
        "escapes_after_dedent() -> Utf8String = \"\"\"\n",
        "    \\n\\t\\$\\u{00E9}\\\"\\\\\\r\n",
        "    \"\"\";\n",
        "verbatim_inline() -> Utf8String = \"\"\"hi\"\"\";\n",
        "verbatim_open_only() -> Utf8String = \"\"\"\n",
        "  hello\"\"\";\n",
        "verbatim_close_only() -> Utf8String = \"\"\"hello\n",
        "\"\"\";\n",
        "escaped_dollar() -> Utf8String = \"\\${not_a_hole}\";\n",
        "main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = (\n",
        "    lf_dedent(),\n",
        "    crlf_dedent(),\n",
        "    empty_prefix(),\n",
        "    empty_dedent(),\n",
        "    escapes_after_dedent(),\n",
        "    verbatim_inline(),\n",
        "    verbatim_open_only(),\n",
        "    verbatim_close_only(),\n",
        "    escaped_dollar(),\n",
        ");\n",
    );

    // Escaped `"\${not_a_hole}"` must parse as a plain `Expr::String`, not `Expr::StringInterp`.
    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module(zed_span::FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let escaped_decl = parsed
        .top_decls
        .iter()
        .find_map(|&did| match parsed.arena.decl(did) {
            Some(Decl::Function { name, body, .. })
                if interner.resolve(*name) == Some("escaped_dollar") =>
            {
                Some(*body)
            }
            _ => None,
        })
        .ok_or("missing escaped_dollar decl")?;
    assert!(matches!(
        parsed.arena.expr(escaped_decl),
        Some(Expr::String(_))
    ));

    let expected = concat!(
        "tuple:(",
        "str:\"line1\\n  indented\\n\\n\\nline2\",",
        "str:\"alpha\\nbeta\",",
        "str:\"top\\nbottom\",",
        "str:\"\",",
        "str:\"\\n\\t$é\\\"\\\\\\r\",",
        "str:\"hi\",",
        "str:\"\\n  hello\",",
        "str:\"hello\\n\",",
        "str:\"${not_a_hole}\"",
        ")",
    );
    assert_4way_parity("triple_dedent_parity", src, expected)
}

#[test]
fn string_interpolation_4way_differential_parity_overloads_closures_and_bubbles() -> TestRes {
    let src = concat!(
        "const_tag = \"zed\";\n\n",
        "greet(who: Utf8String, count: int) -> Utf8String =\n",
        "    \"hi ${who}, n=${count}, nested=[${\"inner(${who})\"}], direct=${Utf8String(\"ok\")}\";\n\n",
        "maybe_str(fail: bool) -> Utf8String | #miss = if fail { #miss } else { \"hit\" };\n",
        "safe_div(a: int, b: int) -> int | #divByZero = a div b;\n\n",
        "with_local_and_capture(flag: bool, outer: Utf8String) -> Utf8String = {\n",
        "    local Utf8String(b: bool) -> Utf8String = if b { \"yes\" } else { \"no\" };\n",
        "    maker = () -> \"flag=${flag}, cap=${outer}\";\n",
        "    maker()\n",
        "};\n\n",
        "with_fallible_local_closure(n: int) -> Utf8String = {\n",
        "    local Utf8String = (v: int) -> if v < 0 { #neg } else { \"pos\" };\n",
        "    (\"v=${n}\") else #neg -> \"neg_handled\"\n",
        "};\n\n",
        "Utf8String(status: #ok | #warn) -> Utf8String = match status {\n",
        "    #ok -> \"OK\",\n",
        "    #warn -> \"WARN\",\n",
        "};\n\n",
        "triple_interp(a: Utf8String, b: Utf8String) -> Utf8String = \"\"\"\n",
        "    pre ${a}   \n",
        "      ${b}\n",
        "    multi ${\n",
        "        a ++ \":\" ++ b\n",
        "    } end\n",
        "    \"\"\";\n\n",
        "main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {\n",
        "    folded = \"tag=${const_tag}!\";\n",
        "    s1 = greet(\"world\", 7);\n",
        "    s2 = with_local_and_capture(true, \"box\");\n",
        "    s3 = (\"val=${maybe_str(true)}\") else #miss -> \"missed\";\n",
        "    s4 = (\"val=${maybe_str(false)}\") else #miss -> \"missed\";\n",
        "    s5 = (\"q=${10 div 0}\") else #divByZero -> \"div0\";\n",
        "    s6 = (\"q=${safe_div(14, 2)}/${safe_div(14, 0)}\") else #divByZero -> \"bubbled\";\n",
        "    s7 = triple_interp(\"L\", \"R\");\n",
        "    s8 = \"state=${#ok}/${#warn}\";\n",
        "    s9 = with_fallible_local_closure(-3);\n",
        "    s10 = with_fallible_local_closure(5);\n",
        "    (folded, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10)\n",
        "};\n\n",
        "// Declared after `main` to verify forward overload dependency ordering.\n",
        "Utf8String(n: int, suffix: Utf8String = \"u\") -> Utf8String =\n",
        "    if n == 7 { \"7\" ++ suffix } else { \"other\" ++ suffix };\n",
    );
    let expected = concat!(
        "tuple:(",
        "str:\"tag=zed!\",",
        "str:\"hi world, n=7u, nested=[inner(world)], direct=ok\",",
        "str:\"flag=yes, cap=box\",",
        "str:\"missed\",",
        "str:\"val=hit\",",
        "str:\"div0\",",
        "str:\"bubbled\",",
        "str:\"pre L   \\n  R\\nmulti L:R end\",",
        "str:\"state=OK/WARN\",",
        "str:\"neg_handled\",",
        "str:\"v=pos\"",
        ")",
    );
    assert_4way_parity("string_interp_parity", src, expected)
}

#[test]
fn string_interpolation_negative_controls_report_exact_hole_spans() -> TestRes {
    // 1. Unresolved identifier inside `${missing}` -> exact E_RES_UNRESOLVED span on `missing`.
    let unresolved_src = "main() -> Utf8String = \"prefix ${missing}\";\n";
    let compiled_u = compile_source("unresolved.zed", unresolved_src, CompileConfig::default())?;
    assert!(compiled_u.has_errors());
    let missing_start = unresolved_src.find("missing").ok_or("missing offset")?;
    let missing_end = missing_start + "missing".len();
    let res_diag = compiled_u
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_RES_UNRESOLVED")
        .ok_or("expected E_RES_UNRESOLVED diagnostic")?;
    let res_span = res_diag.primary_span().ok_or("missing primary span")?;
    assert_eq!(res_span.start.as_usize(), missing_start);
    assert_eq!(res_span.end.as_usize(), missing_end);

    // 2. Missing `Utf8String(int)` overload -> exact diagnostic on hole `42`.
    let no_ov_src = "main() -> Utf8String = \"n = ${42}\";\n";
    let compiled_no = compile_source("no_ov.zed", no_ov_src, CompileConfig::default())?;
    assert!(compiled_no.has_errors());
    let num_start = no_ov_src.find("42").ok_or("42 offset")?;
    let num_end = num_start + "42".len();
    let ov_diag = compiled_no
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_NO_MATCHING_OVERLOAD" || d.code == "E_TYPE_MISMATCH")
        .ok_or("expected missing-overload or type-mismatch diagnostic")?;
    let ov_span = ov_diag.primary_span().ok_or("missing primary span")?;
    assert_eq!(ov_span.start.as_usize(), num_start);
    assert_eq!(ov_span.end.as_usize(), num_end);

    // 3. `Utf8String(int)` returning non-`Utf8String` -> exact E_TYPE_MISMATCH on hole `42`.
    let bad_ret_src = "Utf8String(x: int) -> int = x;\nmain() -> Utf8String = \"v=${42}\";\n";
    let compiled_br = compile_source("bad_ret.zed", bad_ret_src, CompileConfig::default())?;
    assert!(compiled_br.has_errors());
    let br_start = bad_ret_src.find("42").ok_or("42 offset")?;
    let br_end = br_start + "42".len();
    let br_diag = compiled_br
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_TYPE_MISMATCH")
        .ok_or("expected E_TYPE_MISMATCH on non-Utf8String conversion return")?;
    let br_span = br_diag.primary_span().ok_or("missing primary span")?;
    assert_eq!(br_span.start.as_usize(), br_start);
    assert_eq!(br_span.end.as_usize(), br_end);

    // 4. `any` parameter MUST NOT silently bypass `Utf8String(...)` check.
    let any_src = "f(x: any) -> Utf8String = \"v=${x}\";\n";
    let compiled_any = compile_source("any_hole.zed", any_src, CompileConfig::default())?;
    assert!(
        compiled_any.has_errors(),
        "`any` hole without `Utf8String(any)` must be rejected"
    );

    // 5. Unhandled failure atom inside hole must bubble out and fail return type check.
    let bubble_src = "f(x: Utf8String | #err) -> Utf8String = \"hi ${x}\";\n";
    let compiled_bub = compile_source("bubble_hole.zed", bubble_src, CompileConfig::default())?;
    assert!(
        compiled_bub.has_errors(),
        "unhandled #err inside interpolation hole must fail checking"
    );

    // 6. Empty `${}` and malformed `${1 +}` holes fail syntax validation cleanly.
    for bad_hole in [
        "main() -> Utf8String = \"${}\";\n",
        "main() -> Utf8String = \"${1 +}\";\n",
    ] {
        let compiled = compile_source("bad_hole.zed", bad_hole, CompileConfig::default())?;
        assert!(
            compiled.has_errors(),
            "expected syntax error for {bad_hole}"
        );
    }

    // 7. Structural `--calls` query walks into `${...}` interpolation holes.
    let q = zed_driver::query_source(
        "interp_query.zed",
        "g() -> Utf8String = \"ok\";\nf() -> Utf8String = \"hi ${g()}\";\n",
        &zed_driver::QueryMode::Calls("g".to_owned()),
    )?;
    assert!(
        q.hits.iter().any(|h| h.kind == "incoming_call"),
        "expected query --calls to find `g()` inside string interpolation hole: {:?}",
        q.hits
    );
    Ok(())
}
