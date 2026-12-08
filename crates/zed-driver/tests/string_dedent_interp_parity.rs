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
        "    local Utf8String(s: Utf8String) -> Utf8String = s;\n",
        "    local maker = () -> \"flag=${flag}, cap=${outer}\";\n",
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
        "    local folded = \"tag=${const_tag}!\";\n",
        "    local s1 = greet(\"world\", 7);\n",
        "    local s2 = with_local_and_capture(true, \"box\");\n",
        "    local s3 = (\"val=${maybe_str(true)}\") else #miss -> \"missed\";\n",
        "    local s4 = (\"val=${maybe_str(false)}\") else #miss -> \"missed\";\n",
        "    local s5 = (\"q=${10 div 0}\") else #divByZero -> \"div0\";\n",
        "    local s6 = (\"q=${safe_div(14, 2)}/${safe_div(14, 0)}\") else #divByZero -> \"bubbled\";\n",
        "    local s7 = triple_interp(\"L\", \"R\");\n",
        "    local s8 = \"state=${#ok}/${#warn}\";\n",
        "    local s9 = with_fallible_local_closure(-3);\n",
        "    local s10 = with_fallible_local_closure(5);\n",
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
fn local_single_utf8_string_shadows_outer_overload() -> TestRes {
    // Block-local `local Utf8String(b: bool)` shadows outer Tiers (2)-(4) `Utf8String`,
    // so `${outer}` (`outer: Utf8String`) must fail cleanly with a missing-overload error.
    let shadow_src = concat!(
        "f(flag: bool, outer: Utf8String) -> Utf8String = {\n",
        "    local Utf8String(b: bool) -> Utf8String = if b { \"yes\" } else { \"no\" };\n",
        "    \"flag=${flag}, cap=${outer}\"\n",
        "};\n",
    );
    let compiled_sh = compile_source("shadow_utf8.zed", shadow_src, CompileConfig::default())?;
    assert!(
        compiled_sh.has_errors(),
        "block-local Utf8String(bool) must shadow outer Utf8String and reject Utf8String hole"
    );
    let outer_start = shadow_src.find("${outer}").ok_or("outer hole offset")? + 2;
    let outer_end = outer_start + "outer".len();
    let sh_diag = compiled_sh
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_TYPE_MISMATCH")
        .ok_or_else(|| {
            format!(
                "expected E_TYPE_MISMATCH on shadowed Utf8String hole, got: {:?}",
                compiled_sh.diagnostics.as_slice()
            )
        })?;
    let sh_span = sh_diag.primary_span().ok_or("missing primary span")?;
    assert_eq!(sh_span.start.as_usize(), outer_start);
    assert_eq!(sh_span.end.as_usize(), outer_end);
    Ok(())
}

#[test]
fn atom_only_interp_conversion_4way_differential_parity() -> TestRes {
    let src = concat!(
        "Utf8String(x: int) -> #bad = #bad;\n",
        "always_bad() -> #bad = \"prefix${1}\";\n",
        "main() -> Utf8String = always_bad() else #bad -> \"caught_bad\";\n",
    );
    assert_4way_parity("atom_only_interp_parity", src, "str:\"caught_bad\"")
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

    // 2. Missing `Utf8String((int, int))` overload -> exact `E_TYPE_MISMATCH` on hole `(4, 2)`.
    let no_ov_src = "main() -> Utf8String = \"n = ${(4, 2)}\";\n";
    let compiled_no = compile_source("no_ov.zed", no_ov_src, CompileConfig::default())?;
    assert!(compiled_no.has_errors());
    let num_start = no_ov_src.find("(4, 2)").ok_or("tuple offset")?;
    let num_end = num_start + "(4, 2)".len();
    let ov_diag = compiled_no
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_TYPE_MISMATCH")
        .ok_or("expected exact E_TYPE_MISMATCH diagnostic on hole `(4, 2)`")?;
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

    // 4. `any` parameter MUST NOT silently bypass `Utf8String(...)` check -> exact E_TYPE_MISMATCH on `x`.
    let any_src = "f(x: any) -> Utf8String = \"v=${x}\";\n";
    let compiled_any = compile_source("any_hole.zed", any_src, CompileConfig::default())?;
    assert!(compiled_any.has_errors());
    let any_x_start = any_src.find("${x}").ok_or("${x} offset")? + 2;
    let any_x_end = any_x_start + 1;
    let any_diag = compiled_any
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_TYPE_MISMATCH")
        .ok_or("expected exact E_TYPE_MISMATCH on `any` hole")?;
    let any_span = any_diag.primary_span().ok_or("missing primary span")?;
    assert_eq!(any_span.start.as_usize(), any_x_start);
    assert_eq!(any_span.end.as_usize(), any_x_end);

    // 5. Unhandled failure atom inside hole must bubble out -> exact E_UNHANDLED_FAILURE on string expr.
    let bubble_src = "f(x: Utf8String | #err) -> Utf8String = \"hi ${x}\";\n";
    let compiled_bub = compile_source("bubble_hole.zed", bubble_src, CompileConfig::default())?;
    assert!(compiled_bub.has_errors());
    let bub_lit = "\"hi ${x}\"";
    let bub_start = bubble_src.find(bub_lit).ok_or("bubble lit offset")?;
    let bub_end = bub_start + bub_lit.len();
    let bub_diag = compiled_bub
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_UNHANDLED_FAILURE")
        .ok_or("expected exact E_UNHANDLED_FAILURE on unhandled #err hole")?;
    let bub_span = bub_diag.primary_span().ok_or("missing primary span")?;
    assert_eq!(bub_span.start.as_usize(), bub_start);
    assert_eq!(bub_span.end.as_usize(), bub_end);

    // 6. Empty `${}` and malformed `${1 +}` holes emit exact E_SYN_UNEXPECTED_TOKEN at `}`.
    let empty_hole = "main() -> Utf8String = \"${}\";\n";
    let compiled_empty = compile_source("empty_hole.zed", empty_hole, CompileConfig::default())?;
    assert!(compiled_empty.has_errors());
    let empty_close = empty_hole.find('}').ok_or("empty } offset")?;
    let empty_diag = compiled_empty
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_SYN_UNEXPECTED_TOKEN")
        .ok_or("expected exact E_SYN_UNEXPECTED_TOKEN for empty `${}`")?;
    let empty_span = empty_diag.primary_span().ok_or("missing primary span")?;
    assert_eq!(empty_span.start.as_usize(), empty_close);
    assert_eq!(empty_span.end.as_usize(), empty_close + 1);

    let bad_expr_hole = "main() -> Utf8String = \"${1 +}\";\n";
    let compiled_bad = compile_source("bad_hole.zed", bad_expr_hole, CompileConfig::default())?;
    assert!(compiled_bad.has_errors());
    let bad_close = bad_expr_hole.find('}').ok_or("bad } offset")?;
    let bad_diag = compiled_bad
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code == "E_SYN_UNEXPECTED_TOKEN")
        .ok_or("expected exact E_SYN_UNEXPECTED_TOKEN for malformed `${1 +}`")?;
    let bad_span = bad_diag.primary_span().ok_or("missing primary span")?;
    assert_eq!(bad_span.start.as_usize(), bad_close);
    assert_eq!(bad_span.end.as_usize(), bad_close);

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

#[test]
fn multi_unit_string_interp_mangled_local_utf8_4way_parity_and_isolation() -> TestRes {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};
    use zed_driver::{PackageConfig, compile_workspace_file, run_workspace_jit};

    static SEQ: AtomicU64 = AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "zed_multi_unit_interp_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;

    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("fmt.zed"),
        concat!(
            "local Utf8String(x: int) -> Utf8String = if x == 7 { \"seven\" } else { \"other\" };\n",
            "local bump(n: int) -> int = n + 1;\n",
            "render(name: Utf8String, x: int) -> Utf8String = \"hi ${name}: val=${bump(x)}\";\n",
            "nested(x: int) -> Utf8String = \"out[${\"in(${x})\"}]\";\n",
            "dedented(x: int) -> Utf8String = \"\"\"\n",
            "    cost=\\$${x}\n",
            "    \"\"\";\n",
            "esc_and_adj(a: int, b: int) -> Utf8String = \"${a}${b}\\n\\r\\t\\0\\\\\\\"\\u{0001}\";\n",
            "bidi_nfc(s: Utf8String) -> Utf8String = \"\\u{202E}e\\u{0301}${s}\";\n",
            "local fail() -> #boom = #boom;\n",
            "render_fail() -> #boom = \"val=${fail()}\";\n",
        ),
    )?;
    fs::write(
        dir.join("plain.zed"),
        concat!(
            "echo(s: Utf8String) -> Utf8String = \"plain=${s}\";\n",
            "echo2(s: Utf8String) -> Utf8String = \"${s}\";\n",
            "plain_fail() -> #boom = \"val=${#boom}\";\n",
            "block_local_flag(flag: bool) -> Utf8String = {\n",
            "    local Utf8String(b: bool) -> Utf8String = if b { \"yes\" } else { \"no\" };\n",
            "    \"flag=${flag}\"\n",
            "};\n",
        ),
    )?;
    fs::write(dir.join("alias_types.zed"), "type BotAlias = Never;\n")?;
    fs::write(
        dir.join("never_alias.zed"),
        concat!(
            "import alias_types.{BotAlias};\n",
            "type BotDia = BotAlias | BotAlias;\n",
            "local Utf8String(_n: BotDia) -> Utf8String = \"bot\";\n",
            "render_bot(s: Utf8String) -> Utf8String = \"bot=${s}\";\n",
            "alias_fail() -> Utf8String | #boom = \"val=${#boom}\";\n",
        ),
    )?;
    fs::write(
        dir.join("atom_fmt.zed"),
        concat!(
            "local Utf8String(_e: #boom) -> Utf8String = \"caught_atom\";\n",
            "catch_atom() -> Utf8String = \"a=${#boom}\";\n",
        ),
    )?;
    fs::write(
        dir.join("ushout.zed"),
        concat!(
            "local Utf8String(_v: bool | Utf8String, tag: Utf8String = \"?\") -> Utf8String = tag;\n",
            "ask(s: Utf8String) -> Utf8String = \"${s}\";\n",
            "ask_bool(b: bool) -> Utf8String = \"${b}\";\n",
        ),
    )?;
    fs::write(
        dir.join("wide_alias.zed"),
        concat!(
            "type Wide = bool | Utf8String;\n",
            "local Utf8String(_v: Wide) -> Utf8String = \"WIDE\";\n",
            "render_wide(s: Utf8String) -> Utf8String = \"${s}\";\n",
        ),
    )?;
    let main_p = dir.join("main.zed");
    fs::write(
        &main_p,
        concat!(
            "import fmt.{render, nested, dedented, esc_and_adj, bidi_nfc, render_fail};\n",
            "import plain.{echo, echo2, plain_fail, block_local_flag};\n",
            "import never_alias.{render_bot, alias_fail};\n",
            "import atom_fmt.{catch_atom};\n",
            "import ushout.{ask, ask_bool};\n",
            "import wide_alias.{render_wide};\n",
            "Utf8String(x: int) -> Utf8String = if x == 7 { \"ENTRY_WRONG\" } else { \"entry\" };\n",
            "main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = (\n",
            "    render(\"zed\", 6),\n",
            "    nested(7),\n",
            "    dedented(7),\n",
            "    esc_and_adj(7, 8),\n",
            "    bidi_nfc(\"ok\"),\n",
            "    echo(\"ok\"),\n",
            "    echo2(\"id\"),\n",
            "    block_local_flag(true),\n",
            "    render_bot(\"ok\"),\n",
            "    ask(\"hi\"),\n",
            "    ask_bool(true),\n",
            "    render_wide(\"hello\"),\n",
            "    \"entry=${7}\",\n",
            "    render_fail() else #boom -> \"fmt_boom\",\n",
            "    plain_fail() else #boom -> \"plain_boom\",\n",
            "    alias_fail() else #boom -> \"alias_boom\",\n",
            "    catch_atom()\n",
            ");\n",
        ),
    )?;

    let ws_compiled = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(
        !ws_compiled.has_errors(),
        "multi-unit StringInterp compile failed:\n{}",
        ws_compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let expected = concat!(
        "tuple:(",
        "str:\"hi zed: val=seven\",",
        "str:\"out[in(seven)]\",",
        "str:\"cost=$seven\",",
        "str:\"sevenother\\n\\r\\t\\0\\\\\\\"\\u{1}\",",
        "str:\"\\u{202e}e\\u{301}ok\",",
        "str:\"plain=ok\",",
        "str:\"id\",",
        "str:\"flag=yes\",",
        "str:\"bot=ok\",",
        "str:\"hi\",",
        "str:\"?\",",
        "str:\"hello\",",
        "str:\"entry=ENTRY_WRONG\",",
        "str:\"fmt_boom\",",
        "str:\"plain_boom\",",
        "str:\"alias_boom\",",
        "str:\"a=caught_atom\"",
        ")",
    );
    let run = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run.live_objects, 0);
    assert_eq!(run.canonical, expected);

    let linked = ws_compiled
        .linked_source
        .as_deref()
        .ok_or("expected linked source for multi-unit workspace")?;
    assert_4way_parity("multi_unit_interp_linked", linked, expected)?;

    // Single-unit vs linked multi-unit specificity parity:
    // a broader user union `bool | Utf8String` MUST NOT displace builtin `Utf8String(Utf8String)`.
    let single_src = concat!(
        "local Utf8String(_v: bool | Utf8String, tag: Utf8String = \"?\") -> Utf8String = tag;\n",
        "render(s: Utf8String) -> Utf8String = \"${s}\";\n",
        "main() -> (Utf8String, Utf8String) = (render(\"hello\"), \"${true}\");\n",
    );
    assert_4way_parity(
        "single_unit_wide_utf8_specificity",
        single_src,
        "tuple:(str:\"hello\",str:\"?\")",
    )?;

    // Negative isolation control: non-entry unit lacking `Utf8String((int, int))` MUST NOT
    // silently capture entry unit's `Utf8String((int, int))` after linking (pin exact code, file, span).
    let leak_src = "bad(x: (int, int)) -> Utf8String = \"leak=${x}\";\n";
    fs::write(dir.join("leak.zed"), leak_src)?;
    let leak_main = dir.join("leak_main.zed");
    fs::write(
        &leak_main,
        concat!(
            "import leak.{bad};\n",
            "Utf8String(x: (int, int)) -> Utf8String = \"captured\";\n",
            "main() -> Utf8String = bad((1, 2));\n",
        ),
    )?;
    let leak_ws = compile_workspace_file(&leak_main, PackageConfig::default())?;
    assert!(
        leak_ws.has_errors(),
        "non-entry unit must not capture entry unit's Utf8String((int, int))"
    );
    let leak_diag = leak_ws.render_diagnostics(zed_driver::DiagFormat::Plain);
    let leak_err = leak_ws
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_TYPE_MISMATCH")
        .ok_or_else(|| {
            format!("expected E_TYPE_MISMATCH on isolated non-entry unit, got:\n{leak_diag}")
        })?;
    let leak_span = leak_err.primary_span().ok_or("missing leak primary span")?;
    let leak_sf = leak_ws
        .workspace
        .as_ref()
        .ok_or("missing loaded workspace")?
        .sources
        .get(leak_span.file)
        .ok_or("missing leak source file")?;
    assert!(
        leak_sf.name().ends_with("leak.zed"),
        "diagnostic file must be leak.zed, got `{}`",
        leak_sf.name()
    );
    let leak_x_start = leak_src.find("${x}").ok_or("missing ${x}")? + 2;
    assert_eq!(leak_span.start.as_usize(), leak_x_start);
    assert_eq!(leak_span.end.as_usize(), leak_x_start + 1);

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn entry_unit_shadowed_never_alias_does_not_hijack_interp_bottom_shim() -> TestRes {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};
    use zed_driver::{PackageConfig, compile_workspace_file, run_workspace_jit};

    static SEQ: AtomicU64 = AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "zed_never_shadow_interp_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;

    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("helper.zed"),
        concat!(
            "local Utf8String(x: int) -> Utf8String = if x == 7 { \"seven\" } else { \"other\" };\n",
            "local fail() -> #boom = #boom;\n",
            "render_int(x: int) -> Utf8String = \"n=${x}\";\n",
            "render_fail() -> #boom = \"v=${fail()}\";\n",
        ),
    )?;
    let main_p = dir.join("main.zed");
    fs::write(
        &main_p,
        concat!(
            "import helper.{render_int, render_fail};\n",
            "type Never = int;\n",
            "use_shadow(v: Never) -> int = v + 1;\n",
            "main() -> (int, Utf8String, Utf8String) = (\n",
            "    use_shadow(41),\n",
            "    render_int(7),\n",
            "    render_fail() else #boom -> \"caught\"\n",
            ");\n",
        ),
    )?;

    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "entry `type Never = int` must not hijack synthesized bottom shim:\n{}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let expected = "tuple:(int:42,str:\"n=seven\",str:\"caught\")";
    let run = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run.live_objects, 0);
    assert_eq!(run.canonical, expected);
    let linked = ws
        .linked_source
        .as_deref()
        .ok_or("expected linked source for Never-shadow workspace")?;
    assert_4way_parity("shadowed_never_interp_linked", linked, expected)?;

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn exact_utf8_string_overload_matches_single_and_multi_unit_ambiguity() -> TestRes {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};
    use zed_driver::{PackageConfig, compile_workspace_file};

    let exact_body = concat!(
        "local Utf8String(s: Utf8String) -> Utf8String = s ++ \"!\";\n",
        "exclaim(s: Utf8String) -> Utf8String = \"${s}\";\n",
    );
    let single_src = format!("{exact_body}main() -> Utf8String = exclaim(\"boom\");\n");
    let single_unit = compile_source(
        "exact_utf8_single.zed",
        &single_src,
        CompileConfig::default(),
    )?;
    assert!(
        single_unit.has_errors()
            && single_unit
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == "E_AMBIGUOUS_CALL"),
        "single-file exact Utf8String(Utf8String) must emit E_AMBIGUOUS_CALL, got:\n{}",
        single_unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );

    static SEQ: AtomicU64 = AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "zed_exact_utf8_parity_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(dir.join("shout.zed"), exact_body)?;
    let main_p = dir.join("main.zed");
    fs::write(
        &main_p,
        "import shout.{exclaim};\nmain() -> Utf8String = exclaim(\"boom\");\n",
    )?;
    let multi_ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(
        multi_ws.has_errors()
            && multi_ws
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == "E_AMBIGUOUS_CALL"),
        "multi-unit exact Utf8String(Utf8String) must match single-file E_AMBIGUOUS_CALL, got:\n{}",
        multi_ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );

    // Aliased exact `Utf8String` overload (`StrAlias2 = StrAlias | Utf8String`) also matches single-file ambiguity.
    let alias_single_src = concat!(
        "type StrAlias = Utf8String;\n",
        "type StrAlias2 = StrAlias | Utf8String;\n",
        "local Utf8String(s: StrAlias2) -> Utf8String = s ++ \"!\";\n",
        "exclaim_alias(s: Utf8String) -> Utf8String = \"${s}\";\n",
        "main() -> Utf8String = exclaim_alias(\"boom\");\n",
    );
    let alias_single = compile_source(
        "alias_utf8_single.zed",
        alias_single_src,
        CompileConfig::default(),
    )?;
    assert!(
        alias_single
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_AMBIGUOUS_CALL")
    );
    fs::write(dir.join("alias_types.zed"), "type StrAlias = Utf8String;\n")?;
    fs::write(
        dir.join("alias_shout.zed"),
        concat!(
            "import alias_types.{StrAlias};\n",
            "type StrAlias2 = StrAlias | Utf8String;\n",
            "local Utf8String(s: StrAlias2) -> Utf8String = s ++ \"!\";\n",
            "exclaim_alias(s: Utf8String) -> Utf8String = \"${s}\";\n",
        ),
    )?;
    let alias_main = dir.join("alias_main.zed");
    fs::write(
        &alias_main,
        "import alias_shout.{exclaim_alias};\nmain() -> Utf8String = exclaim_alias(\"boom\");\n",
    )?;
    let alias_multi = compile_workspace_file(&alias_main, PackageConfig::default())?;
    assert!(
        alias_multi
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_AMBIGUOUS_CALL"),
        "multi-unit aliased Utf8String must match single-file E_AMBIGUOUS_CALL, got:\n{}",
        alias_multi.render_diagnostics(zed_driver::DiagFormat::Plain)
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn merged_imported_and_local_utf8_overloads_preserve_parity() -> TestRes {
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};
    use zed_driver::{PackageConfig, compile_workspace_file, run_workspace_jit};

    static SEQ: AtomicU64 = AtomicU64::new(0);
    let dir = std::env::temp_dir().join(format!(
        "zed_merged_utf8_interp_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;

    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("shared_fmt.zed"),
        concat!(
            "struct Tag { id: int }\n",
            "Utf8String(t: Tag) -> Utf8String = if t.id == 1 { \"T1\" } else { \"TX\" };\n",
        ),
    )?;
    fs::write(
        dir.join("unit_a.zed"),
        concat!(
            "import shared_fmt.{Tag, Utf8String};\n",
            "local Utf8String(x: int) -> Utf8String = if x == 7 { \"SEVEN\" } else { \"INT\" };\n",
            "fmt_a(t: Tag, x: int) -> Utf8String = \"a=${t}:${x}\";\n",
        ),
    )?;
    fs::write(
        dir.join("unit_b.zed"),
        concat!(
            "import shared_fmt.{Tag, Utf8String};\n",
            "local Utf8String(b: bool) -> Utf8String = if b { \"YES\" } else { \"NO\" };\n",
            "fmt_b(t: Tag, b: bool) -> Utf8String = \"b=${t}:${b}\";\n",
        ),
    )?;
    let main_p = dir.join("main.zed");
    fs::write(
        &main_p,
        concat!(
            "import shared_fmt.{Tag};\n",
            "import unit_a.{fmt_a};\n",
            "import unit_b.{fmt_b};\n",
            "main() -> (Utf8String, Utf8String) = (fmt_a(Tag(id: 1), 7), fmt_b(Tag(id: 2), true));\n",
        ),
    )?;

    let ws = compile_workspace_file(&main_p, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "merged imported+local Utf8String workspace failed:\n{}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let expected = "tuple:(str:\"a=T1:SEVEN\",str:\"b=TX:YES\")";
    let run = run_workspace_jit(
        &main_p,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(run.live_objects, 0);
    assert_eq!(run.canonical, expected);
    let linked = ws
        .linked_source
        .as_deref()
        .ok_or("expected linked source for merged Utf8String workspace")?;
    assert_4way_parity("merged_utf8_interp_linked", linked, expected)?;

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
