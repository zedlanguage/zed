//! Adversarial panic, ICE, stack-overflow, and DoS fuzz audit across the full
//! `zedc` compiler pipeline (`parse -> resolve -> check -> elab -> stage -> opt`)
//! and the entire `zed-diag` diagnostic catalog.

use zed_diag::{
    DiagDoc, DiagnosticFixPlan, Label, RepairOption, RepairSafety, Severity, TextEdit, all_rules,
    lookup_rule, render_ansi, render_json, render_plain,
};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode, format_source_with_mode};
use zed_span::{BytePos, SourceMap, Span};
use zed_syntax::SyntaxMode;

fn run_pipeline_no_panic(name: &str, src: &str) {
    if let Ok(unit) =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)
    {
        let _plain = unit.render_diagnostics(DiagFormat::Plain);
        let _json = unit.render_diagnostics(DiagFormat::Json);
    }
    let _ = format_source_with_mode(name, src, SyntaxMode::DotAssign);
}

#[test]
fn fuzz_01_deeply_nested_constructs_never_stack_overflow_or_panic() {
    let depths = [150usize, 500, 1500];
    for &d in &depths {
        // 1. Nested parentheses
        let parens = format!("f() -> int = {}1{};", "(".repeat(d), ")".repeat(d));
        run_pipeline_no_panic("nested_parens.zed", &parens);

        // 2. Nested blocks
        let blocks = format!("f() -> int = {}1{};", "{ ".repeat(d), " }".repeat(d));
        run_pipeline_no_panic("nested_blocks.zed", &blocks);

        // 3. Nested tuples
        let tuples = format!("f() -> int = {}1{};", "(0, ".repeat(d), ")".repeat(d));
        run_pipeline_no_panic("nested_tuples.zed", &tuples);

        // 4. Nested records
        let records = format!("f() -> int = {}1{};", "{ a: ".repeat(d), " }".repeat(d));
        run_pipeline_no_panic("nested_records.zed", &records);

        // 5. Nested arrays
        let arrays = format!("f() -> int = {}1{};", "[".repeat(d), "]".repeat(d));
        run_pipeline_no_panic("nested_arrays.zed", &arrays);

        // 6. Nested types (parens, arrays, functions, unions)
        let ty_parens = format!("type T = {}int{};", "(".repeat(d), ")".repeat(d));
        run_pipeline_no_panic("nested_ty_parens.zed", &ty_parens);
        let ty_arr = format!("type T = {}int{};", "[".repeat(d), "]".repeat(d));
        run_pipeline_no_panic("nested_ty_arr.zed", &ty_arr);
        let ty_fn = format!("type T = {}int;", "int -> ".repeat(d));
        run_pipeline_no_panic("nested_ty_fn.zed", &ty_fn);
        let ty_union = format!("type T = int{};", " | int".repeat(d));
        run_pipeline_no_panic("nested_ty_union.zed", &ty_union);

        // 7. Nested if/else and chained else-if
        let nested_if = format!(
            "f(b: bool) -> int = {}1{};",
            "if b { ".repeat(d),
            " } else { 0 }".repeat(d)
        );
        run_pipeline_no_panic("nested_if.zed", &nested_if);
        let chained_if = format!(
            "f(b: bool) -> int = if b {{ 0 }}{} else {{ 1 }};",
            " else if b { 0 }".repeat(d)
        );
        run_pipeline_no_panic("chained_if.zed", &chained_if);

        // 8. Nested match and nested else arms
        let nested_match = format!(
            "f(x: int) -> int = {}x{};",
            "match x { _ -> ".repeat(d),
            " }".repeat(d)
        );
        run_pipeline_no_panic("nested_match.zed", &nested_match);
        let nested_else = format!(
            "f(x: int | #err) -> int = {}0{};",
            "(x else #err -> ".repeat(d),
            ")".repeat(d)
        );
        run_pipeline_no_panic("nested_else.zed", &nested_else);

        // 9. Nested loops
        let nested_loop = format!(
            "f() -> int = {}0{};",
            "loop { initial .a = 0; while false; a' = ".repeat(d),
            "; }.a".repeat(d)
        );
        run_pipeline_no_panic("nested_loop.zed", &nested_loop);

        // 10. Nested comments (balanced and unbalanced)
        let bal_comment = format!("{} ok {} f() -> int = 1;", "/* ".repeat(d), " */".repeat(d));
        run_pipeline_no_panic("nested_comment_bal.zed", &bal_comment);
        let unbal_comment = format!("{} f() -> int = 1;", "/* ".repeat(d));
        run_pipeline_no_panic("nested_comment_unbal.zed", &unbal_comment);

        // 11. Nested unary, binary, postfix, patterns
        let unary = format!("f() -> int = {}1;", "-".repeat(d));
        run_pipeline_no_panic("nested_unary.zed", &unary);
        let binary = format!("f() -> int = 1{};", " + 1".repeat(d));
        run_pipeline_no_panic("nested_binary.zed", &binary);
        let postfix = format!("f(x: int) -> int = x{};", ".a".repeat(d));
        run_pipeline_no_panic("nested_postfix.zed", &postfix);
        let pat = format!(
            "f(x: int) -> int = match x {{ {}y{} -> 0 }};",
            "(".repeat(d),
            ")".repeat(d)
        );
        run_pipeline_no_panic("nested_pat.zed", &pat);
    }

    // 12. Deeply nested interpolated strings & triple-quoted strings (depth 150, 400)
    for &d in &[150usize, 400] {
        let interp = format!(
            "f() -> Utf8String = {}\"x\"{};",
            "\"a${".repeat(d),
            "}\"".repeat(d)
        );
        run_pipeline_no_panic("nested_interp.zed", &interp);
        let tq = format!(
            "f() -> Utf8String = {}\"\"\"x\"\"\"{};",
            "\"\"\"a${".repeat(d),
            "}\"\"\"".repeat(d)
        );
        run_pipeline_no_panic("nested_triple_interp.zed", &tq);
    }

    // 13. Deeply nested grammar / regex blocks
    for &d in &[150usize, 500] {
        let gram = format!(
            "grammar G {{ start = {}\"a\"{}; }}",
            "(".repeat(d),
            ")".repeat(d)
        );
        run_pipeline_no_panic("nested_grammar.zed", &gram);
        let gram_alt = format!("grammar G {{ start = \"a\"{}; }}", " | \"b\"".repeat(d));
        run_pipeline_no_panic("wide_grammar.zed", &gram_alt);
    }
}

#[test]
fn fuzz_02_extreme_and_malformed_numeric_literals() {
    let huge_int = "9".repeat(10_000);
    let cases: Vec<(&str, String)> = vec![
        ("huge_int.zed", format!("f() -> int = {huge_int};")),
        ("neg_huge_int.zed", format!("f() -> int = -{huge_int};")),
        (
            "huge_exp_pos.zed",
            "f() -> f64 = 1e999999999999999999999;".into(),
        ),
        (
            "huge_exp_neg.zed",
            "f() -> f64 = 1e-999999999999999999999;".into(),
        ),
        (
            "tiny_frac_huge_exp.zed",
            format!("f() -> f64 = 0.{}1e999999999;", "0".repeat(2000)),
        ),
        ("malformed_hex.zed", "f() -> int = 0x;".into()),
        ("malformed_bin.zed", "f() -> int = 0b2;".into()),
        ("malformed_oct.zed", "f() -> int = 0o9;".into()),
        ("malformed_exp.zed", "f() -> f64 = 1e+;".into()),
        ("malformed_dots.zed", "f() -> f64 = 1..2..3;".into()),
        (
            "malformed_hex_float.zed",
            "f() -> f64 = 0x1p999999999999;".into(),
        ),
        (
            "boundary_low_floats.zed",
            "f(a: f4e2m1, b: f128, c: e8m0, d: i1, e: u1, g: t1_58) -> f128 = b;".into(),
        ),
        (
            "unit_huge_exp.zed",
            "f() -> f64 [m^999999999999] = 1.0;".into(),
        ),
        (
            "unit_neg_huge_exp.zed",
            "f() -> f64 [m^-999999999999] = 1.0;".into(),
        ),
        ("unit_zero_den.zed", "f() -> f64 [m^(1/0)] = 1.0;".into()),
        ("rat_div_zero.zed", "f() -> rat = 1 / 0;".into()),
        ("rat_zero_zero.zed", "f() -> rat = 0 / 0;".into()),
        ("rat_neg_zero.zed", "f() -> rat = 1 / -0;".into()),
    ];
    for (name, src) in &cases {
        run_pipeline_no_panic(name, src);
    }
}

#[test]
fn fuzz_03_adversarial_utf8_delimiters_cycles_and_constraints() {
    let huge_ident = "a".repeat(10_000);
    let wide_union_iv = (0..200)
        .map(|i| format!("int[{}..{}]", i * 10, i * 10 + 5))
        .collect::<Vec<_>>()
        .join(" | ");
    let cases: Vec<(&str, String)> = vec![
        ("null_bytes.zed", "f() -> int = \0 1 \0;".into()),
        (
            "bidi_override.zed",
            "f() -> Utf8String = \"\u{202E}abc\u{2066}def\u{2069}\";".into(),
        ),
        (
            "control_chars.zed",
            "f() -> int = \x01\x02\x07\x08\x1B\x7F 1;".into(),
        ),
        ("trunc_escape_1.zed", "f() -> Utf8String = \"\\".into()),
        ("trunc_escape_2.zed", "f() -> Utf8String = \"\\u{\";".into()),
        (
            "bad_unicode_esc.zed",
            "f() -> Utf8String = \"\\u{FFFFFFFF}\\u{D800}\";".into(),
        ),
        (
            "unterm_triple.zed",
            "f() -> Utf8String = \"\"\"unterminated ${1 + 2".into(),
        ),
        (
            "unbal_open.zed",
            format!("f() -> int = {};", "(".repeat(1000)),
        ),
        (
            "unbal_close.zed",
            format!("f() -> int = {};", ")".repeat(1000)),
        ),
        (
            "mixed_delims.zed",
            format!("f() -> int = {};", "([}])".repeat(300)),
        ),
        ("huge_ident.zed", format!("{huge_ident}() -> int = 1;")),
        (
            "dup_fields.zed",
            "struct S { a: int, a: int, a: f64 }".into(),
        ),
        ("dup_params.zed", "f(x: int, x: int) -> int = x;".into()),
        ("dup_funcs.zed", "f() -> int = 1; f() -> int = 2;".into()),
        (
            "cyclic_type_1.zed",
            "type A = B; type B = A; f(x: A) -> B = x;".into(),
        ),
        (
            "cyclic_type_2.zed",
            "type R = [R]; f(x: R) -> R = x;".into(),
        ),
        (
            "mutual_rec_no_base.zed",
            "f(x: int) -> int = g(x); g(x: int) -> int = f(x);".into(),
        ),
        (
            "contradictory_where.zed",
            "f(x: int) -> int where x > 0 && x < 0 = x;".into(),
        ),
        (
            "wide_interval_union.zed",
            format!("type W = {wide_union_iv}; f(x: W) -> W = x;"),
        ),
        (
            "inverted_huge_range.zed",
            "type Bad = int[999999999999999999999999..-999999999999999999999999];".into(),
        ),
    ];
    for (name, src) in &cases {
        run_pipeline_no_panic(name, src);
    }

    // Deterministic pseudo-random token mutation sweep (300 programs).
    let tokens = [
        "f", "g", "x", "y", "(", ")", "{", "}", "[", "]", "<", ">", ":", ";", ",", ".", "..", "->",
        "=", "==", "!=", "+", "-", "*", "/", "|", "&", "#", "?", "!", "if", "else", "then",
        "match", "loop", "while", "initial", "type", "struct", "import", "where", "int", "f64",
        "bool", "0", "1", "\"hi\"", "\"${x}\"", "/* */", "\n", "\0", "\u{202E}",
    ];
    let mut seed: u64 = 0x5eed_cafe_1234_5678;
    for case_idx in 0..300 {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let len = 8 + ((seed >> 32) as usize % 48);
        let mut src = String::new();
        for _ in 0..len {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            let tok = tokens[((seed >> 33) as usize) % tokens.len()];
            src.push_str(tok);
            src.push(' ');
        }
        run_pipeline_no_panic(&format!("rand_{case_idx}.zed"), &src);
    }
}

#[test]
fn fuzz_04_all_diag_catalog_codes_render_cleanly_in_plain_json_and_fix_plan() {
    let rules = all_rules();
    assert!(
        rules.len() >= 380,
        "expected full diagnostic catalog (>= 380 rules), got {}",
        rules.len()
    );
    let mut sources = SourceMap::new();
    let fid = sources
        .add_file("catalog_probe.zed", "f(x: int) -> int = x + 1;\n")
        .expect("add_file");
    let valid_span = Span::new(fid, BytePos(0), BytePos(10));

    let mut docs = Vec::with_capacity(rules.len());
    for rule in rules {
        assert!(!rule.code.is_empty(), "empty rule code");
        assert!(!rule.title.is_empty(), "empty title for {}", rule.code);
        assert!(!rule.summary.is_empty(), "empty summary for {}", rule.code);
        assert_eq!(
            lookup_rule(rule.code).map(|r| r.code),
            Some(rule.code),
            "lookup_rule round-trip failed for {}",
            rule.code
        );
        let mut doc = DiagDoc::new(Severity::Error, rule.code, valid_span, rule.title);
        doc.labels.push(Label::primary(valid_span, rule.summary));
        doc.repairs.push(RepairOption {
            description: format!("probe repair for {}", rule.code),
            safety: RepairSafety::FormatOnly,
            edits: vec![TextEdit {
                span: valid_span,
                replacement: "f(x: int)".into(),
            }],
        });
        let plain = render_plain(&doc, &sources);
        let ansi = render_ansi(&doc, &sources);
        let json = render_json(&doc, &sources);
        assert!(plain.contains(rule.code), "plain missing {}", rule.code);
        assert!(ansi.contains(rule.code), "ansi missing {}", rule.code);
        assert!(json.contains(rule.code), "json missing {}", rule.code);
        docs.push(doc);
    }
    let plan = DiagnosticFixPlan::from_diagnostics(&docs, RepairSafety::FormatOnly);
    assert_eq!(plan.entries.len(), rules.len());
    let plan_plain = plan.render_plain(&sources);
    let plan_json = plan.render_json(&sources);
    assert!(!plan_plain.is_empty() && plan_json.starts_with('{') && plan_json.ends_with('}'));
}

#[test]
fn fuzz_05_nested_widening_loops_stay_linear_not_exponential() {
    for &d in &[20usize, 50, 100] {
        let widen = format!(
            "f() -> int = {}\"x\"{};\n",
            "loop { initial .a = 0; while false; a' = ".repeat(d),
            "; }.a".repeat(d)
        );
        run_pipeline_no_panic("widen_loop.zed", &widen);
    }
    let deep_err = format!(
        "f() -> int = {}0{};\n",
        "loop { initial .a = 0; while false; a' = ".repeat(150),
        "; }.a".repeat(150)
    );
    run_pipeline_no_panic("repro_loop_150.zed", &deep_err);
    let cyc_widen = "f() -> int = loop { initial .a = 0; initial .b: int = 1; while a < 5; tmp = a + b; tmp2 = tmp + 1; a' = tmp2; b' = a + 1; }.a;
";
    run_pipeline_no_panic("cyc_widen.zed", cyc_widen);
}

#[test]
fn fuzz_06_type_alias_diamond_never_blows_up_zir_lowering_or_printing() {
    for &d in &[15usize, 25, 40] {
        let mut tup = String::from("type T0 = (int, int);\n");
        let mut rec = String::from("type R0 = { a: int, b: int };\n");
        let mut uni = String::from("type U0 = #a | #b;\n");
        for i in 1..=d {
            tup.push_str(&format!("type T{i} = (T{}, T{});\n", i - 1, i - 1));
            rec.push_str(&format!(
                "type R{i} = {{ a: R{}, b: R{} }};\n",
                i - 1,
                i - 1
            ));
            uni.push_str(&format!(
                "type U{i} = (U{}, #t{i}) | (U{}, #u{i});\n",
                i - 1,
                i - 1
            ));
        }
        let tup_ok = format!("{tup}f(x: T{d}) -> int = 0;\n");
        run_pipeline_no_panic("type_diamond_tup.zed", &tup_ok);
        let tup_mismatch = format!("{tup}f(x: T{d}) -> int = x;\n");
        run_pipeline_no_panic("type_diamond_mismatch.zed", &tup_mismatch);
        let rec_ok = format!("{rec}f(x: R{d}) -> int = 0;\n");
        run_pipeline_no_panic("type_diamond_rec.zed", &rec_ok);
        let uni_ok = format!("{uni}f(x: U{d}) -> int = 0;\n");
        run_pipeline_no_panic("type_diamond_uni.zed", &uni_ok);
        if d == 15 {
            // T9 has 2047 ZirType nodes (just under MAX_ZIR_TYPE_NODES = 2048),
            // so [[T9]], {int -> T9}, and (T9) -> int trip the Unary/Map/Arrow caps.
            let unary_ok = format!("{tup}f(x: [[T9]]) -> int = 0;\n");
            run_pipeline_no_panic("type_diamond_arr.zed", &unary_ok);
            let map_ok = format!("{tup}f(x: {{int -> T9}}) -> int = 0;\n");
            run_pipeline_no_panic("type_diamond_map.zed", &map_ok);
            let fn_ok = format!("{tup}f(g: (T9) -> int) -> int = 0;\n");
            run_pipeline_no_panic("type_diamond_fn.zed", &fn_ok);
        }
    }
}

#[test]
fn fuzz_07_repeated_squaring_bigint_and_opt_edge_cases_stay_bounded() {
    for &steps in &[30usize, 100] {
        let mut src = String::from("main() -> int = {\n  a0 = 2;\n");
        for i in 1..steps {
            src.push_str(&format!("  a{i} = a{} * a{};\n", i - 1, i - 1));
        }
        src.push_str(&format!("  a{}\n}};\n", steps - 1));
        run_pipeline_no_panic("bigint_square.zed", &src);
    }
    let opt_edges = [
        "main() -> int = 1 / 0;\n",
        "main() -> int = 1 % 0;\n",
        "main() -> i64 = (-9223372036854775807i64 - 1i64) / (-1i64);\n",
        "main() -> i64 = (-9223372036854775807i64 - 1i64) % (-1i64);\n",
        "main() -> int = 2 ** 1000000000;\n",
        "main() -> int = 2 ** (-1000000000);\n",
        "main() -> i64 = 1i64 << 1000000000;\n",
        "a = 0 * 1000000;\nc = bitNot(5);\nmain() -> int = a + c;\n",
    ];
    for (idx, src) in opt_edges.iter().enumerate() {
        run_pipeline_no_panic(&format!("opt_edge_{idx}.zed"), src);
    }
    let stage_cfg = CompileConfig {
        use_prelude: true,
        ..CompileConfig::default()
    };
    let _ = compile_source_with_mode(
        "stage_zero_bitnot.zed",
        "main() -> int = { a = 0 * 1000000; b = 10 // 3; c = bitNot(5); a + b + c };\n",
        stage_cfg,
        SyntaxMode::DotAssign,
    );
}
