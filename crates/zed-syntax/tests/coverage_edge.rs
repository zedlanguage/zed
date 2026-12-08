//! Edge-case recovery, formatter error-node, and corpus validation tests.

use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, Pat, PatId, Stmt, StmtId, Type, TypeId,
};
use zed_syntax::corpus::{CorpusError, EXPECTED_CORPUS_COUNT, load_corpus};
use zed_syntax::format::{format_expr, format_module, format_pat, format_stmt, format_type};
use zed_syntax::lexer::lex;
use zed_syntax::parser::{parse_expr, parse_module, parse_pat, parse_type};
use zed_syntax::peg::{CompiledPeg, PegAlt, PegExpr, PegGrammar, PegRule, parse_peg, verify_peg};
use zed_syntax::token::SyntaxError;

#[test]
fn parser_recovers_on_malformed_decls_stmts_types_and_pats() {
    let mut interner = Interner::new();
    let bad_modules = [
        "import a.{1};",
        "import a @hash(123);",
        "import a\nnext = 1;",
        "struct S { 123 }",
        "struct S(123) {}",
        "type T = int\nnext = 1;",
        "f(123) = 1;",
        "f() = 1\nnext = 2;",
        "x = 1\nnext = 2;",
        "f() { return 1 }",
        "f() { m <- 1 }",
        "f() { a = 1; b = 2 }",
        "f() { 1 2 }",
        "f() { ; }",
        "f() { a: (int, bool) = (1, true); a }",
        "f() { a: (int = 1; a }",
        "f() { a: int; }",
        "f() { a, 1 = 2; }",
        "f() { if flag 1 }",
        "f() { r = { a: (1 + 2), b: 3 }; r }",
        "f() { r = { a: (1 + 2 }; r }",
        "f() { r = { x: 1, 2: 3 }; r }",
        "f(x = 1;",
        "A.b(x = 1;",
        "1 + 2\nnext = 3;",
    ];
    for src in bad_modules {
        let out = parse_module(FileId(0), src, &mut interner);
        let formatted = format_module(&out.arena, &interner, &out.top_decls);
        assert!(!formatted.is_empty() || out.top_decls.is_empty());
    }

    for bad_ty in [
        "int[0 1]",
        "-foo",
        "{ 1: int }",
        ";",
        "Box(;)",
        "(x: int, ;) -> int",
        "int[0..=]",
        "A | B \\ C",
        "A & B \\ C",
        "A \\ B | C",
        "A \\ B & C",
    ] {
        let (arena, tid, errs) = parse_type(FileId(0), bad_ty, &mut interner);
        assert!(!errs.is_empty(), "expected type error for `{bad_ty}`");
        let _ = format_type(&arena, &interner, tid);
    }

    for bad_pat in [";", "-foo", "(;)", "#err(123:)", "Point(123:)", "{ 123: }"] {
        let (arena, pid, errs) = parse_pat(FileId(0), bad_pat, &mut interner);
        assert!(!errs.is_empty(), "expected pat error for `{bad_pat}`");
        let _ = format_pat(&arena, &interner, pid);
    }

    for head_expr in [
        "if (!{ x = 1; x }) { 1 } else { 0 }",
        "if (0..={ x = 1; x }) { 1 } else { 0 }",
        "if (a else _ -> { x = 1; x }) { 1 } else { 0 }",
        "if ({ x = 1; x }[0]) { 1 } else { 0 }",
        "if ({ x = 1; x } is int) { 1 } else { 0 }",
        "if ({ x = 1; x } with { a = 1 }) { 1 } else { 0 }",
    ] {
        let (arena, eid, errs) = parse_expr(FileId(0), head_expr, &mut interner);
        assert!(errs.is_empty(), "errors for `{head_expr}`: {errs:?}");
        let formatted = format_expr(&arena, &interner, eid);
        let (_, _, errs2) = parse_expr(FileId(1), &formatted, &mut interner);
        assert!(
            errs2.is_empty(),
            "reparse errors for `{formatted}`: {errs2:?}"
        );
    }
}

#[test]
fn formatter_handles_error_nodes_and_out_of_bounds_ids_cleanly() {
    let mut arena = AstArena::new();
    let interner = Interner::new();
    let sp = Span::synthetic();
    let e_err = arena.alloc_expr(Expr::Error, sp);
    let t_err = arena.alloc_type(Type::Error, sp);
    let p_err = arena.alloc_pat(Pat::Error, sp);
    let s_err = arena.alloc_stmt(Stmt::Error, sp);
    let d_err = arena.alloc_decl(Decl::Error, sp);

    assert_eq!(format_expr(&arena, &interner, e_err), "/* error */");
    assert_eq!(format_type(&arena, &interner, t_err), "/* error */");
    assert_eq!(format_pat(&arena, &interner, p_err), "/* error */");
    assert_eq!(format_stmt(&arena, &interner, s_err), "/* error */;");
    assert_eq!(format_module(&arena, &interner, &[d_err]), "/* error */\n");

    // Out-of-bounds handles safely format as empty without panicking.
    assert_eq!(format_expr(&arena, &interner, ExprId(999)), "");
    assert_eq!(format_type(&arena, &interner, TypeId(999)), "");
    assert_eq!(format_pat(&arena, &interner, PatId(999)), "");
    assert_eq!(format_stmt(&arena, &interner, StmtId(999)), "");
    assert_eq!(format_module(&arena, &interner, &[DeclId(999)]), "\n");
}

fn populate_synthetic_corpus(root: &Path) -> std::io::Result<()> {
    fs::create_dir_all(root)?;
    for n in 1..=EXPECTED_CORPUS_COUNT {
        let stem = format!("{n:02}-prog");
        fs::write(
            root.join(format!("{stem}.zed")),
            "// layer L1\n// demo\nx = 1;\n",
        )?;
        fs::write(root.join(format!("{stem}.in")), "1\n")?;
        fs::write(root.join(format!("{stem}.out")), "1\n")?;
    }
    Ok(())
}

#[test]
fn corpus_reports_missing_files_bad_headers_and_lex_failures() {
    let base = std::env::temp_dir().join(format!("zed_syntax_cov_corpus_{}", std::process::id()));
    let _ = fs::remove_dir_all(&base);

    // 1. Missing `main.zed` in a package directory.
    let d_pkg = base.join("missing_main");
    fs::create_dir_all(d_pkg.join("01-pkg")).unwrap();
    fs::write(d_pkg.join("01-pkg/zed.manifest"), "// manifest\n").unwrap();
    assert!(matches!(
        load_corpus(&d_pkg),
        Err(CorpusError::MissingFile { number: 1, .. })
    ));

    // 2. Missing `zed.manifest` in a package directory.
    let d_man = base.join("missing_manifest");
    fs::create_dir_all(d_man.join("01-pkg")).unwrap();
    assert!(matches!(
        load_corpus(&d_man),
        Err(CorpusError::MissingFile { number: 1, .. })
    ));

    // 3. Complete 31-program synthetic corpus with missing `.out` fixture.
    let d_out = base.join("missing_out");
    populate_synthetic_corpus(&d_out).unwrap();
    fs::remove_file(d_out.join("05-prog.out")).unwrap();
    assert!(matches!(
        load_corpus(&d_out),
        Err(CorpusError::MissingFile { number: 5, .. })
    ));

    // 4. Invalid `// layer` header (missing prefix and non-numeric layer).
    let d_hdr = base.join("bad_header");
    populate_synthetic_corpus(&d_hdr).unwrap();
    fs::write(d_hdr.join("01-prog.zed"), "// wrong header\nx = 1;\n").unwrap();
    assert!(matches!(
        load_corpus(&d_hdr),
        Err(CorpusError::InvalidLayerHeader { .. })
    ));
    fs::write(d_hdr.join("01-prog.zed"), "// layer Lxyz\nx = 1;\n").unwrap();
    assert!(matches!(
        load_corpus(&d_hdr),
        Err(CorpusError::InvalidLayerHeader { .. })
    ));

    // 5. `smoke_lex_all` returns `LexFailed` on a lexically broken corpus file.
    let d_lex = base.join("bad_lex");
    populate_synthetic_corpus(&d_lex).unwrap();
    fs::write(d_lex.join("02-prog.zed"), "// layer L1\n// broken\n$\n").unwrap();
    let manifest = load_corpus(&d_lex).unwrap();
    assert!(matches!(
        manifest.smoke_lex_all(),
        Err(CorpusError::LexFailed { .. })
    ));

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn peg_utf8_escapes_and_leading_zero_bad_underscore_repairs() {
    // Multi-byte UTF-8 escape characters inside PEG literals and char classes must not panic.
    let g = parse_peg("Utf8 = '\\é' | [\\é\\😀] L1\n").unwrap();
    let rep = verify_peg(&g, &[]).unwrap();
    assert_eq!(rep.rules.len(), 1);
    assert!(parse_peg("Bad = '\\").is_err());
    assert!(parse_peg("Bad = [\\").is_err());

    // Leading-zero literals with invalid underscores must never offer a non-lexing repair.
    let mut interner = Interner::new();
    for bad in ["00_1.5_", "001.5e1_", "001.5__2", "0_7", "00_1.5"] {
        let err = lex(FileId(0), bad, &mut interner).unwrap_err();
        assert!(matches!(err, SyntaxError::InvalidNumber { .. }));
        if let SyntaxError::InvalidNumber {
            repair: Some(fixed),
            ..
        } = err
        {
            assert!(
                lex(FileId(0), &fixed, &mut interner).is_ok(),
                "repair `{fixed}` for `{bad}` failed to lex"
            );
        }
    }
}

#[test]
fn transparent_left_recursion_and_iterative_peg_verifier_edge_cases() {
    // Transparent left recursion `E = ~E T | T` preserves exact child order `0..n`.
    let grammar = parse_peg("E = ~E T | T L1\nT = 'x' L1").unwrap();
    verify_peg(&grammar, &[]).unwrap();
    let compiled = CompiledPeg::compile(&grammar).unwrap();
    for n in [1usize, 2, 5, 50, 200] {
        let input = "x".repeat(n);
        let res = compiled.parse("E", &input).unwrap();
        assert!(res.full_match);
        let root = res.root.unwrap();
        let kids = res.tree.children(root);
        assert_eq!(kids.len(), n);
        for (idx, &kid) in kids.iter().enumerate() {
            let node = res.tree.node(kid).unwrap();
            assert_eq!(compiled.rule_name(node.rule), Some("T"));
            assert_eq!(node.start as usize, idx);
            assert_eq!(node.len, 1);
        }
    }

    // Exercise empty Choice/Seq, nullable short-circuiting, and LR base-path checking.
    let mk_rule = |alts: Vec<PegExpr>| PegGrammar {
        rules: vec![PegRule {
            name: "E".to_owned(),
            line: 1,
            alternatives: alts
                .into_iter()
                .map(|expr| PegAlt {
                    expr,
                    layer: Some(1),
                    line: 1,
                })
                .collect(),
        }],
    };
    let g1 = mk_rule(vec![
        PegExpr::Seq(vec![
            PegExpr::Ref("E".to_owned()),
            PegExpr::Literal("x".to_owned()),
        ]),
        PegExpr::Choice(Vec::new()),
        PegExpr::Seq(Vec::new()),
    ]);
    assert!(verify_peg(&g1, &[]).unwrap().rules[0].nullable);

    let g2 = mk_rule(vec![
        PegExpr::Seq(vec![
            PegExpr::Ref("E".to_owned()),
            PegExpr::Literal("x".to_owned()),
        ]),
        PegExpr::Choice(vec![
            PegExpr::Seq(vec![
                PegExpr::Choice(vec![
                    PegExpr::Optional(Box::new(PegExpr::Literal("a".to_owned()))),
                    PegExpr::Literal("b".to_owned()),
                ]),
                PegExpr::Optional(Box::new(PegExpr::Literal("c".to_owned()))),
            ]),
            PegExpr::Literal("z".to_owned()),
        ]),
    ]);
    let rep2 = verify_peg(&g2, &[]).unwrap();
    assert!(rep2.rules[0].nullable);
    assert!(rep2.rules[0].left_recursive);
}
