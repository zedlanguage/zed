//! Unit tests covering tokens, lexer, flat AST arena, error recovery,
//! M0-03 PEG grammar verifier, and M0-03 corpus fixture harness.

use std::fs;
use std::path::{Path, PathBuf};

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, BinOp, Decl, Expr, MatchArm, Pat, RangeKind, Stmt, Type};
use zed_syntax::corpus::{CorpusError, EXPECTED_CORPUS_COUNT, load_corpus};
use zed_syntax::lexer::{lex, lex_recovering};
use zed_syntax::parser::{parse_expr, parse_module, parse_pat, parse_type};
use zed_syntax::peg::{
    LEXICAL_EXTERNAL_RULES, PegError, SYNTAX_EXTERNAL_RULES, parse_peg, verify_peg,
};
use zed_syntax::token::{FloatSuffix, Keyword, SyntaxError, TokenKind};

fn repo_zed_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed")
}

#[test]
fn all_37_keywords_token_descriptions_and_error_spans() {
    let all = [
        Keyword::As,
        Keyword::Asc,
        Keyword::Break,
        Keyword::Desc,
        Keyword::Div,
        Keyword::Else,
        Keyword::Emit,
        Keyword::False,
        Keyword::For,
        Keyword::Grammar,
        Keyword::If,
        Keyword::Import,
        Keyword::In,
        Keyword::Initial,
        Keyword::Interface,
        Keyword::Into,
        Keyword::Is,
        Keyword::Law,
        Keyword::Local,
        Keyword::Loop,
        Keyword::Match,
        Keyword::Matching,
        Keyword::Mod,
        Keyword::Not,
        Keyword::Proof,
        Keyword::Return,
        Keyword::Struct,
        Keyword::Test,
        Keyword::This,
        Keyword::True,
        Keyword::Type,
        Keyword::Unordered,
        Keyword::Until,
        Keyword::While,
        Keyword::With,
        Keyword::Without,
    ];
    assert_eq!(all.len(), 36);
    for kw in all {
        assert_eq!(Keyword::lookup(kw.as_str()), Some(kw));
        assert_eq!(TokenKind::Kw(kw).describe(), kw.as_str());
    }
    assert_eq!(Keyword::lookup("positional"), None);
    assert_eq!(Keyword::lookup("let"), None);
    assert_eq!(Keyword::lookup("foo"), None);

    let mut interner = Interner::new();
    let sym = interner.intern("x");
    let kinds = [
        TokenKind::Ident(sym),
        TokenKind::Underscore,
        TokenKind::Atom(sym),
        TokenKind::WildAtom,
        TokenKind::Annot(sym),
        TokenKind::Infix(sym),
        TokenKind::IntLit,
        TokenKind::RatLit,
        TokenKind::FloatLit,
        TokenKind::StringLit,
        TokenKind::Eq,
        TokenKind::EqEq,
        TokenKind::NotEq,
        TokenKind::Plus,
        TokenKind::PlusPlus,
        TokenKind::Minus,
        TokenKind::Star,
        TokenKind::StarDot,
        TokenKind::Slash,
        TokenKind::Caret,
        TokenKind::Lt,
        TokenKind::Le,
        TokenKind::LeftArrow,
        TokenKind::Gt,
        TokenKind::Ge,
        TokenKind::Reduce,
        TokenKind::Arrow,
        TokenKind::PartialArrow,
        TokenKind::Amp,
        TokenKind::AmpAmp,
        TokenKind::Pipe,
        TokenKind::PipePipe,
        TokenKind::Bang,
        TokenKind::Backslash,
        TokenKind::Question,
        TokenKind::QuestionDot,
        TokenKind::LParen,
        TokenKind::RParen,
        TokenKind::LBrace,
        TokenKind::RBrace,
        TokenKind::LBracket,
        TokenKind::RBracket,
        TokenKind::Comma,
        TokenKind::Colon,
        TokenKind::ColonColon,
        TokenKind::Semi,
        TokenKind::Dot,
        TokenKind::DotDot,
        TokenKind::DotDotEq,
        TokenKind::DotDotLt,
        TokenKind::DotDotDot,
        TokenKind::Eof,
    ];
    for kind in kinds {
        assert!(!kind.describe().is_empty());
    }

    assert_eq!(FloatSuffix::split("1.5"), ("1.5", FloatSuffix::Default));
    assert_eq!(FloatSuffix::split("1.5f16"), ("1.5", FloatSuffix::F16));
    assert_eq!(FloatSuffix::split("1.5bf16"), ("1.5", FloatSuffix::Bf16));
    assert_eq!(FloatSuffix::split("1.5f32"), ("1.5", FloatSuffix::F32));
    assert_eq!(FloatSuffix::split("1.5f64"), ("1.5", FloatSuffix::F64));

    let sp = Span::new(FileId(0), BytePos(2), BytePos(5));
    let errs = [
        SyntaxError::UnexpectedChar { ch: '$', span: sp },
        SyntaxError::ForbiddenBidiChar {
            ch: '\u{202E}',
            span: sp,
        },
        SyntaxError::UnterminatedString {
            repair: None,
            span: sp,
        },
        SyntaxError::UnterminatedBlockComment {
            unclosed_depth: 1,
            span: sp,
        },
        SyntaxError::InvalidEscape {
            reason: "bad",
            span: sp,
        },
        SyntaxError::InvalidNumber {
            reason: "bad",
            repair: None,
            span: sp,
        },
        SyntaxError::InvalidInfix {
            reason: "bad",
            span: sp,
        },
        SyntaxError::InvalidAtom { span: sp },
        SyntaxError::UnexpectedToken {
            expected: "expr",
            found: ";".to_owned(),
            span: sp,
        },
    ];
    for err in errs {
        assert_eq!(err.span(), sp);
        assert!(!err.to_string().is_empty());
    }
}

#[test]
fn lexer_numbers_strings_comments_operators_and_edge_cases() {
    let mut interner = Interner::new();
    let src = "\
        // line comment with utf8 café\n\
        /* outer /* nested */ comment */\n\
        0 42 1_000 0xFF_00 0o755 0b1010_0101 3r 0.5r 1e4r \
        1.5 1.5f16 1.5bf16 1.5f32 1.5f64 1e-5 2e+3f32 \
        @inline #ok #_ ~plus~ ~_ok'~ x' _ \
        \"hi\\n\\t\\r\\0\\\\\\\"\\$\\u{41}\\u{1F600}${ { a + \"b\" /* c */ } }\" \
        \"\"\"multi\nline ${\"\"\"inner\"\"\"}\"\"\" \
        ->? -> ... ..< ..= .. ?. *. ^ ++ <- <= >= >< == != && || :: \
        = + - * / < > & | ! \\ ? ( ) { } [ ] , : ; .\
    ";
    let toks = lex(FileId(0), src, &mut interner).unwrap();
    assert_eq!(toks.last().unwrap().kind, TokenKind::Eof);
    assert!(toks.len() > 50);

    // Every offered numeric repair must itself lex cleanly.
    for bad in [
        "07",
        "00",
        "07f64",
        "07r",
        "00.5f16",
        "07bad",
        "1.5rf64",
        "1.5f64f64",
        "1.5f32x",
        "1.5xyz",
        "42f32",
        "1__0",
        "1_",
        "0x",
        "0x_1",
        "0x1__2",
        "0x1_",
        "0x1g",
    ] {
        let err = lex(FileId(0), bad, &mut interner).unwrap_err();
        assert!(
            matches!(err, SyntaxError::InvalidNumber { .. }),
            "expected InvalidNumber for `{bad}`, got {err:?}"
        );
        if let SyntaxError::InvalidNumber {
            repair: Some(fixed),
            ..
        } = err
        {
            assert!(
                lex(FileId(0), &fixed, &mut interner).is_ok(),
                "offered repair `{fixed}` for `{bad}` failed to lex!"
            );
        }
    }

    // Invalid infix operator and escape sequence checks.
    for bad in ["~if~", "~in~", "~a.if~", "~ f ~", "~unclosed", "~~", "~_~"] {
        assert!(matches!(
            lex(FileId(0), bad, &mut interner),
            Err(SyntaxError::InvalidInfix { .. })
        ));
    }
    for bad in ["\"\\u{41\"", "\"\\u{}\"", "\"\\u{110000}\"", "\"\\q\""] {
        assert!(matches!(
            lex(FileId(0), bad, &mut interner),
            Err(SyntaxError::InvalidEscape { .. })
        ));
    }
    for bad in ["\"unterminated", "\"line1\nline2\"", "\"\"\"unterminated"] {
        assert!(matches!(
            lex(FileId(0), bad, &mut interner),
            Err(SyntaxError::UnterminatedString { .. })
        ));
    }
    assert!(matches!(
        lex(FileId(0), "/* unclosed /* inner */", &mut interner),
        Err(SyntaxError::UnterminatedBlockComment { .. })
    ));
    assert!(matches!(
        lex(FileId(0), "// bidi \u{202E} text", &mut interner),
        Err(SyntaxError::ForbiddenBidiChar { .. })
    ));
    assert!(matches!(
        lex(FileId(0), "\u{2066}", &mut interner),
        Err(SyntaxError::ForbiddenBidiChar { .. })
    ));
    assert!(matches!(
        lex(FileId(0), "#", &mut interner),
        Err(SyntaxError::InvalidAtom { .. })
    ));
    assert!(matches!(
        lex(FileId(0), "@", &mut interner),
        Err(SyntaxError::UnexpectedChar { ch: '@', .. })
    ));
    assert!(matches!(
        lex(FileId(0), "$", &mut interner),
        Err(SyntaxError::UnexpectedChar { ch: '$', .. })
    ));

    // Recovering lexer collects multiple errors and still emits trailing valid tokens.
    let recovered = lex_recovering(FileId(0), "$ # 42", &mut interner);
    assert_eq!(recovered.errors.len(), 2);
    assert_eq!(recovered.tokens.len(), 2); // IntLit + Eof
}

#[test]
fn ast_arena_deep_drop_and_metadata() {
    let mut arena = AstArena::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let mut expr = arena.alloc_expr(Expr::Bool(true), sp);
    let mut ty = arena.alloc_type(Type::Infer, sp);
    for _ in 0..10_000 {
        ty = arena.alloc_type(
            Type::Range {
                base: ty,
                low: Some(expr),
                kind: RangeKind::Through,
                high: Some(expr),
            },
            sp,
        );
        let pat = arena.alloc_pat(Pat::Is { binder: None, ty }, sp);
        expr = arena.alloc_expr(
            Expr::Match {
                scrutinee: expr,
                arms: vec![MatchArm {
                    pat,
                    guard: None,
                    body: expr,
                    span: sp,
                }],
            },
            sp,
        );
    }
    let st = arena.alloc_stmt(Stmt::Expr(expr), sp);
    let dc = arena.alloc_decl(Decl::Expr(expr), sp);
    assert_eq!(arena.expr_count(), 10_001);
    assert_eq!(arena.type_count(), 10_001);
    assert_eq!(arena.pat_count(), 10_000);
    assert_eq!(arena.stmt_count(), 1);
    assert_eq!(arena.decl_count(), 1);
    assert_eq!(arena.expr_span(expr), Some(sp));
    assert_eq!(arena.type_span(ty), Some(sp));
    assert_eq!(arena.pat_span(zed_syntax::ast::PatId(0)), Some(sp));
    assert_eq!(arena.stmt_span(st), Some(sp));
    assert_eq!(arena.decl_span(dc), Some(sp));

    // Exercise out-of-order insertion, duplicate/overwrite, and lookup on all AstArena side-tables.
    let (t0, t1, t2) = (
        zed_syntax::ast::TypeId(0),
        zed_syntax::ast::TypeId(1),
        zed_syntax::ast::TypeId(2),
    );
    let dim_a = zed_syntax::ast::ShapeDim {
        name: None,
        extent: Some(expr),
        span: sp,
    };
    arena.set_array_type_dims(t2, vec![dim_a]);
    arena.set_array_type_dims(t0, vec![dim_a]);
    arena.set_array_type_dims(t2, vec![dim_a, dim_a]);
    assert_eq!(arena.array_type_dims(t0).map(<[_]>::len), Some(1));
    assert_eq!(arena.array_type_dims(t2).map(<[_]>::len), Some(2));
    arena.set_arrow_domain_upper(t2, t1);
    arena.set_arrow_domain_upper(t0, t2);
    arena.set_arrow_domain_upper(t2, t0);
    assert_eq!(arena.arrow_domain_upper(t0), Some(t2));
    assert_eq!(arena.arrow_domain_upper(t2), Some(t0));
    arena.mark_any_tuple_type(t2);
    arena.mark_any_tuple_type(t0);
    arena.mark_any_tuple_type(t2);
    assert!(arena.is_any_tuple_type(t0) && arena.is_any_tuple_type(t2));
    arena.mark_any_payload_atom(t2);
    arena.mark_any_payload_atom(t0);
    arena.mark_any_payload_atom(t2);
    assert!(arena.is_any_payload_atom(t0) && arena.is_any_payload_atom(t2));
    let sym_a = zed_intern::SymId(0);
    let bnd = zed_syntax::ast::TypeBound {
        name: sym_a,
        bound: t1,
        span: sp,
    };
    arena.set_type_bounds(t2, vec![bnd]);
    arena.set_type_bounds(t0, vec![bnd]);
    arena.set_type_bounds(t2, vec![bnd]);
    assert_eq!(arena.type_bounds(t0).map(<[_]>::len), Some(1));
    arena.set_import_pin_annot(zed_syntax::ast::DeclId(2), sym_a);
    arena.set_import_pin_annot(dc, sym_a);
    arena.set_import_pin_annot(dc, zed_intern::SymId(1));
    assert_eq!(arena.import_pin_annot(dc), Some(zed_intern::SymId(1)));

    assert_eq!(BinOp::NotIn.as_str(), "not in");
    assert_eq!(RangeKind::Below.as_str(), "..<");
    drop(arena);
}

#[test]
fn peg_verifier_validates_all_three_normative_grammar_files_and_rejects_defects() {
    let grammar_dir = repo_zed_dir().join("grammar");

    let lex_src = fs::read_to_string(grammar_dir.join("lexical.peg")).unwrap();
    let lex_g = parse_peg(&lex_src).unwrap();
    let lex_rep = verify_peg(&lex_g, LEXICAL_EXTERNAL_RULES).unwrap();
    assert!(lex_rep.rules.len() >= 25);
    assert!(lex_rep.left_recursive_sccs.is_empty());

    let syn_src = fs::read_to_string(grammar_dir.join("syntax.peg")).unwrap();
    let syn_g = parse_peg(&syn_src).unwrap();
    let syn_rep = verify_peg(&syn_g, SYNTAX_EXTERNAL_RULES).unwrap();
    assert!(syn_rep.rules.len() >= 100);
    assert!(
        syn_rep
            .left_recursive_sccs
            .iter()
            .any(|c| c.as_slice() == ["Postfix"])
    );
    assert!(
        syn_rep
            .left_recursive_sccs
            .iter()
            .any(|c| c.as_slice() == ["Path"])
    );

    let not_src = fs::read_to_string(grammar_dir.join("notation.peg")).unwrap();
    let not_g = parse_peg(&not_src).unwrap();
    let mut not_externals: Vec<&str> = SYNTAX_EXTERNAL_RULES.to_vec();
    not_externals.extend(syn_g.rules.iter().map(|r| r.name.as_str()));
    let not_rep = verify_peg(&not_g, &not_externals).unwrap();
    assert_eq!(not_rep.rules.len(), 2);

    // Negative controls: duplicate, undefined, direct & mutual unguarded left-recursion.
    let dup = parse_peg("A = 'a' L1\nA = 'b' L1\n").unwrap();
    assert!(matches!(
        verify_peg(&dup, &[]).unwrap_err()[0],
        PegError::DuplicateRule { .. }
    ));

    let undef = parse_peg("A = Missing L1\n").unwrap();
    assert!(matches!(
        verify_peg(&undef, &[]).unwrap_err()[0],
        PegError::UndefinedRule { .. }
    ));

    let direct_lr = parse_peg("A = A 'x' L1\n").unwrap();
    assert!(matches!(
        verify_peg(&direct_lr, &[]).unwrap_err()[0],
        PegError::UnguardedLeftRecursion { .. }
    ));

    let mutual_lr = parse_peg("N = 'a'? L1\nA = N B 'x' L1\nB = A 'y' L1\n").unwrap();
    assert!(matches!(
        verify_peg(&mutual_lr, &[]).unwrap_err()[0],
        PegError::UnguardedLeftRecursion { .. }
    ));

    // Syntax error controls.
    for bad in [
        "| 'a'",
        "123 = 'a'",
        "A 'a'",
        "A = ('a'",
        "A = 'unterminated",
        "A = [unterminated",
        "A = []",
        "A = 'a' )",
        "A = nest('a'",
        "A = ~",
        "A = '\\",
        "A = [\\",
        "A =",
    ] {
        assert!(
            parse_peg(bad).is_err(),
            "expected PEG parse error for `{bad}`"
        );
    }
}

#[test]
fn corpus_harness_verifies_all_31_programs_lexes_every_file_and_checks_errors() {
    let corpus_dir = repo_zed_dir().join("corpus");
    let manifest = load_corpus(&corpus_dir).unwrap();
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);

    // Exact layer distribution across the 31 corpus programs.
    assert_eq!(manifest.entries_at_layer(3).len(), 2);
    assert_eq!(manifest.entries_at_layer(4).len(), 2);
    assert_eq!(manifest.entries_at_layer(5).len(), 7);
    assert_eq!(manifest.entries_at_layer(6).len(), 10);
    assert_eq!(manifest.entries_at_layer(7).len(), 6);
    assert_eq!(manifest.entries_at_layer(13).len(), 1);
    assert_eq!(manifest.entries_at_layer(19).len(), 1);
    assert_eq!(manifest.entries_at_layer(20).len(), 2);

    let pkg_count = manifest
        .entries
        .iter()
        .filter(|e| e.layout.is_package())
        .count();
    assert_eq!(pkg_count, 6);
    assert_eq!(manifest.get_slug("word-count").unwrap().number, 1);
    assert_eq!(manifest.by_number(31).unwrap().slug, "typechecker");

    // Every single `.zed` file across all 31 corpus programs MUST lex cleanly!
    let lex_summary = manifest.smoke_lex_all().unwrap();
    assert_eq!(lex_summary.file_count, 39);
    assert!(lex_summary.token_count > 5_000);

    let mut interner = Interner::new();
    let parsed = manifest.smoke_parse_entry(9, &mut interner).unwrap();
    assert!(!parsed.top_decls.is_empty());
    assert!(matches!(
        manifest.smoke_parse_entry(99, &mut interner),
        Err(CorpusError::IncompleteCorpus { .. })
    ));

    // Negative controls in an isolated temp directory.
    let tmp = std::env::temp_dir().join(format!("zed_syntax_corpus_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    assert!(matches!(
        load_corpus(&tmp.join("does-not-exist")),
        Err(CorpusError::Io { .. })
    ));
    fs::create_dir_all(&tmp).unwrap();
    assert!(matches!(
        load_corpus(&tmp),
        Err(CorpusError::IncompleteCorpus { found: 0, .. })
    ));
    fs::write(tmp.join("1-short.zed"), "// layer L1\n").unwrap();
    fs::write(tmp.join("01-dup.zed"), "// layer L1\nx = 1;\n").unwrap();
    fs::create_dir_all(tmp.join("01-dup")).unwrap();
    fs::write(tmp.join("01-dup/zed.manifest"), "// manifest\n").unwrap();
    fs::write(tmp.join("01-dup/main.zed"), "// layer L1\n").unwrap();
    assert!(matches!(
        load_corpus(&tmp),
        Err(CorpusError::DuplicateNumber { number: 1 })
    ));
    let _ = fs::remove_dir_all(&tmp);

    // Duplicate detected when single file sorts before colliding package directory, plus bad UTF-8.
    fs::create_dir_all(tmp.join("01-zpkg")).unwrap();
    fs::write(tmp.join("01-afile.zed"), "// layer L1\nx = 1;\n").unwrap();
    fs::write(tmp.join("01-zpkg/zed.manifest"), "// manifest\n").unwrap();
    fs::write(tmp.join("01-zpkg/main.zed"), "// layer L1\n").unwrap();
    assert!(matches!(
        load_corpus(&tmp),
        Err(CorpusError::DuplicateNumber { number: 1 })
    ));
    fs::write(tmp.join("01-zpkg/zed.manifest"), [0xffu8, 0xfeu8]).unwrap();
    assert!(matches!(load_corpus(&tmp), Err(CorpusError::Io { .. })));
    let _ = fs::remove_dir_all(&tmp);

    // Missing `zed.manifest` and missing `main.zed` in a package directory.
    fs::create_dir_all(tmp.join("02-nomain")).unwrap();
    assert!(matches!(
        load_corpus(&tmp),
        Err(CorpusError::MissingFile { number: 2, .. })
    ));
    fs::write(tmp.join("02-nomain/zed.manifest"), "// manifest\n").unwrap();
    assert!(matches!(
        load_corpus(&tmp),
        Err(CorpusError::MissingFile { number: 2, .. })
    ));
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn parser_error_recovery_preserves_subsequent_declarations_and_statements() {
    let mut interner = Interner::new();
    let src = "\
        struct { bad }\n\
        type = int;\n\
        ok(x: int) -> int { a = ; return x + 1; }\n\
        broken = 1 + ;\n\
        good = 42;\n\
    ";
    let out = parse_module(FileId(0), src, &mut interner);
    assert!(!out.errors.is_empty());
    let has = |f: fn(&Decl) -> bool| {
        out.top_decls
            .iter()
            .any(|&d| out.arena.decl(d).is_some_and(f))
    };
    assert!(has(|d| matches!(d, Decl::Function { .. })));
    assert!(has(|d| matches!(d, Decl::Bind { .. })));

    assert_eq!(
        parse_expr(FileId(0), "1 + 2 extra", &mut interner).2.len(),
        1
    );
    assert_eq!(parse_type(FileId(0), "int extra", &mut interner).2.len(), 1);
    assert_eq!(parse_pat(FileId(0), "_ extra", &mut interner).2.len(), 1);
}

#[test]
fn display_lookahead_and_ty_ext_edge_coverage() {
    let mut interner = Interner::new();
    // Nested tuple param & defaulted param in block-bodied decl lookahead (`display_lookahead.rs:131,143-144,178-186`).
    let (_, _, errs1) = parse_expr(FileId(0), "{ f(((a, b), c)) { a } }", &mut interner);
    assert!(errs1.is_empty(), "nested tuple local fn errors: {errs1:?}");
    let (_, _, errs2) = parse_expr(FileId(0), "{ f(a = 1, b = 2) { a + b } }", &mut interner);
    assert!(errs2.is_empty(), "defaulted local fn errors: {errs2:?}");
    // Unclosed block-bodied decl return type lookahead recovery (`display_lookahead.rs:72,106,114`).
    for bad_expr in ["{ f() -> (int", "{ f() -> int[", "{ f() -> int"] {
        let (_, _, errs) = parse_expr(FileId(0), bad_expr, &mut interner);
        assert!(!errs.is_empty(), "expected error for `{bad_expr}`");
    }
    // `ty_ext.rs` bounds recovery, invalid facet head, and chained facets merge (`106,109,139,167-169`).
    for bad_ty in ["int for 123", "int for T int", "int with 123(a)"] {
        let (_, _, errs) = parse_type(FileId(0), bad_ty, &mut interner);
        assert!(!errs.is_empty(), "expected error for `{bad_ty}`");
    }
    let (_, _, errs3) = parse_type(
        FileId(0),
        "(int with units(\"m\")) with order(#asc)",
        &mut interner,
    );
    assert!(errs3.is_empty(), "chained facet merge errors: {errs3:?}");
}
