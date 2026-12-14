//! Comprehensive syntax, `in_match_arm` disambiguation, `#_` atom wildcard,
//! formatter (`Fmt` & `CanonFmt`) round-trip/idempotence, and fail-closed
//! `E_SYNTAX_CHAINED_ELSE` / `E_SYN_BARE_ELSE` tests for single-`else`
//! multi-arm atom pattern matching.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Pat, PatId, Type};
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::format::{
    format_module_canonical_with_mode, format_module_with_mode, format_pat,
    format_source_canonical_with_mode,
};
use zed_syntax::parser::{parse_expr_with_mode, parse_module_with_mode, parse_pat};
use zed_syntax::{SyntaxError, SyntaxMode, syntax_errors_to_diags};

type TestRes = Result<(), Box<dyn Error>>;

fn parse_clean_expr(src: &str, mode: SyntaxMode) -> Result<(AstArena, ExprId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (arena, root, errs) = parse_expr_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        errs.is_empty(),
        "mode={mode:?} rejected valid `{src}`: {errs:?}"
    );
    Ok((arena, root))
}

fn assert_is_wild_atom_pat(arena: &AstArena, pat_id: PatId) -> TestRes {
    let Some(Pat::Is { binder: None, ty }) = arena.pat(pat_id) else {
        return Err(format!(
            "expected Pat::Is(None, AnyAtom), got {:?}",
            arena.pat(pat_id)
        )
        .into());
    };
    assert_eq!(
        arena.ty(*ty),
        Some(&Type::AnyAtom),
        "expected Type::AnyAtom on `#_` pattern"
    );
    Ok(())
}

fn assert_roundtrip_and_idempotent(src: &str) -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), src, &mut i1, mode);
        assert!(
            p1.errors.is_empty(),
            "mode={mode:?} rejected `{src}`: {:?}",
            p1.errors
        );
        let fmt_plain = format_module_with_mode(&p1.arena, &i1, &p1.top_decls, mode);
        let canon1 = format_source_canonical_with_mode(FileId(0), src, mode)?;
        for (label, rendered) in [("Fmt", &fmt_plain), ("CanonFmt", &canon1.formatted)] {
            let mut i2 = Interner::new();
            let p2 = parse_module_with_mode(FileId(1), rendered, &mut i2, mode);
            assert!(
                p2.errors.is_empty(),
                "{label} ({mode:?}) emitted unparseable `{rendered}`: {:?}",
                p2.errors
            );
            check_modules_structurally_equal_with_mode(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
                mode,
            )
            .map_err(|e| format!("{label} ({mode:?}) AST drift on `{src}` -> `{rendered}`: {e}"))?;
        }
        let canon2 = format_source_canonical_with_mode(FileId(2), &canon1.formatted, mode)?;
        assert_eq!(
            canon2.formatted, canon1.formatted,
            "CanonFmt ({mode:?}) not idempotent on `{src}`"
        );
    }
    Ok(())
}

#[test]
fn single_arm_comma_multiarm_and_braced_multiarm_parse_shapes() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for single in [
            "divisors[idx] else #outOfBounds -> 0",
            "divisors[idx] else #_ -> 0",
            "divisors[idx] else _ -> 0",
            "divisors[idx] else (#outOfBounds | #divByZero) -> 0",
            "run() else #err(x) -> x",
        ] {
            let (arena, root) = parse_clean_expr(single, mode)?;
            let Some(Expr::Else { arms, .. }) = arena.expr(root) else {
                return Err(format!("expected Expr::Else on `{single}`").into());
            };
            assert_eq!(arms.len(), 1, "`{single}`");
        }

        let comma_inline = "computeRate(divisors:, idx: slot) \
            else #outOfBounds -> #noSuchSlot, #divByZero -> #emptySlot";
        let (a_in, r_in) = parse_clean_expr(comma_inline, mode)?;
        let Some(Expr::Else { arms: arms_in, .. }) = a_in.expr(r_in) else {
            return Err("expected 2-arm Expr::Else".into());
        };
        assert_eq!(arms_in.len(), 2);

        let comma_multi = "computeRate(divisors:, idx: slot)\n\
            else #outOfBounds -> #noSuchSlot,\n\
                 #divByZero -> #emptySlot,\n\
                 #_ -> #unknown";
        let (a_cm, r_cm) = parse_clean_expr(comma_multi, mode)?;
        let Some(Expr::Else { arms: arms_cm, .. }) = a_cm.expr(r_cm) else {
            return Err("expected 3-arm Expr::Else".into());
        };
        assert_eq!(arms_cm.len(), 3);
        assert_is_wild_atom_pat(&a_cm, arms_cm[2].pat.ok_or("missing `#_` pat")?)?;

        for braced in [
            "computeRate(divisors:, idx: slot) else {\n\
               #outOfBounds -> #noSuchSlot,\n\
               #divByZero -> #emptySlot,\n\
               #_ -> #unknown,\n\
             }",
            "computeRate(divisors:, idx: slot) else { #outOfBounds -> 1, #divByZero -> 2, #_ -> 3 }",
        ] {
            let (a_br, r_br) = parse_clean_expr(braced, mode)?;
            let Some(Expr::Else { arms: arms_br, .. }) = a_br.expr(r_br) else {
                return Err("expected 3-arm braced Expr::Else".into());
            };
            assert_eq!(arms_br.len(), 3);
            assert_is_wild_atom_pat(&a_br, arms_br[2].pat.ok_or("missing `#_` pat")?)?;
        }
    }
    Ok(())
}

#[test]
fn wild_atom_pat_and_nested_payload_formatting() -> TestRes {
    let mut i1 = Interner::new();
    let (arena1, p_wild, errs1) = parse_pat(FileId(0), "#_", &mut i1);
    assert!(errs1.is_empty(), "unexpected `#_` errors: {errs1:?}");
    assert_is_wild_atom_pat(&arena1, p_wild)?;
    assert_eq!(format_pat(&arena1, &i1, p_wild), "#_");

    let mut i2 = Interner::new();
    let (arena2, p_wrap, errs2) = parse_pat(FileId(1), "#wrap(#_)", &mut i2);
    assert!(errs2.is_empty(), "unexpected `#wrap(#_)` errors: {errs2:?}");
    let Some(Pat::Atom { positional, .. }) = arena2.pat(p_wrap) else {
        return Err("expected Pat::Atom on `#wrap(#_)`".into());
    };
    assert_eq!(positional.len(), 1);
    assert_is_wild_atom_pat(&arena2, positional[0])?;
    assert_eq!(format_pat(&arena2, &i2, p_wrap), "#wrap(#_)");

    for src in [
        "f(x: int | #a | #b) -> int = x else #a -> 1, #_ -> 2;\n",
        "f(x: int | #wrap(#a) | #other) -> int = match x { #wrap(#_) -> 1, #_ -> 2, n -> n };\n",
        "f(x: int | #err(int) | #a | #b) -> int = x else (#a | #b) -> 0, #err(v) -> v;\n",
    ] {
        assert_roundtrip_and_idempotent(src)?;
    }
    Ok(())
}

#[test]
fn in_match_arm_comma_disambiguation() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        // Unparenthesized match arm: `,` separates match arms, NOT else arms.
        let (a1, r1) = parse_clean_expr("match x { 0 -> f() else #a -> 1, #b -> 2 }", mode)?;
        let Some(Expr::Match { arms: m1, .. }) = a1.expr(r1) else {
            return Err("expected Expr::Match".into());
        };
        assert_eq!(m1.len(), 2, "comma must belong to enclosing match");
        let Some(Expr::Else { arms: e1, .. }) = a1.expr(m1[0].body) else {
            return Err("expected 1-arm Else in match arm 0".into());
        };
        assert_eq!(e1.len(), 1);

        // Unparenthesized lambda inside match arm propagates `in_match_arm = true`.
        let (a2, r2) = parse_clean_expr("match x { 0 -> y -> f(y) else #a -> 1, #b -> 2 }", mode)?;
        let Some(Expr::Match { arms: m2, .. }) = a2.expr(r2) else {
            return Err("expected Expr::Match".into());
        };
        assert_eq!(m2.len(), 2, "comma after lambda body belongs to match");
        let Some(Expr::Lambda { body: lb, .. }) = a2.expr(m2[0].body) else {
            return Err("expected Expr::Lambda".into());
        };
        let Some(Expr::Else { arms: e2, .. }) = a2.expr(*lb) else {
            return Err("expected 1-arm Else in lambda body".into());
        };
        assert_eq!(e2.len(), 1);

        // Braced `else { ... }` works directly inside a match arm body.
        let (a3, r3) = parse_clean_expr(
            "match x { 0 -> f() else { #a -> 1, #b -> 2 }, 1 -> 3 }",
            mode,
        )?;
        let Some(Expr::Match { arms: m3, .. }) = a3.expr(r3) else {
            return Err("expected Expr::Match".into());
        };
        assert_eq!(m3.len(), 2);
        let Some(Expr::Else { arms: e3, .. }) = a3.expr(m3[0].body) else {
            return Err("expected 2-arm braced Else".into());
        };
        assert_eq!(e3.len(), 2);
    }
    Ok(())
}

#[test]
fn in_match_arm_delimiter_resets() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        // `(...)`, `[...]`, `{...}`, and `g(...)` reset `in_match_arm = false`.
        let (ap, rp) =
            parse_clean_expr("match x { 0 -> (f() else #a -> 1, #b -> 2), 1 -> 3 }", mode)?;
        let Some(Expr::Match { arms: mp, .. }) = ap.expr(rp) else {
            return Err("expected Expr::Match".into());
        };
        assert_eq!(mp.len(), 2);
        let Some(Expr::Else { arms: ep, .. }) = ap.expr(mp[0].body) else {
            return Err("parens must reset in_match_arm (2-arm Else)".into());
        };
        assert_eq!(ep.len(), 2);

        let (aa, ra) = parse_clean_expr(
            "match x { 0 -> [f() else #a -> 1, #b -> 2], 1 -> [3] }",
            mode,
        )?;
        let Some(Expr::Match { arms: ma, .. }) = aa.expr(ra) else {
            return Err("expected Expr::Match".into());
        };
        let Some(Expr::Array(items)) = aa.expr(ma[0].body) else {
            return Err("expected 1-element Array".into());
        };
        assert_eq!(items.len(), 1, "array holds one 2-arm Else");

        let (ab, rb) = parse_clean_expr(
            "match x { 0 -> { f() else #a -> 1, #b -> 2 }, 1 -> 3 }",
            mode,
        )?;
        let Some(Expr::Match { arms: mb, .. }) = ab.expr(rb) else {
            return Err("expected Expr::Match".into());
        };
        let Some(Expr::Block { tail: Some(t), .. }) = ab.expr(mb[0].body) else {
            return Err("expected Block in match arm".into());
        };
        let Some(Expr::Else { arms: eb, .. }) = ab.expr(*t) else {
            return Err("expected 2-arm Else in block tail".into());
        };
        assert_eq!(eb.len(), 2);

        let (ac, rc) = parse_clean_expr(
            "match x { 0 -> g(f() else #a -> 1, #b -> 2), 1 -> 3 }",
            mode,
        )?;
        let Some(Expr::Match { arms: mc, .. }) = ac.expr(rc) else {
            return Err("expected Expr::Match".into());
        };
        let Some(Expr::Call { args, .. }) = ac.expr(mc[0].body) else {
            return Err("expected 1-arg Call".into());
        };
        assert_eq!(args.len(), 1, "call takes one 2-arm Else");
    }
    Ok(())
}

#[test]
fn canon_fmt_roundtrip_and_comments() -> TestRes {
    for src in [
        "f(x: int) -> int = g(x) else #a -> 1, #b -> 2, #_ -> 3;\n",
        "f(x: int) -> int = compute_long_operation_alpha(x, 100, 200) \
            else #firstLongFailure -> 10, #secondLongFailure -> 20, #_ -> 30;\n",
        "f(x: int) -> int = compute_long_operation_alpha(x, 100, 200) \
            else #firstVeryLongFailureTagAlpha -> 1000, \
            #secondVeryLongFailureTagBeta -> 2000, #thirdVeryLongFailureTagGamma -> 3000;\n",
        "f(x: int) -> int = match x { 0 -> g(x) else { #a -> 1, #b -> 2 }, _ -> 3 };\n",
        "f(x: int) -> int = match x { 0 -> g(x) else #a -> 1, #b -> 2, _ -> 3 };\n",
        "f(x: int) -> (int -> int) = \
            match x { 0 -> y -> g(y) else { #a -> 1, #b -> 2 }, _ -> z -> z + 3 };\n",
        "f(x: int) -> int {\n  // lead\n  g(x)\n    // before else\n    else #a -> 1,\n    \
            // mid arm\n    #b -> 2, // trail\n    #_ -> 3\n}\n",
        "f(x: int) -> int = g(x) else {\n  #a -> 1,\n  #b -> 2,\n  // dangling before brace\n};\n",
    ] {
        assert_roundtrip_and_idempotent(src)?;
    }
    Ok(())
}

#[test]
fn canon_fmt_precedence_guards_and_match_arm_braces() -> TestRes {
    for src in [
        "f(x: int) = ({ \"k\" -> (g(x) else #a -> 1), #b -> 2 });\n",
        "f(x: int) = ((g(x) else #a -> 1), (p, q) -> p + q);\n",
        "f(x: int) = (g(x) else #a -> 1, y -> y + 1);\n",
        "f(x: int) = h((g(x) else #a -> 1), (p, q) -> p + q);\n",
        "f(c: int) -> int = if (check(c) else #a -> true, #b -> false) { 1 } else { 0 };\n",
        "f(xs: [int] | #a | #b) -> [int] = for x in (xs else #a -> [], #b -> []) { x + 1 };\n",
    ] {
        assert_roundtrip_and_idempotent(src)?;
    }

    let inside = format_source_canonical_with_mode(
        FileId(0),
        "f(x: int) -> int = match x { 0 -> g(x) else { #a -> 1, #b -> 2 }, _ -> 3 };\n",
        SyntaxMode::DotAssign,
    )?;
    assert!(
        inside.formatted.contains("else { #a -> 1, #b -> 2 }"),
        "expected braced `else {{ ... }}` inside match arm, got:\n{}",
        inside.formatted
    );
    let outside = format_source_canonical_with_mode(
        FileId(1),
        "f(x: int) -> int = g(x) else { #a -> 1, #b -> 2 };\n",
        SyntaxMode::DotAssign,
    )?;
    assert!(
        outside.formatted.contains("else #a -> 1, #b -> 2;"),
        "expected comma-separated `else` outside match arm, got:\n{}",
        outside.formatted
    );
    Ok(())
}

#[test]
fn chained_else_rejected_with_recovery_and_bare_else_preserved() -> TestRes {
    let chained_cases = [
        ("f() else #a -> 1 else #b -> 2", 2usize),
        ("f() else #a -> 1, #b -> 2 else #c -> 3", 3usize),
        ("f() else { #a -> 1 } else #b -> 2", 2usize),
        ("f() else #a -> 1 else { #b -> 2, #c -> 3 }", 3usize),
    ];
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for (bad, expected_recovered_arms) in chained_cases {
            let mut interner = Interner::new();
            let (arena, root, errs) = parse_expr_with_mode(FileId(0), bad, &mut interner, mode);
            assert!(
                errs.iter()
                    .any(|e| matches!(e, SyntaxError::ChainedElse { .. })),
                "mode={mode:?} expected SyntaxError::ChainedElse on `{bad}`, got {errs:?}"
            );
            let diags = syntax_errors_to_diags(&errs);
            let diag = diags
                .iter()
                .find(|d| d.code == "E_SYNTAX_CHAINED_ELSE")
                .ok_or_else(|| format!("missing E_SYNTAX_CHAINED_ELSE on `{bad}`"))?;
            assert!(
                diag.headline
                    .contains("only one `else` clause is allowed per expression"),
                "unexpected message: {}",
                diag.headline
            );
            let Some(Expr::Else { arms, .. }) = arena.expr(root) else {
                return Err(format!("expected recovered Expr::Else on `{bad}`").into());
            };
            assert_eq!(
                arms.len(),
                expected_recovered_arms,
                "graceful recovery must keep all arms on `{bad}`"
            );
        }

        // Bare `else { x = 1; x }` and `else 0` MUST still emit `SyntaxError::BareElse`.
        for bare in ["f() else { x = 1; x }", "f() else 0"] {
            let mut interner = Interner::new();
            let (_, _, errs) = parse_expr_with_mode(FileId(1), bare, &mut interner, mode);
            assert!(
                errs.iter()
                    .any(|e| matches!(e, SyntaxError::BareElse { .. })),
                "mode={mode:?} expected BareElse on `{bare}`, got {errs:?}"
            );
            assert!(
                errs.iter()
                    .all(|e| !matches!(e, SyntaxError::ChainedElse { .. })),
                "must not emit ChainedElse on bare `{bare}`: {errs:?}"
            );
            let codes: Vec<&str> = syntax_errors_to_diags(&errs)
                .into_iter()
                .map(|d| d.code)
                .collect();
            assert!(codes.contains(&"E_SYN_BARE_ELSE"));
        }
    }

    // Positive control: `if (c else #err -> false) { 1 } else { 2 }` is NOT chained `else`.
    assert_roundtrip_and_idempotent(
        "f(c: bool | #err) -> int = if (c else #err -> false) { 1 } else { 2 };\n",
    )?;
    Ok(())
}

#[test]
fn canon_else_and_else_fmt_empty_bare_and_brace_guard_arms() -> TestRes {
    // 1. Synthetic `Expr::Else` with empty `arms` exercises `arms.first() == None` / `arms.is_empty()`.
    let mut interner = Interner::new();
    let mut arena = AstArena::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let sym_x = interner.intern("x");
    let base = arena.alloc_expr(Expr::Name(sym_x), sp);
    let empty_else = arena.alloc_expr(
        Expr::Else {
            expr: base,
            arms: Vec::new(),
        },
        sp,
    );
    let decl = arena.alloc_decl(Decl::Expr(empty_else), sp);
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        assert_eq!(
            format_module_with_mode(&arena, &interner, &[decl], mode),
            "x;\n"
        );
        assert_eq!(
            format_module_canonical_with_mode(&arena, &interner, &[decl], mode),
            "x;\n"
        );
    }

    // 2. Recovered bare `else` (`ElseArm { pat: None, .. }`) exercises `else_arm_inner_start`
    //    fallback closure `|| self.expr_start(arm.body)` and `arm.pat == None` in both single
    //    and braced multi-arm paths.
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), "f() = g() else 0;\n", &mut i1, mode);
        assert!(!p1.errors.is_empty());
        assert!(
            format_module_with_mode(&p1.arena, &i1, &p1.top_decls, mode).contains("g() else 0")
        );
        assert!(
            format_module_canonical_with_mode(&p1.arena, &i1, &p1.top_decls, mode)
                .contains("g() else 0")
        );

        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(
            FileId(1),
            "f(x: int) = match x { 0 -> g() else 1 else 2, _ -> 3 };\n",
            &mut i2,
            mode,
        );
        assert!(!p2.errors.is_empty());
        assert!(
            format_module_with_mode(&p2.arena, &i2, &p2.top_decls, mode).contains("else { 1, 2 }")
        );
        assert!(
            format_module_canonical_with_mode(&p2.arena, &i2, &p2.top_decls, mode)
                .contains("else { 1, 2 }")
        );
    }

    // 3. Open-`if` base wrapping, brace-starting non-block arm bodies, single-arm dangling
    //    comment, and comments between base, `else`, and pattern.
    for src in [
        "f(c: bool) = (if c { g() }) else #a -> ({ k: 1 }), #b -> ({ 1, 2 });\n",
        "f(x: int) = g(x) /* before else */ else /* before pat */ #a -> ({ k: 1 });\n",
        "f(x: int) -> int = g(x) else {\n  #a -> 1,\n  // dangling single arm\n};\n",
    ] {
        assert_roundtrip_and_idempotent(src)?;
    }
    Ok(())
}
