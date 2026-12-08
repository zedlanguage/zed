//! Surface syntax, roundtrip formatting (`Fmt` & `CanonFmt`), idempotence,
//! structural AST equality, loop analyzer, and error-recovery tests for
//! `without`, `interface`, `law`, `proof`, `emit`, `struct` laws, and callable
//! `proof { ... }` trailers (`syntax.peg:75,90,99-103,114-124,195`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, InterfaceMember, Stmt};
use zed_syntax::{
    SyntaxMode, analyze_loop_syntax_ext, check_modules_structurally_equal_with_mode,
    format_expr_with_mode, format_module_canonical_with_mode, format_module_with_mode,
    format_source_canonical_with_mode, format_stmt_with_mode, parse_expr_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const SPEC_A2_MODULE_LEGACY: &str = r#"
interface Empty {}

interface Base(T) {
    val: T,
}

local interface Metric(T) {
    import Base(T),
    x: float,
    law nonneg(positional k: float = 0.0) = x + k >= 0.0,
}

struct Point {
    x: int,
    law pos(positional k: int = 1) = x + k > 0,
    y: int = 1,
}

struct TrailingLaw {
    x: int,
    law tail_ok() = x == x,
}

struct LeadingLaw {
    law head_ok() = true,
    x: int,
}

local struct ImportedStruct {
    import Base(int),
    local hidden: int = 0,
}

sig_only: int;
@ensure(true);

law add_comm(a: int, b: int) = a + b == b + a;

local law id_law(x: int) = x == x proof {
    x == x
}

proof {
    1 == 1
}

local proof named_lemma {
    2 == 2
}

proof param_lemma(a: int, b: int) {
    a + b == b + a
}

strip_units(x: float) -> float = ((x with units("m")) without units("m")) + ((x with names()) without names) proof {
    x == x
}

Point.sum(k: int) -> int {
    emit k;
    emit port <- k;
    emit port[0] <- k;
    this.x + this.y + k
} test {
    1 -> 2,
} proof {
    k == k
}
"#;

const SPEC_A2_MODULE_DOT: &str = r#"
interface Empty {}

interface Metric {
    x: float,
    law nonneg() = x >= 0.0,
}

struct Boxed {
    x: int,
    law pos() = x >= 0,
}

law refl(a: int) = a == a;

proof sym(a: int) {
    a == a
}

run(x: float, k: int) -> float {
    .v = (x with units("m")) without units("m");
    emit k;
    emit stream <- k;
    v
} proof {
    k == k
}
"#;

fn assert_roundtrip_and_idempotence(src: &str, mode: SyntaxMode) -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors in {mode:?}: {:?}",
        parsed.errors
    );

    let plain = format_module_with_mode(&parsed.arena, &interner, &parsed.top_decls, mode);
    let mut plain_int = Interner::new();
    let reparsed_plain = parse_module_with_mode(FileId(1), &plain, &mut plain_int, mode);
    assert!(
        reparsed_plain.errors.is_empty(),
        "plain formatted output failed to parse in {mode:?}:\n{plain}\nerrors: {:?}",
        reparsed_plain.errors
    );
    let plain2 = format_module_with_mode(
        &reparsed_plain.arena,
        &plain_int,
        &reparsed_plain.top_decls,
        mode,
    );
    assert_eq!(plain, plain2, "plain formatter not idempotent in {mode:?}");
    check_modules_structurally_equal_with_mode(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        &reparsed_plain.arena,
        &plain_int,
        &reparsed_plain.top_decls,
        mode,
    )
    .map_err(|e| format!("plain formatted AST differed structurally in {mode:?}: {e}"))?;

    let canon =
        format_module_canonical_with_mode(&parsed.arena, &interner, &parsed.top_decls, mode);
    let mut canon_int = Interner::new();
    let reparsed_canon = parse_module_with_mode(FileId(2), &canon, &mut canon_int, mode);
    assert!(
        reparsed_canon.errors.is_empty(),
        "canonical formatted output failed to parse in {mode:?}:\n{canon}\nerrors: {:?}",
        reparsed_canon.errors
    );
    let canon2 = format_module_canonical_with_mode(
        &reparsed_canon.arena,
        &canon_int,
        &reparsed_canon.top_decls,
        mode,
    );
    assert_eq!(
        canon, canon2,
        "canonical formatter not idempotent in {mode:?}"
    );
    check_modules_structurally_equal_with_mode(
        &parsed.arena,
        &interner,
        &parsed.top_decls,
        &reparsed_canon.arena,
        &canon_int,
        &reparsed_canon.top_decls,
        mode,
    )
    .map_err(|e| format!("canonical formatted AST differed structurally in {mode:?}: {e}"))?;

    let canon_out = format_source_canonical_with_mode(FileId(3), src, mode)
        .map_err(|e| format!("canonical format error in {mode:?}: {e:?}"))?;
    let canon_out2 = format_source_canonical_with_mode(FileId(4), &canon_out.formatted, mode)
        .map_err(|e| format!("canonical re-format error in {mode:?}: {e:?}"))?;
    assert_eq!(canon_out.formatted, canon_out2.formatted);
    Ok(())
}

#[test]
fn parses_and_roundtrips_all_spec_a2_forms_in_legacy_and_dot_assign() -> TestRes {
    assert_roundtrip_and_idempotence(SPEC_A2_MODULE_LEGACY, SyntaxMode::Legacy)?;
    assert_roundtrip_and_idempotence(SPEC_A2_MODULE_DOT, SyntaxMode::DotAssign)?;

    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(
        FileId(0),
        SPEC_A2_MODULE_LEGACY,
        &mut interner,
        SyntaxMode::Legacy,
    );
    assert!(parsed.errors.is_empty());

    let mut saw_interface = 0usize;
    let mut saw_law = 0usize;
    let mut saw_proof = 0usize;
    let mut saw_struct_law = 0usize;
    let mut struct_law_positions = Vec::new();
    let mut saw_decl_proofs = 0usize;
    for &did in &parsed.top_decls {
        if !parsed.arena.decl_proofs(did).is_empty() {
            saw_decl_proofs += parsed.arena.decl_proofs(did).len();
        }
        if !parsed.arena.struct_laws(did).is_empty() {
            saw_struct_law += parsed.arena.struct_laws(did).len();
            struct_law_positions.push(parsed.arena.struct_laws(did)[0].insert_before);
        }
        match parsed.arena.decl(did) {
            Some(Decl::Interface { members, .. }) => {
                saw_interface += 1;
                if members.len() == 3 {
                    assert!(matches!(members[0], InterfaceMember::Import { .. }));
                    assert!(matches!(members[1], InterfaceMember::Field { .. }));
                    assert!(matches!(members[2], InterfaceMember::Law { .. }));
                }
            }
            Some(Decl::Law { .. }) => saw_law += 1,
            Some(Decl::Proof { .. }) => saw_proof += 1,
            _ => {}
        }
    }
    assert_eq!(saw_interface, 3);
    assert_eq!(saw_law, 2);
    assert_eq!(saw_proof, 3);
    assert_eq!(saw_struct_law, 3);
    assert_eq!(struct_law_positions, vec![1, 1, 0]);
    assert_eq!(saw_decl_proofs, 2);
    Ok(())
}

#[test]
fn parses_and_formats_without_expr_and_emit_stmt_directly() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let mut interner = Interner::new();
        let (arena, eid, errs) = parse_expr_with_mode(
            FileId(0),
            r#"x without units("m") without names"#,
            &mut interner,
            mode,
        );
        assert!(errs.is_empty(), "{errs:?}");
        assert!(matches!(
            arena.expr(eid),
            Some(Expr::Without { args: None, .. })
        ));
        let printed = format_expr_with_mode(&arena, &interner, eid, mode);
        assert_eq!(printed, r#"x without units("m") without names"#);

        let parsed = parse_module_with_mode(
            FileId(1),
            "f(x: int) { emit x; emit port <- x; emit port[1] <- x; }",
            &mut interner,
            mode,
        );
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let Some(Decl::Function { body, .. }) = parsed.arena.decl(parsed.top_decls[0]) else {
            return Err("expected function decl".into());
        };
        let Some(Expr::Block { stmts, .. }) = parsed.arena.expr(*body) else {
            return Err("expected block body".into());
        };
        assert_eq!(stmts.len(), 3);
        assert!(matches!(
            parsed.arena.stmt(stmts[0]),
            Some(Stmt::Emit { target: None, .. })
        ));
        assert!(matches!(
            parsed.arena.stmt(stmts[1]),
            Some(Stmt::Emit {
                target: Some(_),
                ..
            })
        ));
        assert_eq!(
            format_stmt_with_mode(&parsed.arena, &interner, stmts[0], mode),
            "emit x;"
        );
        assert_eq!(
            format_stmt_with_mode(&parsed.arena, &interner, stmts[1], mode),
            "emit port <- x;"
        );
    }
    Ok(())
}

#[test]
fn structural_equality_distinguishes_all_spec_a2_variants() -> TestRes {
    let pairs = [
        ("interface A { x: int }", "interface A { y: int }"),
        (
            "interface A { import B(int) }",
            "interface A { import B(float) }",
        ),
        (
            "interface A { import B(int) }",
            "interface A { import B(int, bool) }",
        ),
        ("interface A { x: int }", "interface A { law x() = true }"),
        (
            "interface A { law p(x: int) = x == x }",
            "interface A { law p(x: float) = x == x }",
        ),
        (
            "struct S { x: int, law a() = true }",
            "struct S { law a() = true, x: int }",
        ),
        (
            "law p(x: int) = x == x;",
            "law p(x: int) = x == x proof { x == x }",
        ),
        ("proof a { 1 == 1 }", "proof b { 1 == 1 }"),
        (
            "f(x: int) -> int = x proof { x == x }",
            "f(x: int) -> int = x;",
        ),
        (
            "f(x: int) -> int = x without names;",
            r#"f(x: int) -> int = x without units("m");"#,
        ),
        ("f(x: int) { emit x; }", "f(x: int) { emit p <- x; }"),
    ];
    for (a, b) in pairs {
        let mut ia = Interner::new();
        let pa = parse_module_with_mode(FileId(0), a, &mut ia, SyntaxMode::Legacy);
        let mut ib = Interner::new();
        let pb = parse_module_with_mode(FileId(1), b, &mut ib, SyntaxMode::Legacy);
        assert!(pa.errors.is_empty() && pb.errors.is_empty());
        assert!(
            check_modules_structurally_equal_with_mode(
                &pa.arena,
                &ia,
                &pa.top_decls,
                &pb.arena,
                &ib,
                &pb.top_decls,
                SyntaxMode::Legacy,
            )
            .is_err(),
            "expected structural inequality between `{a}` and `{b}`"
        );
    }
    Ok(())
}

#[test]
fn loop_analyzer_walks_emit_and_without_and_parser_recovers_on_malformed_inputs() -> TestRes {
    let loop_src = r#"
run(n: int) {
    loop t {
        initial acc = 0;
        v = (acc with names()) without names;
        emit v;
        emit out <- v;
        acc' = acc + 1;
        while t < n;
    };
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), loop_src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let Some(Decl::Function { body, .. }) = parsed.arena.decl(parsed.top_decls[0]) else {
        return Err("expected function decl".into());
    };
    let Some(Expr::Block { stmts, .. }) = parsed.arena.expr(*body) else {
        return Err("expected block body".into());
    };
    let Some(Stmt::Expr(loop_eid)) = parsed.arena.stmt(stmts[0]) else {
        return Err("expected loop expr stmt".into());
    };
    let _ext = analyze_loop_syntax_ext(&parsed.arena, &interner, *loop_eid);

    let bad_inputs = [
        "f(x: int) = x without 123;",
        "f(x: int) { emit x }",
        "interface 123 {}",
        "interface Bad",
        "interface Bad { law missing_params = true }",
        "interface Bad { 123 }",
        "struct Bad { law missing_params = true }",
        "law 123() = true;",
        "law missing_params = true;",
        "law missing_eq(x: int) true;",
        "law missing_semi(x: int) = true",
        "f(x: int) = x",
    ];
    for bad in bad_inputs {
        let mut bi = Interner::new();
        let out = parse_module_with_mode(FileId(1), bad, &mut bi, SyntaxMode::Legacy);
        assert!(!out.errors.is_empty(), "expected parse error on `{bad}`");
    }
    Ok(())
}
