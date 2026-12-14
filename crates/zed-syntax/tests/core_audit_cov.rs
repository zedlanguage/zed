//! Coverage regression tests for `zed-syntax` remap, dot-assign diagnostics,
//! range-type parsing, and user-grammar charsets.

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{ExprId, RemapBinder, RemapClause, RemapOutLevel};
use zed_syntax::diag::syntax_error_to_diag;
use zed_syntax::parser::parse_module;
use zed_syntax::user_grammar::CharSet256;

#[test]
fn remap_clause_child_traversal_forward_and_reverse_with_reducer() {
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let mut interner = Interner::new();
    let k1 = interner.intern("k1");
    let k2 = interner.intern("k2");
    let remap = RemapClause {
        source: ExprId(10),
        key_binders: vec![RemapBinder {
            name: Some(k1),
            span: sp,
        }],
        input_tupled: false,
        val_binder: RemapBinder {
            name: Some(k2),
            span: sp,
        },
        out_keys: vec![
            RemapOutLevel {
                label: Some(k1),
                expr: ExprId(20),
                span: sp,
            },
            RemapOutLevel {
                label: Some(k2),
                expr: ExprId(21),
                span: sp,
            },
        ],
        output_tupled: false,
        val_label: None,
        out_val: ExprId(30),
        reducer: Some(ExprId(40)),
    };
    let mut fwd = Vec::new();
    remap.for_each_child_expr(|id| fwd.push(id.0));
    assert_eq!(fwd, vec![10, 20, 21, 30, 40]);

    let mut rev = Vec::new();
    remap.for_each_child_expr_rev(|id| rev.push(id.0));
    assert_eq!(rev, vec![40, 30, 21, 20, 10]);
    let mut remap_no_red = remap;
    remap_no_red.reducer = None;
    fwd.clear();
    rev.clear();
    remap_no_red.for_each_child_expr(|id| fwd.push(id.0));
    remap_no_red.for_each_child_expr_rev(|id| rev.push(id.0));
    assert_eq!(fwd, vec![10, 20, 21, 30]);
    assert_eq!(rev, vec![30, 21, 20, 10]);
}

#[test]
fn diag_dot_assign_covers_half_named_arrow_error() {
    let mut interner = Interner::new();
    let src = "f(g: (a: int, int) -> int) -> int = g(1, 2);";
    let res = parse_module(FileId(0), src, &mut interner);
    assert!(!res.errors.is_empty(), "expected HalfNamedArrow error");
    let diags: Vec<_> = res.errors.iter().map(syntax_error_to_diag).collect();
    assert!(
        diags.iter().any(|d| d.code == "E_HALF_NAMED_ARROW"),
        "expected E_HALF_NAMED_ARROW, got {diags:?}"
    );
}

#[test]
fn ty_range_covers_ident_expr_range_and_unknown_bracket_word() {
    let mut interner = Interner::new();
    let src = "f(x: int[lo + 1..=hi], y: float[finite], z: float[bogus]) -> int = x;";
    let res = parse_module(FileId(0), src, &mut interner);
    assert!(res.errors.is_empty(), "unexpected errors: {:?}", res.errors);
}

#[test]
fn user_grammar_charset_ascii_count() {
    let mut cs = CharSet256::empty();
    assert_eq!(cs.ascii_count(), 0);
    for b in b'0'..=b'9' {
        cs.insert_byte(b);
    }
    for b in b'a'..=b'z' {
        cs.insert_byte(b);
    }
    assert_eq!(cs.ascii_count(), 36);
}
