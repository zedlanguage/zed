//! Wave 2 coverage closure tests for `zed-syntax`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "integration test assertions"
)]

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{
    AstArena, Expr, ExprId, IndexKey, InitTarget, RemapBinder, RemapClause, RemapOutLevel,
    analyze_loop_syntax, collect_loop_primed_targets, extract_mut_root_var, is_primed_name,
    primed_base_name,
};
use zed_syntax::user_grammar::{CharClass, CharSet256, ScalarType};
use zed_syntax::{MixedIfRepair, SyntaxError, parse_module, syntax_error_to_diag};

fn sp(start: u32, end: u32) -> Span {
    Span::new(FileId(0), BytePos(start), BytePos(end))
}

#[test]
fn remap_clause_child_expr_forward_and_reverse() {}

#[test]
fn remap_clause_child_expr_forward_and_reverse_arena() {
    let mut arena = AstArena::new();
    let e_src = arena.alloc_expr(Expr::Error, sp(0, 1));
    let e_k0 = arena.alloc_expr(Expr::Error, sp(1, 2));
    let e_k1 = arena.alloc_expr(Expr::Error, sp(2, 3));
    let e_val = arena.alloc_expr(Expr::Error, sp(3, 4));
    let e_red = arena.alloc_expr(Expr::Error, sp(4, 5));

    let clause = RemapClause {
        source: e_src,
        key_binders: vec![RemapBinder {
            name: None,
            span: sp(0, 1),
        }],
        input_tupled: false,
        val_binder: RemapBinder {
            name: None,
            span: sp(1, 2),
        },
        out_keys: vec![
            RemapOutLevel {
                label: None,
                expr: e_k0,
                span: sp(1, 2),
            },
            RemapOutLevel {
                label: None,
                expr: e_k1,
                span: sp(2, 3),
            },
        ],
        output_tupled: false,
        val_label: None,
        out_val: e_val,
        reducer: Some(e_red),
    };

    fn collect_both(c: &RemapClause) -> (Vec<ExprId>, Vec<ExprId>) {
        let mut fwd = Vec::new();
        c.for_each_child_expr(|e| fwd.push(e));
        let mut rev = Vec::new();
        c.for_each_child_expr_rev(|e| rev.push(e));
        (fwd, rev)
    }
    let (fwd, rev) = collect_both(&clause);
    assert_eq!(fwd, vec![e_src, e_k0, e_k1, e_val, e_red]);
    assert_eq!(rev, vec![e_red, e_val, e_k1, e_k0, e_src]);

    let no_red = RemapClause {
        reducer: None,
        ..clause
    };
    let (fwd2, rev2) = collect_both(&no_red);
    assert_eq!(fwd2, vec![e_src, e_k0, e_k1, e_val]);
    assert_eq!(rev2, vec![e_val, e_k1, e_k0, e_src]);
}

#[test]
fn ast_gen_helpers_loop_summary_and_primed_targets() {
    let src = "\
demo(n: int) -> int = {
    arr = [1, 2];
    arr' = arr;
    w = loop {
        initial x: int = 0;
        initial a, b = (1, 2);
        initial w::frames[-2].p = 0;
        initial grid[0] = 0;
        tmp = x + 1;
        while x < n;
        x' = tmp;
        p' = p + 1;
        grid'[0] = x;
        y' = 1;
        arr*.push(x);
        if x == 3 { break; };
        until x >= n;
        x
    };
    w.x
};
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "errors: {:?}", parsed.errors);

    let mut loop_expr = None;
    let mut loop_body = None;
    for idx in 0..parsed.arena.expr_count() {
        let eid = ExprId(idx as u32);
        if let Some(Expr::Loop { body, .. }) = parsed.arena.expr(eid) {
            loop_expr = Some(eid);
            loop_body = Some(body);
            break;
        }
    }
    let loop_expr = loop_expr.expect("loop expr");
    let loop_body = loop_body.expect("loop body");

    let summary = analyze_loop_syntax(&parsed.arena, &interner, loop_expr);
    assert!(summary.has_stops());
    assert_eq!(summary.while_stops().count(), 1);
    assert_eq!(summary.until_stops().count(), 1);
    assert_eq!(summary.break_stops().count(), 1);

    let x_sym = interner.get("x").expect("x");
    let tmp_sym = interner.get("tmp").expect("tmp");
    assert!(summary.has_gen_var(x_sym));
    assert!(summary.is_local_hidden(tmp_sym));

    let targets = collect_loop_primed_targets(&parsed.arena, &interner, *loop_body);
    assert!(!targets.is_empty());
    let x_prime = interner.get("x'").expect("x'");
    let y_prime = interner.get("y'").expect("y'");
    assert!(targets.contains(&(x_prime, true)));
    assert!(targets.contains(&(y_prime, false)));

    assert_eq!(primed_base_name(&interner, x_prime), Some("x"));
    assert_eq!(is_primed_name(&interner, x_prime), Some(x_sym));
    assert_eq!(primed_base_name(&interner, x_sym), None);
}

#[test]
fn ast_gen_mut_root_and_init_targets() {
    let mut interner = Interner::new();
    let x_sym = interner.intern("x");
    let tmp_sym = interner.intern("tmp");
    let mut arena = AstArena::new();
    let base_e = arena.alloc_expr(Expr::Name(x_sym), sp(0, 1));
    let safe_e = arena.alloc_expr(
        Expr::SafeField {
            receiver: base_e,
            field: tmp_sym,
        },
        sp(0, 4),
    );
    let idx_e = arena.alloc_expr(
        Expr::Index {
            receiver: safe_e,
            index: base_e,
        },
        sp(0, 6),
    );
    let lit_e = arena.alloc_expr(Expr::Error, sp(6, 7));
    assert_eq!(extract_mut_root_var(&arena, idx_e), Some(x_sym));
    assert_eq!(extract_mut_root_var(&arena, lit_e), None);

    let k_bound = IndexKey::Bound {
        name: x_sym,
        iter: base_e,
        span: sp(1, 5),
    };
    let k_expr = IndexKey::Expr {
        expr: base_e,
        span: sp(6, 8),
    };
    assert_eq!(k_bound.span(), sp(1, 5));
    assert_eq!(k_expr.span(), sp(6, 8));

    let t_names = InitTarget::Names(vec![x_sym]);
    let t_idx = InitTarget::Indexed {
        name: x_sym,
        keys: vec![k_expr],
    };
    assert!(t_names.is_unkeyed());
    assert!(!t_names.is_keyed());
    assert!(!t_idx.is_unkeyed());
    assert!(t_idx.is_keyed());
}

#[test]
fn diag_dot_assign_all_variants_and_repairs() {
    let cases = vec![
        SyntaxError::HalfNamedArrow { span: sp(0, 10) },
        SyntaxError::ChainedElse {
            else_span: sp(0, 4),
            span: sp(0, 12),
        },
        SyntaxError::ChainedElse {
            else_span: sp(0, 4),
            span: sp(0, 4),
        },
        SyntaxError::BareElse {
            else_span: sp(0, 4),
            insert_pat_at: sp(4, 4),
            span: sp(0, 8),
        },
        SyntaxError::BareElse {
            else_span: sp(0, 4),
            insert_pat_at: sp(5, 5),
            span: sp(0, 8),
        },
        SyntaxError::DotOnStateUpdate {
            dot_span: sp(10, 11),
            name: "x".to_owned(),
            init_name_start: Some(sp(2, 2)),
            span: sp(10, 15),
        },
        SyntaxError::DotOnStateUpdate {
            dot_span: sp(10, 11),
            name: "x".to_owned(),
            init_name_start: None,
            span: sp(10, 15),
        },
        SyntaxError::MixedIfBranchForm {
            span: sp(0, 20),
            repair: MixedIfRepair::WrapExprInBraces {
                arm_start: sp(10, 10),
                arm_end: sp(15, 15),
            },
        },
        SyntaxError::MixedIfBranchForm {
            span: sp(0, 20),
            repair: MixedIfRepair::SwitchThenToBlock {
                then_delete_span: sp(5, 10),
            },
        },
        SyntaxError::MixedIfBranchForm {
            span: sp(0, 20),
            repair: MixedIfRepair::InsertThenBeforeBlock {
                block_start: sp(5, 5),
            },
        },
        SyntaxError::MissingSemiBeforeDotBind {
            dot_start: sp(5, 5),
            eq_span: sp(8, 9),
            span: sp(5, 12),
        },
    ];
    for err in &cases {
        let diag = syntax_error_to_diag(err);
        assert!(!diag.code.is_empty());
        assert!(!diag.headline.is_empty());
    }
}

#[test]
fn charset256_and_ty_range_refinement_edges() {
    let mut cs = CharSet256::empty();
    cs.insert_char('a');
    cs.insert_char('é');
    assert!(cs.contains_char('a'));
    assert!(cs.contains_char('é'));
    assert!(!cs.contains_char('b'));
    assert!(cs.may_match_utf8_lead_byte(b'a'));
    assert!(cs.may_match_utf8_lead_byte(0xC3));
    assert!(!cs.may_match_utf8_lead_byte(b'z'));
    assert_eq!(cs.ascii_count(), 1);

    let mut cs2 = CharSet256::empty();
    assert!(cs2.union_with(cs));
    assert!(!cs2.union_with(cs));
    assert!(cs2.intersects(cs));

    assert_eq!(
        CharSet256::from_char_class(CharClass::Alpha).ascii_count(),
        52
    );
    assert_eq!(
        CharSet256::from_char_class(CharClass::Digit).ascii_count(),
        10
    );
    assert_eq!(
        CharSet256::from_char_class(CharClass::Alnum).ascii_count(),
        62
    );
    assert_eq!(
        CharSet256::from_char_class(CharClass::Space).ascii_count(),
        4
    );
    assert!(CharSet256::from_char_class(CharClass::Any).non_ascii);

    assert!(CharSet256::from_text_scalar_first(ScalarType::Int).contains_byte(b'-'));
    assert!(CharSet256::from_text_scalar_first(ScalarType::F64).contains_byte(b'i'));
    assert!(CharSet256::from_text_scalar_first(ScalarType::Bool).contains_byte(b't'));
    assert!(CharSet256::from_text_scalar_continue(ScalarType::Int).contains_byte(b'5'));
    assert!(CharSet256::from_text_scalar_continue(ScalarType::F32).contains_byte(b'e'));
    assert_eq!(
        CharSet256::from_text_scalar_continue(ScalarType::Bool).ascii_count(),
        0
    );

    let mut interner = Interner::new();
    let ok_src = "\
type T1 = int[0..=10, 20..<30, 40.., _..=5, 7];
type T2 = f64[finite, >= 0.0, x < 10.0, unknownword];
type T3 = str[len 1..=8, len >= 2, card == 3];
type T4 = (s: str where s == \"ok\" for s in int);
type T5 = int where true;
type T6 = int[a..=b, _..<c];
";
    let parsed_ok = parse_module(FileId(0), ok_src, &mut interner);
    assert!(
        parsed_ok.errors.is_empty(),
        "errors: {:?}",
        parsed_ok.errors
    );

    let err_src = "\
type Bad1 = (s: str);
type Bad2 = int[0 + 1 2];
type Bad3 = int[0..=1, ];
";
    let parsed_err = parse_module(FileId(1), err_src, &mut interner);
    assert!(!parsed_err.errors.is_empty());
}
