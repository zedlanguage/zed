//! Unit tests for `watch_probe_purity`: lexical comment/string state transitions,
//! promote-to-test-row edge cases, AST impurity detection, and ZIR purity traversal.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, Decl, Expr, PushTarget, Stmt};
use zed_syntax::{SyntaxMode, parse_expr_with_mode};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, ModuleBuilder, Node, NodeId,
    NodeKind, ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, ZirType,
};

use super::{
    advance_lexical_state, expr_uses_impure_builtin_ast, finalize_probe_result, node_is_impure,
    promote_probe_to_test_row, skip_single_line_string, splice_promoted_row, zir_func_is_impure,
};
use crate::watch_probe::{WatchProbeError, WatchProbeSite};

#[test]
fn lexical_state_handles_nested_blocks_triple_escapes_and_strings() {
    let mut depth = 0usize;
    let mut triple = false;

    // Nested block comments: /* outer /* inner */ still_in */
    advance_lexical_state(b"/* outer /* inner */", &mut depth, &mut triple);
    assert_eq!(depth, 1);
    advance_lexical_state(b"still inside */ // tail comment", &mut depth, &mut triple);
    assert_eq!(depth, 0);

    // Triple-quoted string with escaped quote inside.
    advance_lexical_state(b"x = \"\"\"hello \\\" world", &mut depth, &mut triple);
    assert!(triple);
    advance_lexical_state(b"more \\n text\"\"\" // after", &mut depth, &mut triple);
    assert!(!triple);

    // Single-line string with escape and unterminated string.
    assert_eq!(skip_single_line_string(b"a\\\"b\"rest", 0), 5);
    assert_eq!(skip_single_line_string(b"unterminated", 0), 12);
    advance_lexical_state(b"\"a\\\"b\" // line comment", &mut depth, &mut triple);
    assert_eq!(depth, 0);
}

#[test]
fn promote_probe_covers_all_rejection_and_splice_forms() {
    let src_semicolon = "zero() -> int = 1;\nadd(a: int, b: int) -> int = a + b;\n//> add(2, 3)\n";
    let site_ok = WatchProbeSite {
        line: 3,
        col: 1,
        line_span: (src_semicolon.len() - 14, src_semicolon.len()),
        expr: "add(2, 3)".to_owned(),
    };
    let promoted = promote_probe_to_test_row(src_semicolon, &site_ok, "5", SyntaxMode::Legacy)
        .expect("promote 2-arg");
    assert_eq!(promoted.target_fn, "add");
    assert_eq!(promoted.row_text, "(2, 3) -> 5,");
    assert!(
        promoted
            .patched_source
            .contains("test {\n    (2, 3) -> 5,\n}")
    );

    // 0-arg call promotion.
    let site_zero = WatchProbeSite {
        line: 3,
        col: 1,
        line_span: (src_semicolon.len() - 14, src_semicolon.len()),
        expr: "zero()".to_owned(),
    };
    let prom0 = promote_probe_to_test_row(src_semicolon, &site_zero, "1", SyntaxMode::Legacy)
        .expect("promote 0-arg");
    assert_eq!(prom0.row_text, "() -> 1,");

    // Existing inline single-line `test { 1 -> 2, }` triggers `prefix = "\n"`.
    let src_inline_test = "inc(x: int) -> int = x + 1 test { 1 -> 2, }\n//> inc(5)\n";
    let site_inc = WatchProbeSite {
        line: 2,
        col: 1,
        line_span: (src_inline_test.len() - 11, src_inline_test.len()),
        expr: "inc(5)".to_owned(),
    };
    let prom_inline =
        promote_probe_to_test_row(src_inline_test, &site_inc, "6", SyntaxMode::Legacy)
            .expect("append inline test");
    assert!(prom_inline.patched_source.contains("\n    5 -> 6,\n}"));

    // Existing multiline `test {\n    1 -> 2,\n}` triggers `prefix = ""`.
    let src_ml_test = "inc(x: int) -> int = x + 1 test {\n    1 -> 2,\n}\n//> inc(5)\n";
    let site_ml = WatchProbeSite {
        line: 4,
        col: 1,
        line_span: (src_ml_test.len() - 11, src_ml_test.len()),
        expr: "inc(5)".to_owned(),
    };
    let prom_ml = promote_probe_to_test_row(src_ml_test, &site_ml, "6", SyntaxMode::Legacy)
        .expect("append ml test");
    assert!(prom_ml.patched_source.contains("    5 -> 6,\n}"));

    // Block-body function without trailing `;` hits the `else` branch of `splice_promoted_row`.
    let src_block = "f(x: int) -> int { x + 1 }\n//> f(2)\n";
    let spliced = splice_promoted_row(
        src_block,
        Span::new(FileId(0), BytePos(0), BytePos(26)),
        false,
        (27, src_block.len()),
        "2 -> 3,",
    );
    assert!(spliced.contains("} test {\n    2 -> 3,\n}"));

    // Token-aware `test { ... }` splicing ignores `"test { }"` strings, `latest` idents, and
    // nested braces inside existing test rows (and comments containing `test` / `}`).
    let src_tricky = concat!(
        "label(latest: int) -> Utf8String = if latest == 0 { \"test }\" } else { \"ok\" } test {\n",
        "    0 -> \"test }\",\n",
        "    1 -> { \"ok\" }, // test }\n",
        "}\n",
        "//> label(2)\n",
    );
    let site_tricky = WatchProbeSite {
        line: 5,
        col: 1,
        line_span: (src_tricky.len() - 13, src_tricky.len()),
        expr: "label(2)".to_owned(),
    };
    let prom_tricky =
        promote_probe_to_test_row(src_tricky, &site_tricky, "\"ok\"", SyntaxMode::DotAssign)
            .expect("promote tricky");
    assert!(
        prom_tricky
            .patched_source
            .contains("1 -> { \"ok\" }, // test }\n    2 -> \"ok\",\n}"),
        "misplaced test row in:\n{}",
        prom_tricky.patched_source
    );
    let mut chk_int = Interner::new();
    let reparsed = zed_syntax::parse_module_with_mode(
        FileId(0),
        &prom_tricky.patched_source,
        &mut chk_int,
        SyntaxMode::DotAssign,
    );
    assert!(
        reparsed.errors.is_empty(),
        "promoted source failed to parse: {:?}",
        reparsed.errors
    );

    // Rejection cases: parse error, non-call expr, non-name callee (`a[0](1)`), unknown top-level fn.
    for expr in ["1 +", "1 + 2", "a[0](1)", "unknown_fn(1)"] {
        let bad = WatchProbeSite {
            line: 1,
            col: 1,
            line_span: (0, 0),
            expr: expr.to_owned(),
        };
        assert!(matches!(
            promote_probe_to_test_row(src_semicolon, &bad, "0", SyntaxMode::Legacy),
            Err(WatchProbeError::NotPromotable { .. })
        ));
    }

    // finalize_probe_result: valid word, cross-heap as_ref error, and leaked object error.
    let interner = Interner::new();
    let mut rt_ok = RtContext::new(DEFAULT_STACK_LIMIT);
    let w_ok = rt_ok.heap.alloc_rope_str_owned("ok").expect("alloc");
    let (surf, canon) = finalize_probe_result(&mut rt_ok, w_ok, &interner, 1).expect("ok");
    assert_eq!(surf, "\"ok\"");
    assert!(canon.contains("ok"));

    let mut rt_a = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut rt_b = RtContext::new(DEFAULT_STACK_LIMIT);
    let foreign_w = rt_b
        .heap
        .alloc_rope_str_owned("foreign-heap-rope-payload")
        .expect("alloc b");
    assert!(matches!(
        finalize_probe_result(&mut rt_a, foreign_w, &interner, 2),
        Err(WatchProbeError::EvalError { line: 2, .. })
    ));

    let mut rt_leak = RtContext::new(DEFAULT_STACK_LIMIT);
    let w_ret = rt_leak.heap.alloc_rope_str_owned("ret").expect("alloc ret");
    let leaked = rt_leak
        .heap
        .alloc_rope_str_owned("leak-heap-rope-payload")
        .expect("alloc leak");
    assert!(matches!(
        finalize_probe_result(&mut rt_leak, w_ret, &interner, 3),
        Err(WatchProbeError::EvalError { line: 3, .. })
    ));
    let _ = rt_leak.heap.release(leaked);
}

#[test]
fn zir_and_ast_impurity_cover_all_region_and_node_forms() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_main = interner.intern("main");
    let f_helper = interner.intern("helper");
    let p_out = interner.intern("stdout");
    let a_err = interner.intern("ioError");

    // 1. Pure recursive call + Gamma + Theta + Lambda + ElseHandle (with arm + default_arm) -> false.
    let mut b = ModuleBuilder::new();
    let (fid_h, r_h, _) = b.begin_function(f_helper, &[], true, sp).expect("h");
    let (_, c1) = b
        .emit_const(
            r_h,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c1");
    b.set_region_results(r_h, &[c1]).expect("res h");

    let (fid_m, r_m, _) = b.begin_function(f_main, &[], true, sp).expect("m");
    let (_, c0) = b
        .emit_const(
            r_m,
            ConstVal::Int(0.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c0");
    let (_, cb) = b
        .emit_const(
            r_m,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("cb");
    // Direct Apply to helper + self recursion (triggers `!visited_funcs.insert(fid)`).
    let _ = b
        .emit_apply(
            r_m,
            ApplyTarget::Direct(fid_h),
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("apply h");
    let _ = b
        .emit_apply(
            r_m,
            ApplyTarget::Direct(fid_m),
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("apply self");
    // Gamma with 2 branches.
    let (r_g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, cg0) = b
        .emit_const(
            r_g0,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("cg0");
    b.set_region_results(r_g0, &[cg0]).expect("res g0");
    let (r_g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (_, cg1) = b
        .emit_const(
            r_g1,
            ConstVal::Int(2.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("cg1");
    b.set_region_results(r_g1, &[cg1]).expect("res g1");
    let _ = b
        .emit_gamma(
            r_m,
            cb,
            &[],
            &[r_g0, r_g1],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("gamma");
    // Theta + Lambda.
    let (r_th, th_p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("th");
    let (_, th_c) = b
        .emit_const(
            r_th,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("thc");
    b.set_region_results(r_th, &[th_c, th_p[0]])
        .expect("res th");
    let _ = b
        .emit_theta(r_m, r_th, &[c0], &[EdgeFact::typed(ZirType::Int)], sp)
        .expect("theta");
    let (r_lam, _) = b.create_region(RegionKind::Lambda, &[]).expect("lam");
    let (_, cl) = b
        .emit_const(
            r_lam,
            ConstVal::Int(3.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("cl");
    b.set_region_results(r_lam, &[cl]).expect("res lam");
    let _ = b
        .emit_lambda(r_m, r_lam, 0, 1, &[], EdgeFact::typed(ZirType::Int), sp)
        .expect("lam");
    // ElseHandle with arm + default_arm.
    let (r_eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, ceb) = b
        .emit_const(
            r_eb,
            ConstVal::Int(4.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ceb");
    b.set_region_results(r_eb, &[ceb]).expect("res eb");
    let (r_ea, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ea");
    let (_, cea) = b
        .emit_const(
            r_ea,
            ConstVal::Int(5.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("cea");
    b.set_region_results(r_ea, &[cea]).expect("res ea");
    let (r_ed, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    let (_, ced) = b
        .emit_const(
            r_ed,
            ConstVal::Int(6.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ced");
    b.set_region_results(r_ed, &[ced]).expect("res ed");
    let _ = b
        .emit_else_handle(
            r_m,
            r_eb,
            &[ElseArm {
                atom: a_err,
                handler: r_ea,
            }],
            Some(r_ed),
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )
        .expect("else handle");
    b.set_region_results(r_m, &[c0]).expect("res m");
    let mut pure_mod = b.finish();
    assert!(!zir_func_is_impure(&pure_mod, fid_m));

    // OOB FuncId, OOB RegionId, OOB NodeId, and Gamma/ElseHandle with OOB spans return false cleanly.
    assert!(!zir_func_is_impure(&pure_mod, FuncId(999)));
    assert!(!node_is_impure(
        &pure_mod,
        NodeId(999),
        &mut Vec::new(),
        &mut Vec::new()
    ));
    let bad_gamma_nid = NodeId(pure_mod.nodes.len() as u32);
    pure_mod.nodes.push(Node {
        region: r_m,
        kind: NodeKind::Gamma {
            branches: IdSpan::new(999, 2),
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    assert!(!node_is_impure(
        &pure_mod,
        bad_gamma_nid,
        &mut Vec::new(),
        &mut Vec::new()
    ));
    let bad_else_nid = NodeId(pure_mod.nodes.len() as u32);
    pure_mod.nodes.push(Node {
        region: r_m,
        kind: NodeKind::ElseHandle {
            body: r_m,
            arms: IdSpan::new(999, 2),
            default_arm: None,
        },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    assert!(!node_is_impure(
        &pure_mod,
        bad_else_nid,
        &mut Vec::new(),
        &mut Vec::new()
    ));
    pure_mod.funcs.push(zed_zir::FuncDef {
        name: f_main,
        body: RegionId(999),
        exported: false,
        span: sp,
    });
    assert!(!zir_func_is_impure(
        &pure_mod,
        FuncId((pure_mod.funcs.len() - 1) as u32)
    ));

    // 2. PortCall inside region -> impure == true.
    let mut b_port = ModuleBuilder::new();
    let (fid_p, r_p, _) = b_port.begin_function(f_main, &[], true, sp).expect("p");
    let (_, cp) = b_port
        .emit_const(
            r_p,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("cp");
    let _ = b_port
        .emit_port_call(
            r_p,
            p_out,
            PortOp::Push,
            &[cp],
            &[EdgeFact::typed(ZirType::Unit)],
            sp,
        )
        .expect("port call");
    b_port.set_region_results(r_p, &[cp]).expect("res p");
    assert!(zir_func_is_impure(&b_port.finish(), fid_p));

    // 3. Non-PortCall node with Purity::Impure output edge fact -> impure == true.
    let mut b_imp = ModuleBuilder::new();
    let (fid_i, r_i, _) = b_imp.begin_function(f_main, &[], true, sp).expect("i");
    let (_, ci) = b_imp
        .emit_const(
            r_i,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ci");
    let mut imp_fact = EdgeFact::typed(ZirType::Int);
    imp_fact.purity = Purity::Impure;
    let _ = b_imp
        .emit_prim(r_i, PrimOp::Add, &[ci, ci], imp_fact, sp)
        .expect("imp prim");
    b_imp.set_region_results(r_i, &[ci]).expect("res i");
    assert!(zir_func_is_impure(&b_imp.finish(), fid_i));

    // 4. AST impurity: Stmt::Push and WalkItem::Decl.
    let mut ast_interner = Interner::new();
    let (a1, e1, errs1) = parse_expr_with_mode(
        FileId(0),
        "{ stdout <- \"x\"; 1 }",
        &mut ast_interner,
        SyntaxMode::Legacy,
    );
    assert!(errs1.is_empty());
    assert!(expr_uses_impure_builtin_ast(&a1, e1, &ast_interner));

    // Direct AST with Stmt::Decl wrapping a pure function and Stmt::Push.
    let mut arena = AstArena::new();
    let x_sym = ast_interner.intern("x");
    let lit = arena.alloc_expr(Expr::Int(ast_interner.intern("1")), sp);
    let inner_decl = arena.alloc_decl(
        Decl::Function {
            local: true,
            name: x_sym,
            params: Vec::new(),
            ret_ty: None,
            body: lit,
            tests: Vec::new(),
        },
        sp,
    );
    let st_decl = arena.alloc_stmt(Stmt::Decl(inner_decl), sp);
    let blk_pure = arena.alloc_expr(
        Expr::Block {
            stmts: vec![st_decl],
            tail: Some(lit),
        },
        sp,
    );
    assert!(!expr_uses_impure_builtin_ast(
        &arena,
        blk_pure,
        &ast_interner
    ));

    let st_push = arena.alloc_stmt(
        Stmt::Push {
            target: PushTarget {
                path: vec![x_sym],
                port: None,
                keys: Vec::new(),
            },
            value: lit,
        },
        sp,
    );
    let blk_push = arena.alloc_expr(
        Expr::Block {
            stmts: vec![st_push],
            tail: None,
        },
        sp,
    );
    assert!(expr_uses_impure_builtin_ast(
        &arena,
        blk_push,
        &ast_interner
    ));
}
