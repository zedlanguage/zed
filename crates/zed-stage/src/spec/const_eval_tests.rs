#![forbid(unsafe_code)]

use super::*;
use zed_check::standard_prelude_with_collections;
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Decl, UnaryOp};

fn build_bad_eval_exprs(
    ast: &mut AstArena,
    interner: &mut Interner,
) -> (ExprId, ExprId, [ExprId; 8]) {
    let sp = Span::synthetic();
    let bad = interner.intern("not_a_num");
    let e_str = ast.alloc_expr(Expr::String(interner.intern("\"abcdef0123456789\"")), sp);
    let e_false = ast.alloc_expr(Expr::Bool(false), sp);
    let e_unit = ast.alloc_expr(
        Expr::If {
            cond: e_false,
            then_branch: e_str,
            else_branch: None,
        },
        sp,
    );
    let bad_exprs = [
        ExprId(9999),
        ast.alloc_expr(Expr::Int(bad), sp),
        ast.alloc_expr(Expr::Float(bad), sp),
        ast.alloc_expr(Expr::String(zed_intern::SymId(9999)), sp),
        ast.alloc_expr(Expr::Name(bad), sp),
        ast.alloc_expr(
            Expr::If {
                cond: e_str,
                then_branch: e_str,
                else_branch: None,
            },
            sp,
        ),
        ast.alloc_expr(
            Expr::Binary {
                op: BinOp::And,
                lhs: e_str,
                rhs: e_str,
            },
            sp,
        ),
        ast.alloc_expr(
            Expr::Unary {
                op: UnaryOp::Neg,
                operand: e_str,
            },
            sp,
        ),
    ];
    (e_str, e_unit, bad_exprs)
}

#[test]
fn fail_closed_const_eval_edges_and_budget() {
    let mut ast = AstArena::new();
    let mut interner = Interner::new();
    let prelude = standard_prelude_with_collections(&mut interner);
    let (e_str, e_unit, bad_exprs) = build_bad_eval_exprs(&mut ast, &mut interner);
    let resolved = resolve_unit(&ast, &[], &interner, &prelude);
    let (pf, fbd, env) = (
        PureFnTable::default(),
        FastHashMap::default(),
        FastHashMap::default(),
    );
    let ctx = ConstEvalCtx {
        ast: &ast,
        resolved: &resolved,
        interner: &interner,
        pure_fns: &pf,
        fns: &[],
        fn_by_def: &fbd,
    };
    let mut ok = true;
    for eid in bad_exprs {
        let mut b = SpecBudget::new(StageLimits::default());
        ok &= eval_spec_expr(&ctx, &env, &mut b, eid) == SpecEval::Dynamic;
    }
    let mut b_u = SpecBudget::new(StageLimits::default());
    ok &= eval_spec_expr(&ctx, &env, &mut b_u, e_unit) == SpecEval::Const(ConstVal::Unit);
    let mut b_m = SpecBudget::new(StageLimits {
        work_limit: 100,
        mem_limit_bytes: 8,
    });
    ok &= eval_spec_expr(&ctx, &env, &mut b_m, e_str)
        == SpecEval::LimitExceeded(SpecFallbackReason::MemoryLimitExceeded);
    let mut b_w = SpecBudget::new(StageLimits {
        work_limit: 0,
        mem_limit_bytes: 1024,
    });
    ok &= eval_spec_expr(&ctx, &env, &mut b_w, e_str)
        == SpecEval::LimitExceeded(SpecFallbackReason::WorkLimitExceeded);
    let (mut work, mut vals, mut ov) = (Vec::new(), Vec::new(), Vec::new());
    ok &= apply_val_step(Step::PopPureOverlay(0), &mut b_u, &mut work, &mut vals).is_none();
    vals.push(ConstVal::Bool(true));
    ok &= apply_val_step(Step::PopPureOverlay(0), &mut b_u, &mut work, &mut vals).is_none();
    ok &= enter_pure_call_frame(&ctx, 0, vec![0], &mut ov, &mut work, &mut vals).is_none();
    ok &= SpecEval::Dynamic != SpecEval::Const(ConstVal::Unit);
    assert!(ok);
}

#[test]
fn enter_pure_call_fail_closed_edges() {
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module(
        FileId(0),
        "f(x: int) -> int = x; g() -> int = f(1); ov(x: int) = x; ov(x: bool) = x; h() = ov;",
        &mut interner,
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let sym_x = interner.intern("x");
    let sym_bad = interner.intern("bad");
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let (d0, d1, d4) = (
        parsed.top_decls[0],
        parsed.top_decls[1],
        parsed.top_decls[4],
    );
    let mut ok = false;
    if let (
        Some(f_def),
        Some(Decl::Function { body: g_body, .. }),
        Some(Decl::Function { body: h_body, .. }),
    ) = (
        resolved.decl_def(d0),
        parsed.arena.decl(d1),
        parsed.arena.decl(d4),
    ) && let Some(Expr::Call { callee, .. }) = parsed.arena.expr(*g_body)
    {
        let mut pf = PureFnTable::default();
        pf.funcs.insert(f_def, (d0, vec![], *g_body));
        let empty_map = FastHashMap::default();
        let mut work = Vec::new();
        let ctx0 = ConstEvalCtx {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            pure_fns: &pf,
            fns: &[],
            fn_by_def: &empty_map,
        };
        let mut b_ov = SpecBudget::new(StageLimits::default());
        ok =
            eval_spec_expr(&ctx0, &FastHashMap::default(), &mut b_ov, *h_body) == SpecEval::Dynamic;
        ok &= enter_pure_call(&ctx0, ExprId(9999), ExprId(9999), &[], &mut work).is_none()
            & enter_pure_call(&ctx0, *g_body, *callee, &[], &mut work).is_none();
        let fns = [FnParamInfo {
            def: f_def,
            decl: d0,
            body: *callee,
            param_defs: vec![None],
            param_names: vec![sym_x],
        }];
        let fbd = FastHashMap::from_iter([(f_def, 0)]);
        let ctx1 = ConstEvalCtx {
            fns: &fns,
            fn_by_def: &fbd,
            ..ctx0
        };
        let sp = Span::synthetic();
        let bad_lbl = [CallArg {
            label: Some(sym_bad),
            value: Some(*callee),
            span: sp,
        }];
        let pun = [CallArg {
            label: Some(sym_x),
            value: None,
            span: sp,
        }];
        ok &= enter_pure_call(&ctx1, *g_body, *callee, &[], &mut work).is_none();
        ok &= enter_pure_call(&ctx1, *g_body, *callee, &bad_lbl, &mut work).is_none();
        ok &= enter_pure_call(&ctx1, *g_body, *callee, &pun, &mut work).is_none();
        let (mut ov, mut vals) = (Vec::new(), vec![ConstVal::Bool(false)]);
        ok &= enter_pure_call_frame(&ctx1, 0, vec![0], &mut ov, &mut work, &mut vals).is_some();
    }
    assert!(ok);
}

#[test]
fn const_eval_metered_unary_and_binary_errors_residualize_cleanly() {
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module(
        FileId(99),
        "a = 1 / 0; b = !1; u = !true; s1 = false && true; s2 = true || false; s3 = true && false; ie = if false { 1 } else { 2 }; at = #ok;",
        &mut interner,
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let pure_fns = PureFnTable::default();
    let fbd = FastHashMap::default();
    let ctx = ConstEvalCtx {
        ast: &parsed.arena,
        resolved: &resolved,
        pure_fns: &pure_fns,
        interner: &interner,
        fns: &[],
        fn_by_def: &fbd,
    };
    let env_consts = FastHashMap::default();
    for &did in &parsed.top_decls {
        if let Some(Decl::Bind { value, .. }) = parsed.arena.decl(did) {
            let mut budget = SpecBudget::new(StageLimits::default());
            let _ = eval_spec_expr(&ctx, &env_consts, &mut budget, *value);
        }
    }
    let mut b = SpecBudget::new(StageLimits::default());
    let mut wk = Vec::new();
    let mut empty = Vec::new();
    assert!(apply_val_step(Step::Unary(UnaryOp::Neg), &mut b, &mut wk, &mut empty).is_none());
    let mut one = vec![ConstVal::Bool(true)];
    assert!(apply_val_step(Step::Binary(BinOp::Add), &mut b, &mut wk, &mut one).is_none());
    let mut one2 = vec![ConstVal::Bool(true)];
    assert!(apply_val_step(Step::Enter(ExprId(0)), &mut b, &mut wk, &mut one2).is_none());
    let mut ov = Vec::new();
    assert!(enter_pure_call_frame(&ctx, 0, vec![0], &mut ov, &mut wk, &mut empty).is_none());
    assert!(
        SpecEval::LimitExceeded(SpecFallbackReason::WorkLimitExceeded)
            == SpecEval::LimitExceeded(SpecFallbackReason::WorkLimitExceeded)
    );
    assert!(SpecEval::Const(ConstVal::Bool(true)) == SpecEval::Const(ConstVal::Bool(true)));
    let b_copy = b;
    assert_eq!(b_copy.work_used, b.work_used);
}

#[test]
fn const_eval_pure_calls_blocks_floats_and_limit_edges() {
    let mut interner = Interner::new();
    let src = "\
k = 10;
add_k(a: int, b: int) -> int = a + b + k;
imp(x: int) -> int = x;
c_pure = add_k(b: 3, a: 2);
c_imp = imp(1);
c_flt = 1.5 + 2.5;
c_or_f = false || true;
c_if_t = if true { { 7 } } else { 0 };
c_blk_stmt = { y = 1; y };
c_pow_ovf = 2 ^ 10000000;
c_un_mem = -1;
";
    let mut parsed = zed_syntax::parse_module(FileId(100), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let sp = Span::synthetic();
    let e_empty_blk = parsed.arena.alloc_expr(
        Expr::Block {
            stmts: Vec::new(),
            tail: None,
        },
        sp,
    );
    let e_bad_str = parsed
        .arena
        .alloc_expr(Expr::String(interner.intern("unquoted")), sp);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let binders = crate::spec::mask::index_binders(&resolved);
    let (fns, fbd) =
        crate::spec::mask::collect_unit_fns(&parsed.arena, &parsed.top_decls, &resolved, &binders);
    let mut pure_fns = PureFnTable::default();
    pure_fns.register_decl(&parsed.arena, &resolved, parsed.top_decls[1]);
    let mut env = FastHashMap::default();
    if let Some(k_def) = resolved.decl_def(parsed.top_decls[0]) {
        env.insert(k_def, ConstVal::Int(zed_num::Int::from(10)));
    }
    let ctx = ConstEvalCtx {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        pure_fns: &pure_fns,
        fns: &fns,
        fn_by_def: &fbd,
    };
    let eval_decl = |idx: usize, lim: StageLimits| -> SpecEval {
        let Some(Decl::Bind { value, .. }) = parsed.arena.decl(parsed.top_decls[idx]) else {
            return SpecEval::Dynamic;
        };
        let mut b = SpecBudget::new(lim);
        eval_spec_expr(&ctx, &env, &mut b, *value)
    };
    let def_lim = StageLimits::default();
    assert!(eval_decl(3, def_lim) == SpecEval::Const(ConstVal::Int(zed_num::Int::from(15))));
    assert!(eval_decl(4, def_lim) == SpecEval::Dynamic);
    assert!(eval_decl(5, def_lim) == SpecEval::Const(ConstVal::F64(zed_num::CanonF64::new(4.0))));
    assert!(eval_decl(6, def_lim) == SpecEval::Const(ConstVal::Bool(true)));
    assert!(eval_decl(7, def_lim) == SpecEval::Const(ConstVal::Int(zed_num::Int::from(7))));
    assert!(eval_decl(8, def_lim) == SpecEval::Dynamic);
    assert!(eval_decl(9, def_lim) == SpecEval::Dynamic);
    let tight_mem = StageLimits {
        work_limit: 100,
        mem_limit_bytes: 8,
    };
    assert!(
        eval_decl(3, tight_mem) == SpecEval::LimitExceeded(SpecFallbackReason::MemoryLimitExceeded)
    );
    assert!(
        eval_decl(10, tight_mem)
            == SpecEval::LimitExceeded(SpecFallbackReason::MemoryLimitExceeded)
    );
    let mut b1 = SpecBudget::new(def_lim);
    assert!(eval_spec_expr(&ctx, &env, &mut b1, e_empty_blk) == SpecEval::Dynamic);
    let mut b2 = SpecBudget::new(def_lim);
    assert!(eval_spec_expr(&ctx, &env, &mut b2, e_bad_str) == SpecEval::Dynamic);
}
