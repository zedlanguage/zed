use super::*;
use crate::elab::reduce_par_lower::{
    carrier_for_combiner, extract_coll_elem_ty, policy_code_for_carrier, strip_empty_atom,
    type_matches_atom,
};
use zed_kernel::Prim as KPrim;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Expr};
use zed_syntax::{SyntaxMode, parse_module_with_mode};
use zed_types::TypeArena;
use zed_zir::ZirType;

#[test]
fn reduce_plan_and_par_lower_branch_coverage() {
    // 1. ParFoldCombiner::kernel_prim & flag_op across all 9 variants.
    let cases = [
        (ParFoldCombiner::Add, KPrim::Add),
        (ParFoldCombiner::Mul, KPrim::Mul),
        (ParFoldCombiner::Min, KPrim::Min),
        (ParFoldCombiner::Max, KPrim::Max),
        (ParFoldCombiner::And, KPrim::And),
        (ParFoldCombiner::Or, KPrim::Or),
        (ParFoldCombiner::BitAnd, KPrim::BitAnd),
        (ParFoldCombiner::BitOr, KPrim::BitOr),
        (ParFoldCombiner::BitXor, KPrim::BitXor),
    ];
    for (comb, kprim) in cases {
        assert_eq!(comb.kernel_prim(), kprim);
        let _ = comb.flag_op();
    }

    // 2. AST combiner / policy / unwrap edge branches via real parsed expressions.
    let src = "\
        f(xs: [int], ys: [f64], bs: [bool]) -> int = {\n\
            local a = @canonicalTree (xs >< ((x, y) -> x + y));\n\
            local b = @canonicalTree (xs >< ((x, y) -> x - y));\n\
            local c = @canonicalTree (xs >< ((x, y) -> 1));\n\
            local d = @canonicalTree (xs >< ((x, y) -> min(x, y)));\n\
            local e = @canonicalTree (xs >< ((x, y) -> min(y, x)));\n\
            local e2 = @canonicalTree (xs >< ((x, y) -> min(x, x)));\n\
            local e3 = @canonicalTree (xs >< abs);\n\
            local g = @canonicalTree (xs >< unknown_fn);\n\
            local h = @compensated (xs >< (+));\n\
            local i = @exact (ys >< (*));\n\
            local j = @canonicalTree (bs >< (&&));\n\
            local k = @canonicalTree (bs >< (||));\n\
            local m = @canonicalTree 42;\n\
            local n = @canonicalTree @exact (ys >< (+));\n\
            local o = @canonicalTree (@exact (ys >< (+)));\n\
            local p = @canonicalTree (@inline (xs >< (+)));\n\
            local q = len(xs);\n\
            0\n\
        };\n";
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let _typed = crate::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );

    // Direct unwrap_expr_op & unwrap_annotated_reduce & recognize_combiner edge probes.
    let mut ast = AstArena::new();
    let sp = Span::synthetic();
    let sx = interner.intern("x");
    let sy = interner.intern("y");
    let e_int = ast.alloc_expr(Expr::Int(interner.intern("1")), sp);
    let e_x = ast.alloc_expr(Expr::Name(sx), sp);
    let e_y = ast.alloc_expr(Expr::Name(sy), sp);
    let e_bin = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_x,
            rhs: e_y,
        },
        sp,
    );
    let mk_p = |name| zed_syntax::ast::Param {
        name,
        ty: None,
        default: None,
        span: sp,
    };
    let e_lam_bin = ast.alloc_expr(
        Expr::Lambda {
            params: vec![mk_p(sx), mk_p(sy)],
            body: e_bin,
        },
        sp,
    );
    let e_lam_const = ast.alloc_expr(
        Expr::Lambda {
            params: vec![mk_p(sx), mk_p(sy)],
            body: e_int,
        },
        sp,
    );
    let ann_lam = ast.alloc_expr(
        Expr::Annotated {
            annots: vec![Annot {
                name: interner.intern("inline"),
                has_parens: false,
                args: Vec::new(),
                span: sp,
            }],
            expr: e_lam_bin,
        },
        sp,
    );
    assert_eq!(unwrap_expr_op(&ast, e_int), None);
    assert_eq!(unwrap_expr_op(&ast, e_lam_bin), Some(BinOp::Sub));
    assert_eq!(unwrap_expr_op(&ast, ann_lam), Some(BinOp::Sub));
    assert_eq!(unwrap_expr_op(&ast, e_lam_const), None);
    assert_eq!(strip_annots(&ast, ann_lam), e_lam_bin);
    let ann_not_red = ast.alloc_expr(
        Expr::Annotated {
            annots: vec![Annot {
                name: interner.intern("canonicalTree"),
                has_parens: false,
                args: Vec::new(),
                span: sp,
            }],
            expr: e_int,
        },
        sp,
    );
    assert!(unwrap_annotated_reduce(&ast, &interner, ann_not_red).is_none());
    assert_eq!(unwrap_expr_op(&ast, ann_not_red), None);
    assert!(recognize_combiner(&ast, &resolved, &interner, e_int, |_| None).is_none());
    let unresolved_name = ast.alloc_expr(Expr::Name(interner.intern("nope")), sp);
    assert!(recognize_prelude_name(&ast, &resolved, &interner, unresolved_name).is_none());
    assert!(recognize_combiner(&ast, &resolved, &interner, unresolved_name, |_| None).is_none());
    // Call with missing arg (`None`) and non-param-pair arg inside 2-arg lambda.
    let bad_call = ast.alloc_expr(
        Expr::Call {
            callee: unresolved_name,
            args: vec![
                zed_syntax::ast::CallArg {
                    label: None,
                    value: None,
                    span: sp,
                },
                zed_syntax::ast::CallArg {
                    label: None,
                    value: Some(e_y),
                    span: sp,
                },
            ],
        },
        sp,
    );
    let lam_bad_call = ast.alloc_expr(
        Expr::Lambda {
            params: vec![mk_p(sx), mk_p(sy)],
            body: bad_call,
        },
        sp,
    );
    assert!(recognize_combiner(&ast, &resolved, &interner, lam_bad_call, |_| None).is_none());
    // Prelude name with non-combiner intrinsic_of fallback (`IntrinsicId::MathAbs`).
    for idx in 0..parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(0));
        if matches!(parsed.arena.expr(eid), Some(Expr::Name(_))) {
            let _ = recognize_combiner(&parsed.arena, &resolved, &interner, eid, |_| {
                Some(zed_zir::IntrinsicId::MathAbs)
            });
        }
    }

    // 3. reduce_par_lower type helpers: extract_coll_elem_ty, type_matches_atom, strip_empty_atom.
    let mut arena = TypeArena::new();
    let a_int = arena.array(arena.int_ty);
    let a_f64 = arena.array(arena.f64_ty);
    let r_int = arena.range(arena.int_ty);
    let same_union = arena.union([a_int, r_int]);
    let diff_union = arena.union([a_int, a_f64]);
    assert_eq!(extract_coll_elem_ty(&arena, same_union), Some(arena.int_ty));
    assert_eq!(extract_coll_elem_ty(&arena, diff_union), None);
    assert_eq!(extract_coll_elem_ty(&arena, arena.int_ty), None);

    let sym_e = interner.intern("empty");
    let sym_o = interner.intern("other");
    let atom_e = arena.atom(sym_e);
    let u_atom = arena.union([arena.int_ty, atom_e]);
    assert!(type_matches_atom(&arena, u_atom, Some(sym_e)));
    assert!(type_matches_atom(&arena, u_atom, None));
    assert!(!type_matches_atom(&arena, u_atom, Some(sym_o)));
    assert!(type_matches_atom(&arena, arena.any, Some(sym_e)));

    assert_eq!(
        strip_empty_atom(&ZirType::Union(vec![ZirType::Atom(Some(sym_e))]), sym_e),
        None
    );
    assert_eq!(
        strip_empty_atom(
            &ZirType::Union(vec![ZirType::Atom(Some(sym_e)), ZirType::Int]),
            sym_e
        ),
        Some(ZirType::Int)
    );
    assert!(matches!(
        strip_empty_atom(&ZirType::Union(vec![ZirType::Int, ZirType::F64]), sym_e),
        Some(ZirType::Union(_))
    ));

    // Direct negative branches for carrier_for_combiner & policy_code_for_carrier.
    assert_eq!(
        carrier_for_combiner(&ZirType::Str, ParFoldCombiner::Add),
        None
    );
    assert_eq!(
        carrier_for_combiner(&ZirType::Int, ParFoldCombiner::And),
        None
    );
    assert_eq!(
        policy_code_for_carrier(
            SurfaceFoldPolicy::Compensated,
            zed_zir::par_fold_flags::carrier::INT,
            ParFoldCombiner::Add
        ),
        None
    );
    assert_eq!(
        policy_code_for_carrier(
            SurfaceFoldPolicy::Exact,
            zed_zir::par_fold_flags::carrier::F64,
            ParFoldCombiner::Mul
        ),
        None
    );
    // Non-annotated expr passed directly to validate_annotated_fold_policy (L95) & Default policy (L212).
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    for idx in 0..parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(0));
        if matches!(parsed.arena.expr(eid), Some(Expr::Int(_))) {
            validate_annotated_fold_policy(&mut env, &inputs, eid);
            validate_policy_for_reduce(
                &mut env,
                &inputs,
                SurfaceFoldPolicy::Default,
                eid,
                eid,
                Span::synthetic(),
            );
            break;
        }
    }
    // Resolved non-combiner prelude name (`foo_pre` via explicit PreludeConfig) hits L305 `_ => None` in recognize_prelude_name.
    let mut pre_int = Interner::new();
    let foo_sym = pre_int.intern("foo_pre");
    let pre_src = "f(xs: [int]) -> int = foo_pre;\n";
    let pre_parsed = parse_module_with_mode(FileId(1), pre_src, &mut pre_int, SyntaxMode::Legacy);
    let mut pre_cfg = PreludeConfig::default();
    pre_cfg.funcs.push(foo_sym);
    let pre_res = resolve_unit(&pre_parsed.arena, &pre_parsed.top_decls, &pre_int, &pre_cfg);
    for idx in 0..pre_parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(0));
        if let Some(Expr::Name(sym)) = pre_parsed.arena.expr(eid)
            && *sym == foo_sym
        {
            assert_eq!(
                recognize_prelude_name(&pre_parsed.arena, &pre_res, &pre_int, eid),
                None
            );
        }
    }
    // Elaborating `[rat] >< (+)` hits `plan_zir_par_fold` L49 (`carrier_for_combiner(&ZirType::Rat, Add) == None`).
    let mut rat_int = Interner::new();
    let rat_src = "f(xs: [rat]) -> rat | #empty = xs >< (+);\n";
    let rat_p = parse_module_with_mode(FileId(2), rat_src, &mut rat_int, SyntaxMode::Legacy);
    let rat_r = resolve_unit(
        &rat_p.arena,
        &rat_p.top_decls,
        &rat_int,
        &PreludeConfig::default(),
    );
    let rat_t = crate::check_unit(
        &rat_p.arena,
        &rat_p.top_decls,
        &rat_r,
        &mut rat_int,
        Some(rat_src),
    );
    let _ = crate::elab::elaborate_unit_checked(
        &rat_p.arena,
        &rat_p.top_decls,
        &rat_r,
        &rat_t,
        &rat_int,
    );
    // Cleanly typed `[f32] >< (+)` (zero errors!) reaches `reduce_par_lower::carrier_for_combiner` L49 `None`!
    let mut rat_ok_int = Interner::new();
    let rat_ok_src = "f(xs: [f32]) -> f32 | #empty = xs >< (+);\n";
    let rat_ok_p = parse_module_with_mode(
        zed_span::FileId(0),
        rat_ok_src,
        &mut rat_ok_int,
        SyntaxMode::DotAssign,
    );
    let std_pre = PreludeConfig::standard(&mut rat_ok_int);
    let rat_ok_r = resolve_unit(&rat_ok_p.arena, &rat_ok_p.top_decls, &rat_ok_int, &std_pre);
    let rat_ok_t = crate::check_unit(
        &rat_ok_p.arena,
        &rat_ok_p.top_decls,
        &rat_ok_r,
        &mut rat_ok_int,
        Some(rat_ok_src),
    );
    assert!(rat_ok_p.errors.is_empty(), "{:?}", rat_ok_p.errors);
    assert!(
        !rat_ok_t.has_errors(),
        "rat reduce should typecheck cleanly: {:?}",
        rat_ok_t.diags
    );
    crate::elab::elaborate_unit_checked(
        &rat_ok_p.arena,
        &rat_ok_p.top_decls,
        &rat_ok_r,
        &rat_ok_t,
        &rat_ok_int,
    )
    .expect("elab rat");
    // Hit `reduce_plan.rs` L78 (`interner.resolve(annot.name)? -> None`) and L197 (`expr_types.get(lhs) == None`).
    let bad_annot = zed_syntax::ast::Annot {
        name: zed_intern::SymId(99_999),
        args: Vec::new(),
        has_parens: false,
        span: Span::synthetic(),
    };
    assert!(parse_policy_annot(&rat_ok_int, &bad_annot).is_none());
    let op_add_eid = (0..rat_ok_p.arena.expr_count())
        .map(|i| zed_syntax::ast::ExprId(i as u32))
        .find(|&e| {
            matches!(
                rat_ok_p.arena.expr(e),
                Some(zed_syntax::ast::Expr::OpFunc(_))
            )
        })
        .expect("op func (+)");
    let mut env_nc = TypeEnv::new(&rat_ok_r, &mut rat_ok_int);
    let inputs_nc = CheckInputs {
        ast: &rat_ok_p.arena,
        resolved: &rat_ok_r,
        interner: &rat_ok_int,
        source: Some(rat_ok_src),
    };
    validate_policy_for_reduce(
        &mut env_nc,
        &inputs_nc,
        SurfaceFoldPolicy::Compensated,
        zed_syntax::ast::ExprId(99_999),
        op_add_eid,
        Span::synthetic(),
    );
    assert!(
        recognize_combiner(
            &rat_ok_p.arena,
            &rat_ok_r,
            &rat_ok_int,
            zed_syntax::ast::ExprId(99_999),
            |_| None,
        )
        .is_none()
    );
}
