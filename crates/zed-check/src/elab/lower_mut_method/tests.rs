//! Unit tests covering mutating method-call return classification, place-path
//! widening, `for`-wave detection, and fail-closed defensive guards in
//! [`super`] (`lower_mut_method/{mod,gen_wire,kernel}.rs`).

use zed_domains::{IntDomain, Interval};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_syntax::parse_module;
use zed_types::TypeArena;
use zed_zir::{EdgeFact, RegionKind, ValueId};

use super::gen_wire::{
    PrimedTreeTarget, enter_mut_tree_node, lookup_primed_sym, mut_call_target_slot,
    peel_annot_expr, try_record_mut_or_for_update,
};
use super::kernel::{
    eval_kmut_primed_update, lower_kmut_for_wave, lower_kmut_method_update_term,
    try_lower_kfor_mut_wave_expr,
};
use super::{
    ZirMutMode, classify_mut_call_return, enter_zir_mut_method, extract_mut_place_path,
    is_map_container, widen_indexed_container_ty, widen_mut_call_state_ty,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::gen_loop_step_ops::LoopDefs;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen_branch::{GenTreeState, TreeMode};
use crate::elab::lower_gen_parse::{
    ParsedLoopBody, PrimedUpdateKind, PrimedUpdateStmt, parse_loop_body_ast,
};
use crate::elab::{ElabError, elaborate_unit_checked};
use crate::env::TypeEnv;
use crate::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};

fn check_dot(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    crate::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::DOT_ASSIGN,
    );
    (parsed, resolved, typed, interner)
}

#[test]
fn mut_method_classification_widening_and_place_path_edges() {
    let mut arena = TypeArena::new();
    let i_sub = arena.int_interval(Interval::from_i64(0, 10));
    let i_wide = arena.int_ty;
    let pair_sub = arena.tuple([i_sub, arena.bool_ty]);
    assert!(classify_mut_call_return(&arena, i_wide, Some(i_wide), pair_sub).2);
    let pair_sup = arena.tuple([i_wide, arena.bool_ty]);
    assert!(classify_mut_call_return(&arena, i_sub, Some(i_sub), pair_sup).2);
    let tup2 = arena.tuple([i_wide, i_wide]);
    assert!(!classify_mut_call_return(&arena, tup2, Some(tup2), tup2).2);

    let arr_len = arena.array_len(i_sub, IntDomain::singleton(2_i64.into()));
    let arr_dyn = arena.array(i_sub);
    let map_ty = arena.bounded_morphism(arena.str_ty, arena.str_ty, i_sub, true);
    let b_ty = arena.bool_ty;
    let u = arena.union([arr_len, arr_dyn, map_ty, b_ty]);
    let widened = widen_indexed_container_ty(&mut arena, u, i_wide);
    assert_ne!(widened, u);
    assert_eq!(widen_indexed_container_ty(&mut arena, b_ty, i_wide), b_ty);

    let (parsed, resolved, typed, mut interner) = check_dot(
        "struct C { n: int }\n\
         C.bump(d: int) -> C = C(n: this.n + d);\n\
         f() -> int { r = loop i { initial .xs = [1]; while i < 2; xs*.push(i); }; r.xs.len() }\n\
         g() -> int { r = loop i { initial .a = [C(n: 1)]; while i < 2; for j in 0..<1 where j == 0 { a[j]*.bump(1); }; }; (r.a[0] else #outOfBounds -> C(n: 0)).n }\n\
         h() -> int { r = loop i { initial .c = C(n: 1); while i < 2; if i == 0 { c*.bump(1); } else { _ = (@inline c)*.bump(2); }; }; r.c.n }\n\
         p() -> int { xs = for j in 0..<2 { k = j + 1; k }; xs.len() }\n\
         main() -> int = f() + g() + h() + p();\n",
    );
    assert!(!typed.has_errors(), "diags: {:?}", typed.diags.as_slice());
    let _ = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("elaborate");
    assert!(!is_map_container(&typed, ExprId(99_999)));
    let mut env = TypeEnv::new(&resolved, &mut interner);
    assert!(widen_mut_call_state_ty(&mut env, &parsed.arena, ExprId(99_999)).is_none());
    let mut saw_annot = false;
    for idx in 0..parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(0));
        if matches!(parsed.arena.expr(eid), Some(Expr::Annotated { .. })) {
            assert_ne!(peel_annot_expr(&parsed.arena, eid), eid);
            let p = extract_mut_place_path(&parsed.arena, eid);
            assert_ne!(p.root_eid, eid);
            saw_annot = true;
        }
        if matches!(parsed.arena.expr(eid), Some(Expr::MutMethodCall { .. })) {
            let _ = widen_mut_call_state_ty(&mut env, &parsed.arena, eid);
        }
    }
    assert!(saw_annot);
}

#[test]
fn mut_method_defensive_guards_zir_kernel_and_gen_wire() {
    let (parsed, resolved, typed, mut interner) = check_dot(
        "struct C { n: int }\n\
         C.bump(d: int) -> C = C(n: this.n + d);\n\
         non_wave() -> int {\n\
             r = loop i {\n\
                 initial .a = [C(n: 1), C(n: 2)];\n\
                 while i < 1;\n\
                 _ = for j in 0..<1 { while j < 1; a[j]*.bump(1); a[j]*.bump(2); };\n\
                 _ = for j in 0..<1 { 1 + j };\n\
                 a' = a;\n\
             };\n\
             r.a.len()\n\
         }\n\
         main() -> int = non_wave();\n",
    );
    let sp = Span::synthetic();
    let bad_eid = ExprId(0);
    let missing_sym = SymId(u32::MAX - 1);
    assert!(lookup_primed_sym(&interner, missing_sym).is_none());
    let fresh = interner.intern("unprimed_unique_name");
    assert!(lookup_primed_sym(&interner, fresh).is_none());

    // ZirLowerer defensive error paths.
    let mut zctx = ZirLowerer::new(&parsed.arena, &resolved, &typed, &interner);
    let (rid, _) = zctx.create_region(RegionKind::Function, &[]);
    zctx.cur_region = rid;
    let mut zwork = Vec::new();
    let err =
        enter_zir_mut_method(&mut zctx, bad_eid, ZirMutMode::UpdateOnly, &mut zwork).unwrap_err();
    assert!(matches!(err, ElabError::UnsupportedExpr { .. }));

    // `mut_call_target_slot` & `enter_mut_tree_node` non-matching branches.
    let non_primed = TreeMode::Break { target_level: None };
    assert!(mut_call_target_slot(&parsed.arena, &non_primed, bad_eid).is_none());
    let primed_targets = vec![PrimedTreeTarget {
        base_sym: fresh,
        primed_sym: None,
        fact: EdgeFact::unknown(),
    }];
    let primed_mode = TreeMode::Primed {
        targets: primed_targets.clone(),
    };
    assert!(mut_call_target_slot(&parsed.arena, &primed_mode, bad_eid).is_none());
    let mut tree_st = GenTreeState::new_primed_batch(primed_targets, vec![ValueId(0)], vec![0], sp);
    assert!(enter_mut_tree_node(&mut zctx, &mut tree_st, bad_eid).is_none());

    // Exercise `try_record_mut_or_for_update` across real `for` nodes (including multi-mut & non-mut).
    if let Some((&loop_eid, plan)) = typed.gen_plans.loops.iter().next()
        && let Some(Expr::Loop { body, .. }) = parsed.arena.expr(loop_eid)
    {
        let mut out_body: ParsedLoopBody =
            parse_loop_body_ast(&parsed.arena, &interner, plan, *body);
        let mut gv_map = FastHashMap::default();
        for (idx, gv) in plan.gen_vars.iter().enumerate() {
            gv_map.insert(gv.name, idx);
        }
        let mut seen = FastHashSet::default();
        for idx in 0..parsed.arena.expr_count() {
            let eid = ExprId(u32::try_from(idx).unwrap_or(0));
            let _ = try_record_mut_or_for_update(
                &parsed.arena,
                &interner,
                plan,
                &gv_map,
                eid,
                eid,
                eid,
                &mut seen,
                &mut out_body,
            );
        }
    }

    // KernelLowerer defensive error & non-matching paths.
    let mut kctx = KernelLowerer::new(&parsed.arena, &resolved, &typed, &interner);
    assert!(matches!(
        lower_kmut_method_update_term(&mut kctx, bad_eid, sp),
        Err(ElabError::UnsupportedExpr { .. })
    ));
    assert!(matches!(
        lower_kmut_for_wave(&mut kctx, bad_eid, bad_eid, fresh, None, fresh, sp),
        Err(ElabError::UnsupportedExpr { .. })
    ));
    assert!(
        try_lower_kfor_mut_wave_expr(&mut kctx, None, bad_eid, sp)
            .expect("none wave")
            .is_none()
    );
    assert!(
        try_lower_kfor_mut_wave_expr(&mut kctx, Some((fresh, None, ExprId(99_999))), bad_eid, sp,)
            .expect("mismatch wave")
            .is_none()
    );
    let non_mut_upd = PrimedUpdateStmt {
        gv_idx: 0,
        base_sym: fresh,
        primed_sym: None,
        kind: PrimedUpdateKind::CondTree(bad_eid),
        span: sp,
    };
    let defs = LoopDefs {
        step_var: None,
        gen_vars: Vec::new(),
        primed_gen_vars: Vec::new(),
        step_locals: Vec::new(),
    };
    let mut shared = FastHashMap::default();
    let mut binds = Vec::new();
    assert!(
        eval_kmut_primed_update(
            &mut kctx,
            &non_mut_upd,
            &defs,
            fresh,
            &mut shared,
            &mut binds
        )
        .expect("non-mut")
        .is_none()
    );
    let empty_ast = AstArena::new();
    assert!(
        extract_mut_place_path(&empty_ast, ExprId(0))
            .steps
            .is_empty()
    );

    // Direct `AstArena` shapes exercising every branch of `detect_for_mut_wave` &
    // `extract_single_for_mut_call` (single-expr mut-call, non-block non-mut, `while` skip,
    // bad receiver root, duplicate mut-call rejection in stmts and in tail).
    let (_, _, t_plan, mut i_plan) =
        check_dot("f() -> int { r = loop i { initial .a = 0; while i < 1; a' = a + 1; }; r.a }");
    let plan = t_plan.gen_plans.loops.values().next().expect("loop plan");
    let sym_a = plan.gen_vars[0].name;
    let sym_m = i_plan.intern("bump");
    let mut ast = AstArena::new();
    let e_a = ast.alloc_expr(Expr::Name(sym_a), sp);
    let e_bool = ast.alloc_expr(Expr::Bool(true), sp);
    let e_mut1 = ast.alloc_expr(
        Expr::MutMethodCall {
            receiver: e_a,
            method: sym_m,
            args: Vec::new(),
        },
        sp,
    );
    let e_mut2 = ast.alloc_expr(
        Expr::MutMethodCall {
            receiver: e_a,
            method: sym_m,
            args: Vec::new(),
        },
        sp,
    );
    let e_mut_bad = ast.alloc_expr(
        Expr::MutMethodCall {
            receiver: e_bool,
            method: sym_m,
            args: Vec::new(),
        },
        sp,
    );
    let s_while = ast.alloc_stmt(zed_syntax::ast::Stmt::While(e_bool), sp);
    let s_mut1 = ast.alloc_stmt(zed_syntax::ast::Stmt::Expr(e_mut1), sp);
    let s_mut2 = ast.alloc_stmt(zed_syntax::ast::Stmt::Expr(e_mut2), sp);
    let b_dup_stmts = ast.alloc_expr(
        Expr::Block {
            stmts: vec![s_while, s_mut1, s_mut2],
            tail: None,
        },
        sp,
    );
    let b_dup_tail = ast.alloc_expr(
        Expr::Block {
            stmts: vec![s_mut1],
            tail: Some(e_mut2),
        },
        sp,
    );
    let f_single_mut = ast.alloc_expr(
        Expr::For {
            gens: Vec::new(),
            guard: None,
            body: e_mut1,
        },
        sp,
    );
    let f_single_nonblock = ast.alloc_expr(
        Expr::For {
            gens: Vec::new(),
            guard: None,
            body: e_bool,
        },
        sp,
    );
    let f_bad_root = ast.alloc_expr(
        Expr::For {
            gens: Vec::new(),
            guard: None,
            body: e_mut_bad,
        },
        sp,
    );
    let f_dup_stmts = ast.alloc_expr(
        Expr::For {
            gens: Vec::new(),
            guard: None,
            body: b_dup_stmts,
        },
        sp,
    );
    let f_dup_tail = ast.alloc_expr(
        Expr::For {
            gens: Vec::new(),
            guard: None,
            body: b_dup_tail,
        },
        sp,
    );
    let mut gv_map = FastHashMap::default();
    gv_map.insert(sym_a, 0);
    let mut out_b = ParsedLoopBody {
        init_specs: Vec::new(),
        while_conds: Vec::new(),
        until_conds: Vec::new(),
        step_local_stmts: Vec::new(),
        step_local_by_slot: Vec::new(),
        init_span_by_gv: Vec::new(),
        primed_updates: Vec::new(),
        breaks_by_level: Vec::new(),
        break_stmt_levels: FastHashMap::default(),
        neg_depths: Vec::new(),
        ring_depths: Vec::new(),
        unbounded_self_frames: false,
        bare_expr: None,
        effect_exprs: Vec::new(),
        effect_ports: FastHashMap::default(),
        port_syms: Vec::new(),
    };
    for f_eid in [
        f_single_nonblock,
        f_bad_root,
        f_dup_stmts,
        f_dup_tail,
        f_single_mut,
    ] {
        let mut seen = FastHashSet::default();
        assert!(try_record_mut_or_for_update(
            &ast, &i_plan, plan, &gv_map, f_eid, f_eid, f_eid, &mut seen, &mut out_b
        ));
    }
    assert_eq!(out_b.primed_updates.len(), 1);
}

#[test]
fn kernel_bridge_step_error_and_prelude_paths() {
    use crate::elab::kernel_bridge_step::{
        emit_kfloat, emit_kint, emit_kprelude, emit_krat, emit_kstr, finish_kbinary,
    };
    use zed_kernel::{Term, Value};
    use zed_syntax::ast::BinOp;

    let (parsed, resolved, typed, mut interner) = check_dot("main() -> int = 1;\n");
    let bad_lit = interner.intern("not_a_valid_lit");
    let bad_str = interner.intern("\\");
    let print_sym = interner.intern("print");
    let codec_sym = interner.intern("codec_apply");
    let bogus_sym = interner.intern("no_such_prelude_fn");
    let sp = Span::synthetic();

    let mut kctx = KernelLowerer::new(&parsed.arena, &resolved, &typed, &interner);
    let mut vals = Vec::new();
    assert!(matches!(
        emit_kint(&mut kctx, bad_lit, sp, &mut vals),
        Err(ElabError::InvalidLiteral { kind: "int", .. })
    ));
    assert!(matches!(
        emit_krat(&mut kctx, bad_lit, sp, &mut vals),
        Err(ElabError::InvalidLiteral { kind: "rat", .. })
    ));
    assert!(matches!(
        emit_kfloat(&mut kctx, bad_lit, sp, &mut vals),
        Err(ElabError::InvalidLiteral { kind: "float", .. })
    ));
    assert!(matches!(
        emit_kstr(&mut kctx, bad_str, sp, &mut vals),
        Err(ElabError::InvalidLiteral { kind: "string", .. })
    ));

    let t0 = kctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), sp);
    vals.push(t0);
    vals.push(t0);
    assert!(finish_kbinary(&mut kctx, BinOp::And, false, sp, &mut vals).is_err());

    assert!(emit_kprelude(&mut kctx, print_sym, false, None, None, &[t0], sp).is_err());
    assert!(emit_kprelude(&mut kctx, codec_sym, false, None, None, &[t0, t0, t0], sp).is_ok());
    assert!(matches!(
        emit_kprelude(&mut kctx, bogus_sym, false, None, None, &[t0], sp),
        Err(ElabError::UnsupportedExpr { .. })
    ));
    let mut interner2 = interner;
    let syms1: Vec<SymId> = ["abs", "from_codepoint", "keypaths", "str_from_bytes", "len"]
        .into_iter()
        .map(|s| interner2.intern(s))
        .collect();
    let syms2: Vec<SymId> = ["min", "max", "bitXor", "bitAnd", "bitOr", "shl", "shr"]
        .into_iter()
        .map(|s| interner2.intern(s))
        .collect();
    let sym3 = interner2.intern("keypath_shard");
    let mut kctx2 = KernelLowerer::new(&parsed.arena, &resolved, &typed, &interner2);
    let u0 = kctx2.arena.alloc_spanned(Term::Lit(Value::Bool(true)), sp);
    for s in syms1 {
        assert!(emit_kprelude(&mut kctx2, s, true, None, None, &[u0], sp).is_ok());
    }
    for s in syms2 {
        assert!(emit_kprelude(&mut kctx2, s, false, None, None, &[u0, u0], sp).is_ok());
    }
    assert!(emit_kprelude(&mut kctx2, sym3, false, None, None, &[u0, u0, u0], sp).is_ok());
}
