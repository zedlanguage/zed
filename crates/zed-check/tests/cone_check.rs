//! Tests for barrier-aware incremental cone checking (`zed_check::cone`).

use zed_check::cone::{
    GuardDecision, KnownFacts, PePromotionKind, PendingPeBarrier, check_expr_frontier,
    check_guard_frontier, const_val_to_type, extract_singleton_const, find_pending_barriers,
};
use zed_check::{CheckInputs, CheckMode, FnContext, FnSig, ParamSig, TypeEnv};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_zir::{ConstVal, Purity};

fn find_decl_expr(
    ast: &zed_syntax::ast::AstArena,
    top: &[zed_syntax::ast::DeclId],
    idx: usize,
) -> ExprId {
    match ast.decl(top[idx]) {
        Some(Decl::Bind { value, .. }) => *value,
        Some(Decl::Function { body, .. }) => *body,
        _ => ExprId(u32::MAX),
    }
}

#[test]
fn barrier_strictly_skips_blocked_def_and_expr_without_diagnostics() {
    let mut interner = Interner::new();
    let src = "k = 10;\nf(x: int) -> int = (x / 0) + k;\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let k_def = resolved.decl_def(parsed.top_decls[0]).expect("k def");
    let body = find_decl_expr(&parsed.arena, &parsed.top_decls, 1);

    let mut barrier = PendingPeBarrier::new();
    assert!(barrier.is_empty());
    barrier.block_def(k_def);
    assert!(barrier.is_def_blocked(k_def));
    assert!(!barrier.is_empty());

    let mut env = TypeEnv::new(&resolved, &mut interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    let known = KnownFacts::new();
    let out = check_expr_frontier(
        &mut env,
        &inputs,
        &known,
        &barrier,
        body,
        CheckMode::Synth,
        FnContext::default(),
    );
    assert!(out.blocked);
    assert!(out.expr_ty.is_none());
    assert!(out.edge_fact.is_none());
    assert!(out.diagnostics.is_empty());
    assert_eq!(out.dynamic_demands.len(), 1);
    assert_eq!(out.dynamic_demands[0].blocker_def, Some(k_def));

    barrier.unblock_def(k_def);
    barrier.block_expr(body);
    assert!(barrier.is_expr_blocked(body));
    let demands = find_pending_barriers(&inputs, &barrier, body);
    assert_eq!(demands.len(), 1);
    assert_eq!(demands[0].expr, body);
    assert_eq!(demands[0].blocker_def, None);

    barrier.unblock_expr(body);
    assert!(barrier.is_empty());
    assert!(find_pending_barriers(&inputs, &barrier, body).is_empty());
}

#[test]
fn frontier_discovers_singleton_static_guard_and_pure_call_redex() {
    let mut interner = Interner::new();
    let src = "inc(n: int) -> int = n + 1;\na = 4;\nb = inc(a);\nc = a < 10;\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);

    let inc_def = resolved.decl_def(parsed.top_decls[0]).expect("inc def");
    let a_def = resolved.decl_def(parsed.top_decls[1]).expect("a def");
    let a_expr = find_decl_expr(&parsed.arena, &parsed.top_decls, 1);
    let b_expr = find_decl_expr(&parsed.arena, &parsed.top_decls, 2);
    let c_expr = find_decl_expr(&parsed.arena, &parsed.top_decls, 3);

    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let inc_name = interner.intern("inc");
    let n_name = interner.intern("n");
    let mut known = KnownFacts::new();
    known.fn_sigs.insert(
        inc_def,
        FnSig {
            def_id: inc_def,
            name: inc_name,
            params: vec![ParamSig {
                name: n_name,
                positional: true,
                ty: int_ty,
                has_default: false,
                span: Span::synthetic(),
            }],
            ret_ty: int_ty,
            is_method: false,
            is_prelude: false,
            span: Span::synthetic(),
            ret_span: None,
        },
    );
    known.fn_purity.insert(inc_def, Purity::Pure);

    let barrier = PendingPeBarrier::new();
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };

    // 1. Singleton integer constant discovery (`a = 4`)
    let out_a = check_expr_frontier(
        &mut env,
        &inputs,
        &known,
        &barrier,
        a_expr,
        CheckMode::Synth,
        FnContext::default(),
    );
    assert!(!out_a.blocked);
    assert!(
        out_a
            .discovered_pe
            .iter()
            .any(|d| { d.kind == PePromotionKind::SingletonConstant(ConstVal::Int(Int::from(4))) })
    );

    // 2. Seed `a = 4` -> `b = inc(a)` discovers a `PureCallRedex`
    known.const_defs.insert(a_def, ConstVal::Int(Int::from(4)));
    let out_b = check_expr_frontier(
        &mut env,
        &inputs,
        &known,
        &barrier,
        b_expr,
        CheckMode::Synth,
        FnContext::default(),
    );
    assert!(!out_b.blocked);
    assert!(
        out_b
            .discovered_pe
            .iter()
            .any(|d| d.kind == PePromotionKind::PureCallRedex { callee: inc_def })
    );

    // 3. Seed `const_exprs` on `c` -> discovers both `StaticGuard(true)` and `SingletonConstant(true)`
    known.const_exprs.insert(c_expr.0, ConstVal::Bool(true));
    let out_c = check_expr_frontier(
        &mut env,
        &inputs,
        &known,
        &barrier,
        c_expr,
        CheckMode::Synth,
        FnContext::default(),
    );
    assert!(
        out_c
            .discovered_pe
            .iter()
            .any(|d| d.kind == PePromotionKind::StaticGuard(true))
    );
}

#[test]
fn guard_frontier_handles_blocked_static_domain_and_live_narrowing() {
    let mut interner = Interner::new();
    let src = "flag = true;\n\
               f1(x: int) -> int = if flag { 1 } else { 2 };\n\
               f2(x: int) -> int = if false { 1 } else { 2 };\n\
               f3(x: int) -> int = if x == 7 { x } else { 0 };\n\
               f4(x: int) -> int = x + 1;\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);

    let flag_def = resolved.decl_def(parsed.top_decls[0]).expect("flag def");
    let if1 = find_decl_expr(&parsed.arena, &parsed.top_decls, 1);
    let if2 = find_decl_expr(&parsed.arena, &parsed.top_decls, 2);
    let if3 = find_decl_expr(&parsed.arena, &parsed.top_decls, 3);
    let non_if = find_decl_expr(&parsed.arena, &parsed.top_decls, 4);

    let mut env = TypeEnv::new(&resolved, &mut interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    let mut known = KnownFacts::new();
    let mut barrier = PendingPeBarrier::new();

    // Non-if returns empty BothLive
    assert!(matches!(
        check_guard_frontier(&mut env, &inputs, &known, &barrier, non_if),
        GuardDecision::BothLive { .. }
    ));

    // Blocked on `flag`
    barrier.block_def(flag_def);
    assert!(matches!(
        check_guard_frontier(&mut env, &inputs, &known, &barrier, if1),
        GuardDecision::Blocked { .. }
    ));

    // Unblocked + static `const_exprs` on condition -> TakeThen(from_static: true)
    barrier.unblock_def(flag_def);
    let cond1 = match parsed.arena.expr(if1) {
        Some(zed_syntax::ast::Expr::If { cond, .. }) => *cond,
        _ => ExprId(u32::MAX),
    };
    assert_ne!(cond1, ExprId(u32::MAX));
    known.const_exprs.insert(cond1.0, ConstVal::Bool(true));
    assert!(matches!(
        check_guard_frontier(&mut env, &inputs, &known, &barrier, if1),
        GuardDecision::TakeThen {
            from_static: true,
            pruned_else: Some(_)
        }
    ));

    // Literal `false` -> TakeElse(from_static: false)
    assert!(matches!(
        check_guard_frontier(&mut env, &inputs, &known, &barrier, if2),
        GuardDecision::TakeElse {
            from_static: false,
            ..
        }
    ));

    // Live narrowing `x == 7` -> BothLive with `then_singletons` containing `7`
    let x_def = resolved
        .defs
        .iter_enumerated()
        .filter(|(_, d)| interner.resolve(d.name) == Some("x"))
        .nth(2)
        .map(|(id, _)| id)
        .expect("f3 x def");
    let int_ty = env.arena.int_ty;
    env.set_def_type(x_def, int_ty);
    let decision = check_guard_frontier(&mut env, &inputs, &known, &barrier, if3);
    assert!(matches!(decision, GuardDecision::BothLive { .. }));
    if let GuardDecision::BothLive {
        then_singletons, ..
    } = decision
    {
        assert!(
            then_singletons
                .iter()
                .any(|(d, c)| *d == x_def && *c == ConstVal::Int(Int::from(7)))
        );
    }

    // Domain narrowing proves `x == 7` unreachable when `x` is singleton `5` -> TakeElse
    let five_ty = env.arena.int_singleton(Int::from(5));
    env.set_def_type(x_def, five_ty);
    assert!(matches!(
        check_guard_frontier(&mut env, &inputs, &known, &barrier, if3),
        GuardDecision::TakeElse {
            from_static: false,
            ..
        }
    ));

    // Domain narrowing proves `else` unreachable when `x` is singleton `7` -> TakeThen
    let seven_ty = env.arena.int_singleton(Int::from(7));
    env.set_def_type(x_def, seven_ty);
    assert!(matches!(
        check_guard_frontier(&mut env, &inputs, &known, &barrier, if3),
        GuardDecision::TakeThen {
            from_static: false,
            ..
        }
    ));
}

#[test]
fn find_pending_barriers_walks_all_compound_expr_shapes() {
    let mut interner = Interner::new();
    let src = "k = 1;\n\
               f(a: int) -> int = {\n\
                 t = (-k, [k], k..10, a.abs());\n\
                 if k > 0 { return k; } else { k + 1 }\n\
               };\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let k_def = resolved.decl_def(parsed.top_decls[0]).expect("k def");
    let body = find_decl_expr(&parsed.arena, &parsed.top_decls, 1);

    let mut barrier = PendingPeBarrier::new();
    barrier.block_def(k_def);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    let demands = find_pending_barriers(&inputs, &barrier, body);
    assert!(
        demands.len() >= 5,
        "expected demands across tuple/array/range/if/block, got {}",
        demands.len()
    );
}

#[test]
fn find_pending_barriers_walks_match_lambda_record_with_for_field_decl_and_overloads() {
    let mut interner = Interner::new();
    let src = "k = 1;\n\
               ov(x: int) -> int = x + 1;\n\
               ov(x: bool) -> int = 0;\n\
               f(a: int) -> int = {\n\
                 r = { x: k };\n\
                 _ = r.x;\n\
                 _ = r?.x;\n\
                 _ = r::tag;\n\
                 _ = r with { x = k };\n\
                 g = (y: int = k) -> y + k;\n\
                 _ = match a { 0 where k > 0 -> k, _ -> 0 };\n\
                 _ = for i in k..10 where k > 0 { k };\n\
                 out <- k;\n\
                 nested() -> int = k;\n\
                 ov(a)\n\
               };\n\
               bad_cond() -> int = if 42 { 1 } else { 2 };\n";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let k_def = resolved.decl_def(parsed.top_decls[0]).expect("k def");
    let ov_def = resolved.decl_def(parsed.top_decls[1]).expect("ov def");
    let body = find_decl_expr(&parsed.arena, &parsed.top_decls, 3);
    let bad_if = find_decl_expr(&parsed.arena, &parsed.top_decls, 4);

    let mut barrier = PendingPeBarrier::new();
    barrier.block_def(k_def);
    barrier.block_def(ov_def);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    let demands = find_pending_barriers(&inputs, &barrier, body);
    assert!(
        demands.len() >= 10,
        "expected demands across record/field/with/lambda/match/for/push/decl/overload, got {}",
        demands.len()
    );
    assert!(demands.iter().any(|d| d.blocker_def == Some(ov_def)));

    let mut env = TypeEnv::new(&resolved, &mut interner);
    let empty_bar = PendingPeBarrier::new();
    let known = KnownFacts::new();
    let inputs2 = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    let _ = check_guard_frontier(&mut env, &inputs2, &known, &empty_bar, bad_if);
    assert!(
        env.diags
            .iter()
            .any(|d| d.severity == zed_diag::Severity::Error),
        "non-bool if condition must emit a type mismatch diagnostic"
    );
}

#[test]
fn const_val_singleton_type_roundtrips() {
    let mut interner = Interner::new();
    let ok = interner.intern("ok");
    let mut arena = zed_types::TypeArena::new();

    for val in [
        ConstVal::Unit,
        ConstVal::Bool(true),
        ConstVal::Bool(false),
        ConstVal::Int(Int::from(42)),
        ConstVal::Atom(ok),
    ] {
        let ty = const_val_to_type(&mut arena, &val);
        assert_eq!(extract_singleton_const(&arena, ty), Some(val));
    }
    for non_exact in [
        ConstVal::Rat(Rat::from_int(Int::from(3))),
        ConstVal::F64(CanonF64::new(1.5)),
        ConstVal::F32(CanonF32::new(2.5)),
        ConstVal::Str("hi".into()),
        ConstVal::Bytes(vec![1, 2]),
    ] {
        let ty = const_val_to_type(&mut arena, &non_exact);
        assert_eq!(extract_singleton_const(&arena, ty), None);
    }
}

#[test]
fn cone_walks_set_and_map_displays_and_punned_resolutions() {
    let mut interner = Interner::new();
    let src = "k = 1;
               m = 2;
               take_k(k: int, m: int) -> int = k + m;
               f_set() -> Set(int) = { k, 2 };
               f_map() -> Map(int, int) = { 1 -> k };
               f_rec() -> int = { k:, m: }.k;
               f_pun() -> int = take_k(k:, m:);
";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let k_def = resolved.decl_def(parsed.top_decls[0]).expect("k def");
    let m_def = resolved.decl_def(parsed.top_decls[1]).expect("m def");
    let take_def = resolved.decl_def(parsed.top_decls[2]).expect("take_k def");

    let mut barrier = PendingPeBarrier::new();
    barrier.block_def(k_def);
    barrier.block_def(m_def);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    for idx in 3..=6 {
        let body = find_decl_expr(&parsed.arena, &parsed.top_decls, idx);
        let demands = find_pending_barriers(&inputs, &barrier, body);
        assert_eq!(demands.len(), 1, "decl {idx} must hit blocked k");
        assert_eq!(demands[0].blocker_def, Some(k_def));
    }

    barrier.unblock_def(k_def);
    barrier.unblock_def(m_def);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let k_sym = interner.intern("k");
    let m_sym = interner.intern("m");
    env.fn_sigs.insert(
        take_def,
        zed_check::FnSig {
            def_id: take_def,
            name: interner.intern("take_k"),
            params: vec![
                zed_check::ParamSig {
                    name: k_sym,
                    positional: false,
                    ty: int_ty,
                    has_default: false,
                    span: zed_span::Span::synthetic(),
                },
                zed_check::ParamSig {
                    name: m_sym,
                    positional: false,
                    ty: int_ty,
                    has_default: false,
                    span: zed_span::Span::synthetic(),
                },
            ],
            ret_ty: int_ty,
            is_method: false,
            is_prelude: false,
            span: zed_span::Span::synthetic(),
            ret_span: None,
        },
    );
    let mut known = KnownFacts::new();
    known.const_defs.insert(k_def, ConstVal::Int(Int::from(42)));
    known.const_defs.insert(m_def, ConstVal::Int(Int::from(7)));
    let inputs2 = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    for idx in 3..=6 {
        let body = find_decl_expr(&parsed.arena, &parsed.top_decls, idx);
        let step = zed_check::cone::check_expr_frontier(
            &mut env,
            &inputs2,
            &known,
            &barrier,
            body,
            zed_check::CheckMode::Synth,
            FnContext::default(),
        );
        assert!(
            !step.blocked,
            "decl {idx} should check cleanly once unblocked"
        );
    }
    let seeded_k = env.def_types.get(k_def).copied().expect("seeded k_def");
    assert_eq!(
        extract_singleton_const(&env.arena, seeded_k),
        Some(ConstVal::Int(Int::from(42)))
    );
    let seeded_m = env.def_types.get(m_def).copied().expect("seeded m_def");
    assert_eq!(
        extract_singleton_const(&env.arena, seeded_m),
        Some(ConstVal::Int(Int::from(7)))
    );
}
