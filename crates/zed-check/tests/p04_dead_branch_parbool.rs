//! Regression tests for `P0-1` (transactional dead-branch rollback across loop
//! widening and speculative trials) and `P0-9` (`ParBool` absorbing-boolean
//! preservation alongside `never` / failure-atom operands).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::env::TypeEnv;
use zed_check::taint::{E_TAINT_SINK_VIOLATION, check_typed_unit_taint};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, ExprId};
use zed_syntax::{SyntaxMode, parse_module_with_mode};
use zed_types::is_subtype;

type TestRes = Result<(), Box<dyn Error>>;

struct Bundle {
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
}

fn check_src(src: &str) -> Bundle {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::UNIFORM_BLOCKS,
    );
    Bundle {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn sink_violation_count(b: &Bundle) -> usize {
    let table = check_typed_unit_taint(
        &b.parsed.arena,
        &b.parsed.top_decls,
        &b.resolved,
        &b.typed,
        &b.interner,
    );
    table
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == E_TAINT_SINK_VIOLATION)
        .count()
}

fn find_first_if_in_fn(b: &Bundle, fn_name: &str) -> Option<(ExprId, ExprId, Option<ExprId>)> {
    for &raw in &b.parsed.top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = b.parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, body, .. }) = b.parsed.arena.decl(did)
            && b.interner.resolve(*name) == Some(fn_name)
        {
            let mut stack = vec![*body];
            while let Some(eid) = stack.pop() {
                match b.parsed.arena.expr(eid) {
                    Some(Expr::If {
                        cond,
                        then_branch,
                        else_branch,
                    }) => return Some((*cond, *then_branch, *else_branch)),
                    Some(Expr::Block { tail: Some(t), .. }) => stack.push(*t),
                    _ => {}
                }
            }
        }
    }
    None
}

#[test]
fn p0_1_tx_rollback_vs_branch_narrowing_isolation() {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), "", &mut interner, SyntaxMode::Legacy);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let e1 = ExprId(11);
    let e2 = ExprId(12);
    let int_ty = env.arena.int_ty;

    // Branch-narrowing rollback keeps expr_types while exiting tx.
    let m2 = env.begin_tx();
    assert!(env.in_tx());
    env.set_expr_type(e1, int_ty);
    env.rollback_branch_narrowings(m2);
    assert!(!env.in_tx());
    assert_eq!(env.expr_types.get(e1.0).copied(), Some(int_ty));

    // Full rollback reverts expr_types recorded inside the transaction.
    let m3 = env.begin_tx();
    env.set_expr_type(e2, int_ty);
    env.rollback_tx(m3);
    assert!(env.expr_types.get(e2.0).is_none());
    let unit = env.into_typed_unit();
    assert_eq!(unit.expr_type(e1), Some(int_ty));
}

#[test]
fn p0_1_loop_widening_rollback_never_leaks_stale_dead_branches() -> TestRes {
    // Control: genuinely dead `if false` branch stays pruned -> 0 sink violations.
    let control = check_src(
        "f(u: Utf8String with taint(#untrusted)) -> Utf8String =\n\
         if false { sqlQuery(u) } else { \"ok\" };\n",
    );
    assert_eq!(sink_violation_count(&control), 0);

    // 1. `if` branch inside loop: false on pass 1 (x == 0), live after widening!
    let loop_if = check_src(
        "f(u: Utf8String with taint(#untrusted)) -> int {\n\
           _ = loop {\n\
             initial x = 0;\n\
             while x < 2;\n\
             local _q = if x > 0 { sqlQuery(u) } else { \"ok\" };\n\
             x' = x + 1;\n\
           };\n\
           0\n\
         }\n",
    );
    assert_eq!(
        sink_violation_count(&loop_if),
        1,
        "loop widening rollback must clear pass-1 dead `if` branch"
    );

    // 2. Short-circuit `&&` inside loop (`infer_else.rs`): false on pass 1, live after widening!
    let loop_and = check_src(
        "f(u: Utf8String with taint(#untrusted)) -> int {\n\
           _ = loop {\n\
             initial x = 0;\n\
             while x < 2;\n\
             local _b = (x > 0) && { local _q = sqlQuery(u); true };\n\
             x' = x + 1;\n\
           };\n\
           0\n\
         }\n",
    );
    assert_eq!(
        sink_violation_count(&loop_and),
        1,
        "loop widening rollback must clear pass-1 dead short-circuit `&&` rhs"
    );
    Ok(())
}

#[test]
fn p0_1_loop_widening_rollback_clears_match_guard_and_else() -> TestRes {
    // 3. `match` arm & `where` guard inside loop (`match_check.rs`): dead on pass 1, live after widening!
    let loop_match = check_src(
        "f(u: Utf8String with taint(#untrusted)) -> int {\n\
           _ = loop {\n\
             initial x = 0;\n\
             while x < 2;\n\
             local _m = match x { 0 -> \"ok\", _ -> sqlQuery(u) };\n\
             x' = x + 1;\n\
           };\n\
           0\n\
         }\n",
    );
    assert_eq!(
        sink_violation_count(&loop_match),
        1,
        "loop widening rollback must clear pass-1 unreachable `match` arm"
    );

    let loop_guard = check_src(
        "f(u: Utf8String with taint(#untrusted)) -> int {\n\
           _ = loop {\n\
             initial x = 0;\n\
             while x < 2;\n\
             local _m = match x { n where n > 0 -> sqlQuery(u), _ -> \"ok\" };\n\
             x' = x + 1;\n\
           };\n\
           0\n\
         }\n",
    );
    assert_eq!(
        sink_violation_count(&loop_guard),
        1,
        "loop widening rollback must clear pass-1 dead `match` guard arm"
    );

    // 4. `else` failure handler inside loop (`infer_else.rs`): disjoint on pass 1, live after widening!
    let loop_else = check_src(
        "f(u: Utf8String with taint(#untrusted)) -> int {\n\
           _ = loop {\n\
             initial x = 0;\n\
             while x < 2;\n\
             local _e = ((if x > 0 { #err } else { 1 }) else #err -> { local _q = sqlQuery(u); 0 });\n\
             x' = x + 1;\n\
           };\n\
           0\n\
         }\n",
    );
    assert_eq!(
        sink_violation_count(&loop_else),
        1,
        "loop widening rollback must clear pass-1 disjoint `else` handler"
    );
    Ok(())
}

#[test]
fn p0_9_par_bool_preserves_absorbing_bool_alongside_never_and_failure_operands() -> TestRes {
    // 1. `bad() &&& (x > 3)` can evaluate to `false` (absorbing) or `#boom`.
    let src = "\
bad() -> #boom = #boom;
diverge() -> never = diverge();
f_and(x: int, u: Utf8String with taint(#untrusted)) -> Utf8String =
    if (bad() &&& (x > 3)) { \"then\" } else { sqlQuery(u) };
f_or(x: int, u: Utf8String with taint(#untrusted)) -> Utf8String =
    if (bad() ||| (x > 3)) { sqlQuery(u) } else { \"else\" };
f_div(x: int, u: Utf8String with taint(#untrusted)) -> Utf8String =
    if (diverge() &&& (x > 3)) { \"then\" } else { sqlQuery(u) };
f_non_abs(u: Utf8String with taint(#untrusted)) -> Utf8String =
    if (bad() &&& true) { sqlQuery(u) } else { sqlQuery(u) };
";
    let b = check_src(src);

    let (cond_and, then_and, else_and) =
        find_first_if_in_fn(&b, "f_and").ok_or("missing f_and if")?;
    let else_and = else_and.ok_or("missing f_and else")?;
    let ty_and = *b
        .typed
        .expr_types
        .get(cond_and.0)
        .ok_or("missing cond_and type")?;
    assert!(
        is_subtype(&b.typed.arena, b.typed.arena.bool_false, ty_and).unwrap_or(false),
        "bad() &&& (x > 3) must contain `false`"
    );
    assert!(b.typed.effects.is_branch_dead(then_and));
    assert!(
        !b.typed.effects.is_branch_dead(else_and),
        "else branch of `bad() &&& (x > 3)` is live and must NOT be pruned"
    );

    let (cond_or, then_or, else_or) = find_first_if_in_fn(&b, "f_or").ok_or("missing f_or if")?;
    let else_or = else_or.ok_or("missing f_or else")?;
    let ty_or = *b
        .typed
        .expr_types
        .get(cond_or.0)
        .ok_or("missing cond_or type")?;
    assert!(
        is_subtype(&b.typed.arena, b.typed.arena.bool_true, ty_or).unwrap_or(false),
        "bad() ||| (x > 3) must contain `true`"
    );
    assert!(
        !b.typed.effects.is_branch_dead(then_or),
        "then branch of `bad() ||| (x > 3)` is live and must NOT be pruned"
    );
    assert!(b.typed.effects.is_branch_dead(else_or));

    let (cond_div, then_div, else_div) =
        find_first_if_in_fn(&b, "f_div").ok_or("missing f_div if")?;
    let else_div = else_div.ok_or("missing f_div else")?;
    let ty_div = *b
        .typed
        .expr_types
        .get(cond_div.0)
        .ok_or("missing cond_div type")?;
    assert_eq!(
        ty_div, b.typed.arena.bool_false,
        "(loop {{}}) &&& (x > 3) has absorbing result `false`"
    );
    assert!(b.typed.effects.is_branch_dead(then_div));
    assert!(!b.typed.effects.is_branch_dead(else_div));

    // Control: `bad() &&& true` has no absorbing sibling (`can_absorb == false`) -> both branches dead.
    let (_, then_na, else_na) =
        find_first_if_in_fn(&b, "f_non_abs").ok_or("missing f_non_abs if")?;
    let else_na = else_na.ok_or("missing f_non_abs else")?;
    assert!(b.typed.effects.is_branch_dead(then_na));
    assert!(b.typed.effects.is_branch_dead(else_na));

    // All 3 live branches (`f_and` else, `f_or` then, `f_div` else) must report sink violations!
    assert_eq!(sink_violation_count(&b), 3);
    Ok(())
}

#[test]
fn p0_1_gen_widen_multi_round_containers_and_carriers() -> TestRes {
    // Multi-round container discovery + ParBool dead-branch clearing + deep carrier widening.
    let multi_round = check_src(
        "sqlQuery(q: Utf8String) -> Utf8String = q;\n\
         f_map(k: Utf8String, v: Utf8String) -> Utf8String ->? [Utf8String] {\n\
           local st = loop {\n\
             initial i = 0;\n\
             initial m = Map();\n\
             while i < 3;\n\
             m' = match m.get(k) {\n\
               #notFound -> m.set(k, [v]),\n\
               prev -> m.set(k, prev.push(v)),\n\
             };\n\
             i' = i + 1;\n\
           };\n\
           st.m\n\
         }\n\
         f_par_loop(u: Utf8String with taint(#untrusted)) -> int {\n\
           _ = loop {\n\
             initial x = 0;\n\
             while x < 2;\n\
             local _p = (x > 0) &&& { local _q = sqlQuery(u); true };\n\
             x' = x + 1;\n\
           };\n\
           0\n\
         }\n\
         f_deep_widen(n: int, k: Utf8String) -> Any {\n\
           local empty_dp[i in 5..<2] = i;\n\
           local st = loop {\n\
             initial step = 0;\n\
             initial a = 1;\n\
             initial b = 1.5;\n\
             initial c = \"s\";\n\
             initial d = true;\n\
             initial mp = Map();\n\
             initial st_set = Set(1);\n\
             initial rng = 0..<1;\n\
             initial at = #ok(1);\n\
             while step < n;\n\
             d' = c;\n\
             c' = b;\n\
             b' = a;\n\
             a' = if step == 0 { 2 } else { #tag };\n\
             mp' = match mp.get(k) {\n\
               #notFound -> mp.set(k, 1),\n\
               _ -> mp.set(k, \"s\"),\n\
             };\n\
             st_set' = if step == 0 { Set(\"a\") } else { st_set };\n\
             rng' = if step == 0 { 0..<n } else { rng };\n\
             at' = if step == 0 { #ok(\"a\") } else { #other };\n\
             step' = step + 1;\n\
           };\n\
           (empty_dp, st.d, st.mp, st.st_set, st.rng, st.at)\n\
         }\n",
    );
    // `f_par_loop` passes untrusted `u` to `sqlQuery` in a live branch, so typing
    // reports exactly that one taint violation and nothing else.
    let codes: Vec<&str> = multi_round
        .typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert_eq!(
        codes,
        [E_TAINT_SINK_VIOLATION],
        "multi-round map/par/widen diagnostics: {:?}",
        multi_round.typed.diags
    );
    assert_eq!(sink_violation_count(&multi_round), 1);
    Ok(())
}

#[test]
fn p0_1_gen_widen_atom_rounds_and_tuple_update() -> TestRes {
    let atom_widen = check_src(
        "f_atom_rounds() -> Any {\n\
           local st = loop {\n\
             initial k = 0;\n\
             initial s = #a;\n\
             initial p = 0;\n\
             initial q = 1;\n\
             while k < 5;\n\
             k' = k + 1;\n\
             p', q' = (p + 1, q + 2);\n\
             s' = match s {\n\
               #a -> #b(1),\n\
               #b(_) -> #c(\"x\"),\n\
               #c(_) -> #d(true),\n\
               _ -> #e,\n\
             };\n\
           };\n\
           (st.s, st.p, st.q)\n\
         }\n",
    );
    assert!(
        !atom_widen.typed.has_errors(),
        "atom multi-round widen errors: {:?}",
        atom_widen.typed.diags
    );
    Ok(())
}
