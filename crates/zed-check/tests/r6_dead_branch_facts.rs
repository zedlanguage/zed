//! Integration tests for `R6-00b/dead-branch-facts`: path-sensitive dead-branch
//! recording (`DeadBranchTable`), live-only effect/taint/capability-grant/facet
//! propagation (`FactSummary`), `@cryptosafe` secret-condition exceptions, and
//! `E_DEAD_EFFECTLESS_BLOCK` interaction (`design/04-04 §7`, `design/05-02 §2.5`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::{DeadBranchReason, DeadBranchTable, FactSummary};
use zed_check::{
    CheckConfig, E_DEAD_EFFECTLESS_BLOCK, ExternalEffects, check_module_source_with_config,
};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt};

type TestRes = Result<(), Box<dyn Error>>;

fn parse_and_resolve(src: &str) -> (zed_syntax::ParseOutput, zed_resolve::ResolvedUnit, Interner) {
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module_with_mode(
        FileId(0),
        src,
        &mut interner,
        zed_syntax::SyntaxMode::Legacy,
    );
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (parsed, resolved, interner)
}

fn if_branches(ast: &AstArena, eid: ExprId) -> Result<(ExprId, Option<ExprId>), Box<dyn Error>> {
    match ast.expr(eid) {
        Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => Ok((*then_branch, *else_branch)),
        _ => Err("expected Expr::If".into()),
    }
}

fn check_uniform(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    (parsed, resolved, typed, interner)
}

fn def_by_name(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_did in &parsed.top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Signature { name, .. },
            ) => Some(*name),
            Some(Decl::Bind { targets, .. }) => match targets.first() {
                Some(zed_syntax::ast::BindTarget::Name(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        };
        if name.and_then(|s| interner.resolve(s)) == Some(target) {
            return resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("definition `{target}` not found").into())
}

fn fn_body(
    parsed: &zed_syntax::ParseOutput,
    interner: &Interner,
    target: &str,
) -> Result<ExprId, Box<dyn Error>> {
    for &raw_did in &parsed.top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, body, .. } | Decl::Method { name, body, .. }) =
            parsed.arena.decl(did)
            && interner.resolve(*name) == Some(target)
        {
            return Ok(*body);
        }
    }
    Err(format!("function body `{target}` not found").into())
}

fn find_first_expr(ast: &AstArena, root: ExprId, pred: impl Fn(&Expr) -> bool) -> Option<ExprId> {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if pred(expr) {
            return Some(eid);
        }
        match expr {
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts.iter().rev() {
                    if let Some(Stmt::Expr(e) | Stmt::Bind { value: e, .. }) = ast.stmt(sid) {
                        stack.push(*e);
                    }
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if let Some(eb) = else_branch {
                    stack.push(*eb);
                }
                stack.push(*then_branch);
                stack.push(*cond);
            }
            Expr::Match { scrutinee, arms } => {
                for a in arms.iter().rev() {
                    stack.push(a.body);
                    if let Some(g) = a.guard {
                        stack.push(g);
                    }
                }
                stack.push(*scrutinee);
            }
            Expr::Else { expr: base, arms } => {
                for a in arms.iter().rev() {
                    stack.push(a.body);
                }
                stack.push(*base);
            }
            Expr::Binary { lhs, rhs, .. } => {
                stack.push(*rhs);
                stack.push(*lhs);
            }
            Expr::WithFacet { base, .. } => stack.push(*base),
            _ => {}
        }
    }
    None
}

fn diag_codes(typed: &zed_check::TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn if_dead_branches_excluded_across_const_narrow_domain_and_guard_preserved() -> TestRes {
    let src = r#"
DEBUG = false;
inp = 0 with inStream();
always_false() -> false = false;
always_true() -> true = true;
read_flag() -> bool = inp is int;
write_val(x: int) -> int { print(x); x }

if_lit_false(x: int) -> int = if false { write_val(x) } else { x + 1 };
if_lit_true(x: int) -> int = if true { x + 1 } else { write_val(x) };
if_not_true(x: int) -> int = if !true { write_val(x) } else { x + 1 };
if_const_binding(x: int) -> int = if DEBUG { write_val(x) } else { x + 1 };
if_singleton_fn(x: int) -> int = if always_false() { write_val(x) } else { x + 1 };
if_singleton_true(x: int) -> int = if always_true() { x + 1 } else { write_val(x) };
if_const_cmp_eq(x: int) -> int = if 1 == 2 { write_val(x) } else { x + 1 };
if_const_cmp_ne(x: int) -> int = if 2 != 2 { write_val(x) } else { x + 1 };
if_const_cmp_lt(x: int) -> int = if 5 < 3 { write_val(x) } else { x + 1 };
if_const_cmp_le(x: int) -> int = if 5 <= 3 { write_val(x) } else { x + 1 };
if_const_cmp_gt(x: int) -> int = if 1 > 3 { write_val(x) } else { x + 1 };
if_const_cmp_ge(x: int) -> int = if 1 >= 3 { write_val(x) } else { x + 1 };
if_const_bool_cmp(x: int) -> int = if true == false { write_val(x) } else { x + 1 };
if_const_bool_ne(x: int) -> int = if true != true { write_val(x) } else { x + 1 };
if_domain_contra(x: int[0..=5]) -> int = if x > 10 { write_val(x) } else { x };
if_is_contra(x: int) -> int = if x is Utf8String { write_val(x) } else { x };
if_nested_contra(x: int) -> int = if x > 0 {
    if x < 0 { write_val(x) } else { x }
} else {
    0
};
if_live_branch(c: bool, x: int) -> int = if c { write_val(x) } else { x };
if_guard_preserved(x: int) -> int = if read_flag() && false { write_val(x) } else { x };
if_guard_or_preserved(x: int) -> int = if read_flag() || true { x } else { write_val(x) };
"#;
    let (parsed, resolved, typed, interner) = check_uniform(src);
    assert!(!typed.has_errors(), "unexpected diags: {:?}", typed.diags);

    for name in "if_lit_false if_lit_true if_not_true if_const_binding if_singleton_fn \
        if_singleton_true if_const_cmp_eq if_const_cmp_ne if_const_cmp_lt if_const_cmp_le \
        if_const_cmp_gt if_const_cmp_ge if_const_bool_cmp if_const_bool_ne if_domain_contra \
        if_is_contra if_nested_contra"
        .split_whitespace()
    {
        let d = def_by_name(&parsed, &resolved, &interner, name)?;
        assert_eq!(
            typed.def_effects(d),
            ExternalEffects::PURE,
            "`{name}` must be PURE"
        );
        assert!(
            typed.def_fact_summary(d).is_empty(),
            "`{name}` facts: {:?}",
            typed.def_fact_summary(d)
        );
    }

    let live_d = def_by_name(&parsed, &resolved, &interner, "if_live_branch")?;
    assert_eq!(typed.def_effects(live_d), ExternalEffects::WRITES);

    // Guard evaluation MUST be preserved even when the body is pruned (`design/05-02 §2.5(4)`).
    let gp = def_by_name(&parsed, &resolved, &interner, "if_guard_preserved")?;
    assert_eq!(typed.def_effects(gp), ExternalEffects::READS);
    let gpo = def_by_name(&parsed, &resolved, &interner, "if_guard_or_preserved")?;
    assert_eq!(typed.def_effects(gpo), ExternalEffects::READS);

    // Inspect exact DeadBranchTable entries on `if_lit_false`.
    let body = fn_body(&parsed, &interner, "if_lit_false")?;
    let if_eid =
        find_first_expr(&parsed.arena, body, |e| matches!(e, Expr::If { .. })).ok_or("no if")?;
    let Some(Expr::If {
        cond,
        then_branch,
        else_branch: Some(else_br),
    }) = parsed.arena.expr(if_eid)
    else {
        return Err("expected if/else".into());
    };
    assert!(!typed.is_branch_dead(*cond) && typed.is_branch_dead(*then_branch));
    assert!(!typed.is_branch_dead(*else_br));
    assert!(typed.dead_branches().is_dead_branch_root(*then_branch));
    assert_eq!(
        typed.dead_branch_reason(*then_branch),
        Some(DeadBranchReason::IfConditionPruned)
    );
    assert_eq!(
        typed
            .dead_branches()
            .entry(*then_branch)
            .and_then(|e| e.guard_expr),
        Some(*cond)
    );
    assert!(!typed.dead_branches().is_empty() && typed.dead_branches().len() >= 18);
    assert!(!typed.dead_branches().entries().is_empty());
    Ok(())
}

#[test]
fn match_else_and_short_circuit_dead_branches_excluded() -> TestRes {
    let src = r#"
inp = 0 with inStream();
read_flag() -> bool = inp is int;
write_int(x: int) -> int { print(x); x }
write_bool(b: bool) -> bool { print(b); b }

match_unreach_arm(x: int) -> int = match x {
    _ -> x,
    2 where read_flag() -> write_int(2),
};
match_false_guard(x: int) -> int = match x {
    1 where false -> write_int(1),
    _ -> x,
};
match_domain_guard(x: int[0..=5]) -> int = match x {
    n where n > 10 -> write_int(n),
    _ -> x,
};
match_live_guard_dead_body(x: int) -> int = match x {
    1 where read_flag() && false -> write_int(1),
    _ -> x,
};
match_live_arm(x: int) -> int = match x {
    1 -> write_int(1),
    _ -> x,
};

else_disjoint_tag(x: int, y: int) -> int =
    (x / y) else #other -> write_int(0) else #divByZero -> 0;
else_infallible_tag(x: int) -> int = (x + 1) else #divByZero -> write_int(0);
else_infallible_catchall(x: int) -> int = (x + 1) else _ -> write_int(0);
else_live_tag(x: int, y: int) -> int = (x / y) else #divByZero -> write_int(0);
else_any_atom_live(x: int | #_) -> int | #_ = x else #other -> write_int(0);

sc_and_false(b: bool) -> bool = false && write_bool(b);
sc_or_true(b: bool) -> bool = true || write_bool(b);
sc_domain_and(x: int[0..=5], b: bool) -> bool = (x > 10) && write_bool(b);
sc_atom_lhs(b: bool) -> bool = (#err && write_bool(b)) else #err -> false;
sc_lhs_read_and_false() -> bool = read_flag() && false;
sc_lhs_read_or_true() -> bool = read_flag() || true;
sc_live_and(b: bool) -> bool = b && write_bool(b);
"#;
    let (parsed, resolved, typed, interner) = check_uniform(src);
    // `match_unreach_arm` intentionally emits E_UNREACHABLE_MATCH_ARM; all others are clean.
    let err_count = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == zed_diag::Severity::Error && d.code != "E_UNREACHABLE_MATCH_ARM")
        .count();
    assert_eq!(err_count, 0, "unexpected errors: {:?}", typed.diags);

    for (names, expected, label) in [
        (
            "match_unreach_arm match_false_guard match_domain_guard else_disjoint_tag \
             else_infallible_tag else_infallible_catchall sc_and_false sc_or_true \
             sc_domain_and sc_atom_lhs",
            ExternalEffects::PURE,
            "PURE",
        ),
        (
            "match_live_guard_dead_body sc_lhs_read_and_false sc_lhs_read_or_true",
            ExternalEffects::READS,
            "READS",
        ),
        (
            "match_live_arm else_live_tag else_any_atom_live sc_live_and",
            ExternalEffects::WRITES,
            "WRITES",
        ),
    ] {
        for name in names.split_whitespace() {
            let d = def_by_name(&parsed, &resolved, &interner, name)?;
            assert_eq!(typed.def_effects(d), expected, "`{name}` must be {label}");
        }
    }

    // Verify exact DeadBranchReason for match, else, and short-circuit roots.
    let m_body = fn_body(&parsed, &interner, "match_unreach_arm")?;
    let m_eid = find_first_expr(&parsed.arena, m_body, |e| matches!(e, Expr::Match { .. }))
        .ok_or("no match")?;
    if let Some(Expr::Match { arms, .. }) = parsed.arena.expr(m_eid) {
        assert!(!typed.is_branch_dead(arms[0].body));
        assert_eq!(
            typed.dead_branch_reason(arms[1].body),
            Some(DeadBranchReason::MatchArmUnreachable)
        );
        if let Some(g) = arms[1].guard {
            assert_eq!(
                typed.dead_branch_reason(g),
                Some(DeadBranchReason::MatchArmUnreachable)
            );
        }
    }
    let e_body = fn_body(&parsed, &interner, "else_disjoint_tag")?;
    let e_eid = find_first_expr(&parsed.arena, e_body, |e| matches!(e, Expr::Else { .. }))
        .ok_or("no else")?;
    if let Some(Expr::Else { arms, .. }) = parsed.arena.expr(e_eid) {
        assert_eq!(
            typed.dead_branch_reason(arms[0].body),
            Some(DeadBranchReason::ElseHandlerDisjoint)
        );
    }
    let sc_body = fn_body(&parsed, &interner, "sc_and_false")?;
    if let Some(Expr::Binary { rhs, .. }) = parsed.arena.expr(sc_body) {
        assert_eq!(
            typed.dead_branch_reason(*rhs),
            Some(DeadBranchReason::ShortCircuitPruned)
        );
    }
    Ok(())
}

#[test]
fn unified_facts_taint_grants_facets_hof_and_sanitizer_respect_dead_branches() -> TestRes {
    let src = r#"
@foreign
foreign_io(x: int) -> int = x;

@grants(#net)
@taint(#external)
@units("m")
tagged_helper(x: int) -> int = x + 1;

@sanitizer
cleanse(x: int with taint(#untrusted)) -> int = x;

top_secret = 42 with taint(#secret);
top_typed_secret: int with taint(#pii) = 7;

apply_dead(cb: int -> int, x: int) -> int = if false { cb(x) } else { x };
apply_live(cb: int -> int, x: int) -> int = cb(x);

dead_all_facts(
    x: int,
    s: int with taint(#secret),
    pair: (int with units("s"), [int with taint(#arr)]),
) -> int {
    if false {
        local a = foreign_io(x);
        local b = tagged_helper(a);
        local c = s with capability(#fs) with store("kv") with cost(5);
        local _ts = top_secret;
        local d = top_typed_secret + pair[0];
        print(d);
        local _c = c;
        b + d
    } else {
        x + 1
    }
}

live_all_facts(x: int, s: int with taint(#secret)) -> int {
    if true {
        local a = foreign_io(x);
        local b = tagged_helper(a);
        local c = s with capability(#fs) with store("kv") with cost(5);
        local _ts = top_secret;
        local d = top_typed_secret;
        print(d);
        local _c = c;
        b + d
    } else {
        x
    }
}

hof_dead_caller(x: int) -> int = apply_dead(v -> { local _t = v with taint(#untrusted); print(v); v }, x);
hof_live_caller(x: int) -> int = apply_live(v -> { local _t = v with taint(#untrusted); print(v); v }, x);

sanitized_live(x: int with taint(#untrusted)) -> int = cleanse(x);
"#;
    let (parsed, resolved, typed, mut interner) = check_uniform(src);
    assert!(!typed.has_errors(), "unexpected errors: {:?}", typed.diags);

    let (sym_secret, sym_pii, sym_external, sym_untrusted) = (
        interner.intern("secret"),
        interner.intern("pii"),
        interner.intern("external"),
        interner.intern("untrusted"),
    );
    let (sym_foreign, sym_net, sym_fs, sym_store, sym_print) = (
        interner.intern("foreign"),
        interner.intern("net"),
        interner.intern("fs"),
        interner.intern("store"),
        interner.intern("print"),
    );
    let (sym_cost, sym_units, sym_taint) = (
        interner.intern("cost"),
        interner.intern("units"),
        interner.intern("taint"),
    );

    // 1. Dead branch excludes ALL effects, taints, capability grants, and facets.
    let dead_def = def_by_name(&parsed, &resolved, &interner, "dead_all_facts")?;
    let dead_facts = typed.def_fact_summary(dead_def);
    assert_eq!(typed.def_effects(dead_def), ExternalEffects::PURE);
    assert!(
        dead_facts.is_empty(),
        "expected empty facts, got {dead_facts:?}"
    );
    assert!(!dead_facts.has_taint(sym_secret));
    assert!(!dead_facts.has_capability_grant(sym_foreign));
    assert!(!dead_facts.has_facet(sym_cost));

    // Nested expression inside the dead block is also dead and pure.
    let dead_body = fn_body(&parsed, &interner, "dead_all_facts")?;
    let dead_if = find_first_expr(&parsed.arena, dead_body, |e| matches!(e, Expr::If { .. }))
        .ok_or("no if")?;
    assert_eq!(typed.expr_effects(dead_if), ExternalEffects::PURE);
    assert!(typed.expr_fact_summary(dead_if).is_empty());

    // 2. Live branch preserves ALL effects, taints, capability grants, and facets.
    let live_def = def_by_name(&parsed, &resolved, &interner, "live_all_facts")?;
    let live_facts = typed.def_fact_summary(live_def);
    assert_eq!(typed.def_effects(live_def), ExternalEffects::READ_WRITE);
    for t in [sym_secret, sym_pii, sym_external] {
        assert!(live_facts.has_taint(t));
    }
    for g in [sym_foreign, sym_net, sym_fs, sym_store, sym_print] {
        assert!(live_facts.has_capability_grant(g));
    }
    for f in [sym_cost, sym_units, sym_taint] {
        assert!(live_facts.has_facet(f));
    }

    // 3. HOF callback invoked ONLY inside a dead branch is excluded; live callback included.
    let hof_dead = def_by_name(&parsed, &resolved, &interner, "hof_dead_caller")?;
    assert_eq!(typed.def_effects(hof_dead), ExternalEffects::PURE);
    assert!(typed.def_fact_summary(hof_dead).is_empty());

    let hof_live = def_by_name(&parsed, &resolved, &interner, "hof_live_caller")?;
    assert_eq!(typed.def_effects(hof_live), ExternalEffects::WRITES);
    assert!(typed.def_fact_summary(hof_live).has_taint(sym_untrusted));
    assert!(
        typed
            .def_fact_summary(hof_live)
            .has_capability_grant(sym_print)
    );

    // 4. `@sanitizer` clears outgoing taints.
    let san_def = def_by_name(&parsed, &resolved, &interner, "cleanse")?;
    assert!(typed.def_fact_summary(san_def).taints.is_empty());

    // 5. Direct `FactSummary` & `DeadBranchTable` API + `lambda_fact_summary` coverage.
    let lam_body = fn_body(&parsed, &interner, "hof_live_caller")?;
    let lam_eid = find_first_expr(&parsed.arena, lam_body, |e| {
        matches!(e, Expr::Lambda { .. })
    })
    .or_else(|| {
        if let Some(Expr::Call { args, .. }) = parsed.arena.expr(lam_body) {
            args.first().and_then(|a| a.value)
        } else {
            None
        }
    })
    .ok_or("missing lambda")?;
    assert!(typed.lambda_fact_summary(lam_eid).has_taint(sym_untrusted));
    assert!(typed.lambda_effects(lam_eid).writes_external);

    let empty_dead = DeadBranchTable::new();
    assert!(empty_dead.is_empty());
    assert_eq!(empty_dead.len(), 0);
    assert!(!empty_dead.is_branch_dead(lam_eid));

    let mut a = FactSummary::empty();
    let mut b = FactSummary::empty();
    b.taints.push(sym_secret);
    b.taints.push(sym_untrusted);
    b.taints.sort();
    a.join_in_place(&b);
    a.join_in_place(&b);
    let mut c = FactSummary::empty();
    c.taints.push(sym_pii);
    a.join_in_place(&c);
    assert!(a.has_taint(sym_secret));
    assert!(a.has_taint(sym_pii));
    assert!(a.has_taint(sym_untrusted));
    Ok(())
}

#[test]
fn cryptosafe_and_dead_branch_deep_ast_shapes_and_staged_wrappers() -> TestRes {
    // Exercises @secret/@taint("secret")/Decl::Signature/Decl::Method/Lambda defaults/
    // local Decl inside blocks/method+HOF+push dead-subtree writes/invalid else patterns.
    let src = r#"
struct Boxed { val: int }
out_port = 0 with outStream();
@foreign
sig_foreign: (int) -> int;
@taint(#ann_taint)
@secret
annotated_secret = 1;

Boxed.emit_dead(x: int = 0) {
    if false {
        out_port.send(x);
    };
}

Boxed.emit_hof_dead(xs: [int]) {
    if false {
        local _r = xs.map(v -> { print(v); v });
    };
}

dead_nested_decls_and_lambdas(x: int) {
    if false {
        local_helper(a: int = 1) -> int = a + x;
        local cb = (p: int = 2) -> p + local_helper(x);
        m.stdout <- cb(x);
    };
}

@cryptosafe
cs_deep_shapes(
    s: bool with taint("secret"),
    m: Boxed,
    x: int = 1,
) -> int {
    local_in_cs(k: int = 0) -> int = k + 1;
    local _lam = (p: int with secret() = 0) -> p + 1;
    local _ = x with taint(0);
    local sb: bool with taint(#secret) = s;
    local _as = annotated_secret;
    local _m = match sb {
        true -> 1,
        false -> 2,
        _ where x > 0 -> { print(x); 3 },
    };
    if ({ local t = sb; t }) {
        if ({ local u = sb; !u }) {
            print(x);
            m.val + local_in_cs(x)
        } else {
            x
        }
    } else {
        x
    }
}

m.stdout[0] <- 1;

@cryptosafe
Boxed.cs_method(s: bool with secret(), x: int = 0) -> int {
    if s {
        if !s { print(x); this.val } else { x }
    } else {
        x
    }
}

else_invalid_pat(x: int | #err) -> int = x else (a, b) -> 1;
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);

    let d_dead = def_by_name(
        &parsed,
        &resolved,
        &interner,
        "dead_nested_decls_and_lambdas",
    )?;
    assert_eq!(typed.def_effects(d_dead), ExternalEffects::PURE);
    let codes = diag_codes(&typed);
    assert!(
        !codes.contains(&E_DEAD_EFFECTLESS_BLOCK),
        "dead_nested_decls_and_lambdas / emit_dead / emit_hof_dead must not trigger E_DEAD_EFFECTLESS_BLOCK: {codes:?}"
    );
    let d_cs = def_by_name(&parsed, &resolved, &interner, "cs_deep_shapes")?;
    assert_eq!(typed.def_effects(d_cs), ExternalEffects::WRITES);

    // Also exercise `seed_staged_empty_callables` and `finalize_staged_if_uniform`
    // with `wrapper_blocks`, `pruned = None`, and diverging branches (`block_check.rs`).
    let staged_src = "empty_fn(x: int) { print(x); }\n\
        wrap_div(c: bool, x: int) -> int { { local _w = 0; if c { return x; } else { return x + 1; } } }\n";
    let (p2, r2, mut int2) = parse_and_resolve(staged_src);
    let mut env2 = zed_check::TypeEnv::new(&r2, &mut int2);
    let in2 = zed_check::CheckInputs {
        ast: &p2.arena,
        resolved: &r2,
        interner: &int2,
        source: Some(staged_src),
    };
    zed_check::block_check::seed_staged_empty_callables(&mut env2, &in2, &p2.top_decls);
    let body2 = fn_body(&p2, &int2, "wrap_div")?;
    let if2 = find_first_expr(&p2.arena, body2, |e| matches!(e, Expr::If { .. }))
        .ok_or("missing staged if")?;
    let (tb2, eb2) = if_branches(&p2.arena, if2)?;
    zed_check::block_check::finalize_staged_if_uniform(
        &mut env2,
        &in2,
        if2,
        tb2,
        eb2,
        &[body2],
        None,
    );
    zed_check::block_check::finalize_staged_unit_uniform_blocks(&mut env2, &in2, &p2.top_decls);
    assert!(env2.into_typed_unit().block_form(body2).is_some());
    Ok(())
}

#[test]
fn cryptosafe_preserves_secret_conditioned_branches_and_prunes_public_constants() -> TestRes {
    let src = r#"
secret_sink(x: int) -> int { local _t = x with taint(#leak) with capability(#hw); print(x); x }
debug_sink(x: int) -> int { local _t = x with taint(#debug); print(x); x }

@cryptosafe
cs_secret_branch(s: bool with taint(#secret), x: int) -> int =
    if s { if !s { secret_sink(x) } else { x + 1 } } else { x + 2 };

@cryptosafe
cs_secret_alias_chain(s: bool with taint(#secret), x: int) -> int {
    local a = s;
    local b = a;
    if b { if !b { secret_sink(x) } else { x } } else { x }
}

@cryptosafe
cs_secret_domain_contra(k: int[0..=5] with taint(#secret)) -> int =
    if k > 10 { secret_sink(k) } else { k };

@cryptosafe
cs_public_const_still_prunes(s: bool with taint(#secret), x: int) -> int =
    if false { debug_sink(x) } else { if s { x + 1 } else { x + 2 } };

@cryptosafe
cs_inline_secret_guard(x: int) -> int {
    local sec = x with taint(#secret);
    if sec is int { if sec is not int { secret_sink(x) } else { x } } else { x }
}

@cryptosafe
cs_match_guard(s: int[0..=5] with taint(#secret), x: int) -> int =
    match s { n where n > 10 -> secret_sink(x), _ -> x };

@cryptosafe
cs_else_payload_guard(x: int | #err(bool with taint(#secret))) -> int =
    x else #err(s) -> if s { if !s { secret_sink(0) } else { 1 } } else { 2 };

struct SecWrap { flag: bool }
get_secret() -> bool with taint(#secret) = true;
sig_secret: () -> bool with taint(#secret);

@cryptosafe
cs_secret_call(x: int) -> int {
    local s = get_secret();
    if s { if !s { secret_sink(x) } else { x } } else { x }
}

@cryptosafe
cs_sig_secret_call(x: int) -> int {
    local s = sig_secret();
    if s { if !s { secret_sink(x) } else { x } } else { x }
}

@cryptosafe
cs_tuple_destructure_and_init_and_for(
    raw_secret: (int, bool with taint(#secret)),
    w: SecWrap with taint(#secret),
    xs: [bool] with taint(#secret),
    x: int,
) -> int {
    local _, s1 = raw_secret;
    local a, s2 = raw_secret;
    local _m1 = match (s1, w) {
        (t, SecWrap(flag:)) -> {
            local _t = if t { if !t { secret_sink(x) } else { x } } else { x };
            if flag { if !flag { secret_sink(x) } else { x } } else { x }
        },
    };
    local _m1b = match w {
        SecWrap(flag: fp) -> if fp { if !fp { secret_sink(x) } else { x } } else { x },
    };
    local _m2 = match xs {
        [hd, ..rest] -> {
            local _h = if hd { if !hd { secret_sink(x) } else { x } } else { x };
            match rest {
                [r0, .._r] -> if r0 { if !r0 { secret_sink(x) } else { x } } else { x },
                [..empty_r] -> if empty_r.len < 0 { secret_sink(x) } else { 0 },
                _ -> 0,
            }
        },
        _ -> 0,
    };
    local _m3 = match s1 {
        (b is bool) -> if b { if !b { secret_sink(x) } else { x } } else { 0 },
    };
    local _lp = loop t {
        while t < 1;
        initial st: bool with taint(#secret) = true;
        initial p, q = (a, s1);
        st' = st;
        p' = p;
        q' = q;
        local _r1 = if st { if !st { secret_sink(x) } else { x } } else { x };
        local _r2 = if q { if !q { secret_sink(x) } else { x } } else { x };
    };
    local _fr = for v in [s1, s2] {
        if v { if !v { secret_sink(x) } else { x } } else { x }
    };
    local _s2 = if s2 { if !s2 { secret_sink(x) } else { x } } else { x };
    if s1 { if !s1 { secret_sink(x) } else { x } } else { x }
}

cs_with_facet_expr(s: bool with taint(#secret), x: int) {
    (if s { if !s { secret_sink(x) } else { x } } else { x }) with cryptosafe()
}
"#;
    let (parsed, resolved, typed, mut interner) = check_uniform(src);
    assert!(!typed.has_errors(), "unexpected errors: {:?}", typed.diags);

    let sym_leak = interner.intern("leak");
    let sym_debug = interner.intern("debug");
    let sym_hw = interner.intern("hw");
    let sym_secret = interner.intern("secret");

    for preserved in "cs_secret_branch cs_secret_alias_chain cs_secret_domain_contra \
        cs_inline_secret_guard cs_match_guard cs_else_payload_guard cs_secret_call \
        cs_sig_secret_call cs_tuple_destructure_and_init_and_for cs_with_facet_expr"
        .split_whitespace()
    {
        let d = def_by_name(&parsed, &resolved, &interner, preserved)?;
        assert_eq!(
            typed.def_effects(d),
            ExternalEffects::WRITES,
            "`{preserved}` must NOT prune"
        );
        let facts = typed.def_fact_summary(d);
        assert!(
            facts.has_taint(sym_leak) && facts.has_capability_grant(sym_hw),
            "`{preserved}` facts: {facts:?}"
        );
        // Verify ZERO dead branches were recorded anywhere inside the preserved function body.
        let body_span = parsed
            .arena
            .expr_span(fn_body(&parsed, &interner, preserved)?)
            .ok_or("missing body span")?;
        let dead_inside = typed
            .dead_branches()
            .entries()
            .keys()
            .filter(|&&root| {
                parsed
                    .arena
                    .expr_span(root)
                    .is_some_and(|sp| sp.start >= body_span.start && sp.end <= body_span.end)
            })
            .count();
        assert_eq!(
            dead_inside, 0,
            "`{preserved}` must have 0 pruned branches, found {dead_inside}"
        );
    }

    // Non-secret compile-time constant `if false { debug_sink(x) }` STILL prunes inside @cryptosafe!
    let pub_const = def_by_name(
        &parsed,
        &resolved,
        &interner,
        "cs_public_const_still_prunes",
    )?;
    assert_eq!(typed.def_effects(pub_const), ExternalEffects::PURE);
    let pub_facts = typed.def_fact_summary(pub_const);
    assert!(pub_facts.has_taint(sym_secret));
    assert!(!pub_facts.has_taint(sym_debug));
    Ok(())
}

#[test]
fn dead_effectless_block_rejects_unconditional_pure_but_allows_pruned_conditional_writes() -> TestRes
{
    // 1. Unconditionally effectless Form 0 blocks MUST remain statically rejected.
    for bad_src in [
        "f() { local x = 1; }",
        "f(c: bool) { if c { local x = 1; }; }",
        "f() { if false { local x = 1; }; }",
        "nop() { local a = 1; }\nouter_pure() { if false { nop(); }; }",
    ] {
        let (_, _, typed, _) = check_uniform(bad_src);
        let codes = diag_codes(&typed);
        assert!(
            codes.contains(&E_DEAD_EFFECTLESS_BLOCK),
            "expected E_DEAD_EFFECTLESS_BLOCK for `{bad_src}`, got {codes:?}"
        );
    }

    // 2. GuardSelect / statically pruned effectful conditionals (including transitive
    //    double-pruned chains in ANY declaration order) elide cleanly to PURE no-ops
    //    WITHOUT falsely triggering `E_DEAD_EFFECTLESS_BLOCK` (`design/05-02 §2.5(4)`).
    let good_src = r#"
DEBUG = false;
outer_before_leaf(x: int) { if false { double_pruned_leaf(x); }; }
triple_pruned(x: int) { if false { outer_before_leaf(x); }; }
double_pruned_leaf(x: int) { if DEBUG { print(x); }; }
outer_after_leaf(x: int) { if false { double_pruned_leaf(x); }; }
log_it(x: int) { print(x); }
log_pair(a: int, b: int) { print(a + b); }
run_cb(cb: int -> int, x: int) -> int = cb(x);
maybe_log(x: int) { if DEBUG { m.stdout <- x; }; }
maybe_log_call(x: int) { if false { log_it(x); }; }
maybe_log_infix(x: int) { if false { x ~log_pair~ 1; }; }
maybe_log_hof(x: int) { if false { local _ = run_cb(v -> { print(v); v }, x); }; }
caller_of_pruned(x: int) { maybe_log(x); }
nested_pruned(c: bool, x: int) { if c { if false { print(x); }; }; }
"#;
    let (parsed, resolved, typed, interner) = check_uniform(good_src);
    let codes = diag_codes(&typed);
    assert!(
        !codes.contains(&E_DEAD_EFFECTLESS_BLOCK),
        "pruned effectful conditionals must NOT trigger E_DEAD_EFFECTLESS_BLOCK, got {codes:?}"
    );
    assert!(!typed.has_errors(), "unexpected errors: {:?}", typed.diags);

    for pure_fn in "outer_before_leaf triple_pruned double_pruned_leaf outer_after_leaf \
        maybe_log maybe_log_call maybe_log_infix maybe_log_hof caller_of_pruned nested_pruned"
        .split_whitespace()
    {
        let d = def_by_name(&parsed, &resolved, &interner, pure_fn)?;
        assert_eq!(
            typed.def_effects(d),
            ExternalEffects::PURE,
            "`{pure_fn}` must elide to PURE (`writesExternal == false`)"
        );
    }
    let log_d = def_by_name(&parsed, &resolved, &interner, "log_it")?;
    assert_eq!(typed.def_effects(log_d), ExternalEffects::WRITES);
    Ok(())
}

#[test]
fn staged_guard_select_pruning_hook_populates_dead_branches_and_excludes_effects() -> TestRes {
    let src = "guarded(c: bool, x: int) -> int = if c { print(x); x } else { x + 1 };\n\
               guarded_else(c: bool, x: int) -> int = if c { x + 1 } else { print(x); x };\n";
    let (parsed, resolved, mut interner) = parse_and_resolve(src);
    let mut env = zed_check::TypeEnv::new(&resolved, &mut interner);
    let inputs = zed_check::CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    let (b1, b2) = (
        fn_body(&parsed, &interner, "guarded")?,
        fn_body(&parsed, &interner, "guarded_else")?,
    );
    let ((t1, e1), (t2, e2)) = (
        if_branches(&parsed.arena, b1)?,
        if_branches(&parsed.arena, b2)?,
    );
    zed_check::block_check::finalize_staged_if_uniform(
        &mut env,
        &inputs,
        b1,
        t1,
        e1,
        &[],
        Some(false),
    );
    zed_check::block_check::finalize_staged_if_uniform(
        &mut env,
        &inputs,
        b2,
        t2,
        e2,
        &[],
        Some(true),
    );
    zed_check::block_check::finalize_staged_unit_uniform_blocks(
        &mut env,
        &inputs,
        &parsed.top_decls,
    );
    let typed = env.into_typed_unit();
    assert!(typed.is_branch_dead(t1) && !typed.is_branch_dead(e1.ok_or("missing e1")?));
    assert!(typed.is_branch_dead(e2.ok_or("missing e2")?));
    for name in ["guarded", "guarded_else"] {
        assert_eq!(
            typed.def_effects(def_by_name(&parsed, &resolved, &interner, name)?),
            ExternalEffects::PURE
        );
    }
    Ok(())
}
