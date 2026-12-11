//! Single-unit lexical resolution, shadowing, closures, overloads, prelude merge,
//! UFCS, annotations, push RHS, patterns, types, and typo-suggestion tests.

use zed_ds::Id;
use zed_intern::StringInterner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Expr, Pat};
use zed_syntax::parse_module;

use zed_resolve::{
    BindingId, DefId, DefKind, LexicalEnv, Namespace, OverloadInterner, OverloadSetId,
    PreludeConfig, Resolution, ResolveError, ScopeId, ScopeKind, ScopeStack, UnitId, Visibility,
    resolve_unit,
};

fn parse_and_resolve(
    src: &str,
) -> (
    StringInterner,
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
) {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected syntax errors in fixture: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (interner, parsed, resolved)
}

#[test]
fn resolves_shadowing_closures_order_independence_and_signatures() {
    let src = r#"
sig_only: int;
forward_fn: int -> int;
caller(a: int) -> int = forward_fn(a);
forward_fn(x: int) -> int {
    y = x + sig_only;
    z = {
        x = y + 1;
        f = n -> n + x;
        f(x)
    };
    return z + x;
}
"#;
    let (interner, parsed, resolved) = parse_and_resolve(src);
    assert!(!resolved.has_errors(), "errors: {:?}", resolved.errors);

    // Every Expr::Name resolved to a Single DefId.
    let mut name_count = 0usize;
    for (expr_id, res) in resolved.expr_resolutions() {
        if matches!(parsed.arena.expr(expr_id), Some(Expr::Name(_))) {
            assert!(matches!(res, Resolution::Single(_)));
            name_count += 1;
        }
    }
    assert!(name_count >= 7);

    // `forward_fn` resolves to Single(Func) — not a duplicate with its signature.
    let fwd_sym = interner.get("forward_fn").unwrap();
    let pub_defs = resolved.lookup_public_doc(fwd_sym).unwrap();
    assert_eq!(pub_defs.len(), 1);
    assert_eq!(resolved.def(pub_defs[0]).unwrap().kind, DefKind::Func);
    assert!(resolved.scope(resolved.root_scope).is_some());
    assert!(resolved.decl_def(parsed.top_decls[2]).is_some());
}

#[test]
fn merges_prelude_and_local_overloads_and_preserves_all_ufcs_candidates() {
    let src = r#"
struct Vec2 {
    x: f64,
    y: f64,
}
abs(v: Vec2) -> f64 = v.x + v.y;
Vec2.scale(k: f64) -> f64 = this.x * k;
scale(a: f64, b: f64) -> f64 = a * b;
mix(a: int, b: int) -> int = a + b;
mix(a: f64, b: f64) -> f64 = a + b;

use_all(v: Vec2) -> f64 {
    a = abs(v);
    b = v.scale(2.0);
    c = v.abs();
    d = 1 ~mix~ 2;
    return a + b + c + d;
}
"#;
    let (interner, parsed, resolved) = parse_and_resolve(src);
    assert!(!resolved.has_errors(), "errors: {:?}", resolved.errors);

    let abs_sym = interner.get("abs").unwrap();
    let scale_sym = interner.get("scale").unwrap();
    let mix_sym = interner.get("mix").unwrap();

    let mut saw_abs_overload = false;
    let mut saw_mix_infix_overload = false;
    let mut saw_scale_ufcs = false;
    let mut saw_abs_ufcs = false;

    for (expr_id, res) in resolved.expr_resolutions() {
        match (parsed.arena.expr(expr_id), res) {
            (Some(Expr::Call { .. }), Resolution::Overload(set_id)) => {
                let set = resolved.overload_set(*set_id).unwrap();
                if set.name == abs_sym {
                    // Prelude `abs` + local `abs` merged cleanly into 2 candidates.
                    assert_eq!(set.candidates.len(), 2);
                    saw_abs_overload = true;
                }
            }
            (Some(Expr::InfixCall { op, .. }), Resolution::Overload(set_id)) if *op == mix_sym => {
                let set = resolved.overload_set(*set_id).unwrap();
                assert_eq!(set.candidates.len(), 2);
                saw_mix_infix_overload = true;
            }
            (
                Some(Expr::MethodCall { method, .. }),
                Resolution::Ufcs {
                    method_name,
                    candidates,
                },
            ) => {
                let cands = resolved.overload_candidates(*candidates);
                if *method == scale_sym && *method_name == scale_sym {
                    // Both `Vec2.scale` method AND free `scale` function collected.
                    assert_eq!(cands.len(), 2);
                    saw_scale_ufcs = true;
                }
                if *method == abs_sym && *method_name == abs_sym {
                    assert_eq!(cands.len(), 2);
                    saw_abs_ufcs = true;
                }
            }
            _ => {}
        }
    }
    assert!(saw_abs_overload);
    assert!(saw_mix_infix_overload);
    assert!(saw_scale_ufcs);
    assert!(saw_abs_ufcs);
}

#[test]
fn overload_interner_never_collides_distinct_sets_with_same_first_arm_and_len() {
    let mut interner = StringInterner::new();
    let f = interner.intern("f");
    let mut ov = OverloadInterner::new();
    let s1 = ov.intern(f, vec![DefId(1), DefId(2), DefId(3)]);
    let s2 = ov.intern(f, vec![DefId(1), DefId(2), DefId(4)]);
    let s1_reordered = ov.intern(f, vec![DefId(3), DefId(1), DefId(2), DefId(1)]);

    assert_ne!(s1, s2);
    assert_eq!(s1, s1_reordered);
    assert_eq!(
        ov.get(s1).unwrap().candidates,
        vec![DefId(1), DefId(2), DefId(3)]
    );
    assert_eq!(
        ov.get(s2).unwrap().candidates,
        vec![DefId(1), DefId(2), DefId(4)]
    );
}

#[test]
fn annotated_decls_preserve_top_level_and_push_resolves_rhs() {
    let src = r#"
@unit_tag(1);
@checked
@ensure(x > 0)
positive(x: int) -> int = x test { 1 -> 1 }

@checked
struct Boxed(T) {
    val: T,
}

@checked
Boxed.get() -> int {
    x' <- missing_rhs_val;
    return 0;
}

top_stream' <- another_missing_rhs;
"#;
    let (interner, _parsed, resolved) = parse_and_resolve(src);

    // Annotated top-level function and struct keep `is_top == true` and export publicly.
    let pos_sym = interner.get("positive").unwrap();
    let pos_defs = resolved.lookup_public_doc(pos_sym).unwrap();
    assert!(resolved.def(pos_defs[0]).unwrap().is_top);

    let box_sym = interner.get("Boxed").unwrap();
    assert!(resolved.lookup_public_doc(box_sym).is_some());

    // Both `x' <- missing_rhs_val` (Stmt::Push) and `top_stream' <- another_missing_rhs` (Decl::Push)
    // resolved their RHS expressions and reported the missing identifiers.
    let missing1 = interner.get("missing_rhs_val").unwrap();
    let missing2 = interner.get("another_missing_rhs").unwrap();
    assert_eq!(resolved.errors.len(), 2);
    assert!(resolved.errors.iter().any(|e| matches!(
        e,
        ResolveError::UnresolvedName { name, .. } if *name == missing1
    )));
    assert!(resolved.errors.iter().any(|e| matches!(
        e,
        ResolveError::UnresolvedName { name, .. } if *name == missing2
    )));
}

#[test]
fn resolves_patterns_match_else_for_types_records_and_nested_decls() {
    let src = r#"
struct Base {
    id: int = 0,
}
struct Node(A) {
    import Base,
    value: A,
}
type Alias(T) = int[0..=10] | [T] | (T, bool) | { k: T } | !#none | (T ->? int) | (int \ 0) | (int & int) | #err(T);

demo(xs: [int], p: Node(int), flag: bool) -> int {
    local_helper(a: int) -> int = a + 1;
    type LocalTy = int;
    struct LocalRec { v: LocalTy }
    LocalRec.read() -> int = this.v;

    a = 10;
    rec = { a:, b: xs[0] };
    upd = p with { value = a };
    chk = a is int;
    rng = 0..=a;
    _tup = (rec, upd, chk, rng, [1, 2], -a, a::size, LocalRec(v: a).read());

    matched = match xs {
        [head, ..rest] where flag -> head,
        (x | x) -> x,
        Node(value: v) -> v,
        { value: } -> value,
        #err(msg) -> 0,
        (n is int) -> n,
        (0..=9) -> 1,
        _ -> 2,
    };

    handled = matched else #notFound -> 0 else #err(e) -> e else _ -> 9;
    looped = for item in xs where item > 0 { local_helper(item) };
    if flag { handled } else { looped }
}
"#;
    let (_interner, parsed, resolved) = parse_and_resolve(src);
    assert!(!resolved.has_errors(), "errors: {:?}", resolved.errors);
    assert!(resolved.type_resolutions().count() > 5);
    assert!(resolved.pat_resolutions().count() > 3);

    // Check `Pat::Ctor` resolved `Node` in pat_resolutions.
    assert!(resolved.pat_resolutions().any(|(pid, res)| matches!(
        parsed.arena.pat(pid),
        Some(Pat::Ctor { .. })
    ) && matches!(res, Resolution::Single(_))));
}

#[test]
fn emits_spelling_suggestions_for_values_types_ufcs_and_rejects_bad_this() {
    let src = r#"
struct Counter {
    total: int,
}
compute_total(value: int) -> int {
    hidden = {
        secret_counter = 1;
        secret_counter
    };
    a = comput_total(value);
    b: Countr = value;
    c = value.nonexistent_ufcs();
    d = this;
    return hidden + a + c + d;
}
BadReceiver.oops() -> int = 0;
"#;
    let (interner, _parsed, resolved) = parse_and_resolve(src);
    let compute_sym = interner.get("compute_total").unwrap();
    let counter_sym = interner.get("Counter").unwrap();
    let bad_val = interner.get("comput_total").unwrap();
    let bad_ty = interner.get("Countr").unwrap();
    let secret_sym = interner.get("secret_counter").unwrap();

    // `comput_total` suggests `compute_total` (and never out-of-scope `secret_counter`).
    let val_err = resolved
        .errors
        .iter()
        .find(|e| matches!(e, ResolveError::UnresolvedName { name, .. } if *name == bad_val))
        .unwrap();
    if let ResolveError::UnresolvedName {
        namespace,
        suggestions,
        ..
    } = val_err
    {
        assert_eq!(*namespace, Namespace::Value);
        assert!(suggestions.iter().any(|s| s.name == compute_sym));
        assert!(suggestions.iter().all(|s| s.name != secret_sym));
    }

    // `Countr` suggests `Counter` in type namespace.
    let ty_err = resolved
        .errors
        .iter()
        .find(|e| matches!(e, ResolveError::UnresolvedName { name, .. } if *name == bad_ty))
        .unwrap();
    if let ResolveError::UnresolvedName {
        namespace,
        suggestions,
        ..
    } = ty_err
    {
        assert_eq!(*namespace, Namespace::Type);
        assert!(suggestions.iter().any(|s| s.name == counter_sym));
    }

    // `this` outside a method emits `InvalidThis`.
    assert!(
        resolved
            .errors
            .iter()
            .any(|e| matches!(e, ResolveError::InvalidThis { .. }))
    );

    // Errors are strictly sorted by canonical `sort_key`.
    let keys: Vec<_> = resolved.errors.iter().map(ResolveError::sort_key).collect();
    let mut sorted = keys.clone();
    sorted.sort();
    assert_eq!(keys, sorted);
}

#[test]
fn detects_duplicate_defs_and_covers_compat_scope_stack_and_model_ids() {
    let src = r#"
x = 1;
x = 2;
type T = int;
type T = bool;
f(a: int, a: int) -> int = a;
"#;
    let (_interner, _parsed, resolved) = parse_and_resolve(src);
    let dup_count = resolved
        .errors
        .iter()
        .filter(|e| matches!(e, ResolveError::DuplicateDef { .. }))
        .count();
    assert_eq!(dup_count, 3);

    // Legacy `ScopeStack` backwards compatibility.
    let mut interner = StringInterner::new();
    let s_x = interner.intern("x");
    let mut stack = ScopeStack::new();
    let outer = stack.define(s_x).unwrap();
    assert_eq!(stack.define(s_x), Err(ResolveError::DuplicateBinding(s_x)));
    stack.push_scope();
    let inner = stack.define(s_x).unwrap();
    assert_ne!(outer, inner);
    assert_eq!(stack.lookup(s_x), Some(inner));
    stack.pop_scope();
    stack.pop_scope(); // Root preserved.
    assert_eq!(stack.lookup(s_x), Some(outer));

    // Cover `zed_ds::Id` impls, Display, and `LexicalEnv` edge helpers.
    assert_eq!(DefId::from_u32(3).to_u32(), 3);
    assert_eq!(DefId::from_index(3), Some(DefId(3)));
    assert_eq!(ScopeId::from_u32(2).to_string(), "scope#2");
    assert_eq!(UnitId::from_u32(1).to_string(), "unit#1");
    assert_eq!(OverloadSetId::from_u32(4).to_string(), "overload#4");
    assert_eq!(BindingId::from_u32(5).to_string(), "bind#5");
    assert_eq!(Namespace::Value.to_string(), "value");
    assert_eq!(Namespace::Type.to_string(), "type");
    assert_eq!(Namespace::Unit.to_string(), "unit");

    let mut env = LexicalEnv::with_prelude(&PreludeConfig::empty());
    let span = Span::new(FileId(0), BytePos(0), BytePos(1));
    let _ = env.enter_scope(ScopeKind::Block, UnitId(0), span);
    assert!(
        env.define_value(s_x, DefKind::Local, Visibility::Local, span, false, false)
            .is_ok()
    );
    env.exit_scope();
    env.exit_scope(); // Root preserved.
    assert!(env.lookup_value(s_x).is_none());
}
