#![forbid(unsafe_code)]
//! Integration tests & negative controls for `R4-02a/rec-scc` `fix_check`:
//! monotone `Fix(Lattice)`, `Fix(Definedness)`, convergence-only `until`,
//! step-clock lambda/loop capture, unguarded map `insert`, non-empty blocks,
//! and cross-variable antitone/unbounded shift rejection.

use std::error::Error;

use zed_check::{
    FixDomainKind, GenForceReason, IterationOrder, TypeEnv, TypedUnit, check_module_source,
    classify_loop_iteration_order,
};
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_span::FileId;
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Expr, ExprId};

type TestRes = Result<(), Box<dyn Error>>;
type ReasonPred = fn(&[GenForceReason]) -> bool;

fn check(src: &str) -> (Interner, ParseOutput, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (interner, parsed, resolved, typed)
}

fn collect_loops(parsed: &ParseOutput) -> Vec<ExprId> {
    let mut out = Vec::new();
    for raw in 0..u32::MAX {
        let id = ExprId(raw);
        let Some(expr) = parsed.arena.expr(id) else {
            break;
        };
        if matches!(expr, Expr::Loop { .. }) {
            out.push(id);
        }
    }
    out
}

#[test]
fn fix_check_distinguishes_lattice_definedness_convergence_and_gen() -> TestRes {
    let src = r#"
fix_set_union(extra: Set(int)) {
  loop {
    initial s = Set();
    s' = s.union(extra);
    until s' == s;
  }
}
fix_set_insert(v: int) {
  loop {
    initial s = Set();
    s' = s.insert(v);
    until s == s';
  }
}
fix_bool_or(ready: bool) {
  loop {
    initial f = false;
    f' = f || ready;
    until f' == f;
  }
}
fix_bool_and(ok: bool) {
  loop {
    initial f = true;
    f' = ok && f;
    until f' == f;
  }
}
fix_int_max_min(x: int) {
  a = loop {
    initial hi = 0;
    hi' = max(hi, x);
    until hi' == hi;
  };
  b = loop {
    initial lo = 100;
    lo' = min(x, lo);
    until lo' == lo;
  };
  c = loop {
    initial bits = 0;
    bits' = bitOr(bits, x);
    until bits' == bits;
  };
  d = loop {
    initial mask = 255;
    mask' = bitAnd(mask, x);
    until mask' == mask;
  };
  (a, b, c, d)
}
fix_cond_and_multi_guard(c: bool, x: int, y: int) {
  a = loop {
    initial hi = 0;
    initial lo = 100;
    hi' = if c { hi.max(x) } else { hi };
    lo' = if c { lo.min(y) } else { lo };
    until hi' == hi && lo' == lo;
  };
  b = loop {
    initial p = false;
    initial q = false;
    p' = p || c;
    q' = q || c;
    until (p', q') == (p, q);
  };
  c_no_stop = loop {
    initial f = false;
    f' = f || c;
  };
  d_mut = loop {
    initial s = Set();
    s*.insert(x);
    s*.insert(y);
    until s' == s;
  };
  e_t1 = loop t {
    initial hi = 0;
    local shadow_lam = (t) -> t;
    hi' = match c { true -> max(hi, e_t1::frames[t - 1].hi), false -> hi };
    until hi' == hi;
  };
  f_id = loop {
    initial f = false;
    initial keep = 1;
    f' = f || c;
    keep' = keep;
    until f' == f && keep' == keep;
  };
  g_cross_ok = loop {
    initial a = 0;
    initial b = 0;
    a' = max(a, b);
    b' = max(b, x + 1);
    until a' == a && b' == b;
  };
  (a, b, c_no_stop, d_mut, e_t1, f_id, g_cross_ok)
}
fix_definedness_variants(k: int, v: int, delta: Map(int, int)) {
  a = loop {
    initial m = Map();
    m'[k] <- v;
    m'[k + 1] <- v;
    until m' == m;
  };
  b = loop {
    initial m = Map();
    m' = if k in m { m } else { m.set(k, v) };
    until m' == m;
  };
  c = loop {
    initial m = Map();
    m' = if k not in m { m.set(k, v) } else { m };
    until m' == m;
  };
  d = loop {
    initial m = Map();
    m' = if !(1 in m) { m.set(1, v) } else { m };
    until m' == m;
  };
  e = loop {
    initial m = Map();
    m' = if m.contains("a") { m } else { m.set("a", v) };
    until m' == m;
  };
  f = loop {
    initial m = Map();
    m' = if !m.contains(k) { m.set(k, v) } else { m };
    until m' == m;
  };
  g = loop {
    initial m = Map();
    m' = m.insertIfAbsent(k, v);
    until m' == m;
  };
  h = loop {
    initial m = Map();
    m' = m.mergeNew(delta);
    until m' == m;
  };
  i = loop {
    initial m = Map();
    m*.insertIfAbsent(k, v);
    until m' == m;
  };
  (a, b, c, d, e, f, g, h, i)
}
"#;
    let (_interner, parsed, _resolved, typed) = check(src);
    let loops = collect_loops(&parsed);
    assert_eq!(loops.len(), 24, "expected 24 Fix loops");

    // First 15 loops are `Fix(Lattice)`.
    for (idx, &lid) in loops[..15].iter().enumerate() {
        let cls = typed
            .loop_classification(lid)
            .ok_or_else(|| format!("missing classification for lattice loop {idx}"))?;
        assert_eq!(
            cls.order,
            IterationOrder::Fix(FixDomainKind::Lattice),
            "lattice loop {idx} misclassified: {cls:?}"
        );
        assert_eq!(cls.domain, Some(FixDomainKind::Lattice));
        assert!(cls.reasons.is_empty());
        if idx == 10 {
            assert!(!cls.convergence_only_until);
        } else {
            assert!(
                cls.convergence_only_until,
                "loop {idx} should be convergence_only_until"
            );
        }
    }

    // Last 9 loops are `Fix(Definedness)`.
    for (idx, &lid) in loops[15..].iter().enumerate() {
        let cls = typed
            .loop_classification(lid)
            .ok_or_else(|| format!("missing classification for definedness loop {idx}"))?;
        assert_eq!(
            cls.order,
            IterationOrder::Fix(FixDomainKind::Definedness),
            "definedness loop {idx} misclassified: {cls:?}"
        );
        assert_eq!(cls.domain, Some(FixDomainKind::Definedness));
        assert!(cls.reasons.is_empty());
        assert!(cls.convergence_only_until);
    }

    // Nested `loop t` shadowing outer `t` stays `Fix`; unshadowed inner `loop` reading `t` forces `Gen`.
    let shadow_src = r#"
outer_shadow() {
  loop t {
    initial hi = 0;
    local inner = loop t { initial a = 0; a' = a + 1; until a' == a; };
    hi' = max(hi, 1);
    until hi' == hi;
  }
}
outer_capture() {
  loop t {
    initial hi = 0;
    local inner = loop { initial a = 0; a' = t; until a' == a; };
    hi' = max(hi, 1);
    until hi' == hi;
  }
}
"#;
    let (_, p_sh, _, t_sh) = check(shadow_src);
    let sh_loops = collect_loops(&p_sh);
    assert_eq!(sh_loops.len(), 4);
    assert_eq!(
        t_sh.loop_classification(sh_loops[1]).map(|c| c.order),
        Some(IterationOrder::Fix(FixDomainKind::Lattice)),
        "outer loop with shadowed inner `loop t` should stay Fix"
    );
    let cap_cls = t_sh
        .loop_classification(sh_loops[3])
        .ok_or("missing outer_capture classification")?;
    assert_eq!(cap_cls.order, IterationOrder::Gen);
    assert!(
        cap_cls
            .reasons
            .contains(&GenForceReason::StepClockDependence)
    );

    Ok(())
}

#[test]
fn fix_check_negative_controls_force_time_ordered_gen() -> TestRes {
    let has_nm: ReasonPred = |rs| {
        rs.iter()
            .any(|r| matches!(r, GenForceReason::NonMonotoneUpdate { .. }))
    };
    let has_ow: ReasonPred = |rs| {
        rs.iter()
            .any(|r| matches!(r, GenForceReason::PartialMapOverwriteOrDelete { .. }))
    };
    let has_until: ReasonPred = |rs| rs.contains(&GenForceReason::ActiveUntilStop);
    let has_inf_hist: ReasonPred =
        |rs| rs.contains(&GenForceReason::HistoryLookbackDepth { depth: i64::MAX });
    let has_clk: ReasonPred = |rs| rs.contains(&GenForceReason::StepClockDependence);

    let cases: &[(&str, ReasonPred)] = &[
        (
            "f(r: bool) { loop { initial x = false; while !x; while r; x' = x || r; } }",
            |rs| rs.contains(&GenForceReason::ActiveWhileStop),
        ),
        (
            "f(x: int) { loop { initial hi = 0; hi' = max(hi, x); until hi' > 10; } }",
            has_until,
        ),
        (
            "f(c: bool) { loop { initial a = false; initial b = false; a' = a || c; b' = b || c; until a' == a; } }",
            has_until,
        ),
        (
            "f(c: bool, y: bool) { loop { initial a = false; a' = a || c; until a == y; } }",
            has_until,
        ),
        (
            "f(c: bool, y: bool) { loop { initial a = false; initial b = false; a' = a || c; b' = b || c; until (a', b') == (a, y); } }",
            has_until,
        ),
        (
            "f(c: bool) { loop { initial a = false; a' = a || c; until (a', 1) == (a, 1); } }",
            has_until,
        ),
        (
            "f(x: int) { loop { initial hi = 0; hi' = max(hi, x); until hi' == 0; } }",
            has_until,
        ),
        ("f() { loop { until 1 == 1; } }", |rs| {
            rs.contains(&GenForceReason::EmptyLoopBody)
        }),
        (
            "f(r: bool, s1: bool, s2: bool) { loop { initial x = false; if s1 { break; }; if s2 { break; }; x' = x || r; } }",
            |rs| rs.contains(&GenForceReason::ActiveBreakStop),
        ),
        (
            "f() { loop t { initial hi = 0; hi' = max(hi, t); until hi' == hi; } }",
            has_clk,
        ),
        // Round-2 Finding 3: lambda capturing `t` in body or default param MUST force `Gen`.
        (
            "f() { loop t { initial hi = 0; local fn_t = () -> t; hi' = max(hi, fn_t()); until hi' == hi; } }",
            has_clk,
        ),
        (
            "f() { loop t { initial hi = 0; local fn_d = (x: int = t) -> x; hi' = max(hi, fn_d()); until hi' == hi; } }",
            has_clk,
        ),
        (
            "f() { w = loop t { initial hi = 0; local a = w::frames[t - 2].hi; hi' = max(hi, w::frames[t - 3].hi); until hi' == hi; }; w }",
            |rs| rs.contains(&GenForceReason::HistoryLookbackDepth { depth: 3 }),
        ),
        (
            "f() { w = loop t { initial hi = 0; hi' = max(hi, w::frames[0].hi); until hi' == hi; }; w }",
            has_inf_hist,
        ),
        (
            "f(k: int) { w = loop t { initial hi = 0; hi' = max(hi, w::frames[k - 1].hi); until hi' == hi; }; w }",
            has_inf_hist,
        ),
        (
            "f(k: int) { w = loop t { initial hi = 0; hi' = max(hi, w::frames[t - k].hi); until hi' == hi; }; w }",
            has_inf_hist,
        ),
        (
            "f() { w = loop { initial hi = 0; hi' = max(hi, w::frames.len); until hi' == hi; }; w }",
            has_inf_hist,
        ),
        (
            "f() { loop { initial x = 10; x' = x - 1; until x' == x; } }",
            has_nm,
        ),
        (
            "f() { loop { initial x = 0; x' = x + 1; until x' == x; } }",
            has_nm,
        ),
        (
            "f() { loop { initial b = false; b' = !b; until b' == b; } }",
            has_nm,
        ),
        (
            "f(a: bool, b: bool) { loop { initial x = false; x' = a || b; until x' == x; } }",
            has_nm,
        ),
        (
            "f(a: int, b: int) { loop { initial hi = 0; hi' = max(a, b); until hi' == hi; } }",
            has_nm,
        ),
        (
            "g(x: int) -> int = x;\nf() { loop { initial hi = 0; hi' = g(hi); until hi' == hi; } }",
            has_nm,
        ),
        (
            "f() { loop { initial hi = 0; hi' = max(hi, hi + 1); until hi' == hi; } }",
            has_nm,
        ),
        (
            "f() { loop { initial hi = 0; hi' = hi.max(hi + 1); until hi' == hi; } }",
            has_nm,
        ),
        (
            "f() { loop { initial lo = 10; lo' = min(lo, lo - 1); until lo' == lo; } }",
            has_nm,
        ),
        (
            "f() { loop { initial lo = 10; lo' = lo.min(lo - 1); until lo' == lo; } }",
            has_nm,
        ),
        // Round-2 Finding 4b: non-empty block RHS MUST NOT unwrap past `local` bindings.
        (
            "f() { loop { initial hi = 0; hi' = { local y = hi + 1; max(hi, y) }; until hi' == hi; } }",
            has_nm,
        ),
        // Round-2 Finding 4c: cross-var antitone, cross-var shift, and Mul/IntDiv/Mod scaling.
        (
            "f() { loop { initial a = false; initial b = false; a' = a || b; b' = b || !a; until a' == a && b' == b; } }",
            has_nm,
        ),
        (
            "f() { loop { initial a = 0; initial b = 0; a' = max(a, b + 1); b' = max(b, a + 1); until a' == a && b' == b; } }",
            has_nm,
        ),
        (
            "f() { loop { initial hi = 1; hi' = max(hi, hi * 2); until hi' == hi; } }",
            has_nm,
        ),
        (
            "f() { loop { initial hi = 10; hi' = min(hi, hi div 2); until hi' == hi; } }",
            has_nm,
        ),
        (
            "f() { loop { initial hi = 10; hi' = max(hi, hi mod 3); until hi' == hi; } }",
            has_nm,
        ),
        (
            "f(c: bool, a: bool, b: bool) { loop { initial x = false; x' = if c { x || a } else { x && b }; until x' == x; } }",
            has_nm,
        ),
        (
            "f(x: int) { loop { initial acc = []; acc' <- x; until acc' == acc; } }",
            has_nm,
        ),
        (
            "f(k: int) { loop { initial s = Set(); s' = s.remove(k); until s' == s; } }",
            has_nm,
        ),
        (
            "f(k: int) { loop { initial s = Set(); s*.remove(k); until s' == s; } }",
            has_nm,
        ),
        (
            "f(other: Set(int)) { loop { initial s = Set(); s' = other.union(s); until s' == s; } }",
            has_nm,
        ),
        (
            "f() { loop { initial s = Set(); s' = s.insert(!s); until s' == s; } }",
            has_nm,
        ),
        // Round-2 Finding 4a: non-monotone arg on Set `s*.insert(!s)` & unguarded Map `insert`/`*.insert`.
        (
            "f() { loop { initial s = Set(); s*.insert(!s); until s' == s; } }",
            has_nm,
        ),
        (
            "f() { loop { initial s = Set(); s' = s.clear(); until s' == s; } }",
            has_nm,
        ),
        (
            "f(k: int, v: int) { loop { initial m = Map(); m' = m.insert(k, v); until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int, v: int) { loop { initial m = Map(); m*.insert(k, v); until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int, v: int) { loop { initial m = Map(); m' = m.set(k, v); until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int) { loop { initial m = Map(); m' = m.delete(k); until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int) { loop { initial m = Map(); m' = m.remove(k); until m' == m; } }",
            has_ow,
        ),
        (
            "f(d: Map(int, int)) { loop { initial m = Map(); m' = m.patch(d); until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int) { loop { initial m = Map(); m*.remove(k); until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int, v: int) { loop { initial m = Map(); m' = if k in m { m.set(k, v) } else { m }; until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int) { loop { initial m = Map(); m' = if k in m { m } else { m.delete(k) }; until m' == m; } }",
            has_ow,
        ),
        (
            "f(flag: bool, k: int, v: int) { loop { initial m = Map(); m' = if !flag { m.set(k, v) } else { m }; until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int, k2: int, v: int) { loop { initial m = Map(); m' = if k in m { m } else { m.set(k2, v) }; until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int, v: int) { loop { initial m = Map(); m' = if (k + 1) in m { m } else { m.set(k + 1, v) }; until m' == m; } }",
            has_ow,
        ),
        (
            "f(k: int, v: int) { loop { initial m = Map(); m' = if k in m { local z = 1; m } else { m.set(k, v) }; until m' == m; } }",
            has_ow,
        ),
        ("f() { loop {} }", |rs| {
            rs.contains(&GenForceReason::EmptyLoopBody)
        }),
    ];

    for (idx, (src, pred)) in cases.iter().enumerate() {
        let (_interner, parsed, _resolved, typed) = check(src);
        let loops = collect_loops(&parsed);
        assert_eq!(loops.len(), 1, "case {idx} should have 1 loop");
        let cls = typed
            .loop_classification(loops[0])
            .ok_or_else(|| format!("missing classification for gen case {idx}"))?;
        assert_eq!(
            cls.order,
            IterationOrder::Gen,
            "case {idx} must be Gen:\n{src}\ngot: {cls:?}"
        );
        assert_eq!(cls.domain, None);
        assert!(
            pred(&cls.reasons),
            "case {idx} missing reason:\n{src}\ngot: {:?}",
            cls.reasons
        );
        assert_eq!(typed.fix_classifications().len(), 1);
    }

    // Verify `is_map_type` via populated `TypeEnv::expr_types` (post-`R4-01a/gen-check` path)
    // for both `m.remove(k)` and `m*.insert(k, v)`.
    let src_rm = "f(k: int, m0: Map(int, int)) { loop { initial m = m0; m' = m.remove(k); until m' == m; } }";
    let (mut interner, parsed, resolved, _typed) = check(src_rm);
    let lid = collect_loops(&parsed)[0];
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let map_ty = env.arena.map(env.arena.int_ty, env.arena.int_ty);
    for raw in 0..u32::MAX {
        let Some(expr) = parsed.arena.expr(ExprId(raw)) else {
            break;
        };
        if let Expr::MethodCall { receiver, .. } = expr {
            env.set_expr_type(*receiver, map_ty);
        }
    }
    let cls = classify_loop_iteration_order(&env, &parsed.arena, &resolved, &interner, lid);
    assert!(
        has_ow(&cls.reasons),
        "expected map overwrite reason: {cls:?}"
    );

    Ok(())
}
