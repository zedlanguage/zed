//! Comprehensive surface end-to-end, plan-inspection, algorithmic unit,
//! negative-control, and deep-nesting tests for generation `loop`, `initial`,
//! `with carryForward`, `while`/`until` guard timing, `U_k` break checkpoints,
//! static boundary coverage (1D + multi-dim UTVPI), Presburger `::len`,
//! retention windows, `::frames with bound(n)`, `for` stops, `IndexedDef`, and
//! `O(w log w)` piecewise disjointness (`R4-01a/gen-check`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_check::gen_check::boundary::{MultiDimBoundary, check_multi_dim_boundary_collisions};
use zed_check::gen_check::presburger::{ClosedFormLen, StepCountKind};
use zed_check::gen_check::retention::RetentionWindow;
use zed_check::{
    E_GEN_BOUNDARY_COLLISION, E_GEN_BREAK_INVALID, E_GEN_CARRY_FORWARD_KEYED, E_GEN_FORWARD_READ,
    E_GEN_GUARD_NOT_BOOL, E_GEN_INITIAL_SCOPE, E_GEN_INVALID_BOUND_FACET, E_GEN_MISSING_BOUNDARY,
    E_GEN_NON_DISJOINT_MUT, E_GEN_PIECEWISE_COLLISION, E_GEN_PRIMED_READ, E_GEN_SELF_LOOP_FIELD,
    E_GEN_UNBOUNDED_FRAMES, E_GEN_UNBOUNDED_LOOKBACK, E_GEN_UNPRIMED_LOOP_PUSH,
    E_GEN_UNUPDATED_RECURRENCE, GenLoopPlan, GuardPos, IndexedDefKey, TypedUnit, check_unit,
    standard_prelude_with_collections,
};
use zed_intern::{Interner, SymId};
use zed_resolve::resolve_unit;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, Expr, ExprId, IndexKey, InitTarget, Stmt, SyntaxMode,
};
use zed_syntax::{parse_module, parse_module_with_mode};
use zed_types::{TypeNode, extract_atoms, format_type, is_subtype};

struct Checked {
    typed: TypedUnit,
    interner: Interner,
    loop_exprs: Vec<ExprId>,
}

fn check_src_mode(src: &str, allow_parse_err: bool) -> Checked {
    check_src_syntax_mode(src, SyntaxMode::DotAssign, allow_parse_err)
}

fn check_src_syntax_mode(src: &str, mode: SyntaxMode, allow_parse_err: bool) -> Checked {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    if !allow_parse_err {
        assert!(
            parsed.errors.is_empty(),
            "parse errors for:\n{src}\nerrors: {:?}",
            parsed.errors
        );
    }
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let mut loop_exprs = Vec::new();
    for raw in 0..parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if matches!(
            parsed.arena.expr(eid),
            Some(Expr::Loop { .. } | Expr::For { .. })
        ) {
            loop_exprs.push(eid);
        }
    }
    Checked {
        typed,
        interner,
        loop_exprs,
    }
}

fn assert_ok(src: &str) -> Checked {
    let out = check_src_mode(src, false);
    assert!(
        !out.typed.has_errors(),
        "expected zero diagnostics for:\n{src}\ngot: {:#?}",
        out.typed.diags
    );
    out
}

fn assert_has_code(src: &str, code: &str) -> Checked {
    let out = check_src_mode(src, code == E_GEN_CARRY_FORWARD_KEYED);
    let found = out.typed.diags.as_slice().iter().any(|d| d.code == code);
    assert!(
        found,
        "expected diagnostic `{code}` for:\n{src}\ngot: {:#?}",
        out.typed.diags
    );
    out
}

fn first_loop_plan(c: &Checked) -> Option<&GenLoopPlan> {
    let lid = c.loop_exprs.first().copied()?;
    c.typed.gen_loop_plan(lid)
}

fn field_ty_of(c: &Checked, rec_ty: zed_types::TypeId, name: &str) -> zed_types::TypeId {
    let sym = c.interner.get(name);
    assert!(sym.is_some(), "symbol `{name}` must be interned");
    let Some(sym) = sym else {
        return c.typed.arena.never;
    };
    let found = match c.typed.arena.get(rec_ty) {
        Some(TypeNode::Record(rec)) => rec.fields.iter().find(|f| f.name == sym).map(|f| f.ty),
        _ => None,
    };
    assert!(found.is_some(), "field `{name}` must exist on record type");
    found.unwrap_or(c.typed.arena.never)
}

fn has_field(c: &Checked, rec_ty: zed_types::TypeId, name: &str) -> bool {
    let Some(sym) = c.interner.get(name) else {
        return false;
    };
    match c.typed.arena.get(rec_ty) {
        Some(TypeNode::Record(rec)) => rec.fields.iter().any(|f| f.name == sym),
        _ => false,
    }
}

#[test]
fn loop_initials_carry_forward_local_hiding_and_until_timing() {
    let c = assert_ok(
        r#"
run(p0: int, v0: int, bound: int) = {
  sim = loop t {
    initial .pos = p0;
    initial .vel: int = v0 with carryForward;
    initial .a, .b = (1, 2);
    tmp = pos + vel;
    secret' = tmp;
    .delta = t * 2;
    pos' = pos + vel;
    if t > 0 { vel' = vel + 1; };
    a' = b;
    b' = a;
    until pos' > bound;
  };
  (sim.pos, sim.vel, sim.delta, sim::len)
};
"#,
    );
    let Some(plan) = first_loop_plan(&c) else {
        assert!(first_loop_plan(&c).is_some());
        return;
    };
    assert!(plan.is_loop);
    assert_eq!(plan.guards.len(), 1);
    assert_eq!(plan.guards[0].pos, GuardPos::After);
    assert!(!plan.step_count.may_be_zero);
    assert!(!has_field(&c, plan.frame_ty, "tmp"));
    assert!(!has_field(&c, plan.frame_ty, "secret"));
    assert!(has_field(&c, plan.frame_ty, "pos"));
    assert!(has_field(&c, plan.frame_ty, "vel"));
    assert!(has_field(&c, plan.frame_ty, "delta"));

    let vel_sym = c.interner.get("vel").unwrap_or(SymId(0));
    assert!(
        plan.gen_vars
            .iter()
            .find(|g| g.name == vel_sym)
            .is_some_and(|g| g.carry_forward && g.uses_carry_forward_fallback)
    );
    let delta_sym = c.interner.get("delta").unwrap_or(SymId(0));
    assert!(
        plan.step_locals
            .iter()
            .find(|s| s.name == delta_sym)
            .is_some_and(|s| s.key_only)
    );
}

#[test]
fn loop_presburger_step_counts_and_key_only_parallel_split() {
    let c1 = assert_ok(
        "f() = { sim = loop t { initial .s = 0; while t < 10; k = t * 3; s' = s + k; }; (sim.s, sim::len, sim::frames) };",
    );
    let Some(p1) = first_loop_plan(&c1) else {
        assert!(first_loop_plan(&c1).is_some());
        return;
    };
    assert_eq!(p1.step_count.exact_const, Some(10));
    assert_eq!(
        p1.step_count.kind,
        StepCountKind::Presburger(ClosedFormLen::ExactConst(10))
    );
    assert!(p1.step_count.has_upper_bound && !p1.step_count.may_be_zero);
    let k_sym = c1.interner.get("k").unwrap_or(SymId(0));
    assert!(
        p1.step_locals
            .iter()
            .find(|s| s.name == k_sym)
            .is_some_and(|s| s.key_only && s.parallel_fam_eligible)
    );
    let s_sym = c1.interner.get("s").unwrap_or(SymId(0));
    assert!(
        p1.gen_vars
            .iter()
            .find(|g| g.name == s_sym)
            .is_some_and(|g| g.retention == RetentionWindow::InPlaceZero)
    );

    let c2 = assert_ok(
        "f(n: int) = { sim = loop t { initial .s = 0; while t < n; .k = t + 1; s' = s + k; }; (sim.s, sim.k, sim::frames) };",
    );
    let Some(p2) = first_loop_plan(&c2) else {
        assert!(first_loop_plan(&c2).is_some());
        return;
    };
    assert!(matches!(
        p2.step_count.kind,
        StepCountKind::Presburger(ClosedFormLen::MaxZero { delta: 0, .. })
    ));
    assert!(p2.step_count.may_be_zero && p2.step_count.has_upper_bound);
    let k_res_str = format_type(
        &c2.typed.arena,
        &c2.interner,
        field_ty_of(&c2, p2.result_ty, "k"),
    );
    assert!(k_res_str.contains("#outOfBounds"), "got `{k_res_str}`");

    let c3 = assert_ok("f(a: int, b: int) = loop { initial .k = a; while k < b; k' = k + 3; };");
    assert!(matches!(
        first_loop_plan(&c3).map(|p| &p.step_count.kind),
        Some(StepCountKind::Presburger(ClosedFormLen::AffineCeilDiv {
            step: 3,
            ..
        }))
    ));
    let c3c = assert_ok("f() = loop { initial .k = 1; while k < 10; k' = k + 3; };");
    assert_eq!(
        first_loop_plan(&c3c).and_then(|p| p.step_count.exact_const),
        Some(3)
    );

    let c4 = assert_ok("f() = loop { initial .k = 5; k' = k - 2; until k' <= 0; };");
    assert_eq!(
        first_loop_plan(&c4).and_then(|p| p.step_count.exact_const),
        Some(3)
    );

    let c5 = assert_ok("f() = loop t { initial .k = 0; while t < 20; while k < 9; k' = k + 3; };");
    assert_eq!(
        first_loop_plan(&c5).and_then(|p| p.step_count.exact_const),
        Some(3)
    );

    let c6 = assert_ok(
        "f(n: int) = { sim = loop t { initial .s = 0; while t * t < n; s' = s + t; }; recent = sim::frames with bound(4); (sim.s, recent) };",
    );
    let Some(p6) = first_loop_plan(&c6) else {
        assert!(first_loop_plan(&c6).is_some());
        return;
    };
    assert_eq!(p6.step_count.kind, StepCountKind::RuntimeTested);
    assert!(!p6.step_count.has_upper_bound);
    assert_eq!(p6.demanded_bound, Some(4));
    let s6 = c6.interner.get("s").unwrap_or(SymId(0));
    assert!(
        p6.gen_vars
            .iter()
            .find(|g| g.name == s6)
            .is_some_and(|g| g.retention == RetentionWindow::Fixed(4))
    );
}

#[test]
fn loop_break_checkpoints_independent_and_dependent_typing() {
    let c1 = assert_ok(
        r#"
scan_pairs(xs: [int], ys: [int], n: int) = {
  r = loop i {
    while i < n;
    initial .s = 0;
    .a = xs[i] else #outOfBounds -> 0;
    .b = ys[i] else #outOfBounds -> 0;
    if a < 0 { break; };
    if b < 0 { break; };
    .na = a * 2;
    s' = s + a + b;
  };
  (r.s, r.a, r.b, r.na)
};
"#,
    );
    let Some(p1) = first_loop_plan(&c1) else {
        assert!(first_loop_plan(&c1).is_some());
        return;
    };
    assert_eq!(p1.checkpoints.break_levels, vec![1, 1]);
    assert!(p1.checkpoints.acyclic && !p1.checkpoints.primed_in_decision_closure);
    assert_eq!(p1.checkpoints.checkpoints.len(), 1);
    assert!(
        !format_type(
            &c1.typed.arena,
            &c1.interner,
            field_ty_of(&c1, p1.frame_ty, "a")
        )
        .contains("#skippedByBreak")
    );
    assert!(
        format_type(
            &c1.typed.arena,
            &c1.interner,
            field_ty_of(&c1, p1.frame_ty, "na")
        )
        .contains("#skippedByBreak")
    );
    assert!(
        !format_type(
            &c1.typed.arena,
            &c1.interner,
            field_ty_of(&c1, p1.frame_ty, "s")
        )
        .contains("#skippedByBreak")
    );

    let c2 = assert_ok(
        r#"
chained(xs: [int], n: int) = loop i {
  while i < n;
  initial .s = 0;
  .a = xs[i] else #outOfBounds -> 0;
  .neg = a < 0;
  if neg { break; };
  .q = if neg { 0 } else { a - 5 };
  if q < 0 { break; };
  .after = q * 3;
  s' = s + after;
};
"#,
    );
    let Some(p2) = first_loop_plan(&c2) else {
        assert!(first_loop_plan(&c2).is_some());
        return;
    };
    assert_eq!(p2.checkpoints.break_levels, vec![1, 2]);
    assert_eq!(p2.checkpoints.checkpoints.len(), 2);
    assert!(
        !format_type(
            &c2.typed.arena,
            &c2.interner,
            field_ty_of(&c2, p2.frame_ty, "neg")
        )
        .contains("#skippedByBreak")
    );
    assert!(
        format_type(
            &c2.typed.arena,
            &c2.interner,
            field_ty_of(&c2, p2.frame_ty, "q")
        )
        .contains("#skippedByBreak")
    );

    let c3 = assert_ok(
        r#"
nested_break(n: int) = loop t {
  while t < n;
  initial .s = 0;
  v = if t == 2 { break; } else { 42 };
  if t == 1 { break; } else { if t == 3 { break; }; };
  s' = s + v;
};
"#,
    );
    let Some(p3) = first_loop_plan(&c3) else {
        assert!(first_loop_plan(&c3).is_some());
        return;
    };
    assert_eq!(p3.checkpoints.break_levels, vec![1, 1, 2]);
    let v_sym = c3.interner.get("v").unwrap_or(SymId(0));
    let vp = p3.step_locals.iter().find(|s| s.name == v_sym);
    assert!(vp.is_some_and(|v| {
        is_subtype(&c3.typed.arena, v.base_ty, c3.typed.arena.int_ty).unwrap_or(false)
    }));
}

#[test]
fn loop_atom_guard_bubbling_deep_lookbacks_for_stops_and_indexed_defs() {
    let c1 = assert_ok(
        "atom_guard(xs: [int]) = loop t { initial .s = 0; while (xs[t] > 0); s' = s + 1; };",
    );
    let Some(p1) = first_loop_plan(&c1) else {
        assert!(first_loop_plan(&c1).is_some());
        return;
    };
    let mut arena = c1.typed.arena.clone();
    assert_ne!(extract_atoms(&mut arena, p1.result_ty), arena.never);
    assert!(format_type(&c1.typed.arena, &c1.interner, p1.result_ty).contains("#outOfBounds"));

    let c2 = assert_ok(
        r#"
fib_loop(n: int) = {
  walk = loop t {
    initial .p = 1;
    initial walk::frames[-2].p = 0;
    while t < n;
    prev2 = walk::frames[t - 2].p;
    p' = p + prev2;
  };
  walk.p
};
"#,
    );
    let Some(p2) = first_loop_plan(&c2) else {
        assert!(first_loop_plan(&c2).is_some());
        return;
    };
    let p_sym = c2.interner.get("p").unwrap_or(SymId(0));
    assert!(
        p2.gen_vars
            .iter()
            .find(|g| g.name == p_sym)
            .is_some_and(|g| g.retention == RetentionWindow::Fixed(2))
    );

    assert_ok(
        r#"
tri_loop(n: int) = {
  walk = loop t {
    initial .p = 1;
    initial walk::frames[i in -3..<-1].p = 0;
    while t < n;
    prev3 = walk::frames[t - 3].p;
    p' = p + prev3;
  };
  walk.p
};
"#,
    );

    let c_for = assert_ok(
        r#"
relax_grid(grid: [int]) = for i in 0..<4 where i >= 0 {
  while i < 4;
  if i == 3 { break; };
  val = grid[i]*.relax();
  until i == 2;
  val
};
"#,
    );
    let Some(p_for) = first_loop_plan(&c_for) else {
        assert!(first_loop_plan(&c_for).is_some());
        return;
    };
    assert!(!p_for.is_loop && p_for.guards.len() == 2 && p_for.checkpoints.break_levels == vec![1]);

    let c_idx = assert_ok(
        r#"
cdf[i in 0..<8] = cdf[i - 1] + i with cdf[-1] = 0;
piece_even[i in 0..<4] = i * 2;
piece_even[i in 4..<8] = i * 2 + 1;
dp[i in 0..<4][j in 0..<4] = if i == j { dp[i - 1][j - 1] + 1 } else { dp[i - 1][j] + dp[i][j - 1] }
  with dp[-1][j in -1..<4] = 0, dp[i in 0..<4][-1] = 0;
local_test(n: int, warm: int) = {
  x[i in 0..<warm] = i;
  x[i in warm..<n] = i + 1;
  loc[k in 0..<4] = loc[k - 1] + k with loc[-1] = 0;
  (cdf, dp, loc)
};
"#,
    );
    assert!(c_idx.typed.gen_table().indexed_defs.len() >= 5);
}

#[test]
fn negative_controls_cover_all_sixteen_e_gen_error_codes() {
    let cases: &[(&str, &str)] = &[
        (
            "f() = { walk = loop t { initial .x = 0; while t < 5; x' = walk.x + 1; }; walk };",
            E_GEN_SELF_LOOP_FIELD,
        ),
        (
            "f() = loop { initial .x = 0; x' = x + 1; y = x' + 1; until x' > 10; };",
            E_GEN_PRIMED_READ,
        ),
        (
            "f() = loop t { initial .arr = [0]; while t < 3; arr[t] <- 1; arr' = arr; };",
            E_GEN_UNPRIMED_LOOP_PUSH,
        ),
        ("f() = { initial .x = 1; x };", E_GEN_INITIAL_SCOPE),
        (
            "f() = loop t { initial .unused = 0; initial .x = 0; while t < 3; x' = x + 1; };",
            E_GEN_INITIAL_SCOPE,
        ),
        (
            "f() = loop t { initial .x = t + 1; while t < 3; x' = x + 1; };",
            E_GEN_INITIAL_SCOPE,
        ),
        (
            "f() = { walk = loop t { initial .x = 0; initial walk::frames[-1].x = 0; while t < 3; x' = x + 1; }; walk };",
            E_GEN_BOUNDARY_COLLISION,
        ),
        (
            "f(c: int) = for i in 0..<3 { c*.bump() };",
            E_GEN_NON_DISJOINT_MUT,
        ),
        (
            "f(c: int) = { d[i in 0..<2] = c*.bump(); d };",
            E_GEN_NON_DISJOINT_MUT,
        ),
        (
            "f(n: int) = { walk = loop t { initial .p = 1; while t < n; prev2 = walk::frames[t - 2].p; p' = p + prev2; }; walk };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(n: int) = loop t { while t < n; .x' = t; };",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "bad_cdf[i in 0..<8] = bad_cdf[i - 1] + i;",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "bad_dp[i in 0..<4][j in 0..<4] = bad_dp[i - 1][j] + bad_dp[i][j - 1] with bad_dp[-1][j in 0..<4] = 0;",
            E_GEN_MISSING_BOUNDARY,
        ),
        (
            "f(n: int) = { walk = loop t { initial .p = 0; while t < n; fut = walk::frames[t + 1].p; p' = p + fut; }; walk };",
            E_GEN_FORWARD_READ,
        ),
        ("fwd[i in 0..<4] = fwd[i + 1] + 1;", E_GEN_FORWARD_READ),
        (
            "unb[i in 0..<4] = unb[i - ks[i]] + 1;",
            E_GEN_UNBOUNDED_LOOKBACK,
        ),
        (
            "f() = loop { initial .x = 0; while 42; x' = x + 1; };",
            E_GEN_GUARD_NOT_BOOL,
        ),
        (
            "f() = loop { initial .x = 0; x' = x + 1; until 123; };",
            E_GEN_GUARD_NOT_BOOL,
        ),
        ("f() = for i in 0..<3 where 9 { i };", E_GEN_GUARD_NOT_BOOL),
        ("f() = { break; };", E_GEN_BREAK_INVALID),
        ("f() = { while true; 1 };", E_GEN_BREAK_INVALID),
        (
            "f() = loop t { initial .x = 0; while t < 3; g = (a: int) -> { break; }; x' = x + 1; };",
            E_GEN_BREAK_INVALID,
        ),
        (
            "f(n: int) = { sim = loop t { initial .s = 0; while t * t < n; s' = s + t; }; sim::frames };",
            E_GEN_UNBOUNDED_FRAMES,
        ),
        (
            "f(n: int) = { sim = loop t { initial .s = 0; while t * t < n; s' = s + t; }; sim::frames with bound(-1) };",
            E_GEN_INVALID_BOUND_FACET,
        ),
        (
            "f(n: int) = { sim = loop t { initial .s = 0; while t * t < n; s' = s + t; }; sim::frames with bound(n) };",
            E_GEN_INVALID_BOUND_FACET,
        ),
        (
            "f(n: int) = { sim = loop t { initial .s = 0; while t * t < n; s' = s + t; }; sim::frames with bound(4, overflow: #drop) };",
            E_GEN_INVALID_BOUND_FACET,
        ),
        (
            "overlap[i in 0..<5] = i;\noverlap[i in 3..<8] = i * 2;",
            E_GEN_PIECEWISE_COLLISION,
        ),
    ];
    for &(src, code) in cases {
        let _ = assert_has_code(src, code);
    }

    // Legacy-mode `E_GEN_UNUPDATED_RECURRENCE` coverage (under DotAssign, non-keyed initials auto-carry-forward).
    let legacy_unupd = check_src_syntax_mode(
        "f(flag: bool) = loop t { initial x = 0; while t < 3; if flag { x' = x + 1; }; };",
        SyntaxMode::Legacy,
        false,
    );
    assert!(
        legacy_unupd
            .typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_UNUPDATED_RECURRENCE),
        "expected E_GEN_UNUPDATED_RECURRENCE in Legacy mode, got: {:#?}",
        legacy_unupd.typed.diags
    );

    // Keyed `with carryForward`: rejected both at syntax level and via direct AST checking (`E_GEN_CARRY_FORWARD_KEYED`).
    let mut interner = Interner::new();
    let parsed_bad = parse_module(
        FileId(0),
        "f() = { walk = loop t { initial .x = 0; initial walk::frames[-2].x = 0 with carryForward; while t < 3; x' = x + 1; }; walk };",
        &mut interner,
    );
    assert!(!parsed_bad.errors.is_empty());

    let mut ast = AstArena::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let x_sym = interner.intern("x");
    let xp_sym = interner.intern("x'");
    let zero_sym = interner.intern("0");
    let zero = ast.alloc_expr(Expr::Int(zero_sym), sp);
    let init_s = ast.alloc_stmt(
        Stmt::Initial {
            target: InitTarget::Indexed {
                name: x_sym,
                keys: vec![IndexKey::Expr {
                    expr: zero,
                    span: sp,
                }],
            },
            value: zero,
            carry_forward: true,
        },
        sp,
    );
    let upd_s = ast.alloc_stmt(
        Stmt::Bind {
            targets: vec![BindTarget::Name(xp_sym)],
            ty: None,
            value: zero,
            local: false,
        },
        sp,
    );
    let body = ast.alloc_expr(
        Expr::Block {
            stmts: vec![init_s, upd_s],
            tail: None,
        },
        sp,
    );
    let lp = ast.alloc_expr(
        Expr::Loop {
            step_var: None,
            body,
        },
        sp,
    );
    let top = ast.alloc_decl(Decl::Expr(lp), sp);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&ast, &[top], &interner, &prelude);
    let typed = check_unit(&ast, &[top], &resolved, &mut interner, None);
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_CARRY_FORWARD_KEYED),
        "expected E_GEN_CARRY_FORWARD_KEYED, got: {:#?}",
        typed.diags
    );
}

#[test]
fn surface_edges_top_loops_facets_must_assign_presburger_for_and_indexed() {
    // Top-level loop binding, UFCS `*.` method, zero-len frames, bound(0), unknown facets,
    // `until` old gen read, keyed primed push, match/if/return/for inside loop, `IndexedDef` plans.
    let c_top = assert_ok(
        r#"
int.bump(n: int) -> int = this + n;
top_sim = loop t {
  initial .x = 0;
  initial .f = 1.5;
  initial .flag = true;
  initial .walk_arr = [0];
  while t < 5;
  h = x + 1;
  loc_idx[i in 0..<2] = i;
  neg = x < 0;
  if !neg { _u = 1; print(x); } else { break; };
  m_res = match t { 99 where x > 0 -> { break; }, _ -> t };
  sub_for = for j in 0..<2 where j >= 0 { j };
  _old_x = x*.bump(1);
  f' = f + 1.0;
  flag' = !flag;
  walk_arr'[t + 1] <- m_res;
  walk_arr' <- sub_for[0] else #outOfBounds -> 0;
  until x > 100;
};
top_idx[i in 0..<4] = top_idx[i - 1] + top_idx[-1] with top_idx[-1] = 0;
top_pt[0] = 7;
n = 4;
top_nd[i in 0..<n][j in 0..<n] = i + j;
use_top(xs: [int], m: int -> int, c: int) = {
  zero_sim = loop t { initial .z = 0; while t < 0; z' = z + 1; };
  z_frames = zero_sim::frames;
  b0 = top_sim::frames with bound(0);
  other_w = top_sim with reducer((+));
  unk_l = xs::len;
  unk_f = xs::frames;
  unk_o = xs::shape;
  for i in [1] { c*.bump(1) };
  for_xs = for v in xs { v };
  for_m = for v in m { v };
  for_atom = for i in 0..<3 where (xs[i] > 0) { i };
  single_idx[i in 0..<1] = c*.bump(1);
  (top_sim.x, top_sim::len, top_sim::frames, z_frames, b0, other_w, unk_l, unk_f, unk_o, for_xs, for_m, for_atom, single_idx)
};
"#,
    );
    assert!(c_top.typed.gen_table().loops.len() >= 2);
    let any_idx_key = c_top.typed.gen_table().indexed_defs.keys().next().copied();
    assert!(any_idx_key.is_some_and(|k| c_top.typed.indexed_def_plan(k).is_some()));
    assert!(
        c_top
            .typed
            .indexed_def_plan(IndexedDefKey::Decl(zed_syntax::ast::DeclId(999)))
            .is_none()
    );

    // Must-assign across `if`/`else`, `if { break; } else { x' = ... }`, always-exit, `match`,
    // `local` primed bind/indexed, and `old = pos*.bump(1)` + `old[i in 0..<2] = grid[i]*.relax()`.
    assert_ok(
        r#"
must_paths(c: bool, n: int, grid: [int]) = {
  a = loop t {
    initial .x = 0;
    while t < 3;
    if c { x' = x + 1; } else { x' = x + 2; };
  };
  b = loop t {
    initial .x = 0;
    while t < 3;
    if c { break; } else { x' = x + 1; };
  };
  d = loop t {
    initial .x = 0;
    while t < 3;
    if c { break; } else { break; };
    if c { x' = x + 1; };
  };
  e = loop t {
    initial .x = 0;
    while t < 3;
    match n { 0 -> { x' = x + 1; }, _ -> { x' = x + 2; } };
  };
  g = loop t {
    initial .x = 0;
    initial .arr = grid;
    while t < 3;
    old = x*.bump(1);
    old_g[i in 0..<2] = arr[i]*.relax();
    p' = t;
  };
  (a, b, d, e, g)
};
"#,
    );

    // Presburger operators (`<=`, `>`, `>=`, flipped bounds, `3 + k`, `until` `>`/`<`/`==`/unprimed, `k * 2`).
    let pres_cases: &[(&str, Option<u64>)] = &[
        (
            "f() = loop t { initial .s = 0; while t <= 5; s' = s + 1; };",
            Some(6),
        ),
        (
            "f() = loop t { initial .s = 0; while 5 > t; s' = s + 1; };",
            Some(5),
        ),
        (
            "f() = loop t { initial .s = 0; while 5 >= t; s' = s + 1; };",
            Some(6),
        ),
        (
            "f() = loop { initial .k = 6; while k > 0; k' = k - 2; };",
            Some(3),
        ),
        (
            "f() = loop { initial .k = 6; while k >= 0; k' = k - 2; };",
            Some(4),
        ),
        (
            "f() = loop { initial .k = 6; while 0 < k; k' = k - 2; };",
            Some(3),
        ),
        (
            "f() = loop { initial .k = 6; while 0 <= k; k' = k - 2; };",
            Some(4),
        ),
        (
            "f() = loop { initial .k = 0; k' = 3 + k; until k' > 5; };",
            Some(2),
        ),
        (
            "f() = loop { initial .k = 3; k' = k - 1; until k' < 0; };",
            Some(4),
        ),
        (
            "f() = loop { initial .k = 0; k' = k + 2; until k' == 4; };",
            Some(2),
        ),
        (
            "f() = loop { initial .k = 0; k' = k + 2; until k >= 4; };",
            Some(3),
        ),
        (
            "f() = loop { initial .k = 1; while k < 10; k' = k * 2; };",
            None,
        ),
        (
            "f(n: int) = loop t { initial .k = 0; while t < n; while t < 5; k' = k + 1; };",
            None,
        ),
    ];
    for &(src, expected_const) in pres_cases {
        let c = assert_ok(src);
        assert_eq!(
            first_loop_plan(&c).and_then(|p| p.step_count.exact_const),
            expected_const,
            "src={src}"
        );
    }

    // Lookback edge cases (`frames[-1]`, bare `frames[t - 2]`, `while p < 5`, forward/uncovered lookbacks,
    // `initial x: int = "bad"`, uninterned-base unupdated recurrence, 1D boundary collision, `until` outside loop,
    // sibling functions defining identically-named `loc` without false piecewise collision).
    assert_ok(
        r#"
lb_edges(n: int) = {
  walk = loop t {
    initial .p = 0 with carryForward;
    initial walk::frames[-2].p = 0;
    while p < 5;
    a = walk::frames[-1].p;
    d = walk::frames[t - 2];
    if t > 0 { p' = p + a + d.p; };
  };
  walk
};
sib_a() = { loc[k in 0..<4] = k; loc };
sib_b() = { loc[k in 0..<4] = k; loc };
"#,
    );
    for (src, code) in [
        (
            "f() = { w = loop t { initial .p = 0; while t < 3; b = w::frames[t].p; p' = p + b; }; w };",
            "E_GEN_SELF_CYCLE",
        ),
        (
            "f() = { w = loop t { initial .p = 0; while t < 3; c = w::frames[0].p; p' = p + c; }; w };",
            E_GEN_FORWARD_READ,
        ),
        ("f() = { until false; 1 };", E_GEN_BREAK_INVALID),
        (
            "f(flag: bool) = loop t { while t < 3; if flag { uninit_z' = 1; }; };",
            E_GEN_UNUPDATED_RECURRENCE,
        ),
        (
            "dup_b[i in 0..<4] = dup_b[i - 1] with dup_b[-1] = 0, dup_b[-1] = 1;",
            E_GEN_BOUNDARY_COLLISION,
        ),
        (
            "f() = loop { initial .x: int = \"bad\"; x' = 1; until x' > 0; };",
            "E_TYPE_MISMATCH",
        ),
        (
            "f() = { sim = loop t { initial .s = 0; while t * t < 9; s' = s + 1; }; sim::frames with bound() };",
            E_GEN_INVALID_BOUND_FACET,
        ),
    ] {
        let _ = assert_has_code(src, code);
    }
}

#[test]
fn deeply_nested_loops_stay_strictly_iterative_without_stack_overflow() {
    let depth = 64;
    let mut src = String::from("deep_loops() = {\n");
    for d in 0..depth {
        let _ = writeln!(
            src,
            "  l{d} = loop t{d} {{ initial .x{d} = 0; while t{d} < 2; x{d}' = x{d} + 1;"
        );
    }
    src.push_str(&"  };\n".repeat(depth));
    src.push_str("  l0\n};\n");
    assert_eq!(assert_ok(&src).loop_exprs.len(), depth);
}

#[test]
fn t4_multidim_box_3d_widening_and_break_coverage_edges() {
    let sp = |lo: u32| Span::new(FileId(0), BytePos(lo), BytePos(lo + 1));
    let bnd = |b: Vec<(i64, i64)>, lo: u32| MultiDimBoundary {
        box_bounds: b,
        span: sp(lo),
    };
    let mut boxes3d = vec![bnd(vec![], 0), bnd(vec![(0, 0)], 1)];
    for i in 0..10i64 {
        let u = i as u32;
        boxes3d.push(bnd(vec![(-5, 25), (i * 2, i * 2 + 1), (0, 2)], 10 + u));
        boxes3d.push(bnd(vec![(i * 2, i * 2), (-5, 25), (1, 3)], 30 + u));
        boxes3d.push(bnd(vec![(i * 2, i * 2), (i * 2, i * 2), (2, 2)], 50 + u));
    }
    assert!(!check_multi_dim_boundary_collisions(&boxes3d).is_empty());

    let boxes_bip: Vec<_> = (0..9i64)
        .map(|i| {
            let b = if i == 0 {
                vec![(0, 20), (4, 6)]
            } else {
                vec![(i * 2, i * 2), (i, i)]
            };
            bnd(b, i as u32)
        })
        .collect();
    assert!(!check_multi_dim_boundary_collisions(&boxes_bip).is_empty());

    let mut stag: Vec<_> = (0..10i64)
        .map(|i| bnd(vec![(i, i + 2), (i, i)], i as u32))
        .collect();
    stag.extend([
        bnd(vec![(0, 5), (20, 20)], 20),
        bnd(vec![(0, 5), (20, 20)], 21),
        bnd(vec![(0, 9), (20, 20)], 22),
        bnd(vec![(0, 9), (20, 20)], 23),
    ]);
    assert!(!check_multi_dim_boundary_collisions(&stag).is_empty());

    let boxes260: Vec<_> = (0..260i64)
        .map(|i| bnd(vec![(-1, -1), (i, i + 1)], i as u32))
        .collect();
    assert_eq!(check_multi_dim_boundary_collisions(&boxes260).len(), 259);

    for (src, exp) in [
        (
            "f() = loop t { initial .x = 0; if !(t <= 3) { break; }; x' = x + 1; };",
            5,
        ),
        (
            "f() = loop { initial .k = 5; if !(k > 2) { break; }; k' = k - 1; };",
            4,
        ),
        (
            "f() = loop { initial .k = 5; if !(k >= 2) { break; }; k' = k - 1; };",
            5,
        ),
        (
            "f() = loop t { initial .x = 0; if !(t != 3) { break; }; x' = x + 1; };",
            4,
        ),
        (
            "f() = loop t { initial .x = 0; @note d = 1; x' = x + d; if t >= 2 { break; } else { print(x); } };",
            3,
        ),
    ] {
        assert_eq!(
            first_loop_plan(&assert_ok(src)).and_then(|p| p.step_count.exact_const),
            Some(exp)
        );
    }

    let _ = assert_has_code(
        "f(n: int, a: int) = { s[i in 0..<n] = s[i - 1] with s[-2] = 0, s[-1] = 1, s[k in 5..<2] = 2, s[k in a..=(a + 2)] = 3, s[k in (a + 1)..=(a + 3)] = 4, s[k in 5..<2] = 5; s };",
        E_GEN_BOUNDARY_COLLISION,
    );
    assert_ok(
        r#"
struct Pt { x: int }
nested_init_and_wide(bs: Bytes, rt: rat, v16: f16, vb: bf16, v32: f32, a: int, b: int) = {
  outer = loop t {
    initial .seed = {
      inner = loop u { initial .k: int = 0; initial inner::frames[-2].k = 0; while u < 2; k' = k + inner::frames[u - 2].k + 1; };
      inner.k
    };
    while t < 3;
    seed' = seed + 1;
  };
  wide = loop t {
    initial .u = (); initial .a0 = #tag(1); initial .s = Set(); initial .xs = []; initial .rng = 0..<1;
    while t < 4;
    u' = if u is () { rt } else if u is rat { bs } else { Pt(x: 1) };
    a0' = if a0 is #tag(int) { #other("x") } else { #plain };
    s' = s.union({ t }); xs' = if t == 0 { [1] } else { xs }; rng' = 0..<(t + 2);
  };
  wide2 = loop t {
    initial .x = v16; initial .c1 = 0; initial .c2 = 0; initial .c3 = 0; initial .c4 = 0;
    initial .xs2 = [1]; initial .s2 = { 1 }; initial .a2 = #tag(1);
    initial .m = { 0 -> 0 } with carryForward; initial .m2 = { 0 -> 0 } with carryForward;
    initial .d = [] with carryForward; initial .k = { 0 -> 0 } with carryForward;
    while t < 4;
    x' = if x is f16 { vb } else { v32 };
    c1' = if c1 is int { 1.5 } else { Pt(x: 1) }; c2' = if c2 is int { [1] } else { {1} };
    c3' = if c3 is int { { 1 -> 2 } } else { 0..<2 }; c4' = if c4 is int { true } else { (1, 2) };
    xs2' = ["s"]; s2' = Set(); a2' = if a2 is #tag(int) { 0 } else { true };
    @note m'[i in 0..<2] = i; m2'[i in 0..<2] = i; @note d' <- 1; @note k'[0] <- 1;
  };
  empty_idx[i in 5..<2] = i;
  non_aff[i in 0..<4] = non_aff[i - 1] with non_aff[-1] = 0, non_aff[a * 2] = 1, non_aff[-a] = 2, non_aff[a + b] = 3, non_aff[10 - a] = 4, non_aff[k in 5..] = 5, non_aff[k in 0..<(a * 2)] = 6;
  (outer, wide, wide2, empty_idx, non_aff)
};
"#,
    );
}
