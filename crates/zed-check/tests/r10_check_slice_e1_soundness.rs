//! Soundness, regression, and branch-coverage integration tests for
//! `crates/zed-check` Slice E1 (`block_check/`, `effects/`, and `gen/`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::block_check::finalize_staged_if_uniform;
use zed_check::effects::{
    E_CRYPTOSAFE_SECRET_ALLOC, E_CRYPTOSAFE_SECRET_DIV, E_CRYPTOSAFE_SECRET_FLOAT,
    E_CRYPTOSAFE_SECRET_FOREIGN, E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP,
    E_CRYPTOSAFE_SECRET_PORT, E_CRYPTOSAFE_UNBOUNDED_INT,
};
use zed_check::env::TypeEnv;
use zed_check::{
    BlockForm, CheckConfig, CheckInputs, CheckMode, E_BRANCH_SHAPE_MISMATCH,
    E_GEN_BOUNDARY_COLLISION, E_GEN_MISSING_BOUNDARY, E_GEN_UNBOUNDED_LOOKBACK, FnContext,
    check_expr_iter, check_unit_with_config, standard_prelude_with_collections,
};
use zed_diag::{E_BLOCK_BARE_WITH_EXPOSED, E_BRANCH_EXPOSED_MISMATCH, E_DOT_EXPOSED_UNBOUND_BLOCK};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn check_dot_opt(
    src: &str,
    pass_source: bool,
) -> (zed_syntax::ParseOutput, zed_check::TypedUnit, Interner) {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        pass_source.then_some(src),
        CheckConfig::UNIFORM_BLOCKS,
    );
    (parsed, typed, interner)
}

fn check_dot(src: &str) -> (zed_syntax::ParseOutput, zed_check::TypedUnit, Interner) {
    check_dot_opt(src, true)
}

fn codes(typed: &zed_check::TypedUnit) -> Vec<&'static str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

fn has(typed: &zed_check::TypedUnit, code: &str) -> bool {
    typed.diags.as_slice().iter().any(|d| d.code == code)
}

#[test]
fn block_check_dot_assign_diagnostics_and_repairs() -> TestRes {
    // 1. Bare return expression mixed with multiple dot-exposed bindings + tuple destructure
    let bare_src =
        "mix(x: int) -> int {\n  (.a, .b) = (x + 1, x + 2);\n  .c = x + 3;\n  a + b + c\n}\n";
    let (_, typed, _) = check_dot(bare_src);
    assert!(
        has(&typed, E_BLOCK_BARE_WITH_EXPOSED),
        "{:?}",
        codes(&typed)
    );
    let diag = typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code == E_BLOCK_BARE_WITH_EXPOSED)
        .ok_or("missing E_BLOCK_BARE_WITH_EXPOSED")?;
    let patched = diag.repairs[0].apply(bare_src, FileId(0))?;
    let (_, rechecked, _) = check_dot(&patched);
    assert!(!rechecked.has_errors(), "{:?}", rechecked.diags);

    // 1b. Bare+exposed with `._x` (underscore-prefixed dot binding) and ack-push (no `=`)
    let wild_ack_src =
        "mix_wa(x: int) -> int {\n  (._x, .a) = (x, x + 1);\n  m.stdout <- x -> .ack;\n  a\n}\n";
    let (_, typed_wa, _) = check_dot(wild_ack_src);
    assert!(
        has(&typed_wa, E_BLOCK_BARE_WITH_EXPOSED),
        "{:?}",
        codes(&typed_wa)
    );

    // 2. Branch exposed mismatches: extra+missing, extra-only (clean repair + annotated decls/ack-push), missing-only
    let br_src = r#"
br_cases(c: bool, x: int) {
  r1 = if c { .a = x; .b = x + 1; } else { .a = x + 2; .c = x + 3; };
  r2 = if c { .a = x; } else { .a = x; .extra = x + 1; };
  r3 = if c { .a = x; } else { .a = x; @note .ex2 = x + 1; @note .arr[i in 0..<2] = i; @note m.stdout <- 1 -> .ack; };
  r4 = if c { .a = x; .b = x; } else { .a = x; };
  _ = r1.a + r2.a + r3.a + r4.a;
}
"#;
    let (_, typed_br, _) = check_dot(br_src);
    assert!(
        has(&typed_br, E_BRANCH_EXPOSED_MISMATCH),
        "{:?}",
        codes(&typed_br)
    );

    // 3. One-armed `if` exposing dot-bindings -> E_BRANCH_EXPOSED_MISMATCH
    let (_, typed_one, _) = check_dot("one_arm(c: bool, x: int) { if c { .a = x; }; }");
    assert!(
        has(&typed_one, E_BRANCH_EXPOSED_MISMATCH),
        "{:?}",
        codes(&typed_one)
    );

    // 4. Branch shape mismatch (Form 2 vs BareExpr, Form 0 vs BareExpr)
    let shape_src = "log_v(v: int) { m.stdout <- v; }\nshape_mis(c: bool, x: int) {\n  _ = if c { .a = x; } else { x + 1 };\n  _ = if c { log_v(x); } else { x };\n}\n";
    let (_, typed_sh, _) = check_dot(shape_src);
    assert!(
        has(&typed_sh, E_BRANCH_SHAPE_MISMATCH),
        "{:?}",
        codes(&typed_sh)
    );

    // 5. Statement-position unbound Form 2 constructs (including nested Form 2 tail after stmt)
    let unbound_src = r#"
unbound_all(c: bool, n: int) {
  { .a = 1; };
  { t = 1; if c { .u = t; } else { .u = 2; } };
  if c { .b = 1; } else { .b = 2; };
  match n { 0 -> { .c = 1; }, _ -> { .c = 2; }, };
  for i in 0..<3 { .d = i; };
  loop { .e = 1; break; };
}
"#;
    let (_, typed_ub, _) = check_dot(unbound_src);
    assert!(
        has(&typed_ub, E_DOT_EXPOSED_UNBOUND_BLOCK),
        "{:?}",
        codes(&typed_ub)
    );

    // 6. No-source mode (`source: None`) skips source-dependent repair construction cleanly
    let (_, no_src_bare, _) = check_dot_opt(bare_src, false);
    assert!(has(&no_src_bare, E_BLOCK_BARE_WITH_EXPOSED));
    let (_, no_src_br, _) = check_dot_opt(br_src, false);
    assert!(has(&no_src_br, E_BRANCH_EXPOSED_MISMATCH));
    let (_, no_src_ub, _) = check_dot_opt(unbound_src, false);
    assert!(has(&no_src_ub, E_DOT_EXPOSED_UNBOUND_BLOCK));
    Ok(())
}

#[test]
fn block_check_diverging_exposed_and_loop_form2_and_step_deps() -> TestRes {
    // 1. Diverging Form 2 block + diverging `if` wrapped in outer block
    let div_src = r#"
div_exposed(c: bool, x: int) -> int {
  r = { .a = x + 1; return x; };
  _ = { if c { return x; } else { return x + 1; } };
  r.a
}
"#;
    let (parsed_div, typed_div, _) = check_dot(div_src);
    assert!(
        has(&typed_div, E_DOT_EXPOSED_UNBOUND_BLOCK),
        "{:?}",
        codes(&typed_div)
    );
    let any_exposed = (0..parsed_div.arena.expr_count()).any(|i| {
        matches!(
            typed_div.block_form(ExprId(i as u32)),
            Some(BlockForm::ExposedRecord(_))
        )
    });
    assert!(
        !any_exposed,
        "diverging block must not record ExposedRecord"
    );

    // 1b. Staged `finalize_staged_if_uniform` wrapper divergence propagation & pruned/non-if edges
    {
        let mut interner = Interner::new();
        let src =
            "f(c: bool, x: int) -> int { _ = { if c { return x; } else { return x + 1; } }; 0 }";
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let mut env = TypeEnv::new(&resolved, &mut interner);
        let mut found_if = None;
        let mut wrapper_blk = None;
        for i in 0..parsed.arena.expr_count() {
            let eid = ExprId(i as u32);
            if let Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) = parsed.arena.expr(eid)
            {
                found_if = Some((eid, *then_branch, *else_branch));
            } else if matches!(parsed.arena.expr(eid), Some(Expr::Block { .. }))
                && wrapper_blk.is_none()
            {
                wrapper_blk = Some(eid);
            }
        }
        let (if_id, tb, eb) = found_if.ok_or("missing Expr::If")?;
        let wrap = wrapper_blk.ok_or("missing wrapper block")?;
        let inputs = CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(src),
        };
        let _ = check_expr_iter(
            &mut env,
            &inputs,
            tb,
            CheckMode::Synth,
            FnContext::default(),
        );
        if let Some(e) = eb {
            let _ = check_expr_iter(&mut env, &inputs, e, CheckMode::Synth, FnContext::default());
        }
        finalize_staged_if_uniform(&mut env, &inputs, if_id, tb, eb, &[wrap], None);
        // Also exercise `pruned = Some(true)` with `else_branch = None` and non-If expr fallback
        finalize_staged_if_uniform(&mut env, &inputs, wrap, tb, None, &[], Some(true));
    }

    // 2. Diverging one-armed if + @annot on else branch
    let div_if_src = "div_if(c: bool, x: int) -> int {\n  if c { return 0; };\n  y = if c { 1 } else @pure { 2 };\n  x + y\n}\n";
    let (_, typed_di, _) = check_dot(div_if_src);
    assert!(
        !has(&typed_di, E_BRANCH_SHAPE_MISMATCH),
        "{:?}",
        codes(&typed_di)
    );

    // 3. Form 3 loops with bare return expressions exercising bare_reads_step & defer_bare_nested_scope
    let loop_bare_src = r#"
take_s(s: int) -> int = s;
bare_step_matrix(n: int, arr: [int]) -> int {
  _ = loop t { initial s = 0; while t < n; s' = s + 1; { a: 1, s: } };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; take_s(s:) };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; { arr*.push(1); 0 } };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; { return 0; 1 } };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; (1 without tag(s:)) };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; for i in 0..<4 where i < 2 { i } };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; for i in 0..<2 { i } };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; (a: int = 1) -> a + 1 };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; { helper(a: int = 1) -> int = a; type LocalInt = int; helper() } };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; { @note m.stdout <- 1; 0 } };
  _ = loop t { initial s = 0; while t < n; s' = s + 1; { @note s' = s + 2; 0 } };
  r = loop { .out = n; break; };
  r.out
}
"#;
    let (_, typed_lp, _) = check_dot(loop_bare_src);
    assert!(
        !has(&typed_lp, E_DOT_EXPOSED_UNBOUND_BLOCK),
        "{:?}",
        codes(&typed_lp)
    );

    // 4. Unused-val with Expr::Remap
    let remap_src = "use_remap(mp: Map(int, int)) -> Map(int, int) {\n  inc = 1;\n  mp as k -> v into k -> (v + inc)\n}\n";
    let (_, typed_rm, _) = check_dot(remap_src);
    assert!(!typed_rm.has_errors(), "{:?}", typed_rm.diags);
    Ok(())
}

#[test]
fn effects_cryptosafe_sec73_and_stacked_secret_and_width() -> TestRes {
    // 1. Foreign call inside @cryptosafe
    let foreign_src = "@foreign(\"libc\", \"ext_op\")\next_op: (i64) -> i64;\n@cryptosafe\ncs_calls_foreign(k: i64 with taint(#secret)) -> i64 { ext_op(k) }\n";
    let (_, typed_f, _) = check_dot(foreign_src);
    assert!(
        has(&typed_f, E_CRYPTOSAFE_SECRET_FOREIGN),
        "{:?}",
        codes(&typed_f)
    );

    // 2. Full Sec 7.3 matrix: port, alloc-key method, Set/Map display, div/mod, /, ^, float conv, for-iter/guard, index
    let sec73_src = r#"
@cryptosafe
cs_leaks(k: int with taint(#secret), b: int, xs: [int], mp: Map(int, int)) -> f64 {
  m.stdout <- k;
  _ = m.stdout.send(k);
  _ = mp.get(k);
  _ = { k };
  _ = { k -> 1 };
  _ = k div -2;
  _ = k div b;
  _ = k / 2;
  _ = 2 ^ k;
  _ = for i in 0..<k { i };
  _ = for i in 0..<4 where i == k { i };
  _ = xs[k] else #outOfBounds -> 0;
  f64(k)
}
"#;
    let (_, typed_s, _) = check_dot(sec73_src);
    let c = codes(&typed_s);
    for req in [
        E_CRYPTOSAFE_SECRET_PORT,
        E_CRYPTOSAFE_SECRET_ALLOC,
        E_CRYPTOSAFE_SECRET_DIV,
        E_CRYPTOSAFE_SECRET_FLOAT,
        E_CRYPTOSAFE_SECRET_LOOP,
        E_CRYPTOSAFE_SECRET_INDEX,
    ] {
        assert!(c.contains(&req), "expected {req}, got {c:?}");
    }

    // 3. Cryptosafe width: dead branch skipped
    let width_src =
        "@cryptosafe\ncs_width(x: u64) -> u64 { if false { _ = 1 << 200; x } else { x + 1 } }\n";
    let (_, typed_w, _) = check_dot(width_src);
    assert!(
        !has(&typed_w, E_CRYPTOSAFE_UNBOUNDED_INT),
        "{:?}",
        codes(&typed_w)
    );
    Ok(())
}

#[test]
fn effects_idempotent_wire_and_demand_cone_own() -> TestRes {
    // 1. @idempotent rejects impure call inside pure call args
    let idem_src = "impure_step(x: int) -> int { m.stdout <- x; x + 1 }\npure_wrap(v: int) -> int = v + 1;\n@idempotent\nbad_idem_arg(x: int) -> int { pure_wrap(impure_step(x)) }\n";
    let (_, typed_id, _) = check_dot(idem_src);
    assert!(typed_id.has_errors(), "{:?}", codes(&typed_id));

    // 2. Demand cone own-effect paths: #distinctKeys, builtin port `put(k: "a", v: 1)` hitting param0_by_method,
    //    const-key index, HOF, lambda
    let dc_src = r#"
ov(x: int) -> int = x + 1;
ov(x: Utf8String) -> Utf8String = x;
write_port(p: int, k: int, v: int) { p[k] <- v; }
(x: Utf8String).put(k: Utf8String, v: int) -> int = v;

dc_cases(raw: int, xs: [int]) -> int | #ioError {
  p = raw with commutes(#distinctKeys);
  q = m.stdout with commutes(#distinctKeys);
  _ = for i in 0..<4 { p[i] <- ov(i); q.put(k: "a", v: 1); };
  _ = for i in 0..<4 { raw["k"] <- i; };
  _ = for i in 0..<4 { _ = xs.map((v: int) -> { write_port(p, i, v); v }); };
  f = (z: int) -> { m.stdout <- z; z };
  _ = for i in 0..<4 { _ = f(i); };
  0
}
"#;
    let (_, typed_dc, _) = check_dot(dc_src);
    assert!(!typed_dc.diags.as_slice().is_empty());
    Ok(())
}

#[test]
fn gen_indexed_bounds_exact_cover_and_collisions_and_lookback() -> TestRes {
    // 1. Concrete missing boundary (1D)
    let (_, t1, _) = check_dot("bad_cdf[i in 0..<8] = bad_cdf[i - 1] + i;");
    assert!(has(&t1, E_GEN_MISSING_BOUNDARY), "{:?}", codes(&t1));

    // 2. Symbolic & dynamic-upper missing boundary + statically empty range
    let (_, t2, _) = check_dot(
        r#"
hi_fn(n: int) -> int = n + 1;
f(n: int) -> int {
  a[i in 2..<hi_fn(n)] = a[i - 2] + 1 with a[0] = 0;
  b[j in 5..<2] = b[j - 1] + 1;
  _ = b;
  a[2]
}
"#,
    );
    assert!(has(&t2, E_GEN_MISSING_BOUNDARY), "{:?}", codes(&t2));

    // 3. Unindexed self-reference -> E_GEN_UNBOUNDED_LOOKBACK
    let (_, t3, _) = check_dot("unb[i in 0..<4] = { _ = unb; i };");
    assert!(has(&t3, E_GEN_UNBOUNDED_LOOKBACK), "{:?}", codes(&t3));

    // 4. Duplicate boundary collision -> E_GEN_BOUNDARY_COLLISION
    let (_, t4, _) = check_dot("dup[i in 1..<5] = dup[i - 1] + 1 with dup[0] = 1, dup[0] = 2;");
    assert!(has(&t4, E_GEN_BOUNDARY_COLLISION), "{:?}", codes(&t4));

    // 5. Multi-dimensional indexed def (2D) with missing boundary
    let (_, t5, _) = check_dot(
        "bad_dp[i in 0..<4][j in 0..<4] = bad_dp[i - 1][j] + bad_dp[i][j - 1] with bad_dp[-1][j in 0..<4] = 0;",
    );
    assert!(has(&t5, E_GEN_MISSING_BOUNDARY), "{:?}", codes(&t5));

    // 6. Non-exact-cover piecewise piece (collection of bounded ints) must NOT discharge later boundary
    let (_, t6, _) =
        check_dot("f(xs: [int[0..=1]]) { a[i in xs] = 1; a[i in 2..<5] = a[i - 1] + 1; _ = a; }");
    assert!(has(&t6, E_GEN_MISSING_BOUNDARY), "{:?}", codes(&t6));
    Ok(())
}
