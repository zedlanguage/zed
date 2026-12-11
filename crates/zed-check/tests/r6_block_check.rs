//! End-to-end integration tests for the uniform four-form block checker
//! (`design/03-02 §2.1`, `design/03-04 §4.4`, `design/03-06 §6.1`,
//! `design/04-03 §1.3`), rich multi-line diagnostics, verified closed repairs,
//! and offline `zedc explain` catalog entries.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    BlockForm, CheckConfig, E_BRANCH_BINDING_MISMATCH, E_BRANCH_SHAPE_MISMATCH,
    E_DEAD_EFFECTLESS_BLOCK, E_EMPTY_BLOCK_VALUE, E_MULTIPLE_BARE_EXPRESSIONS,
    E_UNMASKED_BLOCK_BINDING, check_module_source_with_config,
};
use zed_diag::{lookup_rule, render_ansi_batch, render_json_batch, render_plain_batch};
use zed_intern::Interner;
use zed_span::{FileId, SourceMap};

type TestRes = Result<(), Box<dyn Error>>;

fn check_uniform(src: &str) -> (zed_syntax::ParseOutput, zed_check::TypedUnit, Interner) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    (parsed, typed, interner)
}

fn diag_codes(typed: &zed_check::TypedUnit) -> Vec<&'static str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

fn apply_repair_and_recheck(
    src: &str,
    code: &str,
    repair_idx: usize,
) -> Result<String, Box<dyn Error>> {
    let (_, typed, _) = check_uniform(src);
    let diag = typed
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == code)
        .ok_or_else(|| format!("expected diagnostic {code}, got {:?}", diag_codes(&typed)))?;
    let opt = diag
        .repairs
        .get(repair_idx)
        .ok_or_else(|| format!("missing repair #{repair_idx} on {code}"))?;
    let patched = opt.apply(src, FileId(0))?;
    let (_, rechecked, _) = check_uniform(&patched);
    assert!(
        !rechecked.has_errors(),
        "repair #{repair_idx} for {code} produced errors on:\n{patched}\ndiags: {:?}",
        rechecked.diags
    );
    Ok(patched)
}

#[test]
fn valid_forms_0_1_2_3_and_nested_if_collapsing_and_main_exit_zero() -> TestRes {
    let src = r#"
log_msg(s: Utf8String) { m.stdout <- s; }

notify(c: bool) {
  if c { log_msg("yes"); };
}

form1(c: bool) -> int {
  if c { 5 } else { 10 }
}

form2_single() { a = 1 }

form2_coexist(c: bool) {
  local x = if c {
    local step = 1;
    a = step;
    b = step + 1;
  } else {
    a = 2;
    b = 10;
  };
  x.a + x.b
}

nested_collapse(c1: bool, c2: bool) -> Utf8String {
  local x = if c1 {
    if c2 {
      a = 1;
      b = "one";
    } else {
      a = 2;
      b = "two";
    }
  } else {
    local tmp = 3;
    a = tmp;
    b = "three";
  };
  if x.a == 1 { x.b } else { "other" }
}

form3_masked(c: bool) -> int {
  if c { local tmp = 2; tmp + 3 } else { local tmp = 4; tmp + 6 }
}

form2_match(n: int) -> int {
  local r = match n {
    0 -> { local k = 10; a = k; b = 1; },
    _ -> { a = n; b = 2; },
  };
  r.a + r.b
}

empty_map_display() {
  local m = {};
  m
}

form0_for(xs: [int]) {
  for x in xs {
    m.stdout <- x;
  };
}

form2_for(xs: [int]) {
  for x in xs {
    local d = x * 2;
    orig = x;
    doubled = d;
  }
}

form2_loop() -> int {
  local r = loop t {
    while t < 3;
    initial s = 0;
    local delta = t + 1;
    s' = s + delta;
    last = delta;
  };
  r.s + r.last
}

form3_loop() -> int {
  loop t {
    while t < 3;
    initial s = 0;
    local s' = s + t;
    local tmp = s + 1;
    tmp * 2
  }
}

form0_loop_with_break(xs: [int]) {
  loop i {
    while i < 3;
    if xs[i] < 0 { break; };
    m.stdout <- xs[i];
  };
}

main() {
  m.stdout <- "ready";
}
"#;
    let (_, typed, _) = check_uniform(src);
    assert!(
        !typed.has_errors(),
        "valid four-form program failed: {:?}",
        typed.diags
    );

    // Ensure exposed record forms were recorded on `typed.block_form`.
    let has_exposed = typed
        .blocks
        .block_forms
        .values()
        .any(|f| matches!(f, BlockForm::ExposedRecord(_)));
    let has_empty = typed
        .blocks
        .block_forms
        .values()
        .any(|f| matches!(f, BlockForm::Empty));
    let has_masked = typed
        .blocks
        .block_forms
        .values()
        .any(|f| matches!(f, BlockForm::MaskedBareExpr));
    assert!(has_exposed && has_empty && has_masked);
    for &eid in typed.blocks.block_forms.keys() {
        assert!(typed.block_form(eid).is_some());
    }
    Ok(())
}

#[test]
fn form2_local_helper_is_hidden_from_returned_record() -> TestRes {
    let src = r#"
bad_local_access(c: bool) -> int {
  local x = if c {
    local step = 1;
    a = step;
  } else {
    a = 2;
  };
  x.step
}
"#;
    let (_, typed, _) = check_uniform(src);
    assert!(
        diag_codes(&typed).contains(&"E_UNKNOWN_FIELD"),
        "expected E_UNKNOWN_FIELD on hidden `local` binding, got {:?}",
        diag_codes(&typed)
    );
    Ok(())
}

#[test]
fn unmasked_block_binding_renders_bare_expr_line_and_verified_repairs_succeed() -> TestRes {
    let src = "f() {\n  a = 1;\n  b = 2;\n  a + b\n}\n";
    let (_, typed, _) = check_uniform(src);
    assert_eq!(diag_codes(&typed), vec![E_UNMASKED_BLOCK_BINDING]);

    let diag = &typed.diags.as_slice()[0];
    assert!(
        diag.headline.contains("bare (non-assignment) expression"),
        "headline must explain bare (non-assignment) expression: {}",
        diag.headline
    );
    assert!(
        diag.labels
            .iter()
            .any(|l| !l.primary && l.message.contains("bare (non-assignment) expression")),
        "must attach secondary label directly on the bare expression: {:?}",
        diag.labels
    );

    let mut sm = SourceMap::new();
    let _ = sm.add_file("sample.zed", src)?;
    let plain = render_plain_batch(typed.diags.as_slice(), &sm);
    assert!(plain.contains(E_UNMASKED_BLOCK_BINDING));
    assert!(plain.contains("bare (non-assignment) expression"));
    assert!(
        plain.contains("a = 1;"),
        "plain output must show unmasked binding line:\n{plain}"
    );
    assert!(
        plain.contains("a + b"),
        "plain output must show bare expression line:\n{plain}"
    );

    let ansi = render_ansi_batch(typed.diags.as_slice(), &sm);
    assert!(ansi.contains("a + b"));

    let json = render_json_batch(typed.diags.as_slice(), &sm);
    assert!(json.contains(E_UNMASKED_BLOCK_BINDING));
    assert!(json.contains("bare (non-assignment) expression"));

    // Repair 0: prepend `local ` to all unmasked bindings -> Form 3 -> 0 errors.
    let patched_form3 = apply_repair_and_recheck(src, E_UNMASKED_BLOCK_BINDING, 0)?;
    assert!(patched_form3.contains("local a = 1;"));
    assert!(patched_form3.contains("local b = 2;"));

    // Repair 1: remove bare expression -> Form 2 exposed-bindings record -> 0 errors.
    let patched_form2 = apply_repair_and_recheck(src, E_UNMASKED_BLOCK_BINDING, 1)?;
    assert!(!patched_form2.contains("a + b"));
    Ok(())
}

#[test]
fn unmasked_block_binding_fires_in_return_if_match_for_and_loop() -> TestRes {
    let cases = [
        "f() {\n  a = 1;\n  return a;\n}\n",
        "f(c: bool) {\n  if c {\n    a = 1;\n    a + 1\n  } else {\n    2\n  }\n}\n",
        "f(n: int) {\n  match n {\n    0 -> {\n      a = 1;\n      a\n    },\n    _ -> 2,\n  }\n}\n",
        "f(xs: [int]) {\n  for x in xs {\n    a = x + 1;\n    a * 2\n  }\n}\n",
        "f() {\n  loop t {\n    while t < 3;\n    initial x = 0;\n    x' = x + 1;\n    x * 2\n  }\n}\n",
    ];
    for src in cases {
        let (_, typed, _) = check_uniform(src);
        assert!(
            diag_codes(&typed).contains(&E_UNMASKED_BLOCK_BINDING),
            "expected E_UNMASKED_BLOCK_BINDING for:\n{src}\ngot: {:?}",
            diag_codes(&typed)
        );
    }
    Ok(())
}

#[test]
fn multiple_bare_expressions_rejected_with_both_lines_and_repairs() -> TestRes {
    let src = "f() {\n  10 + 1;\n  20 + 2\n}\n";
    let (_, typed, _) = check_uniform(src);
    assert_eq!(diag_codes(&typed), vec![E_MULTIPLE_BARE_EXPRESSIONS]);

    let mut sm = SourceMap::new();
    let _ = sm.add_file("multi.zed", src)?;
    let plain = render_plain_batch(typed.diags.as_slice(), &sm);
    assert!(plain.contains("10 + 1;"));
    assert!(plain.contains("20 + 2"));

    let p0 = apply_repair_and_recheck(src, E_MULTIPLE_BARE_EXPRESSIONS, 0)?;
    assert!(p0.contains("_ = 10 + 1;"));
    let p1 = apply_repair_and_recheck(src, E_MULTIPLE_BARE_EXPRESSIONS, 1)?;
    assert!(!p1.contains("10 + 1;"));

    let (_, typed_ret, _) = check_uniform("f() {\n  return 1;\n  2\n}\n");
    assert!(diag_codes(&typed_ret).contains(&E_MULTIPLE_BARE_EXPRESSIONS));
    Ok(())
}

#[test]
fn dead_effectless_blocks_and_read_only_blocks_are_rejected_with_repairs() -> TestRes {
    // Pure empty block.
    let (_, t1, _) = check_uniform("f() {}\n");
    assert_eq!(diag_codes(&t1), vec![E_DEAD_EFFECTLESS_BLOCK]);

    // Local-only helper block.
    let (_, t2, _) = check_uniform("f() { local a = 1; }\n");
    assert_eq!(diag_codes(&t2), vec![E_DEAD_EFFECTLESS_BLOCK]);

    // `readsExternal`-only block (no `writesExternal`) MUST be rejected.
    let (_, t3, _) = check_uniform("clk = 0 with pull();\nf() { local _ = clk; }\n");
    assert_eq!(diag_codes(&t3), vec![E_DEAD_EFFECTLESS_BLOCK]);
    assert!(t3.diags.as_slice()[0].headline.contains("readsExternal"));

    // Built-in `now()` read-only block also triggers `E_DEAD_EFFECTLESS_BLOCK` with `readsExternal`.
    let (_, t3b, _) = check_uniform("f() { local _ = now(); }\n");
    assert!(diag_codes(&t3b).contains(&E_DEAD_EFFECTLESS_BLOCK));
    assert!(
        t3b.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_DEAD_EFFECTLESS_BLOCK && d.headline.contains("readsExternal"))
    );

    // Closure definition without invocation has writesExternal == false -> rejected!
    let (_, t4, _) = check_uniform("f() { local cb = x -> { m.stdout <- x; }; }\n");
    assert_eq!(diag_codes(&t4), vec![E_DEAD_EFFECTLESS_BLOCK]);

    // Pure `main() {}` rejected with verified `{ 0 }` repair!
    let main_src = "main() {}\n";
    let patched_main = apply_repair_and_recheck(main_src, E_DEAD_EFFECTLESS_BLOCK, 0)?;
    assert!(patched_main.contains("{ 0 }"));

    // Dead `else {}` after effectful `then` rejected with verified removal repair!
    let dead_else = "f(c: bool) {\n  if c { m.stdout <- \"hi\"; } else {}\n}\n";
    let patched_else = apply_repair_and_recheck(dead_else, E_DEAD_EFFECTLESS_BLOCK, 0)?;
    assert!(!patched_else.contains("else"));
    Ok(())
}

#[test]
fn empty_block_value_positions_are_rejected_with_verified_repair() -> TestRes {
    let assign_if = "f(c: bool) {\n  x = if c { m.stdout <- \"hi\"; };\n}\n";
    let (_, t_if, _) = check_uniform(assign_if);
    assert!(diag_codes(&t_if).contains(&E_EMPTY_BLOCK_VALUE));
    let patched = apply_repair_and_recheck(assign_if, E_EMPTY_BLOCK_VALUE, 0)?;
    assert!(!patched.contains("x = "));

    let cases = [
        "f() { local x = { local a = 1; }; x }\n",
        "log_msg(s: Utf8String) { m.stdout <- s; }\nf() { local x = log_msg(\"hi\"); x }\n",
        "f(xs: [int]) { local x = for v in xs { m.stdout <- v; }; x }\n",
        "f() -> int { m.stdout <- \"hi\"; }\n",
    ];
    for src in cases {
        let (_, typed, _) = check_uniform(src);
        assert!(
            diag_codes(&typed).contains(&E_EMPTY_BLOCK_VALUE),
            "expected E_EMPTY_BLOCK_VALUE for:\n{src}\ngot: {:?}",
            diag_codes(&typed)
        );
    }
    Ok(())
}

#[test]
fn branch_shape_and_binding_mismatches_are_rejected_with_verified_repair() -> TestRes {
    // One-armed `if` with Form 2 or Form 1 `then` -> E_BRANCH_SHAPE_MISMATCH.
    let (_, t_one_rec, _) = check_uniform("f(c: bool) { if c { a = 1; }; }\n");
    assert!(diag_codes(&t_one_rec).contains(&E_BRANCH_SHAPE_MISMATCH));

    let (_, t_one_val, _) = check_uniform("f(c: bool) { if c { 5 }; }\n");
    assert!(diag_codes(&t_one_val).contains(&E_BRANCH_SHAPE_MISMATCH));

    // Form 2 vs Form 1 in `if`/`else` and `match`.
    let (_, t_if_mix, _) = check_uniform("f(c: bool) { if c { a = 1; } else { 2 } }\n");
    assert!(diag_codes(&t_if_mix).contains(&E_BRANCH_SHAPE_MISMATCH));

    let (_, t_empty_mix, _) =
        check_uniform("f(c: bool) { if c { m.stdout <- \"a\"; } else { 2 } }\n");
    assert!(diag_codes(&t_empty_mix).contains(&E_BRANCH_SHAPE_MISMATCH));

    let (_, t_match_mix, _) = check_uniform("f(n: int) { match n { 0 -> { a = 1; }, _ -> 2 } }\n");
    assert!(diag_codes(&t_match_mix).contains(&E_BRANCH_SHAPE_MISMATCH));

    // Form 2 binding-set mismatch with extra binding -> E_BRANCH_BINDING_MISMATCH + verified `local` repair!
    let extra_src =
        "f(c: bool) {\n  if c {\n    a = 1;\n  } else {\n    a = 2;\n    helper = 3;\n  }\n}\n";
    let patched = apply_repair_and_recheck(extra_src, E_BRANCH_BINDING_MISMATCH, 0)?;
    assert!(patched.contains("local helper = 3;"));

    // Nested `if..else` leaf binding mismatch caught.
    let nested_bad = r#"
f(c1: bool, c2: bool) {
  if c1 {
    if c2 { a = 1; b = 2; } else { a = 3; }
  } else {
    a = 4; b = 5;
  }
}
"#;
    let (_, t_nested, _) = check_uniform(nested_bad);
    assert!(diag_codes(&t_nested).contains(&E_BRANCH_BINDING_MISMATCH));
    Ok(())
}

#[test]
fn explain_catalog_contains_all_six_block_checker_codes() -> TestRes {
    for code in [
        E_EMPTY_BLOCK_VALUE,
        E_DEAD_EFFECTLESS_BLOCK,
        E_MULTIPLE_BARE_EXPRESSIONS,
        E_UNMASKED_BLOCK_BINDING,
        E_BRANCH_SHAPE_MISMATCH,
        E_BRANCH_BINDING_MISMATCH,
    ] {
        let rule = lookup_rule(code).ok_or_else(|| format!("catalog missing {code}"))?;
        assert_eq!(rule.code, code);
        assert!(rule.spec_ref.contains("02-values-and-equality.md §2.1"));
        assert!(rule.render_plain().contains(code));
        assert!(rule.render_json().contains(code));
    }
    Ok(())
}

#[test]
fn methods_guards_defaults_collections_and_special_blocks_are_checked_uniformly() -> TestRes {
    let src = r#"
struct Boxed { val: int }
Boxed.log_me() { m.stdout <- this.val; }
Boxed.bad_ret() -> int { m.stdout <- this.val; }
Boxed.good_ret() -> int { this.val }

log_s(x: int) { m.stdout <- x; }

rich_exprs(b: Boxed, n: int = 1, xs: [int] = [1, 2]) -> int {
  nested_fn(k: int) -> int { k + 1 }
  local rng = 0..<3;
  local tup = (1, 2);
  local st = { 1, 2 };
  local mp = { 1 -> 2 };
  local rc = { a: 1, b: 2 };
  local upd = b with { val = 3 };
  local msg = "n=${n}";
  local safe = (10 / n) else #divByZero -> 0;
  local mval = match n {
    k where k > 0 -> k,
    _ -> 0,
  };
  local fval = for x in xs where x > 0 { x + 1 };
  b.log_me();
  m.out[0] <- 1;
  print(msg);
  println(msg);
  nested_fn(safe + mval + rc.a + upd.val)
}

multi_return_ok() -> (int, int) {
  return 1, 2;
}

empty_return_ok() {
  return;
}

shadow_form2() {
  a = 1;
  a = 2;
}

indexed_form2() {
  arr[i in 0..<2] = i + 1;
}

stream_emit_and_match_form0(b: Boxed, n: int) {
  match n {
    0 -> { b.log_me(); },
    _ -> { m.stdout <- n; },
  };
}

bad_method_val(b: Boxed) {
  local v = b.log_me();
  v
}

top_arr[i in 0..<2] = i;
m.stdout <- 1;
m.out[0] <- 2;
"#;
    let (_, typed, _) = check_uniform(src);
    let codes = diag_codes(&typed);
    assert!(
        codes.contains(&E_EMPTY_BLOCK_VALUE),
        "expected E_EMPTY_BLOCK_VALUE on Boxed.bad_ret and bad_method_val, got {codes:?}"
    );
    assert!(
        !codes.contains(&E_DEAD_EFFECTLESS_BLOCK),
        "unexpected dead block error: {codes:?}\ndiags: {:?}",
        typed.diags
    );
    Ok(())
}

#[test]
fn loops_unreachable_branches_both_missing_and_extra_and_sourceless_check() -> TestRes {
    // Form 1 bare-expression loop + Form 3 loop with guard atoms + Form 0 loop with guard atoms + primed push + mut call.
    let loop_src = r#"
form1_loop() -> int {
  loop t {
    while t < 3;
    t + 1
  }
}

form3_guard_atoms(x: int) -> int | #divByZero {
  loop t {
    while (10 / x) > t;
    local v = t + 1;
    v
  }
}

form0_guard_atoms(x: int) {
  loop t {
    while (10 / x) > t;
    m.stdout <- t;
  };
}

form0_mut_call(xs: [int]) {
  loop t {
    while t < 1;
    xs*.push(t);
  };
}

form0_primed_push() {
  loop t {
    while t < 2;
    initial a[0] = 0;
    if t >= 0 { local a'[t] <- t; };
    local a'[t] <- t;
  };
}

bad_loop_two_bare() {
  loop t {
    while t < 2;
    1;
    2
  }
}

bad_loop_typed_initial() {
  loop t {
    while t < 2;
    initial x: int = 0;
    x' = x + 1;
    x
  }
}

unreach_if() -> int {
  local a = if true { 1 } else { 2 };
  local b = if false { 1 } else { 2 };
  a + b
}

mismatch_both_missing_and_extra(c: bool) {
  if c {
    a = 1;
    b = 2;
  } else {
    a = 3;
    d = 4;
  }
}

mismatch_two_extras(c: bool) {
  if c {
    a = 1;
  } else {
    a = 2;
    h1 = 3;
    h2 = 4;
  }
}
"#;
    let (_, typed, _) = check_uniform(loop_src);
    let codes = diag_codes(&typed);
    assert!(
        codes.contains(&E_MULTIPLE_BARE_EXPRESSIONS),
        "got {codes:?}"
    );
    assert!(codes.contains(&E_UNMASKED_BLOCK_BINDING), "got {codes:?}");
    assert!(codes.contains(&E_BRANCH_BINDING_MISMATCH), "got {codes:?}");
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_BRANCH_BINDING_MISMATCH
                && d.headline.contains("missing")
                && d.headline.contains("extra")),
        "expected both missing and extra in E_BRANCH_BINDING_MISMATCH headline"
    );

    // Exercise `check_unit_with_config(..., source = None, CheckConfig::UNIFORM_BLOCKS)`.
    let mut interner = Interner::new();
    let src_no_text = "f() { a = 1; a + 1 }\n";
    let parsed = zed_syntax::parse_module_with_mode(
        FileId(0),
        src_no_text,
        &mut interner,
        zed_syntax::SyntaxMode::Legacy,
    );
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed_none = zed_check::check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(diag_codes(&typed_none).contains(&E_UNMASKED_BLOCK_BINDING));
    Ok(())
}

#[test]
fn user_value_methods_emit_streams_and_unified_builtin_write_sinks() -> TestRes {
    // 1. User value-returning method named `write` (both forward & normal order) compiles as Form 1 `int`.
    let buf_src = r#"
struct Buf { n: int }
use_buf_fwd(b: Buf) -> int { b.write(1) }
Buf.write(x: int) -> int { this.n + x }
use_buf_after(b: Buf) -> int { b.write(2) }
"#;
    let (parsed_b, typed_b, _) = check_uniform(buf_src);
    assert!(
        parsed_b.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed_b.errors
    );
    assert!(
        !typed_b.has_errors(),
        "expected clean compilation for Buf.write, got {:?}",
        typed_b.diags
    );

    // 2. Unified built-in void write sinks (`eprintln` x2, `write`+`flush`+`close`) classify as
    // Form 0 (`BlockForm::Empty`) AND `writesExternal` with zero block-checker errors.
    let sinks_src = r#"
multi_eprintln() {
  eprintln("a");
  eprintln("b");
}

write_flush_close() {
  write(1);
  flush(1);
  close(1);
}
"#;
    let mut interner_s = Interner::new();
    let (parsed_s, resolved_s, typed_s) = check_module_source_with_config(
        FileId(0),
        sinks_src,
        &mut interner_s,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(parsed_s.errors.is_empty());
    let sink_codes = diag_codes(&typed_s);
    for forbidden in [
        E_MULTIPLE_BARE_EXPRESSIONS,
        E_DEAD_EFFECTLESS_BLOCK,
        E_EMPTY_BLOCK_VALUE,
        E_UNMASKED_BLOCK_BINDING,
    ] {
        assert!(
            !sink_codes.contains(&forbidden),
            "unexpected {forbidden} on built-in write sinks: {:?}",
            typed_s.diags
        );
    }
    for &did in &parsed_s.top_decls {
        if let Some(zed_syntax::ast::Decl::Function { body, .. }) = parsed_s.arena.decl(did) {
            assert_eq!(typed_s.block_form(*body), Some(&BlockForm::Empty));
            if let Some(def_id) = resolved_s.decl_def(did) {
                assert!(typed_s.def_writes_external(def_id));
            }
        }
    }

    // 3. User value-returning function named `write` is NOT misclassified as Form 0.
    let fn_write_src = r#"
write(x: int) -> int { x + 1 }
use_write(x: int) -> int { write(x) }
"#;
    let (_, typed_w, _) = check_uniform(fn_write_src);
    assert!(
        !typed_w.has_errors(),
        "user `write` fn failed: {:?}",
        typed_w.diags
    );

    // 4. Direct AST `for x in xs { emit(x); };` (`Expr::Call("emit")`) and `{ s.emit(x); }`
    // (`Expr::MethodCall("emit")`) both pass as Form 0 without `E_DEAD_EFFECTLESS_BLOCK`
    // (`emit` is an L4 reserved token in `zed-syntax` until the L4 parser lands).
    let mut interner = Interner::new();
    let mut arena = zed_syntax::ast::AstArena::new();
    let sp = zed_span::Span::new(FileId(0), zed_span::BytePos(0), zed_span::BytePos(1));
    let (f_sym, xs_sym, s_sym, x_sym) = (
        interner.intern("run_emit"),
        interner.intern("xs"),
        interner.intern("s"),
        interner.intern("x"),
    );
    let (int_sym, emit_sym) = (interner.intern("int"), interner.intern("emit"));
    let int_ty = arena.alloc_type(zed_syntax::ast::Type::Name(vec![int_sym]), sp);
    let arr_ty = arena.alloc_type(zed_syntax::ast::Type::Array(int_ty), sp);
    let arg_x = |a: &mut zed_syntax::ast::AstArena| {
        let e = a.alloc_expr(zed_syntax::ast::Expr::Name(x_sym), sp);
        vec![zed_syntax::ast::CallArg {
            label: None,
            value: Some(e),
            span: sp,
        }]
    };
    let emit_callee = arena.alloc_expr(zed_syntax::ast::Expr::Name(emit_sym), sp);
    let args1 = arg_x(&mut arena);
    let emit_call = arena.alloc_expr(
        zed_syntax::ast::Expr::Call {
            callee: emit_callee,
            args: args1,
        },
        sp,
    );
    let s_recv = arena.alloc_expr(zed_syntax::ast::Expr::Name(s_sym), sp);
    let args2 = arg_x(&mut arena);
    let emit_mcall = arena.alloc_expr(
        zed_syntax::ast::Expr::MethodCall {
            receiver: s_recv,
            method: emit_sym,
            args: args2,
        },
        sp,
    );
    let s1 = arena.alloc_stmt(zed_syntax::ast::Stmt::Expr(emit_call), sp);
    let s2 = arena.alloc_stmt(zed_syntax::ast::Stmt::Expr(emit_mcall), sp);
    let for_body = arena.alloc_expr(
        zed_syntax::ast::Expr::Block {
            stmts: vec![s1],
            tail: None,
        },
        sp,
    );
    let method_body = arena.alloc_expr(
        zed_syntax::ast::Expr::Block {
            stmts: vec![s2],
            tail: None,
        },
        sp,
    );
    let xs_iter = arena.alloc_expr(zed_syntax::ast::Expr::Name(xs_sym), sp);
    let for_expr = arena.alloc_expr(
        zed_syntax::ast::Expr::For {
            gens: vec![zed_syntax::ast::ForGen {
                binders: vec![zed_syntax::ast::BindTarget::Name(x_sym)],
                iter: xs_iter,
                span: sp,
            }],
            guard: None,
            body: for_body,
        },
        sp,
    );
    let fs = arena.alloc_stmt(zed_syntax::ast::Stmt::Expr(for_expr), sp);
    let ms = arena.alloc_stmt(zed_syntax::ast::Stmt::Expr(method_body), sp);
    let fn_body = arena.alloc_expr(
        zed_syntax::ast::Expr::Block {
            stmts: vec![fs, ms],
            tail: None,
        },
        sp,
    );
    let mk_param = |name, ty| zed_syntax::ast::Param {
        name,
        ty: Some(ty),
        default: None,
        span: sp,
    };
    let fn_decl = arena.alloc_decl(
        zed_syntax::ast::Decl::Function {
            local: false,
            name: f_sym,
            params: vec![
                mk_param(s_sym, int_ty),
                mk_param(xs_sym, arr_ty),
                mk_param(x_sym, int_ty),
            ],
            ret_ty: None,
            body: fn_body,
            tests: Vec::new(),
        },
        sp,
    );
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&arena, &[fn_decl], &interner, &prelude);
    let typed_emit = zed_check::check_unit_with_config(
        &arena,
        &[fn_decl],
        &resolved,
        &mut interner,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    let emit_codes = diag_codes(&typed_emit);
    for forbidden in [
        E_DEAD_EFFECTLESS_BLOCK,
        E_MULTIPLE_BARE_EXPRESSIONS,
        E_EMPTY_BLOCK_VALUE,
        E_UNMASKED_BLOCK_BINDING,
    ] {
        assert!(
            !emit_codes.contains(&forbidden),
            "unexpected {forbidden} on AST emit blocks: {:?}",
            typed_emit.diags
        );
    }
    assert_eq!(typed_emit.block_form(for_body), Some(&BlockForm::Empty));
    assert_eq!(typed_emit.block_form(method_body), Some(&BlockForm::Empty));
    assert_eq!(typed_emit.block_form(fn_body), Some(&BlockForm::Empty));
    assert!(!typed_emit.expr_writes_external(for_body));
    assert!(!typed_emit.expr_writes_external(method_body));

    // Also verify parsed `for x in xs { emit(x); };` and `{ s.emit(x); }` do not cascade `E_DEAD_EFFECTLESS_BLOCK`.
    let (_, typed_emit_src, _) =
        check_uniform("f(xs: [int]) { for x in xs { emit(x); }; }\ng(s: int) { s.emit(1); }\n");
    assert!(
        !diag_codes(&typed_emit_src).contains(&E_DEAD_EFFECTLESS_BLOCK),
        "unexpected E_DEAD_EFFECTLESS_BLOCK on emit source: {:?}",
        typed_emit_src.diags
    );
    Ok(())
}

#[test]
fn forward_loop_helpers_nested_local_form0_and_overloaded_form0_discovery() -> TestRes {
    // 1. Forward-declared Form 0 `loop` helper + Form 2 `loop` helper (negative control).
    let fwd_loop_src = r#"
caller_loop() {
  run_loop();
  run_loop();
}
run_loop() {
  loop i {
    while i < 3;
    m.stdout <- i;
  };
}
caller_val_loop() -> int {
  local r = val_loop();
  r.s
}
val_loop() {
  loop i {
    while i < 3;
    initial s = 0;
    s' = s + i;
  }
}
"#;
    let (_, t_loop, _) = check_uniform(fwd_loop_src);
    assert!(
        !t_loop.has_errors(),
        "forward Form 0 loop helper failed: {:?}",
        t_loop.diags
    );

    let bad_fwd_loop = r#"
bad_use() {
  local x = run_loop();
  x
}
run_loop() {
  loop i {
    while i < 3;
    m.stdout <- i;
  };
}
"#;
    let (_, t_bad_loop, _) = check_uniform(bad_fwd_loop);
    assert!(
        diag_codes(&t_bad_loop).contains(&E_EMPTY_BLOCK_VALUE),
        "expected E_EMPTY_BLOCK_VALUE assigning forward Form 0 loop helper, got {:?}",
        diag_codes(&t_bad_loop)
    );

    // 2. Nested local Form 0 function inside `if` branch: repeated calls valid, value use rejected.
    let nested_ok = r#"
nested_if_ok(c: bool) {
  if c {
    helper() { m.stdout <- 1; }
    helper();
    helper();
  };
}
"#;
    let (_, t_nested_ok, _) = check_uniform(nested_ok);
    assert!(
        !t_nested_ok.has_errors(),
        "nested local Form 0 helper inside `if` failed: {:?}",
        t_nested_ok.diags
    );

    let nested_bad = r#"
nested_if_bad(c: bool) {
  if c {
    helper() { m.stdout <- 1; }
    local x = helper();
  };
}
"#;
    let (_, t_nested_bad, _) = check_uniform(nested_bad);
    assert!(
        diag_codes(&t_nested_bad).contains(&E_EMPTY_BLOCK_VALUE),
        "expected E_EMPTY_BLOCK_VALUE assigning nested local Form 0 helper, got {:?}",
        diag_codes(&t_nested_bad)
    );

    // 3. Forward-declared overloaded Form 0 helpers: repeated calls valid, value use rejected.
    let fwd_ov_ok = r#"
call_overloaded() {
  log_ov(1);
  log_ov("hi");
}
log_ov(x: int) { m.stdout <- x; }
log_ov(s: Utf8String) { m.stdout <- s; }
"#;
    let (_, t_ov_ok, _) = check_uniform(fwd_ov_ok);
    assert!(
        !t_ov_ok.has_errors(),
        "forward overloaded Form 0 helpers failed: {:?}",
        t_ov_ok.diags
    );

    let fwd_ov_bad = "bad_overloaded() {\n  log_ov(true);\n  local x = log_ov(1);\n  local y = log_ov(true);\n  x\n}\nlog_ov(x: int) { m.stdout <- x; }\nlog_ov(s: Utf8String) { m.stdout <- s; }\n";
    let (_, t_ov_bad, _) = check_uniform(fwd_ov_bad);
    assert!(
        diag_codes(&t_ov_bad).contains(&E_EMPTY_BLOCK_VALUE),
        "expected E_EMPTY_BLOCK_VALUE assigning overloaded Form 0 helper, got {:?}",
        diag_codes(&t_ov_bad)
    );

    // 4. `MainArgs` read-only Form 0 body emits `E_DEAD_EFFECTLESS_BLOCK` mentioning `readsExternal`.
    let main_read_src = r#"
struct MainArgs { stdin: [Utf8String], env: [Utf8String] }
main(m: MainArgs) {
  local _ = m.stdin;
}
"#;
    let (_, t_main_r, _) = check_uniform(main_read_src);
    assert!(
        t_main_r
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_DEAD_EFFECTLESS_BLOCK && d.headline.contains("readsExternal")),
        "expected readsExternal E_DEAD_EFFECTLESS_BLOCK on MainArgs read-only main, got {:?}",
        t_main_r.diags
    );
    Ok(())
}
