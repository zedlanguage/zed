//! Integration tests for `W_UNUSED_VALUE` (`R9-04`, `design/03-05b §4.4` & §5.5):
//! downstream-consumer analysis, dead-branch exclusion, closed verified repair
//! menus, legacy-mode silence, and linear scaling on deep binding chains.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    CheckConfig, TypedUnit, check_module_source_with_config, check_unit_with_config,
    standard_prelude_with_collections,
};
use zed_diag::{DiagDoc, Severity, W_UNUSED_VALUE};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn check_dot(src: &str) -> TypedUnit {
    let mut interner = Interner::new();
    let (_, _, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    typed
}

fn check_legacy(src: &str) -> TypedUnit {
    let mut interner = Interner::new();
    let (_, _, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    typed
}

fn unused_diags(typed: &TypedUnit) -> Vec<&DiagDoc> {
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == W_UNUSED_VALUE)
        .collect()
}

fn assert_no_errors(typed: &TypedUnit, src: &str) {
    let errs: Vec<&DiagDoc> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errs.is_empty(),
        "unexpected errors for:\n{src}\ngot: {errs:?}"
    );
}

fn assert_clean_dot(src: &str) {
    let mut interner = Interner::new();
    let (parsed, _, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors for:\n{src}\ngot: {:?}",
        parsed.errors
    );
    assert_no_errors(&typed, src);
    let warns = unused_diags(&typed);
    assert!(
        warns.is_empty(),
        "expected zero W_UNUSED_VALUE for:\n{src}\ngot: {warns:?}"
    );
}

fn apply_unused_repair(
    src: &str,
    diag_idx: usize,
    repair_idx: usize,
) -> Result<String, Box<dyn Error>> {
    let typed = check_dot(src);
    let warns = unused_diags(&typed);
    let diag = warns
        .get(diag_idx)
        .ok_or_else(|| format!("missing W_UNUSED_VALUE #{diag_idx} in {warns:?}"))?;
    assert_eq!(diag.severity, Severity::Warning);
    let opt = diag
        .repairs
        .get(repair_idx)
        .ok_or_else(|| format!("missing repair #{repair_idx} on {:?}", diag.repairs))?;
    Ok(opt.apply(src, FileId(0))?)
}

#[test]
fn positive_conditional_uses_and_exempt_forms_are_silent() {
    let cases = [
        // Read on only one branch of if/else and brace-less if..then..else
        "f(x: int, c: bool) -> int { v = x + 1; if c { v } else { x } }",
        "f(x: int, c: bool) -> int { v = x + 1; if c then v else x }",
        // Read on only one match arm (and in match guard)
        "f(x: int, k: int) -> int { v = x + 1; match k { 0 -> v, _ -> x } }",
        "f(x: int, k: int) -> int { lim = x + 1; match k { n where n < lim -> n, _ -> x } }",
        // Read on RHS of short-circuit && / || and parallel &&& / |||
        "f(x: int, c: bool) -> bool { v = x + 1; c && v > 0 }",
        "f(x: int, c: bool) -> bool { v = x + 1; c || v > 0 }",
        "f(x: int, c: bool) -> bool { v = x + 1; c &&& v > 0 }",
        "f(x: int, c: bool) -> bool { v = x + 1; c ||| v > 0 }",
        // Read only inside else #atom -> handler
        "may_fail(x: int) -> int | #bad = if x < 0 { #bad } else { x };\n\
         f(x: int) -> int { fallback = x + 10; may_fail(x) else #bad -> fallback }",
        // Dot-exposed single, typed, tuple, record, and indexed bindings
        "f(x: int) { .a = x + 1; .b: int = x + 2; }",
        "f(x: int) { .a, .b = (x, x + 1); }",
        "f(x: int) { (.a, .b) = (x, x + 1); }",
        "f(x: int) { .(a, b) = (x, x + 1); }",
        "f(n: int) { .dp[i in 0..<n] = i * 2; }",
        // Explicit wildcard and underscore-prefixed discards
        "compute(x: int) -> int = x * 2;\n\
         f(x: int) -> int { _ = compute(x); _tmp = compute(x); x }",
        "f(x: int) -> int { a, _ = (x, x + 1); a }",
        "f(x: int) -> int { (a, _) = (x, x + 1); a }",
        // Empty / Form 0 effect statements and void calls
        "log_msg(m, s: Utf8String) { m.stdout <- s; }\n\
         main(m, c: bool) {\n\
           m.stdout <- \"hi\";\n\
           log_msg(m, \"ok\");\n\
           if c { m.stdout <- \"yes\"; };\n\
         }",
        // Loop next-iteration read, while/until guard reads, and ::frames[-1] lookback
        "f(n: int) -> int {\n\
           r = loop i {\n\
             initial acc = 0;\n\
             initial .s = 0;\n\
             while acc < n;\n\
             acc' = acc + 1;\n\
             s' = s + acc;\n\
           };\n\
           r.s\n\
         }",
        "f(n: int) -> int {\n\
           r = loop i {\n\
             initial prev = 1;\n\
             initial .cur = 1;\n\
             while i < n;\n\
             prev' = cur;\n\
             cur' = cur + prev;\n\
           };\n\
           r.cur\n\
         }",
        "f(n: int) -> int {\n\
           r = loop i {\n\
             initial acc = 0;\n\
             initial .s = 0;\n\
             until acc >= n;\n\
             acc' = acc + 1;\n\
             s' = s + i;\n\
           };\n\
           r.s\n\
         }",
        "f(n: int) -> int {\n\
           walk = loop t {\n\
             initial .p = 0;\n\
             initial walk::frames[-2].p = -1;\n\
             initial .s = 0;\n\
             while t < n;\n\
             p' = t + 1;\n\
             s' = s + walk::frames[-1].p;\n\
           };\n\
           walk.s\n\
         }",
        // Used closure, nested function, and indexed family capturing outer local
        "f(x: int) -> int { k = x + 1; cb = (y: int) -> y + k; cb(3) }",
        "f(x: int) -> int { k = x + 1; add_k(y: int) -> int = y + k; add_k(3) }",
        "f(n: int) -> int { base = n + 1; dp[i in 0..<n] = base + i; dp[0] else #notFound -> 0 }",
        // Unit top-level declarations (bindings, structs, methods, indexed defs, tests)
        "TOP_CONST = 42;\n\
         struct Box { v: int = 1 }\n\
         Box.get() -> int = this.v;\n\
         table[i in 0..<4] = i * 2 with table[-1] = 0;\n\
         add1(x: int) -> int { t = x + 1; t } test { 1 -> 2 }\n\
         main(m) { m.stdout <- \"ok\"; }",
        // Punned record field, return statement, UFCS, and infix helper calls
        "f(x: int) { v = x + 1; .r = { v }; }",
        "f(x: int) -> int { v = x + 1; return v; }",
        "f(x: int) -> int { inc(a: int) -> int = a + 1; x.inc() }",
        "f(x: int) -> int { plus(a: int, b: int) -> int = a + b; x ~plus~ 1 }",
        // Form 0 for-loop with injective mutating method call and guard
        "f(grid: [int], lim: int) {\n\
           for i in 0..<4 where i < lim { grid[i]*.relax(); };\n\
         }",
        // Reads inside string interpolation, array/tuple/map/set/with/range/unary/is
        "f(x: int) -> Utf8String {\n\
           a = x + 1;\n\
           b = -a;\n\
           arr = [b, 1];\n\
           r = { k: arr[0] else #notFound -> 0 };\n\
           r2 = r with { k = 2 };\n\
           ok = r2.k is int;\n\
           lbl = if ok { \"yes\" } else { \"no\" };\n\
           \"${lbl}\"\n\
         }",
        // Underscore local function and @log statement are silent
        "f(x: int) -> int { _ignored(a: int) -> int = a + 1; x }",
        "compute(x: int) -> int = x * 2;\n\
         main(m) { @log compute(1); m.stdout <- \"hi\"; }",
        // Annotated dot-exposed binding is silent
        "f(x: int) { @checked .out = x + 1; }",
    ];
    for src in cases {
        assert_clean_dot(src);
    }
}

#[test]
fn unused_bare_and_typed_locals_warn_with_verified_repairs() -> TestRes {
    // Block WITH bare return expression -> offers `_x` and remove, NOT `.x`
    let src_bare = "compute(x: int) -> int = x * 2;\n\
                    f(x: int) -> int { tmp = compute(x); x }";
    let typed = check_dot(src_bare);
    assert_no_errors(&typed, src_bare);
    let warns = unused_diags(&typed);
    assert_eq!(warns.len(), 1, "got {warns:?}");
    assert_eq!(warns[0].severity, Severity::Warning);
    assert!(warns[0].headline.contains("tmp"));
    assert_eq!(
        warns[0].repairs.len(),
        2,
        "expected _tmp + remove only: {:?}",
        warns[0].repairs
    );
    assert!(
        !warns[0]
            .repairs
            .iter()
            .any(|r| r.description.contains("`.tmp`"))
    );

    let renamed = apply_unused_repair(src_bare, 0, 0)?;
    assert!(renamed.contains("_tmp = compute(x);"), "got: {renamed}");
    assert_clean_dot(&renamed);

    let removed = apply_unused_repair(src_bare, 0, 1)?;
    assert!(!removed.contains("tmp"), "got: {removed}");
    assert_clean_dot(&removed);

    // Block WITHOUT bare return expression -> offers `.x`, `_x`, AND remove
    let src_form2 = "compute(x: int) -> int = x * 2;\n\
                     f(x: int) { tmp: int = compute(x); .out = x; }";
    let typed2 = check_dot(src_form2);
    assert_no_errors(&typed2, src_form2);
    let warns2 = unused_diags(&typed2);
    assert_eq!(warns2.len(), 1, "got {warns2:?}");
    assert_eq!(
        warns2[0].repairs.len(),
        3,
        "expected .tmp + _tmp + remove: {:?}",
        warns2[0].repairs
    );

    let exposed = apply_unused_repair(src_form2, 0, 0)?;
    assert!(
        exposed.contains(".tmp: int = compute(x);"),
        "got: {exposed}"
    );
    assert_clean_dot(&exposed);

    let renamed2 = apply_unused_repair(src_form2, 0, 1)?;
    assert!(
        renamed2.contains("_tmp: int = compute(x);"),
        "got: {renamed2}"
    );
    assert_clean_dot(&renamed2);

    let removed2 = apply_unused_repair(src_form2, 0, 2)?;
    assert!(!removed2.contains("tmp"), "got: {removed2}");
    assert_clean_dot(&removed2);

    // Annotated unused bare local `@checked tmp = x + 1;` inside Form 2 block
    let src_annot = "f(x: int) { @checked tmp = x + 1; .out = x; }";
    let exp_annot = apply_unused_repair(src_annot, 0, 0)?;
    assert!(
        exp_annot.contains("@checked .tmp = x + 1;"),
        "got: {exp_annot}"
    );
    assert_clean_dot(&exp_annot);

    let rm_annot = apply_unused_repair(src_annot, 0, 2)?;
    assert!(!rm_annot.contains("tmp"), "got: {rm_annot}");
    assert_clean_dot(&rm_annot);
    Ok(())
}

#[test]
fn unused_destructuring_elements_warn_only_on_unused_target() -> TestRes {
    // Comma multi-bind: only `b` warns; repairs replace `b` with `_b` or `_`
    let src_comma = "pair(x: int) -> (int, int) = (x, x + 1);\n\
                     f(x: int) -> int { a, b = pair(x); a }";
    let typed = check_dot(src_comma);
    assert_no_errors(&typed, src_comma);
    let warns = unused_diags(&typed);
    assert_eq!(warns.len(), 1, "got {warns:?}");
    assert!(warns[0].headline.contains('b'));

    let renamed = apply_unused_repair(src_comma, 0, 0)?;
    assert!(renamed.contains("a, _b = pair(x);"), "got: {renamed}");
    assert_clean_dot(&renamed);

    let wildcarded = apply_unused_repair(src_comma, 0, 1)?;
    assert!(wildcarded.contains("a, _ = pair(x);"), "got: {wildcarded}");
    assert_clean_dot(&wildcarded);

    // Parenthesized tuple destructuring in Form 2 block: offers `.b`, `_b`, `_`
    let src_tuple = "pair(x: int) -> (int, int) = (x, x + 1);\n\
                     f(x: int) { (.a, b) = pair(x); }";
    let typed_t = check_dot(src_tuple);
    assert_no_errors(&typed_t, src_tuple);
    let warns_t = unused_diags(&typed_t);
    assert_eq!(warns_t.len(), 1, "got {warns_t:?}");
    assert_eq!(warns_t[0].repairs.len(), 3, "got {:?}", warns_t[0].repairs);
    let exposed_t = apply_unused_repair(src_tuple, 0, 0)?;
    assert!(
        exposed_t.contains("(.a, .b) = pair(x);"),
        "got: {exposed_t}"
    );
    assert_clean_dot(&exposed_t);

    let wild_t = apply_unused_repair(src_tuple, 0, 2)?;
    assert!(wild_t.contains("(.a, _) = pair(x);"), "got: {wild_t}");
    assert_clean_dot(&wild_t);

    // Record destructuring `{ a, b } = r;` and renamed `{ .a, k: b } = r;`
    let src_rec = "f() -> int { r = { a: 1, b: 2 }; { a, b } = r; a }";
    let typed_r = check_dot(src_rec);
    let warns_r = unused_diags(&typed_r);
    assert_eq!(warns_r.len(), 1, "got {warns_r:?}");
    assert!(warns_r[0].headline.contains('b'));
    let renamed_r = apply_unused_repair(src_rec, 0, 0)?;
    assert!(renamed_r.contains("{ a, b: _b } = r;"), "got: {renamed_r}");
    let wild_r = apply_unused_repair(src_rec, 0, 1)?;
    assert!(wild_r.contains("{ a, b: _ } = r;"), "got: {wild_r}");

    let src_rec_ren = "f() { r = { a: 1, k: 2 }; { .a, k: b } = r; }";
    let typed_rr = check_dot(src_rec_ren);
    let warns_rr = unused_diags(&typed_rr);
    assert_eq!(warns_rr.len(), 1, "got {warns_rr:?}");
    let exp_rr = apply_unused_repair(src_rec_ren, 0, 0)?;
    assert!(exp_rr.contains("{ .a, k: .b } = r;"), "got: {exp_rr}");
    let ren_rr = apply_unused_repair(src_rec_ren, 0, 1)?;
    assert!(ren_rr.contains("{ .a, k: _b } = r;"), "got: {ren_rr}");
    Ok(())
}

#[test]
fn unused_private_loop_initial_and_indexed_and_local_fn_warn() -> TestRes {
    // Unused private `initial acc = 0;` with dead self-update `acc' = acc + 1;`
    let src_loop = "f(n: int) -> int {\n\
                      r = loop i {\n\
                        initial acc = 0;\n\
                        initial .s = 0;\n\
                        while i < n;\n\
                        acc' = acc + 1;\n\
                        s' = s + i;\n\
                      };\n\
                      r.s\n\
                    }";
    let typed = check_dot(src_loop);
    assert_no_errors(&typed, src_loop);
    let warns = unused_diags(&typed);
    assert_eq!(warns.len(), 1, "expected only `acc`, got {warns:?}");
    assert!(warns[0].headline.contains("acc"));
    let exposed_loop = apply_unused_repair(src_loop, 0, 0)?;
    assert!(
        exposed_loop.contains("initial .acc = 0;"),
        "got: {exposed_loop}"
    );
    assert_clean_dot(&exposed_loop);

    let removed_loop = apply_unused_repair(src_loop, 0, 1)?;
    assert!(!removed_loop.contains("acc"), "got: {removed_loop}");
    assert_clean_dot(&removed_loop);

    // Unused typed private `initial acc: int = 0;` and multi-target `tmp, s' = ...;`
    let src_loop_typed = "step(s: int, i: int) -> (int, int) = (i, s + i);\n\
                          f(n: int) -> int {\n\
                            r = loop i {\n\
                              initial acc: int = 0;\n\
                              initial .s = 0;\n\
                              while i < n;\n\
                              acc' = acc + 1;\n\
                              tmp, s' = step(s, i);\n\
                            };\n\
                            r.s\n\
                          }";
    let typed_lt = check_dot(src_loop_typed);
    assert_no_errors(&typed_lt, src_loop_typed);
    let warns_lt = unused_diags(&typed_lt);
    assert_eq!(warns_lt.len(), 2, "expected acc + tmp, got {warns_lt:?}");
    assert!(warns_lt.iter().any(|w| w.headline.contains("acc")));
    assert!(warns_lt.iter().any(|w| w.headline.contains("tmp")));

    // Unused private `initial acc = 0;` with NO updates warns and offers `_acc` rename
    let src_loop_no_upd = "f(n: int) -> int {\n\
                             r = loop i {\n\
                               initial acc = 0;\n\
                               initial .s = 0;\n\
                               while i < n;\n\
                               s' = s + i;\n\
                             };\n\
                             r.s\n\
                           }";
    let renamed_loop = apply_unused_repair(src_loop_no_upd, 0, 1)?;
    assert!(
        renamed_loop.contains("initial _acc = 0;"),
        "got: {renamed_loop}"
    );
    assert!(unused_diags(&check_dot(&renamed_loop)).is_empty());

    // Unused local indexed family (even with self-reference dp[i - 1] and boundary)
    let src_idx = "f(n: int) -> int {\n\
                     dp[i in 0..<n] = if i == 0 { 0 } else { dp[i - 1] + 1 } with dp[-1] = 0;\n\
                     n\n\
                   }";
    let typed_idx = check_dot(src_idx);
    let warns_idx = unused_diags(&typed_idx);
    assert_eq!(warns_idx.len(), 1, "got {warns_idx:?}");
    assert!(warns_idx[0].headline.contains("dp"));
    let fixed_idx = apply_unused_repair(src_idx, 0, 1)?;
    assert_clean_dot(&fixed_idx);

    // Unused local helper function (self-recursive + capturing outer local + internal helper)
    let src_fn = "f(x: int) -> int {\n\
                    cap = x + 1;\n\
                    helper(n: int) -> int {\n\
                      step = n + cap;\n\
                      if n <= 0 { step } else { helper(n - 1) }\n\
                    }\n\
                    x\n\
                  }";
    let typed_fn = check_dot(src_fn);
    assert_no_errors(&typed_fn, src_fn);
    let warns_fn = unused_diags(&typed_fn);
    assert_eq!(
        warns_fn.len(),
        2,
        "expected cap + helper (not step), got {warns_fn:?}"
    );
    assert!(warns_fn.iter().any(|w| w.headline.contains("cap")));
    assert!(warns_fn.iter().any(|w| w.headline.contains("helper")));
    assert!(!warns_fn.iter().any(|w| w.headline.contains("step")));
    let helper_warn = warns_fn
        .iter()
        .find(|w| w.headline.contains("helper"))
        .ok_or("missing helper warning")?;
    assert!(
        !helper_warn
            .repairs
            .iter()
            .any(|r| r.description.contains("`.helper`"))
    );

    // Mutually recursive unused local helper functions both warn
    let src_mutrec = "f(x: int) -> int {\n\
                        even(n: int) -> bool = if n == 0 { true } else { odd(n - 1) };\n\
                        odd(n: int) -> bool = if n == 0 { false } else { even(n - 1) };\n\
                        x\n\
                      }";
    let typed_mr = check_dot(src_mutrec);
    assert_no_errors(&typed_mr, src_mutrec);
    assert_eq!(unused_diags(&typed_mr).len(), 2);

    // Overloaded local helper: only the uncalled overload warns!
    let src_over = "f(x: int) -> int {\n\
                      over(a: int) -> int = a + 1;\n\
                      over(a: Utf8String) -> int = a.len();\n\
                      over(x)\n\
                    }";
    let typed_ov = check_dot(src_over);
    assert_no_errors(&typed_ov, src_over);
    let warns_ov = unused_diags(&typed_ov);
    assert_eq!(
        warns_ov.len(),
        1,
        "only uncalled overload should warn: {warns_ov:?}"
    );

    // Unused closure capturing outer local
    let src_cb = "f(x: int) -> int { cap = x + 1; cb = (y: int) -> y + cap; x }";
    let typed_cb = check_dot(src_cb);
    assert_no_errors(&typed_cb, src_cb);
    let warns_cb = unused_diags(&typed_cb);
    assert_eq!(warns_cb.len(), 2, "expected cap + cb, got {warns_cb:?}");
    Ok(())
}

#[test]
fn discarded_non_empty_expr_stmts_and_writes_external_repairs() -> TestRes {
    // Pure arithmetic expression statement `x + 1;` -> warns with `_ = ` and remove repairs
    let src_arith = "f(x: int) -> int { x + 1; x }";
    let typed_ar = check_dot(src_arith);
    let warns_ar = unused_diags(&typed_ar);
    assert_eq!(warns_ar.len(), 1, "got {warns_ar:?}");
    let fixed_ar = apply_unused_repair(src_arith, 0, 0)?;
    assert!(fixed_ar.contains("_ = x + 1;"), "got: {fixed_ar}");
    assert_clean_dot(&fixed_ar);

    // Pure discarded expression statement `compute(4);` -> `_ = ` AND remove repairs
    let src_pure = "compute(x: int) -> int = x * 2;\n\
                    main(m) { compute(4); m.stdout <- \"hi\"; }";
    let typed_pure = check_dot(src_pure);
    assert_no_errors(&typed_pure, src_pure);
    let warns_pure = unused_diags(&typed_pure);
    assert_eq!(warns_pure.len(), 1, "got {warns_pure:?}");
    assert_eq!(
        warns_pure[0].repairs.len(),
        2,
        "got {:?}",
        warns_pure[0].repairs
    );

    let discarded = apply_unused_repair(src_pure, 0, 0)?;
    assert!(discarded.contains("_ = compute(4);"), "got: {discarded}");
    assert_clean_dot(&discarded);

    let removed = apply_unused_repair(src_pure, 0, 1)?;
    assert!(!removed.contains("compute(4)"), "got: {removed}");
    assert_clean_dot(&removed);

    // Value-returning effect call `write_res(m);` -> ONLY `_ = ` repair (NO remove)
    let src_eff = "write_res(m) -> int { m.stdout <- \"w\"; 1 }\n\
                   main(m) { write_res(m); m.stdout <- \"done\"; }";
    let typed_eff = check_dot(src_eff);
    assert_no_errors(&typed_eff, src_eff);
    let warns_eff = unused_diags(&typed_eff);
    assert_eq!(warns_eff.len(), 1, "got {warns_eff:?}");
    assert_eq!(
        warns_eff[0].repairs.len(),
        1,
        "writesExternal expr stmt must NOT offer removal: {:?}",
        warns_eff[0].repairs
    );
    let fixed_eff = apply_unused_repair(src_eff, 0, 0)?;
    assert!(fixed_eff.contains("_ = write_res(m);"), "got: {fixed_eff}");
    assert_clean_dot(&fixed_eff);

    // Value-returning failure-union call `try_write(m);` -> warns
    let src_union = "try_write(m, ok: bool) -> int | #ioError {\n\
                       m.stdout <- \"w\";\n\
                       if ok { 1 } else { #ioError }\n\
                     }\n\
                     main(m) { try_write(m, true); m.stdout <- \"end\"; }";
    let typed_u = check_dot(src_union);
    let warns_u = unused_diags(&typed_u);
    assert_eq!(warns_u.len(), 1, "got {warns_u:?}");

    // Unused local whose RHS has `writesExternal`: warns on binding, must NOT offer
    // removal, and its argument `payload` IS consumed by the live external write
    let src_eff_bind = "write_val(m, v: int) -> int { m.stdout <- v; 1 }\n\
                        main(m) { payload = 7; status = write_val(m, payload); m.stdout <- \"ok\"; }";
    let typed_eb = check_dot(src_eff_bind);
    assert_no_errors(&typed_eb, src_eff_bind);
    let warns_eb = unused_diags(&typed_eb);
    assert_eq!(
        warns_eb.len(),
        1,
        "only status should warn, got {warns_eb:?}"
    );
    assert!(warns_eb[0].headline.contains("status"));
    assert!(
        !warns_eb[0]
            .repairs
            .iter()
            .any(|r| r.description.contains("remove")),
        "writesExternal binding must not offer remove: {:?}",
        warns_eb[0].repairs
    );
    Ok(())
}

#[test]
fn dead_branch_only_reads_and_shadowing_still_warn() {
    // Read ONLY inside statically dead `if false { x }` branch -> still warns
    let src_dead_if = "f(n: int) -> int { x = n + 1; if false { x } else { n } }";
    let typed = check_dot(src_dead_if);
    assert_no_errors(&typed, src_dead_if);
    let warns = unused_diags(&typed);
    assert_eq!(warns.len(), 1, "got {warns:?}");
    assert!(warns[0].headline.contains('x'));

    // Read ONLY inside short-circuit pruned `false && x > 0` and `true || x > 0`
    let src_dead_and = "f(n: int) -> bool { x = n + 1; false && x > 0 }";
    assert_eq!(unused_diags(&check_dot(src_dead_and)).len(), 1);
    let src_dead_or = "f(n: int) -> bool { x = n + 1; true || x > 0 }";
    assert_eq!(unused_diags(&check_dot(src_dead_or)).len(), 1);

    // Read ONLY inside unreachable match arm or guard-pruned arm
    let src_dead_match = "f(n: int, k: int) -> int { x = n + 1; match k { _ -> n, 0 -> x } }";
    assert_eq!(unused_diags(&check_dot(src_dead_match)).len(), 1);

    // Read ONLY inside disjoint else handler on infallible base
    let src_dead_else = "pure_fn(n: int) -> int = n + 1;\n\
                         f(n: int) -> int { x = n + 2; pure_fn(n) else #bad -> x }";
    assert_eq!(unused_diags(&check_dot(src_dead_else)).len(), 1);

    // Local declared AND used inside dead branch `if false { ... }` -> silent
    let src_inside_dead = "f(n: int) -> int { if false { tmp = n + 1; tmp } else { n } }";
    assert_clean_dot(src_inside_dead);

    // Shadowing: inner `x` is read, outer `x` is NOT read -> outer `x` MUST warn
    let src_shadow = "f(n: int) -> int {\n\
                        x = n + 1;\n\
                        y = { x = n + 2; x * 3 };\n\
                        y\n\
                      }";
    let typed_sh = check_dot(src_shadow);
    assert_no_errors(&typed_sh, src_shadow);
    let warns_sh = unused_diags(&typed_sh);
    assert_eq!(
        warns_sh.len(),
        1,
        "outer shadowed `x` must warn: {warns_sh:?}"
    );
    assert!(warns_sh[0].headline.contains('x'));
}

#[test]
fn sourceless_check_unit_and_legacy_mode_behave_cleanly() {
    // Checking without raw source text still emits W_UNUSED_VALUE with fallback repair
    let src = "f(x: int) -> int { tmp = x + 1; x }";
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed_nosrc = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::DOT_ASSIGN,
    );
    let warns = unused_diags(&typed_nosrc);
    assert_eq!(warns.len(), 1, "got {warns:?}");
    assert_eq!(warns[0].repairs.len(), 1);

    // Legacy mode (`CheckConfig::UNIFORM_BLOCKS`) emits zero W_UNUSED_VALUE
    let legacy_src = "compute(x: int) -> int = x * 2;\n\
                      f(x: int) -> int { local tmp = compute(x); x }";
    let typed_leg = check_legacy(legacy_src);
    assert_no_errors(&typed_leg, legacy_src);
    assert!(
        unused_diags(&typed_leg).is_empty(),
        "legacy mode must not emit W_UNUSED_VALUE"
    );
}

#[test]
fn advanced_constructs_puns_loops_facets_annots_and_sinks() -> TestRes {
    // Punned record field `{ v:, k: 1 }`, punned call arg `take(v:)`, IIFE, default params,
    // annotated expressions, WithFacet, map & set display, and post-loop `::frames[0]` read.
    let positive = [
        "take(v: int) -> int = v;\n\
         @ensure(x >= 0)\n\
         f(x: int = 1) -> int {\n\
           v = x + 1;\n\
           rec = { v:, k: 1 };\n\
           cb = (y: int = v) -> y + 1;\n\
           iife = ((z: int) -> z + rec.k)(take(v:));\n\
           mp = { \"a\" -> iife };\n\
           st = { v, iife };\n\
           _ = (mp, st);\n\
           @checked (cb(1) + iife)\n\
         }",
        // Post-loop `::frames[0].p` + indexed initial + break + Form 3 loop return
        "f(n: int) -> int {\n\
           walk = loop t {\n\
             initial .p = 0;\n\
             while t < n;\n\
             if t > 10 { break; };\n\
             p' = t + 1;\n\
           };\n\
           walk::frames[0].p else #notFound -> 0\n\
         }",
        // Form 3 loop body with explicit `return` + unused local must not offer `.`
        "f(n: int) -> int {\n\
           loop t {\n\
             initial s = 0;\n\
             while t < n;\n\
             s' = s + t;\n\
             return s;\n\
           }\n\
         }",
        // Loop with indexed initial (primary + secondary boundary) and primed keyed push
        "f(n: int) -> int {\n\
           r = loop t {\n\
             initial .a[0] = 0;\n\
             initial a[1] = 1;\n\
             while t < n;\n\
             a'[t + 2] <- t;\n\
           };\n\
           r.a[0] else #notFound -> 0\n\
         }",
        // Void sink calls `emit(x);`, `s.send(1);`, `print("hi");`, Form 0 method & overload
        "struct Sink { v: int }\n\
         Sink.send_v(m) { m.stdout <- this.v; }\n\
         put(m, x: int) { m.stdout <- x; }\n\
         put(m, s: Utf8String) { m.stdout <- s; }\n\
         f(xs: [int], s: Sink, m, idx: int) {\n\
           for x in xs { emit(x); };\n\
           s.send(1);\n\
           print(\"hi\");\n\
           s.send_v(m);\n\
           put(m, idx);\n\
           m.stdout[idx] <- \"k\";\n\
           @checked m.stdout <- \"ok\";\n\
         }\n\
         top_out[0] <- \"init\";",
        // Nested struct default reads outer local; `with pull()` facet expr; non-frames facet
        "f(x: int) -> int {\n\
           d = x + 1;\n\
           struct LocalBox { v: int = d }\n\
           b = LocalBox(v: d);\n\
           clk = b.v with pull();\n\
           _ = target::has_intrinsic;\n\
           clk\n\
         }",
        // Sentinel-free `until` loop exposing `.acc'`
        "f(n: int) -> int {\n\
           r = loop i {\n\
             .acc' = i + 1;\n\
             until i >= n;\n\
           };\n\
           r.acc'\n\
         }",
    ];
    for src in positive {
        let typed = check_dot(src);
        let warns = unused_diags(&typed);
        assert!(
            warns.is_empty(),
            "expected zero W_UNUSED_VALUE for:\n{src}\ngot: {warns:?}"
        );
    }

    // Mutating method call on an UNUSED private loop variable `arr[idx]*.relax()`
    // must NOT falsely mark `arr` used, and multi-target `tmp, acc' = ...;` on unused
    // `initial acc` must suppress destructive removal of `initial acc`.
    let src_mut_loop = "step(a: int) -> (int, int) = (a, a + 1);\n\
                        f(n: int) -> int {\n\
                          r = loop i {\n\
                            initial arr = [0, 1];\n\
                            initial acc = 0;\n\
                            initial .s = 0;\n\
                            while i < n;\n\
                            arr[0]*.relax();\n\
                            tmp, acc' = step(acc);\n\
                            s' = s + i;\n\
                          };\n\
                          r.s\n\
                        }";
    let typed_ml = check_dot(src_mut_loop);
    let warns_ml = unused_diags(&typed_ml);
    assert!(
        warns_ml.iter().any(|w| w.headline.contains("arr")),
        "unused mutated loop state `arr` must warn: {warns_ml:?}"
    );
    let acc_warn = warns_ml
        .iter()
        .find(|w| w.headline.contains("acc"))
        .ok_or("missing acc warning")?;
    assert!(
        !acc_warn
            .repairs
            .iter()
            .any(|r| r.description.contains("remove")),
        "multi-target updated `acc` must not offer removal: {:?}",
        acc_warn.repairs
    );

    // Unused annotated indexed def `@checked dp[i in 0..<n] = i;` and
    // unused non-`@log` annotated expr stmt `@checked compute(1);`
    let src_annots = "compute(x: int) -> int = x * 2;\n\
                      f(n: int) -> int {\n\
                        @checked dp[i in 0..<n] = i;\n\
                        @checked compute(1);\n\
                        n\n\
                      }";
    let typed_an = check_dot(src_annots);
    let warns_an = unused_diags(&typed_an);
    assert_eq!(
        warns_an.len(),
        2,
        "expected dp + compute(1), got {warns_an:?}"
    );

    // Unused private loop state with primed push `buf'[i] <- i;`
    let src_ppush = "f(n: int) -> int {\n\
                       r = loop i {\n\
                         initial buf[0] = 0;\n\
                         initial .s = 0;\n\
                         while i < n;\n\
                         buf'[i + 1] <- i;\n\
                         s' = s + i;\n\
                       };\n\
                       r.s\n\
                     }";
    let typed_pp = check_dot(src_ppush);
    assert!(
        unused_diags(&typed_pp)
            .iter()
            .any(|w| w.headline.contains("buf")),
        "unused primed-pushed `buf` must warn"
    );

    // Local port binding pushed via `p <- "hi";` counts as consumed
    let src_lport = "main(m) { p = m.stdout; p <- \"hi\"; }";
    let typed_lp = check_dot(src_lport);
    assert!(
        unused_diags(&typed_lp).is_empty(),
        "local port pushed via `p <- ...` must be silent: {:?}",
        unused_diags(&typed_lp)
    );

    // Additional edge coverage: top-level & block-local type alias, UFCS field property,
    // annotated exposed indexed def, writesExternal inside initial/indexed/primed-push,
    // explicit unit-returning call, void single/overloaded fallbacks, nested field mut-call,
    // non-frames facet field access, and ack-push.
    let src_edges = "type MyInt = int;\n\
                     write_v(m, v: int) -> int { m.stdout <- v; v }\n\
                     noop() -> () = ();\n\
                     one_void(m, x: int) { m.stdout <- x; }\n\
                     put_v(m, x: int) { m.stdout <- x; }\n\
                     put_v(m, s: Utf8String) { m.stdout <- s; }\n\
                     f(m, n: MyInt) {\n\
                       type LocalT = int;\n\
                       prop(a: LocalT) -> int = a + 1;\n\
                       _ = n.prop;\n\
                       _ = n.missing_m(1);\n\
                       _ = n::other.fld;\n\
                       noop();\n\
                       @checked .ok_dp[i in 0..<n] = write_v(m, i);\n\
                       ack = m.stdout <- \"ack\";\n\
                       _ = loop t {\n\
                         initial acc = write_v(m, 0);\n\
                         initial buf[0] = 0;\n\
                         initial holder = { items: [0, 1] };\n\
                         initial .s = 0;\n\
                         while t < n;\n\
                         acc' = acc + 1;\n\
                         holder.items[0]*.relax();\n\
                         buf'[t + 1] <- write_v(m, t);\n\
                         s' = s + t;\n\
                       };\n\
                       one_void(m);\n\
                       put_v(m, true);\n\
                       println(\"hi\");\n\
                     }";
    let typed_ed = check_dot(src_edges);
    let warns_ed = unused_diags(&typed_ed);
    assert!(
        warns_ed.iter().any(|w| w.headline.contains("acc")),
        "unused writesExternal initial `acc` must still warn: {warns_ed:?}"
    );
    assert!(
        warns_ed.iter().any(|w| w.headline.contains("holder")),
        "unused field-mutated `holder` must still warn: {warns_ed:?}"
    );
    assert!(
        !warns_ed.iter().any(|w| w.headline.contains("ok_dp")),
        "annotated exposed `.ok_dp` must stay silent: {warns_ed:?}"
    );
    assert!(
        !warns_ed.iter().any(|w| w.headline.contains("prop")),
        "UFCS property `prop` must count as used: {warns_ed:?}"
    );
    Ok(())
}

#[test]
fn large_4000_binding_chain_is_linear_and_stack_safe() {
    const N: usize = 4_000;
    let mut src = String::with_capacity(N * 24 + 128);
    src.push_str("chain(x: int) -> int {\n  v0 = x + 1;\n");
    for i in 1..N {
        src.push_str(&format!("  v{i} = v{} + 1;\n", i - 1));
    }
    src.push_str("  unused_leaf = v0 + 1;\n");
    src.push_str(&format!("  v{}\n}}\n", N - 1));

    let typed = check_dot(&src);
    assert_no_errors(&typed, &src);
    let warns = unused_diags(&typed);
    assert_eq!(
        warns.len(),
        1,
        "expected only unused_leaf to warn, got {}",
        warns.len()
    );
    assert!(warns[0].headline.contains("unused_leaf"));
}
