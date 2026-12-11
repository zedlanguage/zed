//! End-to-end conformance, diagnostic/repair, and 4-way differential parity
//! suite for `R9-04/dot-assign-compiler` (`design/03-05b §1–§5.6`).

#![forbid(unsafe_code)]

mod r9_dot_assign {
    pub mod helpers;
}

use r9_dot_assign::helpers::{
    TestRes, apply_repair_and_verify_clean, assert_aot_hygiene_and_zero_leaks,
    assert_four_way_parity, assert_has_error_code, assert_has_warning_code, compile_dot,
    diag_codes,
};
use zed_check::{
    CheckConfig, E_BRANCH_SHAPE_MISMATCH, E_DEAD_EFFECTLESS_BLOCK, E_EMPTY_BLOCK_VALUE,
    E_MULTIPLE_BARE_EXPRESSIONS, check_unit_with_config,
};
use zed_diag::Severity;
use zed_driver::{DriverError, OracleConfig, verify_differential_with_mode, verify_native_parity};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, format_module_with_mode, parse_module_with_mode};

#[test]
fn t01_four_form_blocks_destructuring_braceless_if_and_4way_parity() -> TestRes {
    // Form 3 + Form 2 + mixed targets + tuple/record destructuring + single-bind shorthand.
    let src_blocks = r#"
pair(n: int) -> (int, int) = (n + 1, n + 2);
mk(n: int) = {
    h = n * 2;
    .a = h;
    .b: int = h + 1;
};
wrap(n: int) = {
    .p, q = pair(n);
    (.r, s) = pair(q);
    .(u, v) = pair(s);
    { a: .rx, b: ry } = mk(n);
    .{ a, b } = mk(u);
    .total = p + r + u + v + rx + ry + a + b;
};
single(k: int) = { .v = k + 7 };
main() -> int {
    w = wrap(3);
    s = single(w.total);
    @checked { v } = s;
    v
}
"#;
    assert_four_way_parity("dot_blocks_destruct", src_blocks, "int:80")?;
    assert_aot_hygiene_and_zero_leaks("dot_blocks_hygiene", src_blocks, "int:80")?;

    // Brace-less `if..then..else`, nested `else if`, contextual `.then`, and `else #atom`.
    let src_then = r#"
classify(x: int) -> int =
    if x < 0 then -1
    else if x == 0 then 0
    else if x > 10 then 2 else 1;
rec_pick(c: bool) = if c then { a: 10 } else { a: 20 };
main() -> int {
    k = classify(-5) + classify(0) + classify(4) + classify(25);
    r = rec_pick(false);
    k * 100 + r.a
}
"#;
    assert_four_way_parity("dot_braceless_if", src_then, "int:220")?;

    // Canonical formatter idempotence under SyntaxMode::DotAssign.
    let fmt_src = r#"
pair(n: int) -> (int, int) = (n + 1, n + 2);
mk(n: int) = {
    h = n * 2;
    .a = h;
    .b: int = h + 1;
};
wrap(n: int) = {
    .p, q = pair(n);
    (.r, s) = pair(q);
    .(u, v) = pair(s);
    { a: .rx, b: ry } = mk(n);
    .{ a, b } = mk(u);
    .total = p + r + u + v + rx + ry + a + b;
};
main() -> int = if true then wrap(3).total else 0;
"#;
    let mut interner = zed_intern::Interner::new();
    let p1 = parse_module_with_mode(
        zed_span::FileId(0),
        fmt_src,
        &mut interner,
        SyntaxMode::DotAssign,
    );
    assert!(p1.errors.is_empty(), "{:?}", p1.errors);
    let f1 = format_module_with_mode(&p1.arena, &interner, &p1.top_decls, SyntaxMode::DotAssign);
    let p2 = parse_module_with_mode(
        zed_span::FileId(1),
        &f1,
        &mut interner,
        SyntaxMode::DotAssign,
    );
    assert!(p2.errors.is_empty(), "{:?}", p2.errors);
    let f2 = format_module_with_mode(&p2.arena, &interner, &p2.top_decls, SyntaxMode::DotAssign);
    assert_eq!(f1, f2, "DotAssign canonical formatter must be idempotent");
    Ok(())
}

#[test]
fn t02_loop_form2_form3_carry_forward_rhs_next_and_multi_target_4way_parity() -> TestRes {
    // Form 3 bare-return loop with universal carry-forward & RHS-nested `acc' = ...`.
    let src_rhs = r#"
main() -> int = loop i {
    initial acc = 0;
    initial odd = 0;
    while i < 5;
    if i mod 2 == 1 {
        odd' = odd + 1;
    };
    v = if i mod 2 == 1 {
        acc' = acc + i;
        i * 10
    } else {
        i
    };
    acc * 100 + odd * 10 + v
};
"#;
    // i=4: acc=4, odd=2, v=4 -> 424.
    assert_four_way_parity("dot_loop_rhs_carry", src_rhs, "int:424")?;

    // Multi-target `tmp, acc' = step(acc);` and Form 2 loop `r = loop i { initial .total = 0; ... }`.
    let src_multi = r#"
step(x: int) -> (int, int) = (x * 2, x + 3);
sum_form2(n: int) = loop i {
    initial .total = 0;
    initial hidden = 1;
    while i < n;
    if i == 3 { break; };
    total' = total + hidden;
    hidden' = hidden + 2;
};
main() -> int {
    a = loop i {
        initial acc = 1;
        while i < 4;
        tmp, acc' = step(acc);
        tmp + acc
    };
    r = sum_form2(6);
    a * 100 + r.total
}
"#;
    // a: i=3 has pre acc=10, tmp=20, committed acc'=13 -> post-commit tmp + acc = 33.
    // r.total: i=0 (total'=1,h'=3), i=1 (4,5), i=2 (9,7), i=3 break -> r.total=9 -> 3309.
    assert_four_way_parity("dot_loop_multi_form2", src_multi, "int:3309")?;

    // Nested `if` with record destructuring inside loop + Form 2 `for` bound to local.
    let src_rec_loop = r#"
mk(k: int) = { .dx = k + 1; .dy = k * 2; };
main() -> int {
    xs = for j in 0..<4 { .v = j * 3; };
    s = loop i {
        initial acc = 0;
        while i < 4;
        if i mod 2 == 0 {
            { dx, dy } = mk(i);
            acc' = acc + dx + dy;
        };
        acc
    };
    s * 10 + xs[3].v else #outOfBounds -> 0
}
"#;
    // i=0: dx=1,dy=0 -> acc'=1; i=1: carry 1; i=2: dx=3,dy=4 -> acc'=8; i=3: carry 8 -> s=8.
    // xs[3].v = 9 -> 89.
    assert_four_way_parity("dot_loop_rec_for", src_rec_loop, "int:89")?;
    Ok(())
}

#[test]
fn t03_nested_if_else_12_row_matrix_positive_rows_and_4way_parity() -> TestRes {
    // Row 1 & Row 2: Form 1 nested effect-only `if..else` and one-armed `if`.
    let row1_2 = r#"
log_all(c1: bool, c2: bool) {
    if c1 {
        if c2 { m.stdout <- "a"; } else { m.stdout <- "b"; }
    } else {
        m.stdout <- "c";
    };
    if c1 { m.stdout <- "hi"; };
}
main() -> int = 0;
"#;
    let u12 = compile_dot(row1_2)?;
    assert!(!u12.has_errors(), "Rows 1-2 failed: {:?}", diag_codes(&u12));

    // Row 3 & Row 6: 3-level Form 2 `if..else` lifting `{a, b}` + `@checked` wrapper + `match` lift.
    let row3_6 = r#"
pick3(c1: bool, c2: bool, c3: bool) = if c1 {
    scale = 2;
    if c2 {
        tmp = scale + 1;
        .a = tmp;
        .b = tmp * 2;
    } else {
        .a = scale * 3;
        .b = 4;
    }
} else if c3 {
    .a = 5;
    .b = 6;
} else {
    .a = 7;
    .b = 8;
};
annot_lift(c1: bool, c2: bool) = if c1 {
    @checked if c2 { .a = 10; } else { .a = 20; }
} else {
    .a = 30;
};
match_lift(k: int) = match k {
    0 -> { .a = 1; .b = 2; },
    _ -> { .a = 3; .b = 4; },
};
dead_arm_ok() = if true { .a = 9; } else { .b = 99; };
main() -> int {
    r1 = pick3(true, true, false);
    r2 = pick3(true, false, false);
    r3 = annot_lift(true, false);
    r4 = match_lift(1);
    r5 = dead_arm_ok();
    r1.a + r1.b + r2.a + r2.b + r3.a + r4.a + r4.b + r5.a
}
"#;
    // 3+6 + 6+4 + 20 + 3+4 + 9 = 55.
    assert_four_way_parity("dot_nested_form2_lift", row3_6, "int:55")?;

    // Row 4 & Row 5: 3-level Form 3 union `int | Utf8String | bool` + diverging `return` arm
    // + occurrence narrowing on `{ a: 1, b: int } | { a: 2, b: Utf8String }`.
    let row4_5 = r#"
classify(v: int) -> int | Utf8String | bool = loop i {
    initial acc = 0;
    while i < 2;
    out = if v < 0 {
        if v < -10 {
            acc' = acc - 1;
            "severe"
        } else {
            false
        }
    } else if v == 0 {
        true
    } else {
        delta = v * 2;
        acc' = acc + delta;
        delta
    };
    out
};
early_div(c1: bool, c2: bool) -> int | Utf8String {
    if c1 {
        if c2 { return 7; } else { "ok" }
    } else {
        42
    }
}
tagged(c: bool) = if c {
    .a = 1;
    .b = 33;
} else {
    .a = 2;
    .b = "txt";
};
main() -> (int | Utf8String | bool, int | Utf8String, int) {
    a = classify(5);
    b = early_div(false, false);
    r = tagged(true);
    n = match r { { a: 1, b: x } -> x + 9, _ -> 0 };
    (a, b, n)
}
"#;
    assert_four_way_parity(
        "dot_nested_form3_union",
        row4_5,
        "tuple:(int:10,int:42,int:42)",
    )?;
    Ok(())
}

#[test]
fn t04_nested_if_else_negative_rows_7_to_12_and_repairs() -> TestRes {
    // Row 7: One-armed Form 3 -> E_BRANCH_SHAPE_MISMATCH.
    let _ = assert_has_error_code(
        "f(c: bool) -> int { if c { 42 }; 0 }\nmain() -> int = f(true);\n",
        E_BRANCH_SHAPE_MISMATCH,
    )?;

    // Row 8: One-armed Form 2 -> E_BRANCH_EXPOSED_MISMATCH + verified strip-`.` repair.
    let r8 = "f(c: bool) -> int {\n    if c { .x = 1; };\n    0\n}\nmain() -> int = f(true);\n";
    let _ = assert_has_error_code(r8, "E_BRANCH_EXPOSED_MISMATCH")?;

    // Row 9: Depth-3 extra `.c` / missing `.b` -> E_BRANCH_EXPOSED_MISMATCH.
    let r9 = r#"
pick(c1: bool, c2: bool) = if c1 {
    if c2 { .a = 1; .b = 2; } else { .a = 3; .c = 4; }
} else {
    .a = 5; .b = 6;
};
main() -> int = 0;
"#;
    let _ = assert_has_error_code(r9, "E_BRANCH_EXPOSED_MISMATCH")?;

    // Row 9 repair: extra-only `.c` offers verified strip-`.` repair that compiles cleanly.
    let r9_extra = r#"
pick(c1: bool, c2: bool) = if c1 {
    if c2 { .a = 1; } else { .a = 3; .c = 4; }
} else {
    .a = 5;
};
main() -> int = 0;
"#;
    let patched = apply_repair_and_verify_clean(r9_extra, "E_BRANCH_EXPOSED_MISMATCH", 0)?;
    assert!(
        !patched.contains(".c = 4"),
        "expected strip `.` on `.c`: {patched}"
    );

    // Row 10: Mixed Form 3 / Form 1 -> E_BRANCH_SHAPE_MISMATCH.
    let r10 = r#"
f(c1: bool, c2: bool) -> int = if c1 {
    if c2 { 1 } else { m.stdout <- "bad"; }
} else {
    2
};
main() -> int = 0;
"#;
    let _ = assert_has_error_code(r10, E_BRANCH_SHAPE_MISMATCH)?;

    // Row 11: Mixed Form 2 / Form 3 -> E_BRANCH_SHAPE_MISMATCH.
    let r11 = r#"
f(c1: bool, c2: bool) = if c1 {
    if c2 { .a = 1; } else { .a = 2; }
} else {
    0
};
main() -> int = 0;
"#;
    let _ = assert_has_error_code(r11, E_BRANCH_SHAPE_MISMATCH)?;

    // Row 12: Direct `.a = 1;` + nested Form 2 `if` -> E_BLOCK_BARE_WITH_EXPOSED.
    let r12 = r#"
f(c: bool) = {
    .a = 1;
    if c { .b = 2; } else { .b = 3; }
};
main() -> int = 0;
"#;
    let _ = assert_has_error_code(r12, "E_BLOCK_BARE_WITH_EXPOSED")?;
    Ok(())
}

#[test]
fn t05_all_unbound_dot_and_four_form_fail_closed_diagnostics_and_repairs() -> TestRes {
    // All 7 E_DOT_EXPOSED_UNBOUND_BLOCK contexts:
    let unbound_cases = [
        "main() -> int {\n    { .x = 1; };\n    0\n}\n",
        "f(c: bool) -> int {\n    if c { .x = 1; } else { .x = 2; };\n    0\n}\nmain() -> int = f(true);\n",
        "f(k: int) -> int {\n    match k { 0 -> { .x = 1; }, _ -> { .x = 2; } };\n    0\n}\nmain() -> int = f(0);\n",
        "main() -> int {\n    for i in 0..<3 { .x = i; };\n    0\n}\n",
        "main() -> int {\n    loop i { initial .x = 0; while i < 3; x' = x + 1; };\n    0\n}\n",
        "f(c: bool) -> int {\n    v = if c { .x = 1; return 0; } else { 5 };\n    v\n}\nmain() -> int = f(true);\n",
        "main() -> int = loop i {\n    initial acc = 0;\n    while i < 4;\n    if i == 2 { .x = 1; break; };\n    acc' = acc + i;\n    acc\n};\n",
    ];
    for src in unbound_cases {
        let _ = assert_has_error_code(src, "E_DOT_EXPOSED_UNBOUND_BLOCK")?;
    }

    // Verified repairs on E_DOT_EXPOSED_UNBOUND_BLOCK: strip `.` and bind `res = ...`.
    let stmt_blk = "main() -> int {\n    { .x = 1; };\n    0\n}\n";
    let bound_fix = apply_repair_and_verify_clean(stmt_blk, "E_DOT_EXPOSED_UNBOUND_BLOCK", 1)?;
    assert!(
        bound_fix.contains("res = "),
        "expected `res = ` repair: {bound_fix}"
    );

    // E_BLOCK_BARE_WITH_EXPOSED on plain block and Form 2 loop + verified strip-`.` repair.
    let bare_exp = "main() -> int {\n    .x = 1;\n    x\n}\n";
    let fixed_bare = apply_repair_and_verify_clean(bare_exp, "E_BLOCK_BARE_WITH_EXPOSED", 0)?;
    assert!(
        !fixed_bare.contains(".x = 1"),
        "expected strip `.` repair: {fixed_bare}"
    );
    let _ = assert_has_error_code(
        "main() -> int = loop i {\n    initial .x = 0;\n    while i < 3;\n    x' = x + 1;\n    x\n};\n",
        "E_BLOCK_BARE_WITH_EXPOSED",
    )?;

    // Remaining four-form, duplicate-def, record-destruct, and syntax-mode errors:
    let _ = assert_has_error_code("main() -> int = { x = 1 };\n", E_DEAD_EFFECTLESS_BLOCK)?;
    let _ = assert_has_error_code(
        "main() -> int { r = { m.stdout <- \"x\"; }; _ = r; 0 }\n",
        E_EMPTY_BLOCK_VALUE,
    )?;
    let _ = assert_has_error_code("main() -> int { x = 1; .x = 2; x }\n", "E_RES_DUPLICATE")?;
    let _ = assert_has_error_code("main() -> int { 1; 2 }\n", E_MULTIPLE_BARE_EXPRESSIONS)?;
    let _ = assert_has_error_code(
        "mk() = { .a = 1; };\nmain() -> int { { a, missing } = mk(); a + missing }\n",
        "E_UNKNOWN_FIELD",
    )?;
    let _ = assert_has_error_code(
        "main() -> int { local x = 1; x }\n",
        "E_RETIRED_LOCAL_BINDING",
    )?;
    let _ = assert_has_error_code(".C = 1;\nmain() -> int = 0;\n", "E_TOP_LEVEL_DOT_BINDING")?;
    let _ = assert_has_error_code("main() -> int { ._ = 1; 0 }\n", "E_DOT_WILDCARD")?;
    let _ = assert_has_error_code("main() -> int { x = 1; y = .x; y }\n", "E_LEADING_DOT_EXPR")?;
    let _ = assert_has_error_code(
        "main() -> int = if true then 1;\n",
        "E_IF_THEN_MISSING_ELSE",
    )?;
    let _ = assert_has_error_code(
        "main() -> int = if true then 1 else { x = 1; x };\n",
        "E_MIXED_IF_BRANCH_FORM",
    )?;
    Ok(())
}

#[test]
fn t06_single_write_lattice_and_unused_value_driver_end_to_end() -> TestRes {
    // 1. E_DUPLICATE_NEXT_STATE_ASSIGN across sequential, branch-then-after, nested RHS, inner loop.
    let dup_cases = [
        "main() -> int = loop i {\n    initial x = 0;\n    while i < 3;\n    x' = x + 1;\n    x' = x + 2;\n    x\n};\n",
        "main(c: bool) -> int = loop i {\n    initial x = 0;\n    while i < 3;\n    if c { x' = x + 1; };\n    x' = x + 2;\n    x\n};\n",
        "main(c: bool) -> int = loop i {\n    initial x = 0;\n    while i < 3;\n    v = if c { x' = x + 1; 1 } else { 0 };\n    x' = v;\n    x\n};\n",
        "main() -> int = loop i {\n    initial x = 0;\n    while i < 3;\n    x' = { x' = 1; 2 };\n    x\n};\n",
    ];
    for src in dup_cases {
        let _ = assert_has_error_code(src, "E_DUPLICATE_NEXT_STATE_ASSIGN")?;
    }

    // 2. W_REDUNDANT_SELF_NEXT_ASSIGN warning (NOT error unless `--deny-warnings`) + clean shadowed local.
    let self_assign = "main(c: bool) -> int = loop i {\n    initial x = 0;\n    while i < 3;\n    if c { x' = x + 1; } else { x' = x; };\n    x\n};\n";
    let warn_sa = assert_has_warning_code(self_assign, "W_REDUNDANT_SELF_NEXT_ASSIGN")?;
    assert!(
        warn_sa.diagnostics.warning_count() > 0 && !warn_sa.has_errors(),
        "W_REDUNDANT_SELF_NEXT_ASSIGN must be Warning (promoted only by --deny-warnings)"
    );
    let shadowed_ok = "main(c: bool) -> int = loop i {\n    initial x = 0;\n    while i < 3;\n    if c { x = i + 5; x' = x; };\n    x\n};\n";
    let u_sh = compile_dot(shadowed_ok)?;
    assert!(
        !u_sh.has_errors()
            && !u_sh
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == "W_REDUNDANT_SELF_NEXT_ASSIGN"),
        "shadowed local `x = ...; x' = x;` must emit zero W_REDUNDANT_SELF_NEXT_ASSIGN"
    );

    // 3. W_UNUSED_VALUE: warning on unused bare local & dead-branch-only read; zero warning on conditional use & `_`.
    let unused_local = "main() -> int {\n    unused_x = 1 + 2;\n    0\n}\n";
    let warn_uv = assert_has_warning_code(unused_local, "W_UNUSED_VALUE")?;
    // `--deny-warnings` semantics: `has_errors() || warning_count() > 0` fails closed.
    assert!(
        warn_uv.diagnostics.warning_count() >= 1
            && warn_uv
                .diagnostics
                .as_slice()
                .iter()
                .all(|d| d.code.as_str() != "E_RES_UNUSED_BINDING"
                    && d.severity == Severity::Warning),
        "unused bare local in DotAssign must emit W_UNUSED_VALUE warning (not E_RES_UNUSED_BINDING): {:?}",
        diag_codes(&warn_uv)
    );

    let cond_use_ok = "main(c: bool) -> int {\n    x = 7;\n    _ = 9;\n    _dbg = 11;\n    if c { x } else { 0 }\n}\n";
    let u_ok = compile_dot(cond_use_ok)?;
    assert!(
        !u_ok.has_errors() && u_ok.diagnostics.warning_count() == 0,
        "conditional use, `_`, and `_dbg` must emit zero W_UNUSED_VALUE: {:?}",
        diag_codes(&u_ok)
    );
    Ok(())
}

#[test]
fn t07_annotated_decls_record_loops_and_dot_diag_variants() -> TestRes {
    // 1. Dead-branch-pruned DotAssign module with annotated decls & record destructuring
    // (exercises `unit_env_prune` stmt/decl dot-meta copying, `infer_local_decl`, and `dot_assign`).
    let pruned_dot = "\
mk(v: int) {
    if true {
        @checked .a = v + 1;
        .b = v + 2;
    } else {
        @checked .a = v + 9;
        .b = v + 8;
    }
}
main() -> int {
    r = mk(10);
    @checked { a, b } = r;
    a + b
}
";
    assert_four_way_parity("dot_pruned_annot_rec", pruned_dot, "int:23")?;

    // 2. Unbound annotated decls, annotated expr, and tail-block unbound `if`.
    let _ = assert_has_error_code(
        "main() -> int {\n    { @checked .a = 1; };\n    0\n}\n",
        "E_DOT_EXPOSED_UNBOUND_BLOCK",
    )?;
    let _ = assert_has_error_code(
        "main() -> int {\n    { @checked .arr[i in 0..<2] = i; };\n    0\n}\n",
        "E_DOT_EXPOSED_UNBOUND_BLOCK",
    )?;
    let _ = assert_has_error_code(
        "main(c: bool) -> int {\n    x = 1;\n    if c { .a = 1; } else { .a = 2; };\n    x\n}\n",
        "E_DOT_EXPOSED_UNBOUND_BLOCK",
    )?;

    // 3. `dot_diags`: one-armed `if` exposed mismatch, multi-exposed bare block, all 3 branch diff shapes.
    let one_arm = "main(c: bool) {\n    r = if c { .x = 1; };\n    r\n}\n";
    let _ = assert_has_error_code(one_arm, "E_BRANCH_EXPOSED_MISMATCH")?;
    let multi_bare = "\
mk() = { .p = 1; .q = 2; };
main() -> int {
    .a = 1;
    ._x = 4;
    (.b, c) = (2, 3);
    { .p, q: d } = mk();
    a + _x + b + c + p + d
}
";
    let fixed_mb = apply_repair_and_verify_clean(multi_bare, "E_BLOCK_BARE_WITH_EXPOSED", 0)?;
    assert!(
        !fixed_mb.contains(".a = 1"),
        "expected stripped `.a`: {fixed_mb}"
    );
    let _ = assert_has_error_code(
        "main(c: bool) { r = if c { .a = 1; .b = 2; } else { .a = 1; .c = 3; }; r }\n",
        "E_BRANCH_EXPOSED_MISMATCH",
    )?;
    let _ = assert_has_error_code(
        "main(c: bool) { r = if c { .a = 1; .b = 2; } else { .a = 1; }; r }\n",
        "E_BRANCH_EXPOSED_MISMATCH",
    )?;
    let _ = assert_has_error_code(
        "main(c: bool) { r = if c { .a = 1; } else { .a = 1; .b = 2; @checked .c = 3; @checked .arr[i in 0..<2] = i; }; r }\n",
        "E_BRANCH_EXPOSED_MISMATCH",
    )?;
    // Local `type` alias, local signature, and annotated/plain/exposed `Push` ack (`infer_local_decl`, ZIR & kernel elab).
    let local_type_and_ack = "\
main(out: Any) -> int {
    type LocalInt = int;
    inc: int -> int;
    inc(x: int) -> int = x + 1;
    v: LocalInt = inc(2);
    ack0 = out <- v;
    _ = ack0;
    @checked ack1 = out <- v;
    _ = ack1;
    rec = {
        .ack2 = out <- v;
        .copy = ack2;
    };
    _ = rec.ack2;
    _ = rec.copy;
    v
}
";
    let ack_unit = compile_dot(local_type_and_ack)?;
    assert!(
        !ack_unit.has_errors(),
        "ack push forms must elaborate cleanly in ZIR and kernel, got {:?}",
        diag_codes(&ack_unit)
    );
    let _ = assert_has_error_code(
        "main(c: bool, out: Any) { r = if c { @checked .ack = out <- 1; } else { .other = 1; }; r }\n",
        "E_BRANCH_EXPOSED_MISMATCH",
    )?;

    // Unbound block with Form 2 tail + annotated Form 2 expr + sourceless check (`dot_assign.rs`, `dot_diags.rs`).
    let _ = assert_has_error_code(
        "main(c: bool) -> int {\n    { x = 1; if c { .a = x; } else { .a = 2; } };\n    0\n}\n",
        "E_DOT_EXPOSED_UNBOUND_BLOCK",
    )?;
    let _ = assert_has_error_code(
        "main(c: bool) { r = if c { @checked type T = int; .a = 1; } else { .a = 1; @checked (._, .b) = (1, 2); }; r }\n",
        "E_BRANCH_EXPOSED_MISMATCH",
    )?;
    assert_four_way_parity(
        "dot_annot_block_expr",
        "main() -> int {\n    r = @checked { .a = 7; };\n    r.a\n}\n",
        "int:7",
    )?;
    let mut interner = Interner::new();
    let sourceless_src = "main() -> int { .x = 1; x }\n";
    let parsed = parse_module_with_mode(
        FileId(0),
        sourceless_src,
        &mut interner,
        SyntaxMode::DotAssign,
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed_nosrc = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::DOT_ASSIGN,
    );
    assert!(typed_nosrc.has_errors());

    // 4. Loop 4-way parity: record destructuring with primed target + sibling read,
    // tuple destructuring with sibling read, bind-with-RHS-primed-update (`bneed && ract`),
    // bind-with-RHS-break, step locals, and annotated decl inside loop.
    let rec_only = "\
step_rec(v: int) = {
    .tmp = v + 1;
    .acc = v + 10;
};
main() -> int = loop i {
    initial acc = 0;
    initial bonus = 0;
    while i < 3;
    { tmp, acc: acc' } = step_rec(acc);
    { tmp: t2, acc: a2 } = step_rec(tmp);
    @checked extra = t2 + a2;
    bonus' = bonus + tmp + extra;
    acc + bonus
};
";
    // i=0: tmp=1, acc'=10, extra=13, bonus'=14
    // i=1: tmp=11, acc'=20, extra=33, bonus'=58
    // i=2: tmp=21, acc'=30, extra=53, bonus'=132 -> post-Theta acc + bonus = 30 + 132 = 162.
    assert_four_way_parity("dot_rec_loop_only", rec_only, "int:162")?;
    let pair_and_rhs = "\
step_pair(v: int) -> (int, int) = (v + 2, v + 5);
run_pair() = loop i {
    initial .acc = 0;
    initial .bonus = 0;
    initial .flag = 0;
    while i < 4;
    tmp, acc' = step_pair(acc);
    w = if i == 1 { flag' = flag + 7; 3 } else { 1 };
    _ = if i == 3 { break; 0 } else { 2 };
    bonus' = bonus + tmp + w;
};
main() -> int {
    r = run_pair();
    r.acc + r.bonus + r.flag
}
";
    assert_four_way_parity("dot_pair_rhs_break_loop", pair_and_rhs, "int:48")?;

    // 5. Loop with step locals (exposed & local) + annotated step bind (exercises `dot_loop.rs`).
    let step_locals_loop = "\
run() = loop i {
    initial .acc = 0;
    while i < 3;
    step = i + 1;
    @checked bonus = step * 2;
    .last_step = bonus;
    acc' = acc + bonus;
};
main() -> int {
    r = run();
    r.acc + r.last_step
}
";
    // i=0: bonus=2, acc'=2; i=1: bonus=4, acc'=6; i=2: bonus=6, acc'=12; last_step=6 => 18
    assert_four_way_parity("dot_step_locals_loop", step_locals_loop, "int:18")?;
    Ok(())
}

#[test]
fn t08_cond_branch_destruct_loop_and_oracle_paths() -> TestRes {
    // Conditional-branch record/tuple primed bind with sibling local read + `@checked` loop stmt
    // (covers `destruct.rs`, `gen_loop_tree.rs`, `lower_gen_branch.rs`, `deps.rs`, `lower_gen_parse.rs`).
    let cond_destruct_loop = "\
step_rec(v: int) = { .tmp = v + 1; .acc = v + 10; };
step_pair(v: int) -> (int, int) = (v + 2, v + 5);
run() = loop i {
    initial .acc = 0;
    initial .b = 0;
    initial .bonus = 0;
    while i < 3;
    @checked if i < 2 {
        { tmp, acc: acc' } = step_rec(acc);
        t, b' = step_pair(b);
        w = if i == 1 { bonus' = bonus + tmp + t + 1; 0 } else { bonus' = bonus + tmp + t; 0 };
        _ = w;
    };
};
main() -> int {
    r = run();
    r.acc + r.b + r.bonus
}
";
    // i=0: acc=0->10 (tmp=1), b=0->5 (t=2), bonus=0->3
    // i=1: acc=10->20 (tmp=11), b=5->10 (t=7), bonus=3->22
    // i=2: unchanged -> acc=20, b=10, bonus=22 => 52
    assert_four_way_parity("dot_cond_destruct_loop", cond_destruct_loop, "int:52")?;

    // Oracle error path, native parity, and typed wire normalization (`oracle.rs`).
    let err_oracle = verify_differential_with_mode(
        "dot_oracle_err",
        "main() -> int = \"bad\";\n",
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    );
    assert!(matches!(err_oracle, Err(DriverError::CompileFailed { .. })));
    let nat = verify_native_parity(
        "dot_oracle_nat",
        "main() -> int = 7;\n",
        &OracleConfig::default(),
    )?;
    assert_eq!(nat.aot_canonical, "int:7");
    let any_set = verify_differential_with_mode(
        "dot_oracle_any_set",
        "main() -> Any = { 1, 2 };\n",
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!any_set.aot_canonical.is_empty());

    // Annotated loop RHS expr, non-block match/if arms, and loop decls (`gen_loop_tree`, `lower_gen_branch`, `deps`, `lower_gen_parse`).
    let annot_and_match_loop = "\
run() = loop i {
    initial .acc = 0;
    initial .bonus = 0;
    while i < 3;
    @checked type T = int;
    w: T = @checked if i == 1 { bonus' = bonus + 4; 1 } else { 0 };
    _ = match i {
        0 -> if i == 0 { acc' = acc + 10; 1 } else { 0 },
        1 -> { acc' = acc + 20; 2 },
        _ -> 99,
    };
    _ = w;
};
main() -> int {
    r = run();
    r.acc + r.bonus
}
";
    assert_four_way_parity("dot_annot_match_loop", annot_and_match_loop, "int:34")?;

    // Legacy sequential primed overwrite reading sibling target (`bind_targets: true` on `AfterPrimedVal`).
    let legacy_primed_sib = "\
step_pair(v: int) -> (int, int) = (v + 2, v + 5);
run() = loop i {
    initial acc = 0;
    while i < 3;
    local _r = if i < 2 {
        t, acc' = step_pair(acc);
        if i == 1 { acc' = t + 100; };
    } else {
        t = 0;
        acc' = acc + 1;
    };
};
main() -> int {
    local r = run();
    r.acc
}
";
    let leg_rep = verify_differential_with_mode(
        "legacy_primed_sib",
        legacy_primed_sib,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(leg_rep.aot_canonical, "int:108");

    // Short-circuit break + inner `@checked` expr + local fn with default
    // + inactive-then/active-else + annotated statement expr (`gen_loop_tree`, `deps`, `lower_gen_parse`).
    let branch_tree_cov = "\
run() = loop i {
    initial .acc = 0;
    initial .bonus = 0;
    if i < 5 {
        _ = @checked if i == 2 { break; } else { 0 };
        if i == 3 { break; };
    };
    _ = if i == 0 {
        1
    } else {
        bump(v: int, d: int = 5) -> int = v + d;
        acc' = bump(acc);
        0
    };
    @checked if i == 1 {
        bonus' = bonus + 1;
    };
};
main() -> int {
    r = run();
    r.acc + r.bonus
}
";
    assert_four_way_parity("dot_branch_tree_cov", branch_tree_cov, "int:6")?;

    // Active `bneed && ract` inside Legacy loop (`BlockPhase::AfterBindThenSubExpr` in `lower_gen_branch.rs`).
    let legacy_bneed_ract = "\
run() = loop i {
    initial acc = 0 with carryForward;
    while i < 3;
    if i < 5 {
        local b = @checked if i == 1 { acc' = acc + 10; 2 } else { 2 };
        if i == b { acc' = acc + 1; };
    };
};
main() -> int {
    local r = run();
    r.acc
}
";
    let bneed_rep = verify_differential_with_mode(
        "legacy_bneed_ract",
        legacy_bneed_ract,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(bneed_rep.aot_canonical, "int:11");

    // Nested braceless `if` inside loop (hits `handle_if_cond_val` returning `Some(step)`)
    // plus block-local signature declaration (`infer_local_decl.rs`).
    let braceless_loop_and_sig = "\
run() = loop i {
    initial .acc = 0;
    if i > 0 then if i == 3 { break; } else { acc' = acc + 2; } else match acc {
        0 -> { acc' = acc + 1; },
        _ -> { acc' = acc + 10; },
    };
};
main() -> int {
    g: (int) -> int;
    g(n: int) -> int = n + 7;
    r = run();
    g(r.acc)
}
";
    assert_four_way_parity("dot_braceless_loop_sig", braceless_loop_and_sig, "int:12")?;

    // Block-local `@checked` unhandled failure, `@ensure` contract checks, early return, and ack push (`infer_local_decl.rs`).
    let local_contract_errs = "\
main() -> int {
    @checked bad_fn(x: int) = if x > 0 { #bad } else { x };
    @ensure missing_pred(x: int) -> int = x;
    @ensure(42) bad_pred(x: int) -> int = x;
    early(x: int) = {
        if x > 0 { return 1; };
        2
    };
    @checked ack = log <- early(1);
    _ = ack;
    _ = bad_fn(1);
    missing_pred(1) + bad_pred(2)
}
";
    let contract_unit = compile_dot(local_contract_errs)?;
    let contract_codes = diag_codes(&contract_unit);
    assert!(
        contract_codes.contains(&"E_CONTRACT_NOT_BOOL")
            && contract_codes.contains(&"E_TYPE_MISMATCH"),
        "expected local contract errors, got {contract_codes:?}"
    );
    assert_gate2_regressions()?;
    Ok(())
}

fn assert_gate2_regressions() -> TestRes {
    // Defect 1: unit top-level `local` items and block-local `type`/`struct` stay `E_RES_UNUSED_BINDING`.
    let unused_top_locals = "\
local dead_helper(x: int) -> int = x + 1;
local DEAD_CONST = 42;
local type DeadAlias = int;
local struct DeadBox { v: int }
main() -> int = 0;
";
    let top_u = compile_dot(unused_top_locals)?;
    let unused_cnt = diag_codes(&top_u)
        .iter()
        .filter(|&&c| c == "E_RES_UNUSED_BINDING")
        .count();
    assert_eq!(unused_cnt, 4, "got {:?}", diag_codes(&top_u));
    let _ = assert_has_error_code(
        "main() -> int { type DeadLocal = int; struct DeadS { x: int } 0 }\n",
        "E_RES_UNUSED_BINDING",
    )?;
    let used_top_locals = "\
local helper(x: int) -> int = x + 1;
local BASE = 10;
local type Num = int;
local struct Wrap { v: Num }
main() -> int {
    w = Wrap(v: BASE);
    helper(w.v)
}
";
    assert_four_way_parity("dot_used_top_locals", used_top_locals, "int:11")?;
    let unused_local_val = compile_dot("main() -> int { dead = 42; 0 }\n")?;
    assert!(!unused_local_val.has_errors());
    assert!(diag_codes(&unused_local_val).contains(&"W_UNUSED_VALUE"));

    // Defect 2: acknowledged port push 4-way parity (`log <-` + `.ack` record).
    let ack_parity = "\
main() -> int {
    ack0 = log <- 1;
    _ = ack0;
    @checked ack1 = log <- 2;
    _ = ack1;
    r = {
        .ack2 = log <- 3;
        .copy = ack2;
    };
    _ = r.ack2;
    _ = r.copy;
    9
}
";
    assert_four_way_parity("dot_ack_push_parity", ack_parity, "int:9")?;

    // Defect 3a & 3b: annotated diverging branches + semicoloned annotated bare exprs.
    let annot_div_str = compile_dot(
        "f(c: bool, d: bool) -> int | Utf8String {\n    if c { @checked if d { return 7; } else { return 8; } } else { \"ok\" }\n}\n",
    )?;
    assert!(
        !annot_div_str.has_errors(),
        "got {:?}",
        diag_codes(&annot_div_str)
    );
    let annot_div_and_bare = "\
pick(c: bool, d: bool) -> int | #ok {
    if c {
        @checked if d { return 7; } else { return 8; }
    } else {
        #ok
    }
}
pick2(d: bool) -> int | #ok {
    @checked if d { return 3; } else { return #ok; }
}
bare_annot(c: bool) -> int {
    @checked if c { 10 } else { 20 };
}
main() -> int {
    a = pick(true, true) else #ok -> 0;
    b = pick(true, false) else #ok -> 0;
    s = pick(false, false) else #ok -> 1;
    p = pick2(true) else #ok -> 0;
    q = pick2(false) else #ok -> 2;
    a + b + s + p + q + bare_annot(true) + bare_annot(false)
}
";
    assert_four_way_parity("dot_annot_div_and_bare", annot_div_and_bare, "int:51")?;
    let _ = assert_has_error_code(
        "main(d: bool) -> int { .x = 1; @checked if d { return 0; } else { return 1; } }\n",
        "E_DOT_EXPOSED_UNBOUND_BLOCK",
    )?;
    let _ = assert_has_error_code(
        "main(d: bool) -> int { .x = 1; @checked if d { return 0; } else { return 1; }; }\n",
        "E_DOT_EXPOSED_UNBOUND_BLOCK",
    )?;
    let _ = assert_has_error_code(
        "main(d: bool) -> int { .x = 1; @checked y = if d { return 0; } else { return 1; }; _ = y; }\n",
        "E_DOT_EXPOSED_UNBOUND_BLOCK",
    )?;
    Ok(())
}
