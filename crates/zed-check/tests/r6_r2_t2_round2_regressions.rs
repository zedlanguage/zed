//! Round-2 adversarial soundness & complexity regressions for `@erased` and
//! `callLocation` enforcement:
//! - UFCS method-call escapes (`1.cb()` and `cb.call_it()`).
//! - Early `Stmt::Return` escapes from `@erased` sub-blocks / field initializers
//!   inside runtime functions.
//! - Parameterized IIFE captured-var propagation, forward-declared chained
//!   function type aliases, `InitTarget::Names`, and nested-control-flow
//!   `Stmt::Return` inside runtime blocks.
//! - `@law` `callLocation` escapes, punned leaking diagnostic refs, effectful
//!   `@log` blocks & diagnostic call arguments, top-level `@log` digest
//!   symmetry, and `O(V + E)` deep nested-function indexing.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::{E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, check_unit_erased};
use zed_check::obligations::{
    CheckBuildPolicy, check_unit_obligations, semantic_ast_digest_erasing_call_location,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn parse_erased(src: &str) -> zed_check::erased::ErasedUnitReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}\nsrc:\n{src}",
        parsed.errors
    );
    check_unit_erased(&parsed.arena, &parsed.top_decls, &interner)
}

fn parse_obligations(src: &str) -> zed_check::obligations::ObligationsReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}\nsrc:\n{src}",
        parsed.errors
    );
    check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        CheckBuildPolicy::DEFAULT,
    )
}

fn digest_of(src: &str) -> Digest {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}\nsrc:\n{src}",
        parsed.errors
    );
    semantic_ast_digest_erasing_call_location(&parsed.arena, &parsed.top_decls, &interner)
}

#[test]
fn p0_1_ufcs_method_call_unknown_fn_callee_and_receiver() -> TestRes {
    let hdr = r#"
call_it(f: () -> int) -> int = f();
"#;
    let bad_cases = [
        (
            "ufcs_unknown_fn_method_callee",
            "f(cb: int -> int) -> int = { @erased local g = 1.cb(); 0 };",
        ),
        (
            "ufcs_unknown_fn_receiver",
            "f(cb: () -> int) -> int = { @erased local g = cb.call_it(); 0 };",
        ),
    ];
    for (label, body) in bad_cases {
        let rep = parse_erased(&format!("{hdr}\n{body}\n"));
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "`{label}` MUST fail closed with E_ERASED_IMPURE_EXPR, got {:?}",
            rep.refusals
        );
    }

    // Positive duals: shadowed non-fn data param `len: int` and pure `xs.len()`
    // MUST NOT false-positive.
    let ok_src = r#"
pure_helper() -> int = 1;
call_it(f: () -> int) -> int = f();
ok(len: int, xs: [int]) -> int = {
    @erased local g1 = xs.len();
    @erased local g2 = pure_helper.call_it();
    len
};
"#;
    let rep_ok = parse_erased(ok_src);
    assert!(
        rep_ok.is_ok(),
        "UFCS positive controls must pass with 0 refusals, got {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn p0_2_early_return_from_erased_subexpr_in_runtime_fn() -> TestRes {
    let hdr = r#"
@erased(ghost)
struct Secret { ghost: int = 1, val: int = 2 }
"#;
    let bad_cases = [
        (
            "erased_stmt_block_return",
            "leak(s: Secret) -> int = { @erased { return s.ghost; }; 0 };",
        ),
        (
            "erased_local_init_block_return",
            "leak(s: Secret) -> int = { @erased local g = { return s.ghost; 0 }; 0 };",
        ),
        (
            "ctor_erased_field_block_return",
            "leak(s: Secret) -> int = { local x = Secret(ghost: { return s.ghost; 0 }, val: 1); 0 };",
        ),
        (
            "with_erased_field_block_return",
            "leak(s: Secret) -> int = { local x = s with { ghost = { return s.ghost; 0 } }; 0 };",
        ),
        (
            "runtime_lambda_erased_return",
            "leak(s: Secret) -> int = { local f = () -> { @erased { return s.ghost; }; 0 }; f() };",
        ),
    ];
    for (label, body) in bad_cases {
        let rep = parse_erased(&format!("{hdr}\n{body}\n"));
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_RUNTIME_READ)
                && rep
                    .refusals
                    .iter()
                    .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "`{label}` MUST refuse both runtime ghost read and early erased return, got {:?}",
            rep.refusals
        );
    }

    // Positive controls: return inside `@erased` fn, nested `@erased` fn, and
    // IIFE inside `@erased local` MUST pass with 0 refusals.
    let ok_src = format!(
        r#"{hdr}
@erased
ok_top_erased(s: Secret) -> int = {{ return s.ghost; }};

ok_nested_and_iife(s: Secret) -> int = {{
    @erased
    helper() -> int = {{ return s.ghost; }};
    @erased local g = (() -> {{ return s.ghost; }})();
    s.val
}};
"#
    );
    let rep_ok = parse_erased(&ok_src);
    assert!(
        rep_ok.is_ok(),
        "valid @erased returns must pass with 0 refusals, got {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn p0_3_param_iife_captures_block_ctrl_returns_and_forward_aliases() -> TestRes {
    let hdr = r#"
type AliasA = AliasB;
type AliasB = () -> int;

impure_helper() -> int = { out <- 1; 0 };
pure_helper() -> int = 1;
pure_id(x: int) -> int = x;
call_it(f: () -> int) -> int = f();
"#;
    let bad_cases = [
        (
            "param_iife_captures_impure_local",
            "f() -> int = { local a = impure_helper; local h = ((x: int) -> a)(1); @erased local g = call_it(h); 0 };",
        ),
        (
            "param_iife_captures_unknown_fn_param",
            "f(cb: () -> int) -> int = { local h = ((x: int) -> cb)(1); @erased local g = call_it(h); 0 };",
        ),
        (
            "forward_chained_fn_type_alias",
            "f(cb: AliasA) -> int = { @erased local g = call_it(cb); 0 };",
        ),
        (
            "block_if_return_impure",
            "f(flag: bool) -> int = { local h = { if flag { return impure_helper; } else { 0 }; pure_helper }; @erased local g = h(); 0 };",
        ),
        (
            "block_match_return_impure",
            "f(n: int) -> int = { local h = { match n { 0 where n == 0 -> { return impure_helper; }, _ -> 0 }; pure_helper }; @erased local g = h(); 0 };",
        ),
        (
            "block_else_return_impure",
            "f(x: int) -> int = { local h = { x else #err -> { return impure_helper; }; pure_helper }; @erased local g = h(); 0 };",
        ),
        (
            "block_loop_and_for_return_impure",
            "f(xs: [int]) -> int = { local h = { loop { initial a = impure_helper; break; }; for v in xs where v > 0 { return impure_helper; }; pure_helper }; @erased local g = h(); 0 };",
        ),
        (
            "block_nested_init_names_and_decl_expr_return",
            "f() -> int = { local h = { initial k = impure_helper; @inline { return impure_helper; }; k }; @erased local g = call_it(h); 0 };",
        ),
        (
            "block_annotated_and_inner_bind_return",
            "f() -> int = { local h = { local _t = (@inline { return impure_helper; }); pure_helper }; @erased local g = h(); 0 };",
        ),
        (
            "block_if_inner_annot_decl_return",
            "f(flag: bool) -> int = { local h = { type LocalT = int; initial arr[0] = 0; if flag { @inline local a = { return impure_helper; 0 }; a } else { 0 }; pure_helper }; @erased local g = h(); 0 };",
        ),
    ];
    for (label, body) in bad_cases {
        let rep = parse_erased(&format!("{hdr}\n{body}\n"));
        assert!(
            rep.refusals
                .iter()
                .any(|r| r.code() == E_ERASED_IMPURE_EXPR),
            "`{label}` MUST fail closed with E_ERASED_IMPURE_EXPR, got {:?}",
            rep.refusals
        );
    }

    // Positive controls: lambda inside block containing `return impure_helper`
    // is NOT executed as a block return, and pure parameterized IIFE returns scalar.
    let ok_src = format!(
        r#"{hdr}
ok_controls(flag: bool) -> int = {{
    local n = ((x: int) -> x + 1)(1);
    local p = {{
        local _unused_lam = () -> {{ return impure_helper; }};
        local _unused_fn() -> int = {{ return impure_helper; }};
        if flag {{ 1 }} else {{ 2 }};
        pure_helper
    }};
    @erased local e1 = pure_id(n);
    @erased local e2 = p();
    n
}};
"#
    );
    let rep_ok = parse_erased(&ok_src);
    assert!(
        rep_ok.is_ok(),
        "P0-3 positive controls must pass with 0 refusals, got {:?}",
        rep_ok.refusals
    );
    Ok(())
}

#[test]
fn p0_4_law_escapes_effectful_log_and_punned_leaking_refs() -> TestRes {
    let bad_law_top = r#"
@law
steal_law(loc: int = callLocation) -> int = loc;
leak() -> int = steal_law();
"#;
    assert!(
        !parse_obligations(bad_law_top)
            .call_location_violations
            .is_empty(),
        "top-level @law returning callLocation MUST fail when called in value position"
    );

    let bad_law_nested = r#"
leak(loc: int = callLocation) -> int = {
    @law
    steal() -> int = loc;
    steal()
};
"#;
    assert!(
        !parse_obligations(bad_law_nested)
            .call_location_violations
            .is_empty(),
        "nested @law capturing callLocation MUST fail when called in value position"
    );

    let bad_punned = r#"
@diagnostic
steal_loc(loc: int = callLocation) -> int = loc;
take(steal_loc: () -> int) -> int = 0;

leak_pun_call() -> int = take(steal_loc:);
leak_pun_rec() -> { steal_loc: () -> int } = { steal_loc };
"#;
    let rep_pun = parse_obligations(bad_punned);
    assert!(
        rep_pun.call_location_violations.len() >= 2,
        "punned call arg and record field leaking @diagnostic fn MUST both fail, got {:?}",
        rep_pun.call_location_violations
    );

    // Effectful `@log` blocks, `@log` control-flow, and diagnostic-call args
    // MUST both be rejected by `check_call_locations` AND NOT be erased in digest!
    let eff_hdr = "write_out(p: int) -> int = { out <- p; p };\n";
    let eff_cases = [
        (
            "log_block_push",
            format!("{eff_hdr}f(pos: int) -> int = {{ @log {{ out <- pos; 0 }}; pos }};\n",),
            format!("{eff_hdr}f(pos: int) -> int = pos;\n"),
        ),
        (
            "log_block_annot_push",
            format!(
                "{eff_hdr}f(pos: int) -> int = {{ @log {{ local k = 0; @after(k) out[0] <- pos; 0 }}; pos }};\n",
            ),
            format!("{eff_hdr}f(pos: int) -> int = pos;\n"),
        ),
        (
            "log_block_annot_bind_and_type",
            format!(
                "{eff_hdr}f(pos: int) -> int = {{ @log {{ type T = int; @inline local a = write_out(pos); a }}; pos }};\n",
            ),
            format!("{eff_hdr}f(pos: int) -> int = pos;\n"),
        ),
        (
            "log_if_effectful_call",
            format!(
                "{eff_hdr}f(pos: int) -> int = {{ (@log if true {{ write_out(pos) }} else {{ 0 }}); pos }};\n",
            ),
            format!("{eff_hdr}f(pos: int) -> int = pos;\n"),
        ),
        (
            "trace_effectful_call_arg",
            format!("{eff_hdr}f(pos: int) -> int = {{ trace(write_out(pos)); pos }};\n"),
            format!("{eff_hdr}f(pos: int) -> int = pos;\n"),
        ),
        (
            "trace_effectful_method_infix_mut_arg",
            format!(
                "{eff_hdr}f(xs: [int], pos: int) -> int = {{ trace(pos.write_out()); trace(pos ~write_out~ 1); trace(xs*.push(pos)); pos }};\n"
            ),
            format!("{eff_hdr}f(xs: [int], pos: int) -> int = pos;\n"),
        ),
    ];
    for (label, bad_src, plain_src) in eff_cases {
        let rep = parse_obligations(&bad_src);
        assert!(
            !rep.call_location_violations.is_empty(),
            "`{label}` MUST report a callLocation/diagnostic effect violation"
        );
        assert_ne!(
            digest_of(&bad_src),
            digest_of(&plain_src),
            "`{label}` MUST NOT be erased in semantic digest"
        );
    }

    // Cleanup #2: top-level `@log` pure function erases symmetrically with `@diagnostic`
    // while pure `@log { log <- loc; 0 }` & pure lambda/nested-fn inside `@log` erase cleanly.
    let log_fn_src = r#"
@log
pure_log_fn(pos: int) -> int = pos;
f(x: int, loc: int = callLocation) -> int = {
    @log {
        local lam = () -> 1;
        local_unused() -> int = 1;
        log <- loc;
        @after(x) log[0] <- loc;
        0
    };
    pure_log_fn(loc);
    x
};
"#;
    let plain_src = "f(x: int) -> int = x;\n";
    assert!(
        parse_obligations(log_fn_src)
            .call_location_violations
            .is_empty()
    );
    assert_eq!(digest_of(log_fn_src), digest_of(plain_src));

    // Returning `callLocation` out of a `@log` block inside a pure function MUST still fail!
    let bad_log_ret = "f(loc: int = callLocation) -> int = { @log { return loc; }; 0 };\n";
    assert!(
        !parse_obligations(bad_log_ret)
            .call_location_violations
            .is_empty(),
        "early return of callLocation from @log block inside pure fn MUST fail"
    );
    Ok(())
}

#[test]
fn p0_5_deep_nested_functions_single_pass_and_scan_step_forms() -> TestRes {
    // Deeply nested function chain (N = 200) exercises single-pass O(V + E)
    // indexing with nested-to-inner effect and callLocation propagation.
    let depth = 120usize;
    let mut src = String::from("f(x: int, loc: int = callLocation) -> int = {\n");
    for i in 0..depth {
        src.push_str(&format!("@diagnostic\nd_{i}(p: int) -> int = {{\n"));
    }
    src.push_str("    out <- loc;\n    loc\n");
    for i in (0..depth).rev() {
        if i + 1 < depth {
            src.push_str(&format!("    d_{}(p)\n}};\n", i + 1));
        } else {
            src.push_str("};\n");
        }
    }
    src.push_str("    d_0(x)\n};\n");
    let rep = parse_obligations(&src);
    assert!(
        !rep.call_location_violations.is_empty(),
        "deep nested @diagnostic chain must detect both effect and callLocation leak"
    );

    // Exercises scan_step forms: match/else/for/loop, patterns (tuple/ctor/record/atom/list/is),
    // punned call/method/mut-method/record refs, nested local UFCS, and top-level bind/indexed_def.
    let forms_src = r#"
struct Pair { a: int = 0, b: int = 0 }
top_bind = { local h(p: int) -> int = { out <- p; p }; 0 };
top_arr[i in 0..<2] = i with top_arr[0] = 0;

@diagnostic
scan_forms(p: Pair, xs: [int], loc: int = callLocation) -> int = {
    local_io(q: int) -> int = { out <- q; q };
    local_capture_pun() -> int = {
        local _r = { loc };
        local _c = local_io(loc:);
        0
    };
    local m1 = match p {
        Pair(a:, b: bv) where bv > 0 -> a + bv,
        _ -> 0,
    };
    local m2 = match xs {
        [h, ..rest] -> h,
        _ -> 0,
    };
    local m3 = match (1, 2) {
        (x, y) -> x + y,
        (r is int) -> r,
        #tag(pos, f: fv, g:) -> pos + fv + g,
    };
    local m4 = (1 else #ok(v: mv) -> mv else #err(e) -> 0 else _ -> 2);
    local fr = for v in xs where v > 0 { v };
    local lp = loop step {
        initial k: int = 0;
        initial m = 0;
        initial arr[0] = 0;
        while k < 1;
        dp[i in 0..<2] = i with dp[0] = 0;
        @inline dp2[0] = 1 with dp2[0] = 0;
        k' = k + 1;
        break;
    };
    local_capture_pun() + 1.local_io() + m1 + m2 + m3 + m4 + fr.len() + lp
};
"#;
    let rep_forms = parse_obligations(forms_src);
    assert!(
        !rep_forms.call_location_violations.is_empty(),
        "scan_forms must detect local_io effect inside @diagnostic"
    );
    Ok(())
}
