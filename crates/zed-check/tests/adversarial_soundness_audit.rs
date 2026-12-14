//! Adversarial soundness regression suite and hardware-PMU scaling benchmark for
//! the pre-`v0.0.1` `zed-check` audit:
//! 1. `effects/walk.rs`: `Expr::Remap` traversal in effect & `@cryptosafe` walks.
//! 2. `effects/cryptosafe_leak.rs`: secret-dependent `until` loop guards.
//! 3. `effects/cryptosafe_width.rs`: signed negative `shr` magnitude bounds.
//! 4. `taint/eval.rs`: taint preservation across `Expr::Remap`.
//! 5. `erased/walk_step.rs`: `@erased` ghost-field reads inside `Expr::Remap`.
//! 6. `ports_consume/walk.rs`: `@mustConsume` port tracking inside `Expr::Remap`.
//! 7. `unit_check/ops.rs`: unary `-` preserving `Rat`/`F64`/`F32` `const_val`.
//! 8. `failure.rs`: `bind_pat_type` field projection and punned field binding.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, ScalingReport, check_scaling, check_scaling_allocating};
use zed_check::effects::{
    E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP, E_CRYPTOSAFE_UNBOUNDED_INT,
};
use zed_check::erased::{E_ERASED_RUNTIME_READ, check_unit_erased};
use zed_check::failure::bind_pat_type;
use zed_check::taint::{E_TAINT_SINK_VIOLATION, TaintConfig, analyze_unit_taint_with_config};
use zed_check::unit_check::{
    BinaryUnitOp, QuantityType, UnaryUnitOp, UnitCheckEnv, check_binary_op, check_unary_op,
};
use zed_check::{
    CheckConfig, TypeEnv, check_module_source_with_config, check_unit_with_config,
    standard_prelude_with_collections,
};
use zed_domains::units_affine::{ConstNumericVal, NumericKind};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::{DefId, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Pat, PatField};
use zed_syntax::{SyntaxMode, parse_module, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn diag_codes(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.0.to_owned())
        .collect()
}

#[test]
fn cryptosafe_secret_until_loop_and_remap_index_are_rejected() -> TestRes {
    // Bug #2: secret-dependent `until` loop guard inside `@cryptosafe` must fail closed.
    let bad_until = r#"
@cryptosafe
f(s: int with taint(#secret)) -> int {
    loop i {
        initial .acc = 0;
        acc' = acc + 1;
        until i >= bitAnd(s, 7);
    }.acc
}
"#;
    let codes = diag_codes(bad_until);
    assert!(
        codes.iter().any(|c| c == E_CRYPTOSAFE_SECRET_LOOP),
        "expected {E_CRYPTOSAFE_SECRET_LOOP}, got {codes:?}"
    );

    // Positive control: public `until` guard passes without secret-loop error.
    let ok_until = r#"
@cryptosafe
f(s: int with taint(#secret)) -> int {
    loop i {
        initial .acc = bitAnd(s, 7);
        acc' = acc;
        until i >= 4;
    }.acc
}
"#;
    let ok_codes = diag_codes(ok_until);
    assert!(
        !ok_codes.iter().any(|c| c == E_CRYPTOSAFE_SECRET_LOOP),
        "unexpected {E_CRYPTOSAFE_SECRET_LOOP} on public until: {ok_codes:?}"
    );

    // Bug #1: secret-dependent indexing inside `Expr::Remap` must be caught by `@cryptosafe`.
    let bad_remap = r#"
@cryptosafe
f(m: Map(int, int), tbl: [int], s: int with taint(#secret)) -> Map(int, int) =
    m as k -> v into k -> (tbl[bitAnd(s, 3)] else #outOfBounds -> 0);
"#;
    let r_codes = diag_codes(bad_remap);
    assert!(
        r_codes.iter().any(|c| c == E_CRYPTOSAFE_SECRET_INDEX),
        "expected {E_CRYPTOSAFE_SECRET_INDEX} inside Expr::Remap, got {r_codes:?}"
    );
    Ok(())
}

#[test]
fn cryptosafe_width_rejects_negative_shr_bigint_escalation() -> TestRes {
    // Bug #3: `shr(-1, 1) == -1`, NOT `0`. Chaining `shl(..., 127)` twice yields `-2^254`!
    let bad_neg_shr_chain = r#"
@cryptosafe
f(s: int with taint(#secret)) -> int {
    local x = bitAnd(s, 1) - 2;
    local y = shr(x, 1);
    local z = shl(y, 127);
    shl(z, 127)
}
"#;
    let c1 = diag_codes(bad_neg_shr_chain);
    assert!(
        c1.iter().any(|c| c == E_CRYPTOSAFE_UNBOUNDED_INT),
        "expected {E_CRYPTOSAFE_UNBOUNDED_INT} for negative shr->shl chain, got {c1:?}"
    );

    // `shr(-3, 1) == -2`, so `shl(shr(x, 1), 127)` has magnitude `2^128` (overflows u128).
    let bad_neg3 = r#"
@cryptosafe
f(s: int with taint(#secret)) -> int {
    local x = bitAnd(s, 1) - 3;
    shl(shr(x, 1), 127)
}
"#;
    let c2 = diag_codes(bad_neg3);
    assert!(
        c2.iter().any(|c| c == E_CRYPTOSAFE_UNBOUNDED_INT),
        "expected {E_CRYPTOSAFE_UNBOUNDED_INT} for shl(shr(-3, 1), 127), got {c2:?}"
    );

    // `shr(-1, 128) == -1` (magnitude 1), so `shl(shr(x, 128), 127) * 4` overflows 128 bits.
    let bad_neg128 = r#"
@cryptosafe
f(s: int with taint(#secret)) -> int {
    local x = bitAnd(s, 1) - 2;
    shl(shr(x, 128), 127) * 4
}
"#;
    let c3 = diag_codes(bad_neg128);
    assert!(
        c3.iter().any(|c| c == E_CRYPTOSAFE_UNBOUNDED_INT),
        "expected {E_CRYPTOSAFE_UNBOUNDED_INT} for shr(neg, 128), got {c3:?}"
    );

    // `shr(neg, 0)` keeps magnitude intact; `shr(nonneg, 128)` yields 0 and stays bounded.
    let ok_shifts = r#"
@cryptosafe
f(s: int with taint(#secret)) -> int {
    local a = bitAnd(s, 255);
    local b = a - 3;
    shr(a, 128) + shr(a, 2) + shr(b, 0) + shr(b, 1)
}
"#;
    let c4 = diag_codes(ok_shifts);
    assert!(
        !c4.iter().any(|c| c == E_CRYPTOSAFE_UNBOUNDED_INT),
        "unexpected {E_CRYPTOSAFE_UNBOUNDED_INT} on bounded shifts: {c4:?}"
    );
    Ok(())
}

#[test]
fn taint_is_not_laundered_through_expr_remap() -> TestRes {
    // Bug #4: tainted map passed through `Expr::Remap` must remain tainted at sink.
    let src = r#"
handle(m: Map(int, Utf8String) with taint(#untrusted)) -> Utf8String {
    local remapped = m as k -> v into k -> v;
    sqlQuery(remapped[0] else #notFound -> "ok")
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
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
    let analysis = analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        None,
        &typed.effects,
        &interner,
        &TaintConfig::default(),
    );
    assert!(
        !analysis.violations.is_empty(),
        "expected {E_TAINT_SINK_VIOLATION} through Expr::Remap, got 0 violations"
    );
    Ok(())
}

#[test]
fn erased_field_read_inside_expr_remap_is_rejected() -> TestRes {
    // Bug #5: reading an `@erased` field inside `Expr::Remap` must fail closed.
    let src = r#"
@erased(ghost)
struct Boxed {
    ghost: int = 0,
    live: int = 1,
}

leak_via_remap(m: Map(int, int), b: Boxed) -> Map(int, int) =
    m as k -> v into k -> v + b.ghost;
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let report = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    let diags = report.diagnostics();
    assert!(
        diags.iter().any(|d| d.code == E_ERASED_RUNTIME_READ),
        "expected {E_ERASED_RUNTIME_READ} inside Expr::Remap, got {diags:?}"
    );
    Ok(())
}

#[test]
fn ports_consume_tracks_linear_port_inside_expr_remap() -> TestRes {
    // Bug #6: consuming a `mustConsume` value inside `Expr::Remap` must be observed.
    let src_consumed = r#"
release_tok(x: int) -> int = x;
f(m: Map(int, int), p: int) -> Map(int, int) {
    local tok = p with mustConsume(by: [release_tok], else: "must release");
    m as k -> v into k -> v + release_tok(tok)
}
"#;
    let mut interner = Interner::new();
    let (_p, _r, typed) = check_module_source_with_config(
        FileId(0),
        src_consumed,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    let has_unconsumed = typed
        .diags
        .as_slice()
        .iter()
        .any(|d| d.headline.contains("mustConsume"));
    assert!(
        !has_unconsumed,
        "expected port consumed inside Expr::Remap, got {:?}",
        typed.diags.as_slice()
    );
    Ok(())
}

#[test]
fn unit_check_unary_neg_preserves_rat_f64_f32_const_values() -> TestRes {
    // Bug #7: unary `-` must preserve `ConstNumericVal::{Rat, F64, F32}` for exponents.
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner)?;
    let sp = Span::synthetic();

    let half_rat = QuantityType::unitless_const(ConstNumericVal::Rat(Rat::new(
        Int::from(1_i64),
        Int::from(2_i64),
    )?));
    let neg_rat = check_unary_op(&env, &UnaryUnitOp::Neg, &half_rat, &interner, sp)
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(
        neg_rat.const_val,
        Some(ConstNumericVal::Rat(Rat::new(
            Int::from(-1_i64),
            Int::from(2_i64)
        )?))
    );

    let half_f64 = QuantityType::unitless_const(ConstNumericVal::from_f64(0.5));
    let neg_f64 = check_unary_op(&env, &UnaryUnitOp::Neg, &half_f64, &interner, sp)
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(neg_f64.const_val, Some(ConstNumericVal::from_f64(-0.5)));

    let two_f32 = QuantityType::unitless_const(ConstNumericVal::from_f32(2.0));
    let neg_f32 = check_unary_op(&env, &UnaryUnitOp::Neg, &two_f32, &interner, sp)
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(neg_f32.const_val, Some(ConstNumericVal::from_f32(-2.0)));

    // End-to-end: `(m^2) ^ (-0.5)` resolves to `m^-1` rather than failing!
    let m2 = env
        .resolve_unit_text("m^2", &mut interner, sp)
        .map_err(|d| format!("{d:?}"))?;
    let area = QuantityType::strict(
        NumericKind::F64,
        m2,
        zed_check::unit_check::UnitOrigin::Written,
    );
    let inv_len = check_binary_op(&env, BinaryUnitOp::Pow, &area, &neg_f64, &interner, sp)
        .map_err(|d| format!("{d:?}"))?;
    let expected = env
        .resolve_unit_text("m^-1", &mut interner, sp)
        .map_err(|d| format!("{d:?}"))?;
    assert_eq!(inv_len.effective_unit(), expected);
    Ok(())
}

#[test]
fn failure_bind_pat_type_projects_named_and_punned_atom_fields() -> TestRes {
    // Bug #8: `bind_pat_type` must project named atom record fields & bind punned fields.
    let mut interner = Interner::new();
    let src = "x = 1;\n";
    let mut parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);

    let err_sym = interner.intern("err");
    let code_sym = interner.intern("code");
    let msg_sym = interner.intern("msg");
    let c_sym = interner.intern("c");
    let sp_code = Span::new(FileId(0), BytePos(10), BytePos(14));
    let sp_msg = Span::new(FileId(0), BytePos(20), BytePos(23));

    let rec_ty = env
        .arena
        .closed_record([(code_sym, env.arena.int_ty), (msg_sym, env.arena.bool_ty)]);
    let atom_ty = env.arena.atom_payload(err_sym, rec_ty);

    let c_pat = parsed.arena.alloc_pat(Pat::Name(c_sym), sp_code);
    let atom_pat = parsed.arena.alloc_pat(
        Pat::Atom {
            name: err_sym,
            positional: Vec::new(),
            fields: vec![
                PatField {
                    name: code_sym,
                    pat: Some(c_pat),
                    span: sp_code,
                },
                PatField {
                    name: msg_sym,
                    pat: None,
                    span: sp_msg,
                },
            ],
        },
        Span::synthetic(),
    );

    let msg_def = DefId(9001);
    env.binder_defs.insert((msg_sym, sp_msg), msg_def);
    bind_pat_type(&mut env, &parsed.arena, &resolved, atom_pat, atom_ty);

    assert_eq!(
        env.def_types.get(msg_def).copied(),
        Some(env.arena.bool_ty),
        "punned atom field `msg` must be bound to its projected field type `bool`"
    );
    Ok(())
}

#[test]
fn pmu_scaling_cryptosafe_shr_and_negative_control_1x_to_8x() -> TestRes {
    fn build_source(n: usize) -> String {
        let mut s = String::from("@cryptosafe\nf(s: int with taint(#secret)) -> int {\n");
        s.push_str("    local x = bitAnd(s, 255) - 3;\n");
        for i in 0..n {
            s.push_str(&format!("    local y{i} = shr(x, 1) + {i};\n"));
        }
        s.push_str(&format!("    y{}\n}}\n", n - 1));
        s
    }

    let rep: ScalingReport = check_scaling_allocating(
        "zed_check_cryptosafe_shr_1x_to_8x",
        32,
        3,
        build_source,
        |src| {
            let mut interner = Interner::new();
            let (_p, _r, t) = check_module_source_with_config(
                FileId(0),
                src,
                &mut interner,
                CheckConfig::UNIFORM_BLOCKS,
            );
            t.diags.as_slice().len()
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );

    // Active negative control: O(n^2) workload MUST fail linear scaling ceiling.
    let quad_err = check_scaling(
        "zed_check_negative_control_quadratic",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(black_box(j)));
                }
            }
            acc
        },
    );
    assert!(
        quad_err.is_err(),
        "negative control quadratic workload must fail linear scaling ceiling"
    );
    Ok(())
}

#[test]
fn coverage_closure_edges_for_audit_modules() -> TestRes {
    // 1. failure.rs: unsupported `else` literal pattern triggers `push_else_pat_err`.
    let bad_else = r#"
f(x: int) -> int | #err { if x == 0 { #err } else { x } }
g(x: int) -> int { f(x) else (#err | 42) -> 0 }
"#;
    let else_codes = diag_codes(bad_else);
    assert!(
        else_codes.iter().any(|c| c == "E_INVALID_ELSE_PAT"),
        "expected E_INVALID_ELSE_PAT for literal else pattern, got: {else_codes:?}"
    );

    // 2. cryptosafe_width.rs: `if` without `else` + union int carrier (`int | #err`).
    let cs_edges = r#"
@cryptosafe
f(x: int where x >= 0 && x <= 255, b: bool) -> int | #err {
    v = if b { x };
    _ = v;
    u: int | #err = if b { x } else { #err };
    _ = u + 1;
    u
}
"#;
    let _ = diag_codes(cs_edges);

    // 3. unit_check/ops.rs: ProdReduce with negative const_len on unitless triggers error closure.
    let mut interner = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut interner)?;
    let span = Span::new(FileId(0), BytePos(0), BytePos(1));
    let neg_prod = check_unary_op(
        &env,
        &UnaryUnitOp::ProdReduce {
            const_len: Some(Int::from(-1i64)),
        },
        &QuantityType::unitless(NumericKind::F64),
        &interner,
        span,
    );
    assert!(
        neg_prod.is_err(),
        "expected negative ProdReduce const_len error"
    );
    Ok(())
}
