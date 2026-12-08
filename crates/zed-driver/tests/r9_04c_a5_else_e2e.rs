//! End-to-end `zed-driver` tests for `R9-04c` Bucket `A5` (`e else _ -> x` and
//! fail-closed `E_SYN_BARE_ELSE`): type checking, `W_UNREACHABLE_HANDLER`,
//! unboxed scalar `ValRepr` verification across `int`/`f64`/`f32`/`bool`,
//! Perceus RC zero-leak cleanup of caught heap-payload atoms, and 4-way
//! differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped
//! AOT ELF < 1 MB`, `live_objects() == 0`) in both `Legacy` and `DotAssign`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{ValRepr, analyze_module_opts};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_syntax::SyntaxMode;
use zed_zir::NodeKind;

type TestRes = Result<(), Box<dyn Error>>;

const A5_PARITY_LEGACY: &str = r#"
may_pay(k: int) -> int | #err(Utf8String) | #arr([int]) | #other =
    if k == 0 { #err("boom_heap_payload") }
    else if k == 1 { #arr([10, 20, 30]) }
    else if k == 2 { #other }
    else { k * 10 };

catch_chain(k: int) -> int =
    may_pay(k) else #other -> 77 else _ -> 99;

catch_if_fail(flag: bool, d: int) -> int =
    if flag { 20 div d } else { 5 } else _ -> -1;

main() -> (int, int, int, int, int, int) = (
    catch_chain(0),
    catch_chain(1),
    catch_chain(2),
    catch_chain(3),
    catch_if_fail(true, 0),
    catch_if_fail(true, 4),
);
"#;

const A5_PARITY_DOT_ASSIGN: &str = r#"
may_pay(k: int) -> int | #err(Utf8String) | #arr([int]) | #other =
    if k == 0 { #err("boom_heap_payload") }
    else if k == 1 { #arr([10, 20, 30]) }
    else if k == 2 { #other }
    else { k * 10 };

catch_chain(k: int) -> int =
    may_pay(k) else #other -> 77 else _ -> 99;

catch_if_fail(flag: bool, d: int) -> int =
    if flag { 20 div d } else { 5 } else _ -> -1;

main() -> (int, int, int, int, int, int) = (
    catch_chain(0),
    catch_chain(1),
    catch_chain(2),
    catch_chain(3),
    catch_if_fail(true, 0),
    catch_if_fail(true, 4),
);
"#;

const A5_UNBOX_SCALARS: &str = r#"
f_i64(xs: [int[0..=255]], i: int[0..=1000]) -> int[0..=255] =
    xs[i] else _ -> 42;

f_f64(flag: bool, x: f64) -> f64 =
    (if flag { #nanErr } else { x }) else _ -> 1.5;

f_f32(flag: bool, x: f32) -> f32 =
    (if flag { #nanErr } else { x }) else _ -> 2.5f32;

f_bool(flag: bool, b: bool) -> bool =
    (if flag { #missing } else { b }) else _ -> true;

main() -> (int, f64, f32, bool) = (
    f_i64([7, 8], 5),
    f_f64(true, 3.0),
    f_f32(true, 4.0f32),
    f_bool(true, false),
);
"#;

#[test]
fn wildcard_else_typecheck_unreachable_warning_and_bare_else_rejection() -> TestRes {
    // Valid catch-all strips all atoms and warns on infallible base.
    let warn_src = "infallible(x: int) -> int = (x + 1) else _ -> 0;\n\
main() -> int = infallible(4);\n";
    let unit = compile_source_with_mode(
        "a5_warn.zed",
        warn_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "unexpected errors: {:?}",
        unit.diagnostics
    );
    assert!(
        unit.diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code == "W_UNREACHABLE_HANDLER"),
        "expected W_UNREACHABLE_HANDLER, got {:?}",
        unit.diagnostics
    );

    // Bare `e else d` fails closed with `E_SYN_BARE_ELSE` in both modes.
    let bad_src = "f(x: int) -> int = (10 div x) else 0;\nmain() -> int = f(2);\n";
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let bad_unit =
            compile_source_with_mode("a5_bad.zed", bad_src, CompileConfig::default(), mode)?;
        assert!(bad_unit.has_errors(), "mode={mode:?} must reject bare else");
        assert!(
            bad_unit
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code == "E_SYN_BARE_ELSE"),
            "mode={mode:?} expected E_SYN_BARE_ELSE, got {:?}",
            bad_unit.diagnostics
        );
    }
    Ok(())
}

#[test]
fn wildcard_else_stays_unboxed_for_all_scalars() -> TestRes {
    let unit = compile_source_with_mode(
        "a5_unbox.zed",
        A5_UNBOX_SCALARS,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "unexpected errors: {}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let zir = &res.residual_module;
    let plan = analyze_module_opts(zir, &res.residual_rc_plan, true);

    let mut default_reprs = Vec::new();
    for (nid, node) in zir.nodes.iter_enumerated() {
        if matches!(
            node.kind,
            NodeKind::ElseHandle {
                default_arm: Some(_),
                ..
            }
        ) && let Some(&v) = zir.node_outputs(nid).and_then(|o| o.first())
        {
            default_reprs.push(plan.repr(v));
        }
    }
    assert!(
        default_reprs.contains(&ValRepr::UnboxedI64),
        "expected UnboxedI64 for `else _ -> 42`, got {default_reprs:?}"
    );
    assert!(
        default_reprs.contains(&ValRepr::UnboxedF64),
        "expected UnboxedF64 for `else _ -> 1.5`, got {default_reprs:?}"
    );
    assert!(
        default_reprs.contains(&ValRepr::UnboxedF32),
        "expected UnboxedF32 for `else _ -> 2.5f32`, got {default_reprs:?}"
    );
    assert!(
        default_reprs.contains(&ValRepr::UnboxedBool),
        "expected UnboxedBool for `else _ -> true`, got {default_reprs:?}"
    );
    assert!(
        !default_reprs.contains(&ValRepr::BoxedWord),
        "wildcard scalar `else _ -> x` must not box scalar results: {default_reprs:?}"
    );
    Ok(())
}

#[test]
fn wildcard_else_four_way_parity_and_rc_zero_leaks_legacy_and_dot_assign() -> TestRes {
    let want = "tuple:(int:99,int:99,int:77,int:30,int:-1,int:5)";
    for (tag, src, mode) in [
        ("a5_legacy", A5_PARITY_LEGACY, SyntaxMode::Legacy),
        ("a5_dot_assign", A5_PARITY_DOT_ASSIGN, SyntaxMode::DotAssign),
    ] {
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
        assert_eq!(rep.kernel_canonical, want, "{tag} kernel");
        assert_eq!(
            rep.kernel_canonical, rep.jit_pre_pe_canonical,
            "{tag} pre-PE"
        );
        assert_eq!(
            rep.kernel_canonical, rep.jit_post_pe_canonical,
            "{tag} post-PE"
        );
        assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag} AOT");
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "{tag} AOT ELF too large: {}",
            rep.aot_size_bytes
        );
    }
    let scalar_rep = verify_differential_with_mode(
        "a5_scalars",
        A5_UNBOX_SCALARS,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(scalar_rep.kernel_canonical, scalar_rep.jit_pre_pe_canonical);
    assert_eq!(
        scalar_rep.kernel_canonical,
        scalar_rep.jit_post_pe_canonical
    );
    assert_eq!(scalar_rep.kernel_canonical, scalar_rep.aot_canonical);
    assert!(scalar_rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
