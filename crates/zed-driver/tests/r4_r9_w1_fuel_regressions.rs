//! Ring-`R4` Round-9 (`R4-R9-W1`) end-to-end 4-way differential fuel regressions:
//! 1. `R4-R9-U1`: PE-pruned mutual `@fuel(3)` SCC parity (`FuelSccPlan` carry-through
//!    across Post-PE JIT and standalone AOT ELF when a dead branch hides the back-edge).
//! 2. `R4-R9-U2`: Remaining four `is_callback_join_prim` ops (`Reindex`, `Join3`,
//!    `JoinDiff`, `JoinNWay`) with bounded non-hanging post-trip sentinels and
//!    `live_objects() == 0`.
//! 3. `R4-R9-U3`: `@fuel(4)` self-recursive and mutually recursive `&&&` / `|||`
//!    4-way differential parity and zero-leak cleanup.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    run_jit, verify_differential,
};
use zed_zir::{NodeKind, PrimOp};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE JIT vs AOT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: unexpected canonical value");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source(tag, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag}: unexpected compile errors: {:?}",
        unit.diagnostics.as_slice()
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: RC leak detected");
    Ok(unit)
}

fn has_prim(unit: &CompiledUnit, op: PrimOp) -> Result<bool, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    Ok(elab
        .module
        .nodes
        .as_slice()
        .iter()
        .any(|n| matches!(n.kind, NodeKind::Prim(p) if p == op)))
}

/// `R4-R9-U1`: End-to-end 4-way differential test proving `FuelSccPlan` overrides
/// survive PE dead-branch pruning (`local z = 0; if z > 0 { b(n) } else { a(n - 1) }`).
///
/// If Post-PE drops the canonical pre-PE SCC `{a, b}`, `b(4)` treats `a(3)` as an
/// external SCC with a fresh `@fuel(3)` counter and returns `0` instead of `-10`.
#[test]
fn r4_r9_u1_pe_pruned_mutual_scc_override_4way_parity() -> TestRes {
    let src = r#"
@fuel(3) a(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { local z = 0; if z > 0 { b(n) } else { a(n - 1) } };
@fuel(3) b(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { a(n - 1) };
main() -> int = (a(3) else #fuelExhausted -> -1) + (b(4) else #fuelExhausted -> -10) + (b(3) else #fuelExhausted -> -100);
"#;
    let unit = assert_4way("r4_r9_u1_pe_pruned_mutual_scc", src, "int:-10")?;
    assert!(
        unit.residual().is_some(),
        "expected Post-PE residual module for PE-pruned mutual SCC regression"
    );
    Ok(())
}

/// `R4-R9-U2`: Covers the remaining four `is_callback_join_prim` primitives
/// (`Reindex`, `Join3`, `JoinDiff`, `JoinNWay`) inside `@fuel(2)` functions with
/// owned heap values, bounded non-hanging post-trip sentinels (`999 + live.len`),
/// exact 4-way differential parity, and `live_objects() == 0`.
///
/// - `Reindex` (`val_fn`) and `Join3` (`onL`, `onB`, `onR`) invoke user closures
///   that trip the enclosing SCC and catch `#fuelExhausted`; removing either from
///   `is_callback_join_prim` skips `emit_post_non_scc_fuel_check`, evaluates
///   `999 + live.len` (`int:1001`), and fails immediately without hanging.
/// - `JoinDiff` and `JoinNWay` currently take no user closure callbacks and are
///   verified inside fueled functions for both within-budget execution and
///   zero-leak `#fuelExhausted` unwinding across all 4 engines.
#[test]
fn r4_r9_u2_remaining_four_callback_join_prims_bounded_4way() -> TestRes {
    let callback_cases: &[(&str, PrimOp, &str, &str)] = &[
        (
            "reindex_val_fn_post_trip_bounded_and_owned_rc",
            PrimOp::Reindex,
            r#"
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local src = Map((n - 1, n));
        local _ = reindex(
            src,
            k -> k + 10,
            (_k, v) -> (g(v - 1) else #fuelExhausted -> live[0])
        ).len;
        if n > 2 { 999 + live.len } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "join3_both_handler_post_trip_bounded_and_owned_rc",
            PrimOp::Join3,
            r#"
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local lhs = Map((1, n - 1));
        local rhs = Map((1, n));
        local _ = lhs.join3(
            rhs,
            #keep,
            #keep,
            #keep,
            (va: int) -> va,
            (_k: int, va: int, _vb: int) -> (g(va) else #fuelExhausted -> live[0]),
            (vb: int) -> vb
        );
        if n > 2 { 999 + live.len } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "join3_left_only_handler_post_trip_bounded_and_owned_rc",
            PrimOp::Join3,
            r#"
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local lhs = Map((1, n - 1));
        local rhs = Map((2, n));
        local _ = lhs.join3(
            rhs,
            #keep,
            #keep,
            #keep,
            (va: int) -> (g(va) else #fuelExhausted -> live[0]),
            (va: int, _vb: int) -> va,
            (vb: int) -> vb
        );
        if n > 2 { 999 + live.len } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "join3_right_only_handler_post_trip_bounded_and_owned_rc",
            PrimOp::Join3,
            r#"
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local lhs = Map((1, n));
        local rhs = Map((2, n - 1));
        local _ = lhs.join3(
            rhs,
            #keep,
            #keep,
            #keep,
            (va: int) -> va,
            (va: int, _vb: int) -> va,
            (vb: int) -> (g(vb) else #fuelExhausted -> live[0])
        );
        if n > 2 { 999 + live.len } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "join_diff_fueled_owned_rc_and_bounded_exhaustion",
            PrimOp::JoinDiff,
            r#"
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local m0 = Map((1, n), (2, n + 1));
        local m1 = Map((1, n), (2, n + 2), (3, n + 3));
        local diffed = m0.diff(m1, #symmetric);
        local sub = g(n - 1);
        sub + diffed.len + live.len
    };
main() -> (int, int) = (
    g(2) else #fuelExhausted -> -2,
    g(5) else #fuelExhausted -> -2
);
"#,
            "tuple:(int:8,int:-2)",
        ),
        (
            "join_nway_fueled_owned_rc_and_bounded_exhaustion",
            PrimOp::JoinNWay,
            r#"
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local m1 = Map((1, n), (2, n + 1));
        local m2 = Map((2, n + 2), (3, n + 3));
        local m3 = Map((2, n + 4), (4, n + 5));
        local joined = joinN(m1, m2, m3);
        local sub = g(n - 1);
        sub + joined.len + live.len
    };
main() -> (int, int) = (
    g(2) else #fuelExhausted -> -2,
    g(5) else #fuelExhausted -> -2
);
"#,
            "tuple:(int:6,int:-2)",
        ),
    ];

    for &(tag, prim, src, want) in callback_cases {
        let unit = assert_4way(tag, src, want)?;
        assert!(
            has_prim(&unit, prim)?,
            "{tag}: expected elaborated ZIR to contain {prim:?}"
        );
    }
    Ok(())
}

/// `R4-R9-U3`: End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT
/// == Post-PE JIT == stripped AOT ELF < 1 MB`, `live_objects() == 0`) for `@fuel`
/// self-recursive and mutually recursive `&&&` / `|||` functions.
#[test]
fn r4_r9_u3_fuel_par_bool_self_and_mutual_4way_parity() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "fuel_par_bool_self_and_probe_c",
            r#"
@fuel(4) ev(n: int) -> bool | #fuelExhausted = if n <= 0 { true } else { ev(n - 1) &&& true };
main() -> int = (if (ev(3) else #fuelExhausted -> false) { 1 } else { 0 }) + (if (ev(8) else #fuelExhausted -> true) { 10 } else { 0 });
"#,
            "int:11",
        ),
        (
            "fuel_par_bool_self_or_boundary",
            r#"
@fuel(4) or_rec(n: int) -> bool | #fuelExhausted = if n <= 0 { false } else { or_rec(n - 1) ||| false };
main() -> int =
    (if (or_rec(4) else #fuelExhausted -> true) { 1 } else { 0 })
    + (if (or_rec(5) else #fuelExhausted -> true) { 10 } else { 0 });
"#,
            "int:10",
        ),
        (
            "fuel_par_bool_mutual_and_or_probe_d",
            r#"
@fuel(4) even_pb(n: int) -> bool | #fuelExhausted =
    if n <= 0 { true } else { odd_pb(n - 1) &&& true };
@fuel(4) odd_pb(n: int) -> bool | #fuelExhausted =
    if n <= 0 { false } else { even_pb(n - 1) ||| false };
main() -> int =
    (if (even_pb(4) else #fuelExhausted -> false) { 1 } else { 0 })
    + (if (odd_pb(3) else #fuelExhausted -> false) { 10 } else { 0 })
    + (if (even_pb(5) else #fuelExhausted -> true) { 100 } else { 0 })
    + (if (odd_pb(5) else #fuelExhausted -> true) { 1000 } else { 0 });
"#,
            "int:1111",
        ),
        (
            "fuel_par_bool_mutual_owned_rc_cleanup",
            r#"
@fuel(4) even_rc(n: int) -> bool | #fuelExhausted =
    if n <= 0 { true } else {
        local live = [n, n + 1];
        (odd_rc(n - 1) &&& (live.len == 2))
    };
@fuel(4) odd_rc(n: int) -> bool | #fuelExhausted =
    if n <= 0 { false } else {
        local live = [n, n + 2];
        (even_rc(n - 1) ||| (live.len == 99))
    };
main() -> int =
    (if (even_rc(4) else #fuelExhausted -> false) { 1 } else { 0 })
    + (if (even_rc(6) else #fuelExhausted -> true) { 10 } else { 0 });
"#,
            "int:11",
        ),
    ];

    for &(tag, src, want) in cases {
        let _ = assert_4way(tag, src, want)?;
    }
    Ok(())
}
