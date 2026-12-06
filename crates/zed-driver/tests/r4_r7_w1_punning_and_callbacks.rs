//! Regressions for `R4-R7-W1` punning, UFCS, and collection-callback fuel enforcement:
//! 1. `R4-R7-U1`: Punned call-arg, punned record-field, and zero-arg UFCS mutual
//!    fueled SCC 4-way parity (`live_objects == 0`) + `E_FUEL_SCC_MISMATCH` enforcement.
//! 2. `R4-R7-U3`: `local_rec_cycle` / `E_INVALID_FUEL` enforcement on punned record
//!    fields (`{ rec: }`), punned struct constructors (`Holder(rec:)`), punned
//!    indirect calls (`ap(rec:, k - 1)`), and lambda default params (`(f = rec) -> ...`).
//! 3. `R4-R7-U5`: Direct fueled function callbacks passed into `zed-kernel`
//!    `apply_value_call` collection primitives (`sortBy`, `chunkBy`, `scan`) — both
//!    fresh entry at exact `limit` vs `limit + 1` and re-entry from inside the SCC.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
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
    Ok(())
}

/// `R4-R7-U1`: Punned call args, punned record fields, and zero-arg UFCS
/// field calls between mutually recursive `@fuel(n)` functions share one SCC
/// across `zed-check` (`E_FUEL_SCC_MISMATCH`), `zed-stage`, `zed-kernel`, JIT, and AOT.
#[test]
fn r4_r7_u1_punned_and_ufcs_mutual_fueled_scc_4way_and_mismatch() -> TestRes {
    let parity_cases: &[(&str, &str, &str)] = &[
        (
            "punned_call_arg_mutual_scc",
            r#"
ap_p(pong_fc: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = pong_fc(x);
ap_q(ping_fc: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = ping_fc(x);
@fuel(2) ping_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap_p(pong_fc:, x: n - 1) };
@fuel(2) pong_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap_q(ping_fc:, x: n - 1) };
main() -> (int, int, int) = (
    ping_fc(2) else #fuelExhausted -> -1,
    ping_fc(3) else #fuelExhausted -> -2,
    ping_fc(5) else #fuelExhausted -> -3
);
"#,
            "tuple:(int:0,int:-2,int:-3)",
        ),
        (
            "punned_record_field_mutual_scc",
            r#"
@fuel(2) ping_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { pong_fc: }; local f = r.pong_fc; f(n - 1) };
@fuel(2) pong_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { ping_fc: }; local f = r.ping_fc; f(n - 1) };
main() -> (int, int, int) = (
    ping_fc(2) else #fuelExhausted -> -1,
    ping_fc(3) else #fuelExhausted -> -2,
    ping_fc(5) else #fuelExhausted -> -3
);
"#,
            "tuple:(int:0,int:-2,int:-3)",
        ),
        (
            "zero_arg_ufcs_field_mutual_scc",
            r#"
@fuel(2) ping_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { (n - 1).pong_fc };
@fuel(2) pong_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { (n - 1).ping_fc };
main() -> (int, int, int) = (
    ping_fc(2) else #fuelExhausted -> -1,
    ping_fc(3) else #fuelExhausted -> -2,
    ping_fc(5) else #fuelExhausted -> -3
);
"#,
            "tuple:(int:0,int:-2,int:-3)",
        ),
        (
            "overloaded_punned_call_arg_mutual_scc",
            r#"
ap_p(pong_fc: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = pong_fc(x);
ap_q(ping_fc: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = ping_fc(x);
pong_fc(b: bool) -> int = if b { 2 } else { 0 };
@fuel(2) ping_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap_p(pong_fc:, x: n - 1) };
@fuel(2) pong_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap_q(ping_fc:, x: n - 1) };
main() -> (int, int, int) = (
    ping_fc(2) else #fuelExhausted -> -1,
    ping_fc(3) else #fuelExhausted -> -2,
    pong_fc(true)
);
"#,
            "tuple:(int:0,int:-2,int:2)",
        ),
    ];
    for &(tag, src, want) in parity_cases {
        assert_4way(tag, src, want)?;
    }

    // Mismatched / partial `@fuel` across punned mutual SCCs MUST fail with `E_FUEL_SCC_MISMATCH`.
    let mismatch_cases: &[(&str, &str)] = &[
        (
            "punned_call_arg_fuel_mismatch",
            r#"
ap_p(pong_fc: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = pong_fc(x);
ap_q(ping_fc: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = ping_fc(x);
@fuel(1) ping_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap_p(pong_fc:, x: n - 1) };
@fuel(5) pong_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap_q(ping_fc:, x: n - 1) };
main() -> int = ping_fc(2) else #fuelExhausted -> -1;
"#,
        ),
        (
            "punned_record_field_fuel_mismatch",
            r#"
@fuel(1) ping_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { pong_fc: }; local f = r.pong_fc; f(n - 1) };
@fuel(5) pong_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { ping_fc: }; local f = r.ping_fc; f(n - 1) };
main() -> int = ping_fc(2) else #fuelExhausted -> -1;
"#,
        ),
        (
            "punned_record_field_partial_fuel",
            r#"
@fuel(2) ping_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { pong_fc: }; local f = r.pong_fc; f(n - 1) };
pong_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { ping_fc: }; local f = r.ping_fc; f(n - 1) };
main() -> int = ping_fc(2) else #fuelExhausted -> -1;
"#,
        ),
        (
            "zero_arg_ufcs_field_fuel_mismatch",
            r#"
@fuel(1) ping_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { (n - 1).pong_fc };
@fuel(5) pong_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { (n - 1).ping_fc };
main() -> int = ping_fc(2) else #fuelExhausted -> -1;
"#,
        ),
    ];
    for &(tag, src) in mismatch_cases {
        let unit = compile_source(tag, src, CompileConfig::default())?;
        assert!(
            unit.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code == "E_FUEL_SCC_MISMATCH"),
            "{tag}: expected E_FUEL_SCC_MISMATCH, got {:?}",
            unit.diagnostics.as_slice()
        );
    }
    Ok(())
}

/// `R4-R7-U3`: `local_rec_cycle` / `E_INVALID_FUEL` catches punned record
/// fields (`{ rec: }`), punned struct constructors (`Holder(rec:)`), punned
/// indirect calls (`ap(rec:, k - 1)`), mutual punned cycles, and lambda defaults.
#[test]
fn r4_r7_u3_punned_record_ctor_indirect_and_lambda_default_rejected() -> TestRes {
    let bad_cases: &[(&str, &str)] = &[
        (
            "local_rec_punned_record_field",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = { local r = { rec: }; local f = r.rec; if k <= 0 { 0 } else { f(k - 1) + 1 } };
        rec(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_punned_struct_ctor",
            r#"
struct Holder { rec: int -> int }
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = { local h = Holder(rec:); local f = h.rec; if k <= 0 { 0 } else { f(k - 1) + 1 } };
        rec(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_punned_indirect_call",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = {
            local ap = (rec: int -> int, x: int) -> rec(x);
            if k <= 0 { 0 } else { ap(rec:, k - 1) + 1 }
        };
        rec(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_lambda_default_param",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = if k <= 0 { 0 } else { ((f: int -> int = rec) -> f(k - 1))() + 1 };
        rec(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_mutual_punned_record_and_ctor",
            r#"
struct WrapA { a: int -> int }
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        a(k: int) -> int = { local r = { b: }; local f = r.b; if k <= 0 { 0 } else { f(k - 1) + 1 } };
        b(k: int) -> int = { local h = WrapA(a:); local f = h.a; if k <= 0 { 0 } else { f(k - 1) + 1 } };
        a(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
    ];
    for &(tag, src) in bad_cases {
        let unit = compile_source(tag, src, CompileConfig::default())?;
        assert!(
            unit.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code == "E_INVALID_FUEL"),
            "{tag}: expected E_INVALID_FUEL, got {:?}",
            unit.diagnostics.as_slice()
        );
    }
    Ok(())
}

/// `R4-R7-U5`: Direct fueled function callbacks passed to `apply_value_call`
/// collection primitives (`sortBy`, `chunkBy`, `scan`) enforce exact `@fuel(n)` limits
/// on both fresh entry (`limit` vs `limit + 1`) and re-entry from inside the SCC.
#[test]
fn r4_r7_u5_apply_value_call_direct_fueled_callbacks_4way_parity() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "sort_by_direct_fueled_fresh_boundary",
            r#"
@fuel(2) kfn(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { kfn(n - 1) + 1 };
first0(xs: [int]) -> int = xs[0] else #outOfBounds -> -9;
main() -> (int, int) = (
    first0(Seq(2, 1).sortBy(kfn)) else #fuelExhausted -> -1,
    first0(Seq(3, 1).sortBy(kfn)) else #fuelExhausted -> -2
);
"#,
            "tuple:(int:1,int:-2)",
        ),
        (
            "chunk_by_direct_fueled_fresh_boundary",
            r#"
@fuel(2) kfn(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { kfn(n - 1) + 1 };
main() -> (int, int) = (
    (Seq(2, 1).chunkBy(kfn).len) else #fuelExhausted -> -1,
    (Seq(3, 1).chunkBy(kfn).len) else #fuelExhausted -> -2
);
"#,
            "tuple:(int:2,int:-2)",
        ),
        (
            "scan_direct_fueled_fresh_and_reentry",
            r#"
@fuel(2) acc_f(a: int, x: int) -> int | #fuelExhausted =
    if x <= 0 { a } else { acc_f(a + 1, x - 1) };
first0(xs: [int]) -> int = xs[0] else #outOfBounds -> -9;
main() -> (int, int) = (
    first0([2].scan(0, acc_f, #sequential)) else #fuelExhausted -> -1,
    first0([3].scan(0, acc_f, #sequential)) else #fuelExhausted -> -2
);
"#,
            "tuple:(int:2,int:-2)",
        ),
        (
            "scan_direct_fueled_reentry_inside_scc",
            r#"
@fuel(2) rec_scan(a: int, x: int) -> int | #fuelExhausted =
    if x <= 0 { a } else { first0([x - 1].scan(a + 1, rec_scan, #sequential)) };
first0(xs: [int]) -> int = xs[0] else #outOfBounds -> 0;
main() -> (int, int) = (
    rec_scan(0, 2) else #fuelExhausted -> -1,
    rec_scan(0, 5) else #fuelExhausted -> -2
);
"#,
            "tuple:(int:2,int:-2)",
        ),
    ];
    for &(tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}
