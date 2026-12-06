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

fn scc_ids_by_name(unit: &zed_driver::CompiledUnit, name: &str) -> Vec<u32> {
    let mut out: Vec<u32> = unit
        .staged
        .rec_effects
        .defs
        .iter()
        .filter_map(|(&def_id, eff)| {
            let info = unit.staged.resolved.def(def_id)?;
            (unit.interner.resolve(info.name) == Some(name)).then_some(eff.scc_id)
        })
        .collect();
    out.sort_unstable();
    out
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

/// `R4-R8-U1`: Canonical ZIR `FuelSccPlan` + typed overload resolution keep
/// `zed-kernel`, Pre-PE JIT, Post-PE JIT, and AOT 4-way identical across
/// overloaded calls, overloaded first-class/punned values, and statically dead
/// or PE-pruned branches (`live_objects() == 0`).
#[test]
fn r4_r8_u1_overload_and_dead_branch_4way_parity() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "overload_callee_same_arity_no_phantom_scc",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { h(n - 1) };
@fuel(3) h(n: int) -> int | #fuelExhausted = n;
@fuel(3) h(b: bool) -> int | #fuelExhausted = g(1) + g(1) + g(1) + g(1) + g(1) + g(1);
main() -> (int, int) = (h(true) else #fuelExhausted -> -1, g(2) else #fuelExhausted -> -2);
"#,
            "tuple:(int:0,int:1)",
        ),
        (
            "overload_callee_diff_arity_no_phantom_scc",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { h(n - 1, 0) };
@fuel(3) h(n: int, k: int) -> int | #fuelExhausted = n + k;
@fuel(3) h(b: bool) -> int | #fuelExhausted = g(1) + g(1) + g(1) + g(1) + g(1) + g(1);
main() -> (int, int) = (h(true) else #fuelExhausted -> -1, g(2) else #fuelExhausted -> -2);
"#,
            "tuple:(int:0,int:1)",
        ),
        (
            "overload_callee_unfueled_peer_no_phantom_scc",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { h(n - 1) };
h(n: int) -> int = n;
@fuel(3) h(b: bool) -> int | #fuelExhausted = g(1) + g(1) + g(1) + g(1) + g(1) + g(1);
main() -> (int, int) = (h(true) else #fuelExhausted -> -1, g(2) else #fuelExhausted -> -2);
"#,
            "tuple:(int:0,int:1)",
        ),
        (
            "overload_first_class_value_no_phantom_scc",
            r#"
ap(cb: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = cb(x);
@fuel(2) pong(b: bool) -> int | #fuelExhausted = if b { ping(2) } else { pong(false) };
@fuel(2) ping(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(pong, n - 1) };
@fuel(2) pong(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(ping, n - 1) };
main() -> int = pong(true) else #fuelExhausted -> -1;
"#,
            "int:0",
        ),
        (
            "overload_punned_record_field_selected_only",
            r#"
use_rec(r: { pong_fc: int -> int | #fuelExhausted }, x: int) -> int | #fuelExhausted =
    match r { { pong_fc: f } -> f(x) };
@fuel(2) pong_fc(b: bool) -> int | #fuelExhausted = if b { ping_fc(2) } else { pong_fc(false) };
@fuel(2) ping_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { use_rec({ pong_fc: }, n - 1) };
@fuel(2) pong_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { ping_fc: }; match r { { ping_fc: f } -> f(n - 1) } };
main() -> (int, int) = (
    pong_fc(true) else #fuelExhausted -> -1,
    ping_fc(3) else #fuelExhausted -> -2
);
"#,
            "tuple:(int:0,int:-2)",
        ),
        (
            "dead_branch_const_cmp_4way_parity",
            r#"
@fuel(2) a(n: int) -> int | #fuelExhausted = if 1 > 2 { b(n) } else { n };
@fuel(2) b(n: int) -> int | #fuelExhausted = a(n) + a(n) + a(n) + a(n) + a(n);
main() -> (int, int) = (b(1) else #fuelExhausted -> -1, a(3) else #fuelExhausted -> -2);
"#,
            "tuple:(int:5,int:3)",
        ),
        (
            "dead_branch_const_false_4way_parity",
            r#"
@fuel(2) a(n: int) -> int | #fuelExhausted = if false { b(n) } else { n };
@fuel(2) b(n: int) -> int | #fuelExhausted = a(n) + a(n) + a(n) + a(n) + a(n);
main() -> (int, int) = (b(1) else #fuelExhausted -> -1, a(3) else #fuelExhausted -> -2);
"#,
            "tuple:(int:5,int:3)",
        ),
        (
            "dead_branch_pe_pruned_expr_4way_parity",
            r#"
@fuel(2) a(n: int) -> int | #fuelExhausted = if 1 + 1 == 3 { b(n) } else { n };
@fuel(2) b(n: int) -> int | #fuelExhausted = a(n) + a(n) + a(n) + a(n) + a(n);
main() -> (int, int) = (b(1) else #fuelExhausted -> -1, a(3) else #fuelExhausted -> -2);
"#,
            "tuple:(int:5,int:3)",
        ),
    ];
    for &(tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }

    // Direct `rec_effects` SCC partition checks (`#1077` for `rec_effects_ast.rs` +
    // `TypedUnit::selected_{call_arg,record_field}_pun`): unrelated overloads must NOT
    // be merged into the fueled SCC in `rec_effects`, while selected overloads MUST.
    let u_callee = compile_source("u1_scc_callee", cases[0].1, CompileConfig::default())?;
    let g_sccs = scc_ids_by_name(&u_callee, "g");
    let h_sccs = scc_ids_by_name(&u_callee, "h");
    assert_eq!(g_sccs.len(), 1);
    assert_eq!(h_sccs.len(), 2);
    assert!(
        !h_sccs.contains(&g_sccs[0]),
        "overloaded callee `h(bool)` must not merge into `g`'s rec_effects SCC: g={g_sccs:?} h={h_sccs:?}"
    );

    let u_val = compile_source("u1_scc_val", cases[3].1, CompileConfig::default())?;
    let ping_sccs = scc_ids_by_name(&u_val, "ping");
    let pong_sccs = scc_ids_by_name(&u_val, "pong");
    assert_eq!(ping_sccs.len(), 1);
    assert_eq!(pong_sccs.len(), 2);
    assert_eq!(
        pong_sccs.iter().filter(|&&id| id == ping_sccs[0]).count(),
        1,
        "only `pong(int)` — never `pong(bool)` — may share `ping`'s rec_effects SCC: ping={ping_sccs:?} pong={pong_sccs:?}"
    );

    let u_rec_pun = compile_source("u1_scc_rec_pun", cases[4].1, CompileConfig::default())?;
    let pfc_sccs = scc_ids_by_name(&u_rec_pun, "ping_fc");
    let qfc_sccs = scc_ids_by_name(&u_rec_pun, "pong_fc");
    assert_eq!(pfc_sccs.len(), 1);
    assert_eq!(qfc_sccs.len(), 2);
    assert_eq!(
        qfc_sccs.iter().filter(|&&id| id == pfc_sccs[0]).count(),
        1,
        "only `pong_fc(int)` — never `pong_fc(bool)` — may share `ping_fc`'s rec_effects SCC: ping_fc={pfc_sccs:?} pong_fc={qfc_sccs:?}"
    );

    // Overloaded callback passed to builtin combinator (`sortBy`) exercises
    // `rec_effects_ast::check_callback_args` typed overload selection.
    assert_4way(
        "overload_sort_by_callback_selected_only",
        r#"
@fuel(2) kfn(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { kfn(n - 1) + 1 };
@fuel(2) kfn(b: bool) -> int | #fuelExhausted = if b { 1 } else { 0 };
first0(xs: [int]) -> int = xs[0] else #outOfBounds -> -9;
main() -> (int, int) = (
    first0(Seq(2, 1).sortBy(kfn)) else #fuelExhausted -> -1,
    kfn(true) else #fuelExhausted -> -2
);
"#,
        "tuple:(int:1,int:1)",
    )?;
    Ok(())
}

/// `R4-R8-U3`: `local_rec_cycle` / `E_INVALID_FUEL` rejects local recursive
/// functions wrapped inside `Expr::ParBool` (`&&&` / `|||`) and `Expr::Annotated`
/// (`@after(...)` / `@note ...`).
#[test]
fn r4_r8_u3_par_bool_and_annotated_local_rec_cycle_rejected() -> TestRes {
    let bad_cases: &[(&str, &str)] = &[
        (
            "local_rec_par_bool_and",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> bool = if k <= 0 { true } else { rec(k - 1) &&& true };
        if rec(n) { 1 } else { 0 }
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_par_bool_or",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> bool = if k <= 0 { false } else { rec(k - 1) ||| false };
        if rec(n) { 1 } else { 0 }
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_annotated_expr_body",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = if k <= 0 { 0 } else { local v = @after(k) rec(k - 1); v + 1 };
        rec(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_annotated_arg_expr",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = if k <= 0 { 0 } else { local v = @after(rec(k - 1)) 1; v };
        rec(n)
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

/// `R4-R8-U4`: Callback-invoking collection `PrimOp`s (`sortBy`, `chunkBy`,
/// `scan`, `group`, `discardTopDown`) emit a post-call fuel-tripped check in
/// native JIT & AOT so a tripped enclosing SCC aborts immediately without
/// executing post-trip `spin(0)` and releases all owned heap values (`live_objects == 0`).
#[test]
fn r4_r8_u4_callback_join_prims_post_trip_early_exit_4way() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "sort_by_post_trip_spin_and_owned_rc",
            r#"
spin(n: int) -> int = loop t { while t >= 0; initial s = 0; s' = s + 1; }.s + n;
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1, n + 2];
        local _ = Seq(n - 1, n).sortBy((x: int) -> (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0));
        if n > 2 { spin(0) } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "chunk_by_post_trip_spin_and_owned_rc",
            r#"
spin(n: int) -> int = loop t { while t >= 0; initial s = 0; s' = s + 1; }.s + n;
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local _ = Seq(n - 1, n).chunkBy((x: int) -> (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0));
        if n > 2 { spin(0) } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "scan_post_trip_spin_and_owned_rc",
            r#"
spin(n: int) -> int = loop t { while t >= 0; initial s = 0; s' = s + 1; }.s + n;
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local _ = [n - 1, n].scan(0, (a: int, x: int) -> a + (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0), #sequential);
        if n > 2 { spin(0) } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "group_post_trip_spin_and_owned_rc",
            r#"
spin(n: int) -> int = loop t { while t >= 0; initial s = 0; s' = s + 1; }.s + n;
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local _ = [n - 1, n].group((x: int) -> (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0));
        if n > 2 { spin(0) } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "discard_post_trip_spin_and_owned_rc",
            r#"
spin(n: int) -> int = loop t { while t >= 0; initial s = 0; s' = s + 1; }.s + n;
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local _ = Set(n - 1, n).discardTopDown((x: int) -> (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0) >= 0).len;
        if n > 2 { spin(0) } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "slice_by_key_post_trip_spin_and_owned_rc",
            r#"
spin(n: int) -> int = loop t { while t >= 0; initial s = 0; s' = s + 1; }.s + n;
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local live = [n, n + 1];
        local _ = Seq(n - 1).sliceByKey((x: int) -> (g(x) else #fuelExhausted -> live[0]), 0..=100);
        if n > 2 { spin(0) } else { live.len }
    };
main() -> int = g(5) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
    ];
    for &(tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}

/// `R4-R8-U5`: Non-UFCS punned record destructuring (`match r { { pong_fc: f } -> ... }`,
/// zero `.pong_fc` field access) enforces `E_FUEL_SCC_MISMATCH` directly via
/// `infer_decl/order.rs::record_field_pun_resolution`.
#[test]
fn r4_r8_u5_non_ufcs_punned_record_destructuring_scc_mismatch() -> TestRes {
    let cases: &[(&str, &str)] = &[
        (
            "non_ufcs_punned_record_destructuring_diff_fuel",
            r#"
@fuel(1) ping_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { pong_fc: }; match r { { pong_fc: f } -> f(n - 1) } };
@fuel(5) pong_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { ping_fc: }; match r { { ping_fc: f } -> f(n - 1) } };
main() -> int = ping_fc(2) else #fuelExhausted -> -1;
"#,
        ),
        (
            "non_ufcs_punned_record_destructuring_partial_fuel",
            r#"
@fuel(2) ping_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { pong_fc: }; match r { { pong_fc: f } -> f(n - 1) } };
pong_fc(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local r = { ping_fc: }; match r { { ping_fc: f } -> f(n - 1) } };
main() -> int = ping_fc(2) else #fuelExhausted -> -1;
"#,
        ),
    ];
    for &(tag, src) in cases {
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

/// `R4-R8-U1`: `FuelLimits::with_scc_plan` carries a canonical `FuelSccPlan`
/// built on pre-PE ZIR across a PE-pruned ZIR whose back-edge was folded away.
#[test]
fn r4_r8_u1_fuel_scc_plan_with_overrides_across_pruned_zir() -> TestRes {
    use zed_codegen::{FuelLimits, FuelSccPlan};
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, ZirType};

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (f0, b0, p0) = b.begin_function(
        interner.intern("a"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (f1, b1, p1) = b.begin_function(
        interner.intern("b"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, r0) = b.emit_apply(
        b0,
        ApplyTarget::Direct(f1),
        &[p0[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(b0, &r0)?;
    let (_, r1) = b.emit_apply(
        b1,
        ApplyTarget::Direct(f0),
        &[p1[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(b1, &r1)?;
    b.set_entry(f0);
    let full_zir = b.finish();

    let empty_plan = FuelSccPlan::build(&full_zir, &FuelLimits::new());
    assert_eq!(empty_plan.effective_limit(f0), None);

    let base_fuel = FuelLimits::new().with_limit(f0, 4);
    let canonical = FuelSccPlan::build(&full_zir, &base_fuel);
    assert_eq!(canonical.scc_id_of(f0), canonical.scc_id_of(f1));
    assert_eq!(canonical.effective_limit(f1), Some(4));

    let mut bp = ModuleBuilder::new();
    let (pf0, pb0, _) = bp.begin_function(
        interner.intern("a"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (pf1, pb1, _) = bp.begin_function(
        interner.intern("b"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, c0) = bp.emit_const(pb0, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, c1) = bp.emit_const(pb1, ConstVal::Int(Int::zero()), int_f, sp)?;
    bp.set_region_results(pb0, &[c0])?;
    bp.set_region_results(pb1, &[c1])?;
    bp.set_entry(pf0);
    let pruned_zir = bp.finish();

    let carried = base_fuel.with_scc_plan(&canonical);
    let replayed = FuelSccPlan::build(&pruned_zir, &carried);
    assert_eq!(replayed.scc_id_of(pf0), canonical.scc_id_of(f0));
    assert_eq!(replayed.scc_id_of(pf1), canonical.scc_id_of(f1));
    assert_eq!(replayed.effective_limit(pf1), Some(4));
    Ok(())
}

/// `R4-R8-W1` Round 2 (`rec/calls.rs`): `Expr::ParBool` (`&&&`/`|||`) and
/// `Expr::Annotated` (`@after(...)`) are walked exhaustively during top-level
/// SCC ordering so `@total` cannot certify infinite recursion as acyclic and
/// mismatched `@fuel` mutual cycles cannot evade `E_FUEL_SCC_MISMATCH`.
#[test]
fn r4_r8_r2_par_bool_and_annotated_total_and_fuel_scc_enforced() -> TestRes {
    let total_cases: &[(&str, &str)] = &[
        (
            "total_inf_par_bool_and",
            r#"
@total inf(n: int) -> bool = inf(n + 1) &&& true;
main() -> int = 0;
"#,
        ),
        (
            "total_inf_annotated_expr",
            r#"
@total inf(n: int) -> int = { local v = @after(n) inf(n + 1); v };
main() -> int = 0;
"#,
        ),
        (
            "total_inf_annotated_arg",
            r#"
@total inf(n: int) -> int = { local v = @after(inf(n + 1)) 1; v };
main() -> int = 0;
"#,
        ),
    ];
    for &(tag, src) in total_cases {
        let unit = compile_source(tag, src, CompileConfig::default())?;
        assert!(
            unit.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code == "E_TOTAL_UNPROVED_TERMINATION"),
            "{tag}: expected E_TOTAL_UNPROVED_TERMINATION, got {:?}",
            unit.diagnostics.as_slice()
        );
    }

    let mismatch_cases: &[(&str, &str)] = &[
        (
            "fuel_mismatch_via_par_bool_and",
            r#"
@fuel(1) ping(n: int) -> bool | #fuelExhausted = if n <= 0 { true } else { pong(n - 1) &&& true };
@fuel(5) pong(n: int) -> bool | #fuelExhausted = if n <= 0 { true } else { ping(n - 1) &&& true };
main() -> int = 0;
"#,
        ),
        (
            "fuel_mismatch_via_annotated_expr",
            r#"
@fuel(1) ping(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { local v = @after(n) pong(n - 1); v };
@fuel(5) pong(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { local v = @after(n) ping(n - 1); v };
main() -> int = 0;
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
