//! `#1077` Regressions for Ring-`R4` Round-7 Convergence Wave `R4-R7-W1`
//! (`R4-R7-U1` through `R4-R7-U5`):
//! - `R4-R7-U1`: Canonical fueled SCC partition across `zed-stage`, `zed-kernel`,
//!   and `zed-codegen` for mutually recursive first-class function values and aliases.
//! - `R4-R7-U2`: Top-down active scope search in `FuelScopeStack` and `zed-kernel`
//!   for interleaved distinct fueled SCCs (`A -> B -> A`, finite & infinite).
//! - `R4-R7-U3`: Closing first-class alias/branch/mutual evasion of `local_rec_cycle`
//!   under `@fuel(n)` (`E_INVALID_FUEL`).
//! - `R4-R7-U4`: Post-trip spin 4-way regressions (`p2_spin_after_trip`,
//!   `p3_closure_spin_after_trip`) killing reverts of `emit_post_non_scc_fuel_check`.
//! - `R4-R7-U5`: Option-Y compositional 4-way unwind parity when unfueled helpers
//!   catch `#fuelExhausted` (`p5_helper_burn_after_trip` + observable port-log &
//!   value parity across `zed-kernel`, Pre-PE JIT, Post-PE JIT, and AOT ELF).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, FuelLimits, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object_with_fuel, link_executable,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, EvalSession, FuncFuelEntry, FuncFuelTable, MemoryPorts,
    PortOp as KernelPortOp, Prim, Term, TermArena, Value,
};
use zed_num::Int;
use zed_rt::{ClockReading, PortCaps, PortError, RtContext, RtPortHost};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PortOp as ZirPortOp,
    PrimOp, RegionKind, ZirType, plan_module_rc,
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

/// `R4-R7-U1`: First-class function value references and local aliases between
/// mutually recursive `@fuel(n)` functions share one canonical SCC across
/// `zed-stage`, `zed-kernel`, Pre-PE JIT, Post-PE JIT, and AOT ELF (`live == 0`).
#[test]
fn r4_r7_u1_first_class_mutual_fueled_scc_4way_parity() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "h2c_firstclass_mutual",
            r#"
ap(cb: int -> int | #fuelExhausted, a: int) -> int | #fuelExhausted = cb(a);
@fuel(1) a(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(b, n - 1) };
@fuel(1) b(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(a, n - 1) };
main() -> (int, int) = (a(1) else #fuelExhausted -> -1, a(40) else #fuelExhausted -> -2);
"#,
            "tuple:(int:0,int:-2)",
        ),
        (
            "h2d_small",
            r#"
ap(cb: int -> int | #fuelExhausted, a: int) -> int | #fuelExhausted = cb(a);
@fuel(1) a(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(b, n - 1) };
@fuel(1) b(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(a, n - 1) };
main() -> (int, int, int, int) = (
    a(1) else #fuelExhausted -> -1,
    a(2) else #fuelExhausted -> -2,
    a(3) else #fuelExhausted -> -3,
    b(2) else #fuelExhausted -> -4
);
"#,
            "tuple:(int:0,int:-2,int:-3,int:-4)",
        ),
        (
            "h2g_alias",
            r#"
@fuel(1) a(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { local k = b; k(n - 1) };
@fuel(1) b(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { local k = a; k(n - 1) };
main() -> (int, int, int, int) = (
    a(1) else #fuelExhausted -> -1,
    a(2) else #fuelExhausted -> -2,
    a(3) else #fuelExhausted -> -3,
    b(2) else #fuelExhausted -> -4
);
"#,
            "tuple:(int:0,int:-2,int:-3,int:-4)",
        ),
        (
            "h4b_fueled_peer",
            r#"
ap(cb: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = cb(x);
@fuel(3) a(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(h, n - 1) + 1 };
@fuel(3) h(n: int) -> int | #fuelExhausted = a(n);
main() -> (int, int, int, int, int) = (
    a(1) else #fuelExhausted -> -1,
    a(2) else #fuelExhausted -> -2,
    a(3) else #fuelExhausted -> -3,
    a(4) else #fuelExhausted -> -4,
    a(7) else #fuelExhausted -> -7
);
"#,
            "tuple:(int:1,int:-2,int:-3,int:-4,int:-7)",
        ),
        (
            "h4c_unfueled_helper_alias",
            r#"
ap(cb: int -> int | #fuelExhausted, x: int) -> int | #fuelExhausted = cb(x);
@fuel(3) a(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { local f = ap; f(h, n - 1) + 1 };
@fuel(3) h(n: int) -> int | #fuelExhausted = a(n);
main() -> (int, int, int, int, int) = (
    a(1) else #fuelExhausted -> -1,
    a(2) else #fuelExhausted -> -2,
    a(3) else #fuelExhausted -> -3,
    a(4) else #fuelExhausted -> -4,
    a(7) else #fuelExhausted -> -7
);
"#,
            "tuple:(int:1,int:-2,int:-3,int:-4,int:-7)",
        ),
        (
            "ping_fc_pong_fc",
            r#"
ap(cb: int -> (int | #fuelExhausted), x: int) -> int | #fuelExhausted = cb(x);
@fuel(2) ping_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(pong_fc, n - 1) };
@fuel(2) pong_fc(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { ap(ping_fc, n - 1) };
main() -> (int, int, int) = (
    ping_fc(2) else #fuelExhausted -> -7,
    ping_fc(3) else #fuelExhausted -> -9,
    ping_fc(5) else #fuelExhausted -> -8
);
"#,
            "tuple:(int:0,int:-9,int:-8)",
        ),
    ];
    for &(tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}

/// `R4-R7-U2`: Interleaved distinct fueled SCCs `A -> B -> A` reuse `A`'s outer
/// active scope in both `FuelScopeStack` and `zed-kernel` (bounded finite calls
/// exhaust cleanly; non-decreasing `a(0)` returns `#fuelExhausted` with zero
/// `#stackOverflow` and zero hang).
#[test]
fn r4_r7_u2_interleaved_distinct_fueled_sccs_4way_parity() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "interleaved_a_b_a_finite_50",
            r#"
@fuel(10) b(cb: int -> (int | #fuelExhausted), n: int) -> int | #fuelExhausted =
    if n < -999 { b(cb, n + 1) } else { cb(n) };
@fuel(2) a(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { b((k: int) -> a(k - 1), n) + 1 };
main() -> (int, int) = (a(2) else #fuelExhausted -> -1, a(50) else #fuelExhausted -> -2);
"#,
            "tuple:(int:2,int:-2)",
        ),
        (
            "interleaved_a_b_a_nondecreasing_zero",
            r#"
@fuel(2) b(cb: int -> (int | #fuelExhausted), n: int) -> int | #fuelExhausted =
    if n < -999 { b(cb, n + 1) } else { cb(n) };
@fuel(2) a(n: int) -> int | #fuelExhausted = b((k: int) -> a(k + 1), n);
main() -> int = (a(0) else #fuelExhausted -> -1) else #stackOverflow -> -999;
"#,
            "int:-1",
        ),
        (
            "interleaved_walk_via_fueled_map",
            r#"
@fuel(10) my_map(cb: int -> (int | #fuelExhausted), n: int) -> int | #fuelExhausted =
    if n < -999 { my_map(cb, n + 1) } else { cb(n) };
@fuel(2) walk(n: int) -> int | #fuelExhausted =
    if n <= 0 { 1 } else { my_map((k: int) -> walk(k - 1), n) };
main() -> (int, int) = (walk(2) else #fuelExhausted -> -1, walk(50) else #fuelExhausted -> -2);
"#,
            "tuple:(int:1,int:-2)",
        ),
        (
            "interleaved_b_catches_a_fuel_and_returns",
            r#"
@fuel(10) b_catch(cb: int -> (int | #fuelExhausted), n: int) -> int | #fuelExhausted =
    if n < -999 { b_catch(cb, n + 1) } else { (cb(n) else #fuelExhausted -> 77) + 1 };
@fuel(2) a_outer(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { b_catch((k: int) -> a_outer(k - 1), n) + 1 };
main() -> (int, int) = (a_outer(2) else #fuelExhausted -> -1, a_outer(5) else #fuelExhausted -> -2);
"#,
            "tuple:(int:4,int:-2)",
        ),
    ];
    for &(tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}

/// `R4-R7-U3`: Local recursive functions under `@fuel(n)` accessed via local
/// aliases, conditional callee expressions, mutual aliases, or overloaded local
/// functions are statically rejected with `E_INVALID_FUEL`.
#[test]
fn r4_r7_u3_local_rec_first_class_evasion_rejected_with_e_invalid_fuel() -> TestRes {
    let bad_cases: &[(&str, &str)] = &[
        (
            "local_rec_alias_finite",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = { local f = rec; if k <= 0 { 0 } else { f(k - 1) + 1 } };
        rec(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_alias_infinite",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = { local f = rec; f(k + 1) + 1 };
        rec(n)
    };
main() -> int = (g(0) else #fuelExhausted -> -1) else #stackOverflow -> -999;
"#,
        ),
        (
            "local_rec_if_callee",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = if k <= 0 { 0 } else { (if k > 0 { rec } else { rec })(k - 1) + 1 };
        rec(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_mutual_alias",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        la(k: int) -> int = { local f = lb; if k <= 0 { 0 } else { f(k - 1) + 1 } };
        lb(k: int) -> int = la(k);
        la(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_overload_alias",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = { local f: int -> int = rec; if k <= 0 { 0 } else { f(k - 1) + 1 } };
        rec(a: int, b: int) -> int = a + b;
        rec(n)
    };
main() -> int = g(500) else #fuelExhausted -> -1;
"#,
        ),
        (
            "local_rec_overload_callback",
            r#"
ap(cb: int -> int, x: int) -> int = cb(x);
@fuel(1) g(n: int) -> int | #fuelExhausted =
    if n < 0 { g(n + 1) } else {
        rec(k: int) -> int = if k <= 0 { 0 } else { ap(rec, k - 1) + 1 };
        rec(a: int, b: int) -> int = a + b;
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

    // Positive control: acyclic local helper aliased inside `@fuel(n)` stays accepted!
    assert_4way(
        "local_acyclic_alias_ok",
        r#"
@fuel(3) g(n: int) -> int | #fuelExhausted = {
    inc(k: int) -> int = k + 1;
    local f = inc;
    if n <= 0 { 0 } else { g(n - 1) + f(0) }
};
main() -> (int, int) = (g(3) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
        "tuple:(int:3,int:-2)",
    )
}

/// `R4-R7-U4`: Post-trip spin regressions (`p2_spin_after_trip`,
/// `p3_closure_spin_after_trip`) killing reverts of `emit_post_non_scc_fuel_check`.
#[test]
fn r4_r7_u4_post_trip_spin_aborts_immediately_4way_parity() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "p2_spin_after_trip",
            r#"
spin(n: int) -> int = loop t { while t >= 0; initial s = 0; s' = s + 1; }.s + n;
ap(cb: int -> int | #fuelExhausted, k: int) -> int | #fuelExhausted = cb(k);
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local r = ap(g, n - 1);
        local w = if n > 2 { spin(0) } else { 0 };
        r + w + 1
    };
main() -> (int, int) = (g(2) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:2,int:-2)",
        ),
        (
            "p3_closure_spin_after_trip",
            r#"
spin(n: int) -> int = loop t { while t >= 0; initial s = 0; s' = s + 1; }.s + n;
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local cb = (k: int) -> (g(k) else #fuelExhausted -> -100);
        local r = cb(n - 1);
        local w = if n > 2 { spin(0) } else { 0 };
        r + w + 1
    };
main() -> (int, int) = (g(2) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:2,int:-2)",
        ),
    ];
    for &(tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}

/// `R4-R7-U5` (Option Y): Compositional 4-way unwind parity when unfueled
/// helpers catch `#fuelExhausted` (`p5_helper_burn_after_trip` + observable
/// port-log & value parity across `zed-kernel`, Pre-PE JIT, Post-PE JIT, AOT).
#[test]
fn r4_r7_u5_compositional_unfueled_handler_4way_and_port_log_parity() -> TestRes {
    // 1. `p5_helper_burn_after_trip`: unfueled `swallow` catches `#fuelExhausted`
    //    and runs a bounded `burn` loop before returning to `g`, which then
    //    discards `swallow`'s value and propagates `#fuelExhausted` -> `(2, -2)`.
    assert_4way(
        "p5_helper_burn_after_trip",
        r#"
burn(n: int) -> int = loop t { while t < n; initial s = 0; s' = s + 1; }.s;
swallow(cb: int -> int | #fuelExhausted, k: int) -> int = {
    local v = cb(k) else #fuelExhausted -> -7;
    if v == -7 { burn(50) } else { v }
};
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { swallow(g, n - 1) + 1 };
main() -> (int, int) = (g(2) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
        "tuple:(int:2,int:-2)",
    )?;

    // 2. Unfueled helper catching `#fuelExhausted` both inside `g` (discarded by `g` -> `-2`)
    //    and outside `g` (`swallow(g, 6)` -> `-7`) agrees across all 4 tiers (`live == 0`).
    assert_4way(
        "r4_r7_u5_helper_catches_inside_and_outside",
        r#"
swallow(cb: int -> int | #fuelExhausted, k: int) -> int =
    cb(k) else #fuelExhausted -> -7;
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { (swallow(g, n - 1) else #fuelExhausted -> -100) + 1 };
main() -> (int, int, int) = (
    g(2) else #fuelExhausted -> -1,
    g(6) else #fuelExhausted -> -2,
    swallow(g, 6)
);
"#,
        "tuple:(int:2,int:-2,int:-7)",
    )?;

    // 3. Observable `zed-kernel` port-log proof (`#1077` Option-Y killer):
    //    - Unfueled `swallow`'s `else #fuelExhausted` pushes `k` to `helper_port` -> `[3, 4, 5]`.
    //    - Fueled `g`'s own inner `else #fuelExhausted` pushes to `inner_port` -> `[]` (bypassed).
    let (k_helper_log, k_inner_log) = eval_kernel_option_y_port_logs()?;
    assert_eq!(
        k_helper_log,
        vec![3, 4, 5],
        "zed-kernel must run unfueled helper else-handler in LIFO unwind order [3, 4, 5]"
    );
    assert!(
        k_inner_log.is_empty(),
        "zed-kernel must still bypass fueled SCC's own inner else-handler, got {k_inner_log:?}"
    );

    // 4. Discriminating native Option-Y port-log parity (`R4-R7-U5`):
    //    `swallow`'s intermediate handler pushes `"c\n"` (`3` times across unwinding
    //    frames `k = 3, 4, 5`) while `g`'s inner handler pushes `"i\n"` (`0` times,
    //    bypassed by `emit_post_non_scc_fuel_check`), matching `zed-kernel` `[3, 4, 5]` & `[]`!
    let (jit_pre, jit_post, aot) = eval_native_option_y_port_logs()?;
    assert_eq!(
        jit_pre,
        (k_helper_log.len(), 0, 1),
        "Pre-PE JIT (helper=3, inner=0, outer=1) push counts must match kernel"
    );
    assert_eq!(
        jit_post,
        (k_helper_log.len(), 0, 1),
        "Post-PE JIT (helper=3, inner=0, outer=1) push counts must match kernel"
    );
    assert_eq!(
        aot,
        (k_helper_log.len(), 0, 1),
        "AOT ELF (helper=3, inner=0, outer=1) push counts must match kernel"
    );
    Ok(())
}

/// Evaluates `g(6)` (`@fuel(2)`) calling unfueled `swallow(g, n - 1)` directly on
/// `zed-kernel` with `MemoryPorts` to verify that unfueled `swallow`'s `Term::Else`
/// executes in LIFO order (`[3, 4, 5]`) while `g`'s own inner `Term::Else` is bypassed (`[]`).
fn eval_kernel_option_y_port_logs() -> Result<(Vec<i64>, Vec<i64>), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let fuel_atom = interner.intern("fuelExhausted");
    let helper_port = interner.intern("helper_port");
    let inner_port = interner.intern("inner_port");
    let s_self = interner.intern("self_g");
    let s_swallow = interner.intern("swallow");
    let s_cb = interner.intern("cb");
    let s_k = interner.intern("k");
    let s_n = interner.intern("n");
    let s_g = interner.intern("g");
    let s_tmp = interner.intern("_p");

    let mut arena = TermArena::new();
    // swallow(cb, k) = (cb(k)) else #fuelExhausted -> { helper_port <- k; 42 }
    let v_cb = arena.alloc(Term::Var(s_cb));
    let v_k = arena.alloc(Term::Var(s_k));
    let call_cb = arena.alloc(Term::App {
        callee: v_cb,
        args: vec![v_k],
    });
    let push_helper = arena.alloc(Term::Port(KernelPortOp::Push {
        port: helper_port,
        key: None,
        value: v_k,
    }));
    let lit42 = arena.alloc(Term::Lit(Value::Int(Int::from(42))));
    let helper_fb = arena.alloc(Term::Let {
        name: s_tmp,
        value: push_helper,
        body: lit42,
    });
    let swallow_body = arena.alloc(Term::Else {
        expr: call_cb,
        atoms: vec![fuel_atom],
        bind: None,
        fallback: helper_fb,
    });
    let swallow_lam = arena.alloc(Term::Lambda {
        params: vec![s_cb, s_k],
        body: swallow_body,
    });

    // g(n) = if n <= 0 { 0 } else { (swallow(g, n - 1) else #fuelExhausted -> { inner_port <- n; -100 }) + 1 }
    let v_n = arena.alloc(Term::Var(s_n));
    let lit0 = arena.alloc(Term::Lit(Value::Int(Int::zero())));
    let lit1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let cond = arena.alloc(Term::Prim {
        prim: Prim::Le,
        args: vec![v_n, lit0],
    });
    let n_m1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![v_n, lit1],
    });
    let v_sw = arena.alloc(Term::Var(s_swallow));
    let v_self = arena.alloc(Term::Var(s_self));
    let call_sw = arena.alloc(Term::App {
        callee: v_sw,
        args: vec![v_self, n_m1],
    });
    let push_inner = arena.alloc(Term::Port(KernelPortOp::Push {
        port: inner_port,
        key: None,
        value: v_n,
    }));
    let lit_m100 = arena.alloc(Term::Lit(Value::Int(Int::from(-100))));
    let inner_fb = arena.alloc(Term::Let {
        name: s_tmp,
        value: push_inner,
        body: lit_m100,
    });
    let inner_else = arena.alloc(Term::Else {
        expr: call_sw,
        atoms: vec![fuel_atom],
        bind: None,
        fallback: inner_fb,
    });
    let plus1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![inner_else, lit1],
    });
    let g_body = arena.alloc(Term::If {
        cond,
        then_br: lit0,
        else_br: plus1,
    });

    // Z-combinator for recursive `g` bound to `s_g`, with `s_self` receiving `g`.
    let g_lam = arena.alloc(Term::Lambda {
        params: vec![s_n],
        body: g_body,
    });
    let s_x = interner.intern("zx");
    let s_y = interner.intern("zy");
    let s_f = interner.intern("zf");
    let vx = arena.alloc(Term::Var(s_x));
    let vy = arena.alloc(Term::Var(s_y));
    let vf = arena.alloc(Term::Var(s_f));
    let xx = arena.alloc(Term::App {
        callee: vx,
        args: vec![vx],
    });
    let xxy = arena.alloc(Term::App {
        callee: xx,
        args: vec![vy],
    });
    let eta = arena.alloc(Term::Lambda {
        params: vec![s_y],
        body: xxy,
    });
    let f_eta = arena.alloc(Term::App {
        callee: vf,
        args: vec![eta],
    });
    let half = arena.alloc(Term::Lambda {
        params: vec![s_x],
        body: f_eta,
    });
    let z_app = arena.alloc(Term::App {
        callee: half,
        args: vec![half],
    });
    let g_gen = arena.alloc(Term::Lambda {
        params: vec![s_self],
        body: g_lam,
    });
    let z_def = arena.alloc(Term::Let {
        name: s_f,
        value: g_gen,
        body: z_app,
    });

    // Entry: g(6) else #fuelExhausted -> -2
    let v_g = arena.alloc(Term::Var(s_g));
    let lit6 = arena.alloc(Term::Lit(Value::Int(Int::from(6))));
    let call_g6 = arena.alloc(Term::App {
        callee: v_g,
        args: vec![lit6],
    });
    let lit_m2 = arena.alloc(Term::Lit(Value::Int(Int::from(-2))));
    let top_else = arena.alloc(Term::Else {
        expr: call_g6,
        atoms: vec![fuel_atom],
        bind: None,
        fallback: lit_m2,
    });
    let let_g = arena.alloc(Term::Let {
        name: s_g,
        value: z_def,
        body: top_else,
    });
    let root = arena.alloc(Term::Let {
        name: s_swallow,
        value: swallow_lam,
        body: let_g,
    });

    let mut table = FuncFuelTable::new();
    table.fn_bodies.insert(
        g_body,
        FuncFuelEntry {
            scc_id: 1,
            limit: 2,
            exhaust_atom: fuel_atom,
        },
    );
    let mut ports = MemoryPorts::new();
    ports.add_output(helper_port, Commutes::None, None);
    ports.add_output(inner_port, Commutes::None, None);
    let mut session = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_func_fuel(table);
    let res = session.eval(root)?;
    assert_eq!(res, Value::Int(Int::from(-2)));

    let helper_log: Vec<i64> = ports
        .output_entries(helper_port)
        .iter()
        .filter_map(|e| match &e.value {
            Value::Int(n) => n.to_i64(),
            _ => None,
        })
        .collect();
    let inner_log: Vec<i64> = ports
        .output_entries(inner_port)
        .iter()
        .filter_map(|e| match &e.value {
            Value::Int(n) => n.to_i64(),
            _ => None,
        })
        .collect();
    Ok((helper_log, inner_log))
}

/// Runs `@fuel(2) g(6, st)` -> unfueled `swallow(cb, n - 1, st)` across Pre-PE
/// JIT, Post-PE JIT, and stripped standalone AOT ELF (`< 1 MB`, `live_objects == 0`):
/// - Unfueled `swallow` catches `#fuelExhausted` in its `ElseHandler` and pushes
///   `"c\n"` via `PortOp::Push` (`3` times across `n = 3, 4, 5`).
/// - Fueled `g` has both an inner `else #fuelExhausted` handler and a post-call
///   `PortOp::Push("i\n")` that execute `0` times because `emit_post_non_scc_fuel_check`
///   aborts `g` immediately once `g`'s SCC trips, cleanly proving Option Y on native.
type PushTriple = (usize, usize, usize);

fn eval_native_option_y_port_logs() -> Result<(PushTriple, PushTriple, PushTriple), Box<dyn Error>>
{
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let stdout_sym = interner.intern("stdout");
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_unk = EdgeFact::typed(ZirType::Unknown);
    let f_unit = EdgeFact::typed(ZirType::Unit);
    let f_st = EdgeFact::typed(ZirType::State(stdout_sym));
    let f_cb = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::State(stdout_sym)],
        results: vec![ZirType::State(stdout_sym)],
    });
    let ps_sw = [
        ParamSpec::new(f_cb.clone()),
        ParamSpec::new(f_int.clone()),
        ParamSpec::new(f_st.clone()),
    ];
    let ps_g = [ParamSpec::new(f_int.clone()), ParamSpec::new(f_st.clone())];
    let ret_st = std::slice::from_ref(&f_st);

    let mut b = ModuleBuilder::new();
    // 1. Unfueled `swallow(cb, k, st) -> State(stdout)`:
    //    calls `cb(k, st) -> r`; its `ElseHandler` catches `#fuelExhausted`,
    //    pushes `"c\n"` to `stdout`, and returns the updated `State(stdout)`.
    let (sw_fid, sw_body, sw_ps) =
        b.begin_function(interner.intern("swallow"), &ps_sw, false, sp)?;
    let (_, cb_res) = b.emit_apply(
        sw_body,
        ApplyTarget::Indirect,
        &[sw_ps[0], sw_ps[1], sw_ps[2]],
        ret_st,
        sp,
    )?;
    let (sw_eb, sw_ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_st.clone())])?;
    b.set_region_results(sw_eb, &[sw_ep[0]])?;
    let (sw_eh, sw_hp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_unk.clone()), ParamSpec::new(f_st.clone())],
    )?;
    let (_, c_msg) = b.emit_const(sw_eh, ConstVal::Str("c\n".into()), f_str.clone(), sp)?;
    let (_, st_c) = b.emit_port_call(
        sw_eh,
        stdout_sym,
        ZirPortOp::Push,
        &[sw_hp[1], c_msg],
        ret_st,
        sp,
    )?;
    b.set_region_results(sw_eh, &[st_c[0]])?;
    let (_, sw_out) = b.emit_else_handle(
        sw_body,
        sw_eb,
        &[ElseArm {
            atom: SymId(atoms.fuel_exhausted),
            handler: sw_eh,
        }],
        None,
        &[cb_res[0]],
        ret_st,
        sp,
    )?;
    b.set_region_results(sw_body, &sw_out)?;

    // 2. Fueled `@fuel(2) g(n, st) -> State(stdout)`:
    //    if n <= 0 { st } else {
    //      r = swallow((k, s) -> g(k, s), n - 1, st);
    //      // Both inner `ElseHandler` and post-call push `"i\n"` MUST be bypassed!
    //      r2 = r else #fuelExhausted -> push("i\n");
    //      push("i\n", r2)
    //    }
    let (g_fid, g_body, gp) = b.begin_function(interner.intern("g"), &ps_g, false, sp)?;
    let (_, z0) = b.emit_const(g_body, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, done) = b.emit_prim(g_body, PrimOp::Le, &[gp[0], z0], f_bool, sp)?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &ps_g)?;
    let (l_reg, lp) = b.create_region(RegionKind::Lambda, &ps_g)?;
    let (_, l_out) = b.emit_apply(
        l_reg,
        ApplyTarget::Direct(g_fid),
        &[lp[0], lp[1]],
        ret_st,
        sp,
    )?;
    b.set_region_results(l_reg, &l_out)?;
    let (_, clo) = b.emit_lambda(br_rec, l_reg, 2, 1, &[], f_cb, sp)?;
    let (_, c1) = b.emit_const(br_rec, ConstVal::Int(Int::from(1)), f_int.clone(), sp)?;
    let (_, nm1) = b.emit_prim(br_rec, PrimOp::Sub, &[rp[0], c1], f_int.clone(), sp)?;
    let (_, r_sw) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(sw_fid),
        &[clo, nm1, rp[1]],
        ret_st,
        sp,
    )?;
    let (g_eb, g_ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_st.clone())])?;
    b.set_region_results(g_eb, &[g_ep[0]])?;
    let (g_eh, g_hp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_unk.clone()), ParamSpec::new(f_st.clone())],
    )?;
    let (_, i_msg1) = b.emit_const(g_eh, ConstVal::Str("i\n".into()), f_str.clone(), sp)?;
    let (_, st_ih) = b.emit_port_call(
        g_eh,
        stdout_sym,
        ZirPortOp::Push,
        &[g_hp[1], i_msg1],
        ret_st,
        sp,
    )?;
    b.set_region_results(g_eh, &[st_ih[0]])?;
    let (_, g_after) = b.emit_else_handle(
        br_rec,
        g_eb,
        &[ElseArm {
            atom: SymId(atoms.fuel_exhausted),
            handler: g_eh,
        }],
        None,
        &[r_sw[0]],
        ret_st,
        sp,
    )?;
    let (_, i_msg2) = b.emit_const(br_rec, ConstVal::Str("i\n".into()), f_str.clone(), sp)?;
    let (_, st_ip) = b.emit_port_call(
        br_rec,
        stdout_sym,
        ZirPortOp::Push,
        &[g_after[0], i_msg2],
        ret_st,
        sp,
    )?;
    b.set_region_results(br_rec, &[st_ip[0]])?;

    let (br_done, dp) = b.create_region(RegionKind::GammaBranch, &ps_g)?;
    b.set_region_results(br_done, &[dp[1]])?;
    let (_, g_out) = b.emit_gamma(
        g_body,
        done,
        &[gp[0], gp[1]],
        &[br_rec, br_done],
        ret_st,
        sp,
    )?;
    b.set_region_results(g_body, &g_out)?;

    // 3. Entry `main()`: mints `st0 = Unit` once, calls `g(6, st_init)`, catches
    //    `#fuelExhausted` in `meh` pushing `"m\n"` (`1` time).
    let (m_fid, m_body, _) = b.begin_function(interner.intern("main"), &[], false, sp)?;
    let (_, c6) = b.emit_const(m_body, ConstVal::Int(Int::from(6)), f_int.clone(), sp)?;
    let (_, st0) = b.emit_const(m_body, ConstVal::Unit, f_unit, sp)?;
    let (_, empty_s) = b.emit_const(m_body, ConstVal::Str("".into()), f_str.clone(), sp)?;
    let (_, st_init) = b.emit_port_call(
        m_body,
        stdout_sym,
        ZirPortOp::Push,
        &[st0, empty_s],
        ret_st,
        sp,
    )?;
    let (_, g6) = b.emit_apply(
        m_body,
        ApplyTarget::Direct(g_fid),
        &[c6, st_init[0]],
        ret_st,
        sp,
    )?;
    let (meb, mep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_st.clone())])?;
    b.set_region_results(meb, &[mep[0]])?;
    let (meh, mhp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_unk), ParamSpec::new(f_st.clone())],
    )?;
    let (_, m_msg) = b.emit_const(meh, ConstVal::Str("m\n".into()), f_str, sp)?;
    let (_, st_m) = b.emit_port_call(
        meh,
        stdout_sym,
        ZirPortOp::Push,
        &[mhp[1], m_msg],
        ret_st,
        sp,
    )?;
    b.set_region_results(meh, &[st_m[0]])?;
    let (_, _m_st) = b.emit_else_handle(
        m_body,
        meb,
        &[ElseArm {
            atom: SymId(atoms.fuel_exhausted),
            handler: meh,
        }],
        None,
        &[g6[0]],
        ret_st,
        sp,
    )?;
    let (_, ret0) = b.emit_const(m_body, ConstVal::Int(Int::zero()), f_int, sp)?;
    b.set_region_results(m_body, &[ret0])?;
    b.set_entry(m_fid);

    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let fuel = FuelLimits::new().with_limit(g_fid, 2);
    let caps = PortCaps {
        stdout: true,
        ..PortCaps::default()
    };

    let mut jit_counts = [(0usize, 0usize, 0usize); 2];
    for (idx, enable_proof_opts) in [false, true].into_iter().enumerate() {
        let jit = JitModule::compile_with_fuel(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                atoms,
            },
            &fuel,
        )?;
        let c_pushes = Arc::new(AtomicUsize::new(0));
        let i_pushes = Arc::new(AtomicUsize::new(0));
        let m_pushes = Arc::new(AtomicUsize::new(0));
        let mut ctx = RtContext::default();
        ctx.set_ports(Box::new(CountingStdoutHost {
            caps: caps.clone(),
            c_pushes: Arc::clone(&c_pushes),
            i_pushes: Arc::clone(&i_pushes),
            m_pushes: Arc::clone(&m_pushes),
        }));
        let w = jit.call_entry_owned(&mut ctx)?;
        let v = w.as_ref(&ctx.heap)?.as_int().ok_or("expected 0")?;
        assert_eq!(v, 0);
        ctx.heap.release(w)?;
        assert_eq!(ctx.heap.live_objects(), 0);
        jit_counts[idx] = (
            c_pushes.load(Ordering::SeqCst),
            i_pushes.load(Ordering::SeqCst),
            m_pushes.load(Ordering::SeqCst),
        );
    }

    let tmp_dir = std::env::temp_dir().join(format!("zed-r4r7u5-aot-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir)?;
    let exe_path = tmp_dir.join("option_y_port_aot");
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: zed_rt::DEFAULT_STACK_LIMIT,
        port_caps: caps,
        main_limits: zed_rt::MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: String::new(),
        module_name: "option_y_port".to_owned(),
    };
    let obj = emit_module_object_with_fuel(&zir, &rc, None, Some(&interner), &aot_cfg, &fuel)?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let out = Command::new(&exe_path).output()?;
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(out.status.success(), "AOT execution failed");
    let aot_stdout = String::from_utf8_lossy(&out.stdout);
    let aot_c = aot_stdout.lines().filter(|&l| l == "c").count();
    let aot_i = aot_stdout.lines().filter(|&l| l == "i").count();
    let aot_m = aot_stdout.lines().filter(|&l| l == "m").count();
    Ok((jit_counts[0], jit_counts[1], (aot_c, aot_i, aot_m)))
}

struct CountingStdoutHost {
    caps: PortCaps,
    c_pushes: Arc<AtomicUsize>,
    i_pushes: Arc<AtomicUsize>,
    m_pushes: Arc<AtomicUsize>,
}

impl RtPortHost for CountingStdoutHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        Ok(None)
    }
    fn stdout_write(&mut self, bytes: &[u8]) -> Result<(), PortError> {
        if bytes == b"c\n" {
            self.c_pushes.fetch_add(1, Ordering::SeqCst);
        } else if bytes == b"i\n" {
            self.i_pushes.fetch_add(1, Ordering::SeqCst);
        } else if bytes == b"m\n" {
            self.m_pushes.fetch_add(1, Ordering::SeqCst);
        }
        Ok(())
    }
    fn stderr_write(&mut self, _bytes: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn file_read(&mut self, _path: &str) -> Result<Vec<u8>, PortError> {
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            target: String::new(),
        })
    }
    fn file_write(&mut self, _path: &str, _bytes: &[u8]) -> Result<(), PortError> {
        Err(PortError::PermissionDenied {
            capability: "fs.write",
            target: String::new(),
        })
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        Err(PortError::PermissionDenied {
            capability: "clock",
            target: String::new(),
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        0
    }
}
