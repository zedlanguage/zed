//! `#1077` End-to-end surface `@fuel(n)` 4-way differential parity tests
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `live_objects() == 0`) covering:
//! - Self-recursion (`@total @fuel(1) down(4)`, `@fuel(5) spin(100)`, exact boundary `n == 5` vs `n == 6`),
//! - Unbounded growing recursion (`@total @fuel(1) grow(1)` -> `#fuelExhausted`),
//! - Omitted return type annotation (`@fuel(3) omit_ret(n)` -> `#fuelExhausted`),
//! - Mutual recursion SCC (`@fuel(5) ping <-> pong`) sharing ONE counter across all 4 tiers,
//! - Surface `loop` exhaustion (`@fuel(3) loop_walk`) matching exact back-edge count,
//! - Caller `else #fuelExhausted -> fallback` recovery across all 4 tiers,
//! - `run_jit`, `run_jit_recorded`, `replay_jit`, and `build_aot` end-to-end.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, replay_jit,
    run_jit, run_jit_recorded, verify_differential,
};
use zed_rt::MemoryPortHost;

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
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

fn fuel_exhausted_canonical(src: &str) -> Result<String, Box<dyn Error>> {
    let u = compile_source("fuel_atom.zed", src, CompileConfig::default())?;
    assert!(
        !u.has_errors(),
        "unexpected errors:\n{}",
        u.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    Ok(format!("atom:{}", u.atoms.fuel_exhausted))
}

#[test]
fn surface_fuel_self_recursion_and_growing_recursion_4way_parity() -> TestRes {
    // 1. Surface `@fuel(1)` exhaustion reproducer (`fuel.zed`): `@total @fuel(1) down(4)` -> `#fuelExhausted`!
    let src_down = r#"
@total @fuel(1) down(n: int) -> int | #fuelExhausted =
    if n <= 0 { 42 } else { down(n - 1) };
main() -> int | #fuelExhausted = down(4);
"#;
    let exh = fuel_exhausted_canonical(src_down)?;
    assert_4way("r4_fuel_down_exh", src_down, &exh)?;

    // Exact boundary: `@total @fuel(1) down(1)` takes 1 recursive call -> succeeds with `42`!
    let src_down_ok = r#"
@total @fuel(1) down(n: int) -> int | #fuelExhausted =
    if n <= 0 { 42 } else { down(n - 1) };
main() -> int | #fuelExhausted = down(1);
"#;
    assert_4way("r4_fuel_down_ok", src_down_ok, "int:42")?;

    // 2. Unbounded countdown (`spin(100)` under `@fuel(5)`).
    let src_spin = r#"
@fuel(5) spin(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { spin(n - 1) };
main() -> int | #fuelExhausted = spin(100);
"#;
    assert_4way("r4_fuel_spin_exh", src_spin, &exh)?;

    // Exact boundary `spin(5)` succeeds while `spin(6)` exhausts.
    let src_spin_5 = r#"
@fuel(5) spin(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { spin(n - 1) };
main() -> int | #fuelExhausted = spin(5);
"#;
    assert_4way("r4_fuel_spin_ok5", src_spin_5, "int:0")?;

    let src_spin_6 = r#"
@fuel(5) spin(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { spin(n - 1) };
main() -> int | #fuelExhausted = spin(6);
"#;
    assert_4way("r4_fuel_spin_exh6", src_spin_6, &exh)?;

    // 3. Exact `fuel-grow.zed` reproducer: unbounded growing recursion terminates cleanly!
    let src_grow = r#"
@total @fuel(1) grow(n: int) -> int | #fuelExhausted =
    if n >= 16 { 42 } else { grow(n * 2) };
main() -> int | #fuelExhausted = grow(1);
"#;
    assert_4way("r4_fuel_grow_exh", src_grow, &exh)?;

    // 4. Infinite recursion `inf(n + 1)` under `@fuel(5)` terminates cleanly across all 4 tiers!
    let src_inf = r#"
@fuel(5) inf(n: int) -> int | #fuelExhausted = inf(n + 1);
main() -> int | #fuelExhausted = inf(0);
"#;
    assert_4way("r4_fuel_inf_exh", src_inf, &exh)?;

    // 5. Omitted return type annotation (`@fuel(3) omit_ret(n: int) = ...`) is NOT folded by PE!
    let src_omit = r#"
@fuel(3) omit_ret(n: int) = if n <= 0 { 7 } else { omit_ret(n - 1) };
main() = omit_ret(10);
"#;
    assert_4way("r4_fuel_omit_ret", src_omit, &exh)?;
    // 10. Non-recursive `@fuel(1)` function (`verdict.fuel_limit` fallback + `RecordWith`/`Range` walk)
    //     and `verify_differential` error path coverage.
    assert_4way(
        "r4_surf_fuel_nonrec_trivial",
        "@fuel(1) trivial(x: int) -> int = { local s = 0..=x; local r = { a: x } with { a = x + 1 }; if s.len > 0 { r.a } else { 0 } }; main() -> int = trivial(3);",
        "int:4",
    )?;
    assert!(
        verify_differential(
            "r4_surf_fuel_bad_src",
            "main() -> int = \"not_an_int\";",
            &OracleConfig::default()
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn surface_fuel_mutual_scc_loop_and_else_recovery_4way_parity() -> TestRes {
    // 1. Mutual recursion SCC sharing ONE `@fuel(5)` counter across `ping <-> pong`!
    let src_mut_exh = r#"
@fuel(5) ping(n: int) -> int | #fuelExhausted =
    if n <= 0 { 10 } else { pong(n - 1) };
@fuel(5) pong(n: int) -> int | #fuelExhausted =
    if n <= 0 { 20 } else { ping(n - 1) };
main() -> int | #fuelExhausted = ping(6);
"#;
    let exh = fuel_exhausted_canonical(src_mut_exh)?;
    assert_4way("r4_fuel_mutual_exh", src_mut_exh, &exh)?;

    let src_mut_ok = r#"
@fuel(5) ping(n: int) -> int | #fuelExhausted =
    if n <= 0 { 10 } else { pong(n - 1) };
@fuel(5) pong(n: int) -> int | #fuelExhausted =
    if n <= 0 { 20 } else { ping(n - 1) };
main() -> int | #fuelExhausted = ping(5);
"#;
    assert_4way("r4_fuel_mutual_ok", src_mut_ok, "int:20")?;

    // 2. Surface `loop` under `@fuel(3)`: 4 iterations = 3 back-edges (ok), 5 iterations = 4 back-edges (exhausted)!
    let src_loop_ok = r#"
@fuel(3) count_loop(n: int) -> int | #fuelExhausted =
    loop t {
        while t < n;
        initial s = 0;
        s' = s + t + 1;
    }.s;
main() -> int | #fuelExhausted = count_loop(4);
"#;
    assert_4way("r4_fuel_loop_ok", src_loop_ok, "int:10")?;

    let src_loop_exh = r#"
@fuel(3) count_loop(n: int) -> int | #fuelExhausted =
    loop t {
        while t < n;
        initial s = 0;
        s' = s + t + 1;
    }.s;
main() -> int | #fuelExhausted = count_loop(5);
"#;
    assert_4way("r4_fuel_loop_exh", src_loop_exh, &exh)?;

    // 3. Caller `else #fuelExhausted -> fallback` recovery across all 4 tiers!
    let src_recover = r#"
@fuel(4) walk(n: int) -> int | #fuelExhausted =
    if n <= 0 { 1 } else { walk(n - 1) };
main() -> (int, int) = (
    walk(4) else #fuelExhausted -> -1,
    walk(5) else #fuelExhausted -> -1,
);
"#;
    assert_4way("r4_fuel_else_recover", src_recover, "tuple:(int:1,int:-1)")?;

    // 4. `run_jit`, `run_jit_recorded`, and `replay_jit` also enforce `@fuel(n)` cleanly!
    let unit = compile_source("rec_replay_fuel.zed", src_mut_exh, CompileConfig::default())?;
    assert!(!unit.has_errors());
    let run_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(run_out.canonical, exh);
    assert_eq!(run_out.live_objects, 0);

    let (rec_out, log) = run_jit_recorded(&unit, &RunConfig::default(), MemoryPortHost::default())?;
    assert_eq!(rec_out.canonical, exh);
    assert_eq!(rec_out.live_objects, 0);

    let rep_out = replay_jit(&unit, log, &RunConfig::default())?;
    assert_eq!(rep_out.run.canonical, exh);
    assert_eq!(rep_out.run.live_objects, 0);
    // 10. Non-recursive `@fuel(1)` function (`verdict.fuel_limit` fallback + `RecordWith`/`Range` walk)
    //     and `verify_differential` error path coverage.
    assert_4way(
        "r4_surf_fuel_nonrec_trivial",
        "@fuel(1) trivial(x: int) -> int = { local s = 0..=x; local r = { a: x } with { a = x + 1 }; if s.len > 0 { r.a } else { 0 } }; main() -> int = trivial(3);",
        "int:4",
    )?;
    assert!(
        verify_differential(
            "r4_surf_fuel_bad_src",
            "main() -> int = \"not_an_int\";",
            &OracleConfig::default()
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn surface_fuel_restituted_mutation_dup_and_theta_4way_parity() -> TestRes {
    // 1. Exact #1562 Defect A1 reproducer: `@fuel(1)` restituted callee mutates `xs` via `xs.push(n)`
    //    before recursive call inside inner `else #fuelExhausted -> ys.len`; outer caller recovers
    //    `arr.len` (`int:2`, completely unmutated, `live_objects == 0` across all 4 tiers!).
    let src_a1_inner_else = r#"
@fuel(1) f(xs: Vec(int), n: int) -> int | #fuelExhausted =
    if n == 0 { #fuelExhausted } else {
        local ys = xs.push(n);
        f(ys, n - 1) else #fuelExhausted -> ys.len
    };
main() -> int = { local arr = [10, 20]; f(arr, 5) else #fuelExhausted -> arr.len };
"#;
    assert_4way("r4_fuel_a1_inner_else", src_a1_inner_else, "int:2")?;

    // 2. Defect A1 variant: non-tail `_ = f(ys, n - 1); ys.len` + explicit `#fuelExhausted` (`n == 0`)
    //    + normal non-exhausted completion (`n == 1`, `@fuel(5)`), all `live_objects == 0`.
    let src_a1_nontail_and_normal = r#"
@fuel(1) f1(xs: Vec(int), n: int) -> int | #fuelExhausted =
    if n == 0 { #fuelExhausted } else {
        local ys = xs.push(n);
        _ = f1(ys, n - 1);
        ys.len
    };
@fuel(5) f_ok(xs: Vec(int), n: int) -> int | #fuelExhausted =
    if n == 0 { #fuelExhausted } else if n == 1 { xs.push(1).len } else {
        local ys = xs.push(n);
        f_ok(ys, n - 1)
    };
main() -> (int, int, int) = {
    local a1 = [10, 20];
    local r1 = f1(a1, 5) else #fuelExhausted -> a1.len;
    local a2 = [10, 20, 30];
    local r2 = f1(a2, 0) else #fuelExhausted -> a2.len;
    local a3 = [10, 20];
    local r3 = f_ok(a3, 2) else #fuelExhausted -> a3.len;
    (r1, r2, r3)
};
"#;
    assert_4way(
        "r4_fuel_a1_nontail_normal",
        src_a1_nontail_and_normal,
        "tuple:(int:2,int:3,int:4)",
    )?;

    // 3. Defect A1 Theta-bearing restituted `@fuel(1)` callee mutating `xs` inside a `loop`:
    //    entry shadow ref keeps `arr` unmutated (`int:2`, `live_objects == 0`) on loop exhaustion!
    let src_a1_theta = r#"
@fuel(1) spin_arr(xs: Vec(int), n: int) -> int | #fuelExhausted =
    if n == 0 { #fuelExhausted } else {
        loop t {
            while t < n;
            initial a = xs;
            a' = a.push(t);
        }.a.len
    };
main() -> (int, int) = {
    local a1 = [10, 20];
    local r1 = spin_arr(a1, 5) else #fuelExhausted -> a1.len;
    local a2 = [10, 20];
    local r2 = spin_arr(a2, 1) else #fuelExhausted -> a2.len;
    (r1, r2)
};
"#;
    assert_4way("r4_fuel_a1_theta", src_a1_theta, "tuple:(int:2,int:3)")?;

    // 4. Exact #1562 Defect A2 reproducer: multi-count `Dup(xs)` before pre-call fuel trip
    //    inside restituted callee (`_ = dup_trip(xs, n - 1); xs.len`) — zero leak (`live_objects == 0`)!
    //    With `@fuel(1)` and `n = 3`, depth-0 consumes `1 -> 0` and depth-1 trips `exh_blk` right
    //    after `Dup(xs)` (`count == 2`), then unwinds to outer `arr.len` (`int:3`, `live_objects == 0`).
    let src_a2_dup = r#"
@fuel(1) dup_trip(xs: Vec(int), n: int) -> int | #fuelExhausted =
    if n == 0 { #fuelExhausted } else {
        _ = dup_trip(xs, n - 1);
        xs.len
    };
main() -> int = { local arr = [10, 20, 30]; dup_trip(arr, 3) else #fuelExhausted -> arr.len };
"#;
    assert_4way("r4_fuel_a2_dup_trip", src_a2_dup, "int:3")?;

    // Also explicitly assert `live_objects == 0` via `run_jit` on all 4 programs!
    for (name, src) in [
        ("a1_inner", src_a1_inner_else),
        ("a1_nontail", src_a1_nontail_and_normal),
        ("a1_theta", src_a1_theta),
        ("a2_dup", src_a2_dup),
    ] {
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(!unit.has_errors(), "{name} compile error");
        let out = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(out.live_objects, 0, "{name}: RC leak detected");
    }
    Ok(())
}
