//! `#1077` Regressions for `R4-R6-U2` (re-entrant `@fuel(n)` SCC scope tracking
//! across closures, callbacks, first-class function values, external helpers,
//! and mutual HOF SCCs, plus `E_INVALID_FUEL` rejection of recursive local
//! functions under `@fuel(n)`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    emit_aot_object, run_jit, verify_differential,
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

#[test]
fn r4_r6_u2_reentrant_fuel_all_twelve_reproducers_4way_parity() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "rec_lam_twice",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local h = (x: int) -> (g(n - 1) else #fuelExhausted -> -100) + x; h(1) + h(0) };
main() -> (int, int, int) = (g(1) else #fuelExhausted -> -1, g(2) else #fuelExhausted -> -2, g(6) else #fuelExhausted -> -3);
"#,
            "tuple:(int:1,int:-2,int:-3)",
        ),
        (
            "rec_lam_twice_f8",
            r#"
@fuel(8) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local h = (x: int) -> (g(n - 1) else #fuelExhausted -> -100) + x; h(1) + h(0) };
main() -> (int, int, int) = (g(2) else #fuelExhausted -> -1, g(3) else #fuelExhausted -> -2, g(4) else #fuelExhausted -> -3);
"#,
            "tuple:(int:3,int:-2,int:-3)",
        ),
        (
            "rec_lam_hof",
            r#"
ap(cb: int -> int, a: int) -> int = cb(a);
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { ap((x: int) -> (g(n - 1) else #fuelExhausted -> -100) + x, 1) };
main() -> (int, int) = (g(3) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:3,int:-2)",
        ),
        (
            "rec_lam_hof_twice",
            r#"
ap2(cb: int -> int, a: int) -> int = cb(a) + cb(a);
@fuel(8) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { ap2((x: int) -> (g(n - 1) else #fuelExhausted -> -100) + x, 1) };
main() -> (int, int, int) = (g(2) else #fuelExhausted -> -1, g(3) else #fuelExhausted -> -2, g(4) else #fuelExhausted -> -3);
"#,
            "tuple:(int:6,int:-2,int:-3)",
        ),
        (
            "rec_lam_noelse_twice",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local h = (x: int) -> g(n - 1); (h(1) else #fuelExhausted -> -50) + (h(0) else #fuelExhausted -> -60) };
main() -> (int, int, int) = (g(1) else #fuelExhausted -> -1, g(2) else #fuelExhausted -> -2, g(6) else #fuelExhausted -> -3);
"#,
            "tuple:(int:0,int:-2,int:-3)",
        ),
        (
            "rec_in_listmap",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local ys = [1, 2].map(v -> (g(n - 1) else #fuelExhausted -> -100) + v); (ys[0] else #outOfBounds -> 0) + (ys[1] else #outOfBounds -> 0) };
main() -> (int, int, int) = (g(1) else #fuelExhausted -> -1, g(2) else #fuelExhausted -> -2, g(6) else #fuelExhausted -> -3);
"#,
            "tuple:(int:3,int:-2,int:-3)",
        ),
        (
            "rec_lam_hof_deep",
            r#"
ap(cb: int -> int, a: int) -> int = cb(a);
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { ap((x: int) -> (g(n - 1) else #fuelExhausted -> -100) + x, 1) };
main() -> int = g(500) else #fuelExhausted -> -2;
"#,
            "int:-2",
        ),
        (
            "scc_member_as_cb",
            r#"
ap(cb: int -> int | #fuelExhausted, a: int) -> int | #fuelExhausted = cb(a);
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { (ap(g, n - 1) else #fuelExhausted -> -100) + 1 };
main() -> (int, int) = (g(3) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:3,int:-2)",
        ),
        (
            "alias_member",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local k = g; (k(n - 1) else #fuelExhausted -> -100) + 1 };
main() -> (int, int) = (g(3) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:3,int:-2)",
        ),
        (
            "alias_member_hof",
            r#"
ap(cb: int -> int | #fuelExhausted, a: int) -> int | #fuelExhausted = cb(a);
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local k = g; (ap(k, n - 1) else #fuelExhausted -> -100) + 1 };
main() -> (int, int) = (g(3) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:3,int:-2)",
        ),
        (
            "ext_helper_reenter",
            r#"
@fuel(3) g(cb: int -> int | #fuelExhausted, n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { (cb(n - 1) else #fuelExhausted -> -100) + 1 };
h(n: int) -> int | #fuelExhausted = g(h, n);
main() -> (int, int) = (h(3) else #fuelExhausted -> -1, h(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:3,int:-2)",
        ),
        (
            "ext_helper_reenter_lam",
            r#"
@fuel(3) g(cb: int -> int, n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { cb(n - 1) + 1 };
h(n: int) -> int = g((k: int) -> h(k), n) else #fuelExhausted -> -100;
main() -> (int, int) = (h(3), h(6));
"#,
            "tuple:(int:3,int:-100)",
        ),
    ];
    for &(tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}

#[test]
fn r4_r6_u2_mutual_hof_infinite_controls_and_nested_distinct_sccs_4way() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "mutual_scc_via_hof",
            r#"
apply_i(cb: int -> (int | #fuelExhausted), x: int) -> int | #fuelExhausted = cb(x);
@fuel(1) ping(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { apply_i((x: int) -> pong(x), n - 1) };
@fuel(1) pong(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { ping(n - 1) };
main() -> int = ping(5) else #fuelExhausted -> -1;
"#,
            "int:-1",
        ),
        (
            "hof_self_rec_infinite",
            r#"
apply_i(cb: int -> (int | #fuelExhausted), x: int) -> int | #fuelExhausted = cb(x);
@fuel(1) inf_g(n: int) -> int | #fuelExhausted = apply_i((x: int) -> inf_g(n + 1), 1);
main() -> int = (inf_g(0) else #fuelExhausted -> -1) else #stackOverflow -> -999;
"#,
            "int:-1",
        ),
        (
            "first_class_fn_infinite",
            r#"
apply_i(cb: int -> (int | #fuelExhausted), x: int) -> int | #fuelExhausted = cb(x);
@fuel(1) inf_g(n: int) -> int | #fuelExhausted = apply_i(inf_g, n + 1);
main() -> int = (inf_g(0) else #fuelExhausted -> -1) else #stackOverflow -> -999;
"#,
            "int:-1",
        ),
        (
            "direct_rec_control",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { (g(n - 1) else #fuelExhausted -> -100) + 1 };
main() -> (int, int) = (g(3) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:3,int:-2)",
        ),
        (
            "rec_lam_once",
            r#"
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { local h = (x: int) -> (g(n - 1) else #fuelExhausted -> -100) + x; h(1) };
main() -> (int, int) = (g(3) else #fuelExhausted -> -1, g(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:3,int:-2)",
        ),
        (
            "nested_distinct_sccs_isolated",
            r#"
@fuel(1) inner(k: int) -> int | #fuelExhausted =
    if k <= 0 { 0 } else { inner(k - 1) + 1 };
@fuel(4) outer(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { (inner(5) else #fuelExhausted -> 10) + outer(n - 1) };
main() -> (int, int) = (outer(2) else #fuelExhausted -> -1, outer(6) else #fuelExhausted -> -2);
"#,
            "tuple:(int:20,int:-2)",
        ),
    ];
    for &(tag, src, want) in cases {
        assert_4way(tag, src, want)?;
    }
    Ok(())
}

#[test]
fn r4_r6_u2_rc_carrying_midframe_trip_owned_params_and_restitute_zero_leaks() -> TestRes {
    // 1. Live heap arrays/records/captures AND heap-allocated callback return value
    //    when an indirect closure call and external helper trip fuel mid-frame.
    assert_4way(
        "rc_live_locals_and_heap_ret_on_trip",
        r#"
ap_box(cb: int -> [int], a: int) -> [int] = cb(a);
@fuel(2) g(xs: [int], n: int) -> [int] | #fuelExhausted =
    if n <= 0 {
        xs
    } else {
        local keep = [n, n + 1, n + 2];
        local h = (k: int) -> {
            local sub = g([k, n], n - 1) else #fuelExhausted -> [99, 100];
            [sub.len(), keep.len()]
        };
        local a = ap_box(h, 1);
        local b = h(2);
        [a.len(), b.len(), keep.len(), xs.len()]
    };
main() -> (int, int) = (
    (g([1, 2], 1) else #fuelExhausted -> [0]).len(),
    (g([1, 2, 3], 5) else #fuelExhausted -> []).len(),
);
"#,
        "tuple:(int:4,int:0)",
    )?;

    // 2. Restituted external helper called from inside a fueled SCC (`ext_fuel_rest_overlap`):
    //    exercises BOTH branches of the post-external-call fuel check when `tripped != 0`:
    //    (a) `ext_prop` returns `#fuelExhausted` leaving owned `live_arr` untouched (restituted ->
    //        caller drops `live_arr` via `atom_blk` with `live_objects == 0`);
    //    (b) `ext_val` swallows `#fuelExhausted` inside `cb`, consumes `live_arr` via `arr.set`,
    //        and returns a heap `[int]` (`val_blk` drops returned `[int]` without double-freeing
    //        `live_arr`, `live_objects == 0`).
    assert_4way(
        "rc_restitute_reentry_and_ext_owned_param",
        r#"
ext_call(arr: [int], cb: int -> int | #fuelExhausted, k: int) -> [int] | #fuelExhausted = {
    local v = cb(k);
    if v is #fuelExhausted {
        #fuelExhausted
    } else {
        arr.set(0, v) else #outOfBounds -> arr
    }
};
@fuel(2) r_atom(xs: [int], n: int) -> int | #fuelExhausted =
    if n <= 0 {
        xs.len()
    } else {
        local live_arr = [n, n + 1];
        local out = ext_call(live_arr, (k: int) -> r_atom([k, n], k), n - 1) else #fuelExhausted -> live_arr;
        out.len()
    };
@fuel(2) r_val(xs: [int], n: int) -> int | #fuelExhausted =
    if n <= 0 {
        xs.len()
    } else {
        local live_arr = [n, n + 1];
        local out = ext_call(
            live_arr,
            (k: int) -> (r_val([k, n], k) else #fuelExhausted -> 77),
            n - 1,
        ) else #fuelExhausted -> live_arr;
        out.len()
    };
main() -> (int, int, int, int) = {
    local a = [10, 20, 30];
    local ok_a = r_atom(a, 1) else #fuelExhausted -> a.len() * 100;
    local b = [1, 2, 3, 4];
    local exh_a = r_atom(b, 5) else #fuelExhausted -> b.len() * 100;
    local c = [5, 6];
    local ok_v = r_val(c, 1) else #fuelExhausted -> c.len() * 100;
    local d = [7, 8, 9];
    local exh_v = r_val(d, 5) else #fuelExhausted -> d.len() * 100;
    (ok_a, exh_a, ok_v, exh_v)
};
"#,
        "tuple:(int:2,int:400,int:2,int:300)",
    )?;

    // 3. Self-recursive function passing lambdas through `if` (`Gamma`) and `loop` (`Theta`)
    //    into recursive arguments, plus escaping 1-capture closure Perceus reuse and DWARF
    //    lambda lowering (`emit_dwarf: true`).
    let gamma_theta_reuse_src = r#"
rec_cb(n: int, cb: int -> int) -> int =
    if n <= 0 {
        cb(0)
    } else {
        local c1 = if n == 1 { ((x: int) -> x + n) } else { ((x: int) -> x + 2) };
        local a = rec_cb(n - 1, c1);
        local st = loop t {
            while t < 1;
            initial f = c1;
            initial acc = 0;
            acc' = acc + rec_cb(n - 1, f);
            f' = (x: int) -> f(x) + t;
        };
        a + st.acc
    };
apply_clo(f: int -> int, x: int) -> int = f(x);
replace_clo(k: int) -> int -> int = {
    local f0 = (x: int) -> x + k;
    local base = apply_clo(f0, 1);
    (x: int) -> x + base
};
main() -> (int, int) = {
    local f1 = replace_clo(10);
    (rec_cb(2, (x: int) -> x), f1(3))
};
"#;
    assert_4way(
        "lambda_through_gamma_theta_and_closure_reuse",
        gamma_theta_reuse_src,
        "tuple:(int:4,int:14)",
    )?;
    let unit = compile_source(
        "lambda_dwarf_obj",
        gamma_theta_reuse_src,
        CompileConfig::default(),
    )?;
    assert!(!unit.has_errors());
    let obj = emit_aot_object(&unit, &BuildConfig::new("lambda_dwarf_obj"))?;
    assert!(!obj.bytes.is_empty());

    // 4. Restituted external callees returning NON-`#fuelExhausted` failure atoms
    //    (both bare `#oops` and payload-bearing `#oops([int])`) after fuel trips:
    //    covers local owned restituted args, param restituted args, pure propagated
    //    `restitute_mask` via `propagated_calls`, and heap payload-atom release (`live_objects == 0`).
    assert_4way(
        "rest_ext_non_fuel_atom_local_and_param",
        r#"
ext_oops(arr: [int], cb: int -> int | #fuelExhausted, k: int) -> [int] | #oops = {
    local v = cb(k);
    if v is #fuelExhausted {
        #oops
    } else {
        arr.set(0, v) else #outOfBounds -> arr
    }
};
@fuel(2) r_oops_local(xs: [int], n: int) -> int | #fuelExhausted =
    if n <= 0 {
        xs.len()
    } else {
        local live_arr = [n, n + 1];
        local out = ext_oops(live_arr, (k: int) -> r_oops_local([k, n], k), n - 1) else #oops -> live_arr;
        out.len()
    };
@fuel(2) r_oops_param(xs: [int], n: int) -> int | #fuelExhausted =
    if n <= 0 {
        xs.len()
    } else {
        local out = ext_oops(xs, (k: int) -> r_oops_param([k, n], k), n - 1) else #oops -> xs;
        out.len()
    };
main() -> (int, int) = {
    local a = [1, 2, 3, 4];
    local b = [5, 6, 7, 8, 9];
    (
        r_oops_local(a, 5) else #fuelExhausted -> a.len() * 100,
        r_oops_param(b, 5) else #fuelExhausted -> b.len() * 100,
    )
};
"#,
        "tuple:(int:400,int:500)",
    )?;

    assert_4way(
        "rest_ext_pure_propagated_and_payload_atom",
        r#"
ext_prop(arr: [int], cb: int -> int | #fuelExhausted, k: int) -> [int] | #oops = {
    local v = cb(k);
    if v is #fuelExhausted {
        #oops
    } else {
        arr.set(0, v) else #outOfBounds -> arr
    }
};
@fuel(2) r_pure_prop(xs: [int], n: int) -> [int] | #oops | #fuelExhausted =
    if n <= 0 {
        xs
    } else {
        ext_prop(xs, (k: int) -> (r_pure_prop([k, n], k) else #oops -> []).len(), n - 1)
    };
ext_payload(arr: [int], cb: int -> int | #fuelExhausted, k: int) -> [int] | #oops([int]) = {
    local v = cb(k);
    if v is #fuelExhausted {
        #oops([k, k + 1, k + 2])
    } else {
        arr.set(0, v) else #outOfBounds -> arr
    }
};
@fuel(2) r_payload(xs: [int], n: int) -> int | #fuelExhausted =
    if n <= 0 {
        xs.len()
    } else {
        local live_arr = [n, n + 1];
        local out = ext_payload(live_arr, (k: int) -> r_payload([k, n], k), n - 1) else #oops(_) -> live_arr;
        out.len()
    };
main() -> (int, int, int) = {
    local a = [1, 2, 3];
    local v1 = (r_pure_prop(a, 5) else #fuelExhausted -> a) else #oops -> a;
    local b = [4, 5, 6, 7];
    local v2 = (r_pure_prop(b, 5) else #oops -> b) else #fuelExhausted -> [9];
    local c = [10, 20];
    local v3 = r_payload(c, 5) else #fuelExhausted -> c.len() * 100;
    (v1.len(), v2.len(), v3)
};
"#,
        "tuple:(int:3,int:1,int:200)",
    )?;
    Ok(())
}

#[test]
fn r4_r6_u2_local_recursive_fn_under_fuel_rejected_with_e_invalid_fuel() -> TestRes {
    let cases = [
        (
            "self_recursive_local_fn_finite",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted = {
    rec(k: int) -> int = if k <= 0 { 0 } else { rec(k - 1) };
    rec(n)
};
main() -> int = g(5) else #fuelExhausted -> -1;
"#,
        ),
        (
            "self_recursive_local_fn_infinite",
            r#"
@fuel(1) g(n: int) -> int | #fuelExhausted = {
    rec(k: int) -> int = rec(k + 1);
    rec(n)
};
main() -> int = g(0) else #fuelExhausted -> -1;
"#,
        ),
    ];
    for (tag, src) in cases {
        let unit = compile_source(tag, src, CompileConfig::default())?;
        assert!(unit.has_errors(), "{tag}: expected E_INVALID_FUEL");
        let codes: Vec<&str> = unit
            .diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&"E_INVALID_FUEL"),
            "{tag}: expected E_INVALID_FUEL, got {codes:?}"
        );
    }
    Ok(())
}
