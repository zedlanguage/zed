//! `#1077` Regressions for `R4-R3-U1a` & `R4-R3-U1b`:
//! - Mixed-limit & partly annotated `@fuel(n)` SCCs statically rejected with `E_FUEL_SCC_MISMATCH`
//!   (both plain `@fuel` and `@total @fuel`, including non-terminating SCCs);
//! - Runtime `@fuel(n)` preserved across all 4 tiers (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `live_objects() == 0`) for fueled functions containing `.patch`,
//!   `.splice`, recursive `.fold`/`.map`, indirect callbacks, and unproved helpers;
//! - Exact `@fuel(1..=6)` back-edge boundary parity for `Term::Gen` (`.patch`/`.splice`) and
//!   recursive `.fold`/`.map`.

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
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source(tag, src, CompileConfig::default())?;
    assert!(!unit.has_errors(), "{tag}: unexpected compile errors");
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: RC leak detected");
    Ok(())
}

fn assert_fuel_scc_mismatch(tag: &str, src: &str) -> TestRes {
    let unit = compile_source(tag, src, CompileConfig::default())?;
    assert!(unit.has_errors(), "{tag}: expected E_FUEL_SCC_MISMATCH");
    let codes: Vec<&str> = unit
        .diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.contains(&"E_FUEL_SCC_MISMATCH"),
        "{tag}: expected E_FUEL_SCC_MISMATCH in {codes:?}"
    );
    assert!(
        zed_diag::lookup_rule("E_FUEL_SCC_MISMATCH").is_some(),
        "E_FUEL_SCC_MISMATCH must be registered in zed-diag catalog"
    );
    Ok(())
}

#[test]
fn r4_r3_u1a_mixed_and_partial_fuel_sccs_rejected_statically() -> TestRes {
    // 1. Mixed limits (non-@total).
    assert_fuel_scc_mismatch(
        "mixed_limits",
        r#"
@fuel(2) ping(n: int) -> int | #fuelExhausted = if n <= 0 { 10 } else { pong(n - 1) };
@fuel(50) pong(n: int) -> int | #fuelExhausted = if n <= 0 { 20 } else { ping(n - 1) };
main() -> int = ping(10) else #fuelExhausted -> -1;
"#,
    )?;
    // 2. Partly annotated SCC (non-@total).
    assert_fuel_scc_mismatch(
        "partial_scc",
        r#"
@fuel(3) ping(n: int) -> int | #fuelExhausted = if n <= 0 { 10 } else { pong(n - 1) };
pong(n: int) -> int | #fuelExhausted = if n <= 0 { 20 } else { ping(n - 1) };
main() -> int = ping(10) else #fuelExhausted -> -1;
"#,
    )?;
    // 3. Mixed limits under `@total` (including non-terminating SCC).
    assert_fuel_scc_mismatch(
        "mixed_total_inf",
        r#"
@total @fuel(2) ping(n: int) -> int | #fuelExhausted = pong(n + 1);
@total @fuel(50) pong(n: int) -> int | #fuelExhausted = ping(n + 1);
main() -> int = ping(0) else #fuelExhausted -> -1;
"#,
    )?;
    // 4. Non-terminating partly annotated SCC.
    assert_fuel_scc_mismatch(
        "partial_inf",
        r#"
@fuel(3) ping(n: int) -> int | #fuelExhausted = pong(n + 1);
pong(n: int) -> int | #fuelExhausted = ping(n + 1);
main() -> int = ping(0) else #fuelExhausted -> -1;
"#,
    )?;
    // 5. Positive control: uniform `@total @fuel(7)` infinite SCC compiles and exhausts cleanly!
    assert_4way(
        "uniform_total_inf",
        r#"
@total @fuel(7) ping(n: int) -> int | #fuelExhausted = pong(n + 1);
@total @fuel(7) pong(n: int) -> int | #fuelExhausted = ping(n + 1);
main() -> int = ping(0) else #fuelExhausted -> -1;
"#,
        "int:-1",
    )
}

#[test]
fn r4_r3_u1a_fuel_preserved_across_patch_splice_fold_map_callbacks_and_helpers() -> TestRes {
    // 1. `@fuel(1)` with `Map.patch` MUST exhaust on `n = 10` (not silently run unbounded!).
    assert_4way(
        "fuel_spin_patch",
        r#"
@fuel(1) spin_patch(n: int) -> int | #fuelExhausted =
    if n <= 0 {
        local m = Map((1, 10)).patch({ 1 -> #set(20) });
        m[1] else #notFound -> 0
    } else {
        spin_patch(n - 1)
    };
main() -> int = spin_patch(10) else #fuelExhausted -> -1;
"#,
        "int:-1",
    )?;

    // 2. `@fuel(1)` with `Vec.splice` MUST exhaust on `n = 10`.
    assert_4way(
        "fuel_spin_splice",
        r#"
@fuel(1) spin_splice(n: int) -> int | #fuelExhausted =
    if n <= 0 {
        local xs = [10, 20].splice({ 1 -> [#set(200)] });
        xs[1] else #outOfBounds -> 0
    } else {
        spin_splice(n - 1)
    };
main() -> int = spin_splice(10) else #fuelExhausted -> -1;
"#,
        "int:-1",
    )?;

    // 3. `@fuel(1)` with recursive `Chain.fold` MUST exhaust on `n = 10`.
    assert_4way(
        "fuel_spin_fold",
        r#"
type Chain = #nil | #cons(int, Chain);
@fuel(1) spin_fold(xs: Chain, n: int) -> int | #fuelExhausted =
    if n <= 0 {
        xs.fold((node: #nil | #cons(int, int)) -> match node {
            #nil -> 0,
            #cons(v, acc) -> v + acc,
        })
    } else {
        spin_fold(xs, n - 1)
    };
main() -> int = spin_fold(#cons(1, #cons(2, #nil)), 10) else #fuelExhausted -> -1;
"#,
        "int:-1",
    )?;

    // 4. `@fuel(3)` with callback parameter `cb: int -> int` MUST enforce boundary (`3` ok, `6` exh).
    assert_4way(
        "fuel_cb_param",
        r#"
@fuel(3) g(cb: int -> int, n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else { cb(g(cb, n - 1) else #fuelExhausted -> -100) };
main() -> (int, int) = (
    g(x -> x + 1, 3) else #fuelExhausted -> -1,
    g(x -> x + 1, 6) else #fuelExhausted -> -2,
);
"#,
        "tuple:(int:3,int:-2)",
    )?;

    // 5. `@fuel(3)` with local lambda indirect call + re-entry.
    assert_4way(
        "fuel_lambda_reenter",
        r#"
@fuel(3) g(n: int) -> int | #fuelExhausted =
    if n <= 0 { 0 } else {
        local h = (x: int) -> (g(n - 1) else #fuelExhausted -> -100) + x;
        h(1)
    };
main() -> (int, int) = (
    g(3) else #fuelExhausted -> -1,
    g(6) else #fuelExhausted -> -2,
);
"#,
        "tuple:(int:3,int:-2)",
    )?;

    // 6. `@fuel(1)` calling an unproved external helper MUST still exhaust on recursion!
    assert_4way(
        "fuel_unproved_helper",
        r#"
unproved_h(k: int) -> int = if k <= 0 { 99 } else { unproved_h(k + 1) };
@fuel(1) spin_helper(n: int) -> int | #fuelExhausted =
    if n <= 0 { unproved_h(0) } else { spin_helper(n - 1) };
main() -> (int, int) = (
    spin_helper(1) else #fuelExhausted -> -1,
    spin_helper(10) else #fuelExhausted -> -2,
);
"#,
        "tuple:(int:99,int:-2)",
    )
}

#[test]
fn r4_r3_u1b_gen_patch_splice_and_fold_map_exact_fuel_boundaries_4way() -> TestRes {
    // 1. Exact `Term::Gen` vs `Theta` back-edge parity for 2-key and 3-key `Map.patch`:
    //    2 keys = 1 back-edge (`@fuel(1)` ok); 3 keys = 2 back-edges (`@fuel(1)` exh, `@fuel(2)` ok).
    assert_4way(
        "gen_patch_boundaries",
        r#"
@fuel(1) patch2_f1() -> int | #fuelExhausted = {
    local m = Map((1, 10), (2, 20)).patch({ 1 -> #set(100), 2 -> #set(200) });
    (m[1] else #notFound -> 0) + (m[2] else #notFound -> 0)
};
@fuel(1) patch3_f1() -> int | #fuelExhausted = {
    local m = Map((1, 1), (2, 2), (3, 3)).patch({ 1 -> #set(10), 2 -> #set(20), 3 -> #set(30) });
    m[3] else #notFound -> 0
};
@fuel(2) patch3_f2() -> int | #fuelExhausted = {
    local m = Map((1, 1), (2, 2), (3, 3)).patch({ 1 -> #set(10), 2 -> #set(20), 3 -> #set(30) });
    (m[1] else #notFound -> 0) + (m[2] else #notFound -> 0) + (m[3] else #notFound -> 0)
};
main() -> (int, int, int) = (
    patch2_f1() else #fuelExhausted -> -1,
    patch3_f1() else #fuelExhausted -> -2,
    patch3_f2() else #fuelExhausted -> -3,
);
"#,
        "tuple:(int:300,int:-2,int:60)",
    )?;

    // 2. Exact `Term::Gen` vs `Theta` back-edge parity for `Vec.splice` across `@fuel(1..=6)`:
    //    2-elem/2-key splice takes 2 fuel (`@fuel(1)` exh, `@fuel(2)` ok);
    //    3-elem/3-key splice takes 3 fuel (`@fuel(2)` exh, `@fuel(3..=6)` ok).
    assert_4way(
        "gen_splice_boundaries",
        r#"
@fuel(1) splice2_f1(a: int, b: int) -> int | #fuelExhausted = {
    local xs = [1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] });
    (xs[0] else #outOfBounds -> 0) + (xs[1] else #outOfBounds -> 0)
};
@fuel(2) splice2_f2(a: int, b: int) -> int | #fuelExhausted = {
    local xs = [1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] });
    (xs[0] else #outOfBounds -> 0) + (xs[1] else #outOfBounds -> 0)
};
@fuel(2) splice3_f2(a: int, b: int, c: int) -> int | #fuelExhausted = {
    local xs = [1, 2, 3].splice({ 0 -> [#set(a)], 1 -> [#set(b)], 2 -> [#set(c)] });
    xs[2] else #outOfBounds -> 0
};
@fuel(3) splice3_f3(a: int, b: int, c: int) -> int | #fuelExhausted = {
    local xs = [1, 2, 3].splice({ 0 -> [#set(a)], 1 -> [#set(b)], 2 -> [#set(c)] });
    xs[2] else #outOfBounds -> 0
};
@fuel(4) splice3_f4(a: int, b: int, c: int) -> int | #fuelExhausted = {
    local xs = [1, 2, 3].splice({ 0 -> [#set(a)], 1 -> [#set(b)], 2 -> [#set(c)] });
    (xs[0] else #outOfBounds -> 0) + (xs[2] else #outOfBounds -> 0)
};
@fuel(5) splice3_f5(a: int, b: int, c: int) -> int | #fuelExhausted = {
    local xs = [1, 2, 3].splice({ 0 -> [#set(a)], 1 -> [#set(b)], 2 -> [#set(c)] });
    (xs[0] else #outOfBounds -> 0) + (xs[1] else #outOfBounds -> 0) + (xs[2] else #outOfBounds -> 0)
};
@fuel(6) splice3_f6(a: int, b: int, c: int) -> int | #fuelExhausted = {
    local xs = [1, 2, 3].splice({ 0 -> [#set(a)], 1 -> [#set(b)], 2 -> [#set(c)] });
    (xs[0] else #outOfBounds -> 0) + (xs[1] else #outOfBounds -> 0) + (xs[2] else #outOfBounds -> 0)
};
main() -> (int, int, int, int, int, int, int) = (
    splice2_f1(10, 20) else #fuelExhausted -> -1,
    splice2_f2(10, 20) else #fuelExhausted -> -2,
    splice3_f2(10, 20, 30) else #fuelExhausted -> -20,
    splice3_f3(10, 20, 30) else #fuelExhausted -> -3,
    splice3_f4(10, 20, 30) else #fuelExhausted -> -4,
    splice3_f5(10, 20, 30) else #fuelExhausted -> -5,
    splice3_f6(10, 20, 30) else #fuelExhausted -> -6,
);
"#,
        "tuple:(int:-1,int:30,int:-20,int:30,int:40,int:60,int:60)",
    )?;

    // 3. Recursive `.fold` & `.map` boundaries across `@fuel(1..=6)` (Q4 parity check):
    //    Euler-tour `.fold`/`.map` driver runs as an external combinator without stealing
    //    the caller's fuel steps; caller's own recursion exhausts at the exact boundary!
    assert_4way(
        "rec_fold_and_map_fuel_boundaries",
        r#"
type Chain(A) = #nil | #cons(A, Chain(A));
@fuel(1) fold_f1(xs: Chain(int)) -> int | #fuelExhausted =
    xs.fold((node: #nil | #cons(int, int)) -> match node {
        #nil -> 0,
        #cons(v, acc) -> v + acc,
    });
@fuel(2) map_then_fold_f2(xs: Chain(int), n: int) -> int | #fuelExhausted =
    if n <= 0 {
        local ys = xs.map(A: (x: int) -> x * 2);
        ys.fold((node: #nil | #cons(int, int)) -> match node {
            #nil -> 0,
            #cons(v, acc) -> v + acc,
        })
    } else {
        map_then_fold_f2(xs, n - 1)
    };
main() -> (int, int, int) = {
    local c = #cons(1, #cons(2, #cons(3, #cons(4, #cons(5, #nil)))));
    (
        fold_f1(c) else #fuelExhausted -> -1,
        map_then_fold_f2(c, 2) else #fuelExhausted -> -2,
        map_then_fold_f2(c, 3) else #fuelExhausted -> -3,
    )
};
"#,
        "tuple:(int:15,int:30,int:-3)",
    )
}

#[test]
fn r4_r4_u2_non_recursive_patch_and_splice_fuel_require_exhaust_ret() -> TestRes {
    // Missing `| #fuelExhausted` on non-recursive `@fuel(1)` with `.patch` / `.splice` -> REJECTED!
    for (label, src) in [
        (
            "non_rec_map_patch_missing_exhaust",
            r#"
@fuel(1) sneaky_patch() -> int = {
    local m = { 0 -> 1, 1 -> 2 }.patch({ 0 -> #set(10), 1 -> #set(20) });
    m[0] else #notFound -> 0
};
main() -> int = sneaky_patch();
"#,
        ),
        (
            "non_rec_vec_splice_missing_exhaust",
            r#"
@fuel(1) sneaky_splice(a: int, b: int) -> int = {
    local xs = [1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] });
    xs[0] else #outOfBounds -> 0
};
main() -> int = sneaky_splice(10, 20);
"#,
        ),
    ] {
        let unit = compile_source(label, src, CompileConfig::default())?;
        assert!(unit.has_errors(), "{label}: expected E_INVALID_FUEL");
        let codes: Vec<&str> = unit
            .diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&"E_INVALID_FUEL"),
            "{label}: expected E_INVALID_FUEL, got {codes:?}"
        );
    }

    // Positive control: explicit `| #fuelExhausted` passes typecheck AND matches across all 4 tiers!
    assert_4way(
        "non_rec_patch_splice_with_exhaust_ret_4way",
        r#"
@fuel(1) ok_patch(a: int, b: int, c: int) -> int | #fuelExhausted = {
    local m = { 0 -> 1, 1 -> 2, 2 -> 3 }.patch({ 0 -> #set(a), 1 -> #set(b), 2 -> #set(c) });
    m[0] else #notFound -> 0
};
@fuel(1) ok_splice(a: int, b: int) -> int | #fuelExhausted = {
    local xs = [1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] });
    xs[0] else #outOfBounds -> 0
};
main() -> (int, int) = (
    ok_patch(10, 20, 30) else #fuelExhausted -> -11,
    ok_splice(10, 20) else #fuelExhausted -> -22,
);
"#,
        "tuple:(int:-11,int:-22)",
    )
}

#[test]
fn r4_r4_u4_stage_reverify_downgrades_callee_and_dependent_when_uncertified_caller_violates()
-> TestRes {
    // `g(n: int[0..])` relies on `n >= 0` (`n == 0` base), `wrap()` calls `g(5)` (proved total),
    // and `rogue()` is stripped of its cert and mutated to call `g(-1)`:
    // `reverify_rec_effects_against_zir` MUST downgrade BOTH `g` and its dependent `wrap`!
    let src = r#"
g(n: int[0..]) -> int = if n == 0 { 0 } else { g(n - 1) };
wrap() -> int = g(5);
rogue() -> int = g(99);
main() -> int = wrap() + rogue();
"#;
    let mut interner = zed_intern::Interner::new();
    let mut staged = zed_stage::compile_unit_interleaved(
        zed_span::FileId(0),
        src,
        &mut interner,
        zed_stage::StageLimits::default(),
    )?;
    let mut elab = staged.elaborated.take().ok_or("expected elaborated ZIR")?;
    let def_by_name = |want: &str| -> Option<zed_resolve::DefId> {
        staged
            .rec_effects
            .defs
            .values()
            .find(|e| interner.resolve(e.name) == Some(want))
            .map(|e| e.def_id)
    };
    let g_def = def_by_name("g").ok_or("missing g def")?;
    let wrap_def = def_by_name("wrap").ok_or("missing wrap def")?;
    let rogue_def = def_by_name("rogue").ok_or("missing rogue def")?;
    assert!(staged.rec_effects.is_verified_always_ends(g_def));
    assert!(staged.rec_effects.is_verified_always_ends(wrap_def));
    for scc in &mut staged.rec_effects.sccs {
        if scc.members.contains(&rogue_def) {
            scc.encoded_cert = None;
            scc.cert = None;
        }
    }
    let mut flipped = 0usize;
    for (_, cv) in elab.module.consts.iter_enumerated_mut() {
        if let zed_zir::ConstVal::Int(n) = cv
            && *n == zed_num::Int::from(99)
        {
            *n = zed_num::Int::from(-1);
            flipped += 1;
        }
    }
    assert_eq!(flipped, 1);
    let down = zed_stage::rec_effects::reverify_rec_effects_against_zir(
        &mut staged.rec_effects,
        &elab.module,
        &elab.func_ids,
        &mut staged.typed,
        &interner,
    );
    assert!(
        down >= 2,
        "expected both `g` and dependent `wrap` downgraded, got {down}"
    );
    assert!(!staged.rec_effects.is_verified_always_ends(g_def));
    assert!(!staged.rec_effects.is_verified_always_ends(wrap_def));
    assert!(matches!(
        staged.rec_effects.get(g_def).map(|e| &e.ending),
        Some(zed_stage::PublishedEndingVerdict::Unproved { .. })
    ));
    assert!(matches!(
        staged.rec_effects.get(wrap_def).map(|e| &e.ending),
        Some(zed_stage::PublishedEndingVerdict::Unproved { .. })
    ));
    Ok(())
}

#[test]
fn r4_r4_u3_loop_frames_whole_hub_and_field_lookback_widening() -> TestRes {
    // Non-scaling test exercising cyclic `frame_hub` wake-up across direct field lookbacks,
    // whole-frame aliases, and a singleton carrier widening before a cyclic `::frames` SCC.
    let src = r#"
whole_and_field() -> int = {
    local sim = loop t {
        while t < 4;
        initial v0 = 0;
        initial v1 = 1;
        local f = sim::frames[t - 1];
        local f2 = sim::frames[t - 1];
        v0' = if t == 0 { true } else { f.v0 };
        v1' = v1 + sim::frames[t - 1].v1 + (f2.v1 - f2.v1);
    };
    local ro = loop t {
        while t < 3;
        initial x = 1;
        x' = x + 1;
        local snap = ro::frames[t - 1];
        local _ = snap.x;
    };
    local mixed = loop t {
        while t < 4;
        initial s = 0;
        initial a = 0;
        s' = if t == 0 { 1 } else { 2 };
        local prev = mixed::frames[t - 1];
        a' = prev.s + prev.a;
    };
    sim.v1 + ro.x + mixed.a
};
main() -> int = whole_and_field();
"#;
    let unit = compile_source("r4_r4_u3_frames_hub", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "unexpected errors: {:?}",
        unit.diagnostics.as_slice()
    );
    let typed = &unit.staged.typed;
    let mut found = (false, false, false);
    let m_int = zed_types::CarrierMask::from_carrier(zed_types::Carrier::Int);
    let m_bool_int = m_int.union(zed_types::CarrierMask::from_carrier(
        zed_types::Carrier::Bool,
    ));
    for (def_id, &ty_id) in typed.def_types.iter() {
        let Some(def) = unit.staged.resolved.def(def_id) else {
            continue;
        };
        let Some(name) = unit.interner.resolve(def.name) else {
            continue;
        };
        if !matches!(name, "sim" | "ro" | "mixed") {
            continue;
        }
        let Some(zed_types::TypeNode::Record(rec)) = typed.arena.get(ty_id) else {
            return Err(format!("expected record carrier for {name}").into());
        };
        let field_carriers = |fname: &str| -> Result<zed_types::CarrierMask, Box<dyn Error>> {
            let sym = unit
                .interner
                .get(fname)
                .ok_or_else(|| format!("missing interned field {name}.{fname}"))?;
            let fid = rec
                .field(sym)
                .ok_or_else(|| format!("missing field {name}.{fname}"))?;
            Ok(typed.arena.carriers(fid))
        };
        match name {
            "sim" => {
                assert_eq!(field_carriers("v0")?, m_bool_int, "sim.v0 must be bool|int");
                assert_eq!(field_carriers("v1")?, m_int, "sim.v1 must be int");
                found.0 = true;
            }
            "ro" => {
                assert_eq!(field_carriers("x")?, m_int, "ro.x must be int");
                found.1 = true;
            }
            "mixed" => {
                assert_eq!(field_carriers("s")?, m_int, "mixed.s must be int");
                assert_eq!(field_carriers("a")?, m_int, "mixed.a must be int");
                found.2 = true;
            }
            _ => {}
        }
    }
    assert_eq!(
        found,
        (true, true, true),
        "expected sim, ro, and mixed defs"
    );
    Ok(())
}

#[test]
fn r4_r5_u2_fuel_ops_inside_closures_and_local_fns_rejected_statically() -> TestRes {
    // Reject all `.patch`/`.splice`/`loop`/`for` inside nested closures or local functions
    // of `@fuel(n)` functions with `E_INVALID_FUEL` (fail-closed value-only fuel semantics).
    let rejected = [
        (
            "lam_twice",
            r#"
@fuel(1) f(a: int) -> int | #fuelExhausted = {
    local h = (x: int) -> {
        local m = Map((1, 1), (2, 2)).patch({ 1 -> #set(x), 2 -> #set(x) });
        m[2] else #notFound -> 0
    };
    h(a) + h(a)
};
main() -> int = f(10) else #fuelExhausted -> -1;
"#,
        ),
        (
            "two_lams",
            r#"
@fuel(1) f(a: int) -> int | #fuelExhausted = {
    local h1 = (x: int) -> {
        local m = Map((1, 1), (2, 2)).patch({ 1 -> #set(x), 2 -> #set(x) });
        m[2] else #notFound -> 0
    };
    local h2 = (x: int) -> {
        local m = Map((1, 1), (2, 2)).patch({ 1 -> #set(x), 2 -> #set(x) });
        m[2] else #notFound -> 0
    };
    h1(a) + h2(a)
};
main() -> int = f(10) else #fuelExhausted -> -1;
"#,
        ),
        (
            "hof_patch",
            r#"
apply_i(cb: int -> int, x: int) -> int = cb(x);
@fuel(1) f(a: int) -> int | #fuelExhausted =
    apply_i((x: int) -> {
        local m = Map((1, 1), (2, 2), (3, 3)).patch({ 1 -> #set(x), 2 -> #set(x), 3 -> #set(x) });
        m[3] else #notFound -> 0
    }, a);
main() -> int = f(10) else #fuelExhausted -> -1;
"#,
        ),
        (
            "hof_splice",
            r#"
apply_i(cb: int -> int, x: int) -> int = cb(x);
@fuel(1) f(a: int) -> int | #fuelExhausted =
    apply_i((x: int) -> {
        local xs = [1, 2, 3].splice({ 0 -> [#set(x)], 1 -> [#set(x)], 2 -> [#set(x)] });
        xs[2] else #outOfBounds -> 0
    }, a);
main() -> int = f(10) else #fuelExhausted -> -1;
"#,
        ),
        (
            "named_hof_patch",
            r#"
apply_i(cb: int -> int, x: int) -> int = cb(x);
@fuel(1) f(a: int) -> int | #fuelExhausted = {
    local h = (x: int) -> {
        local m = Map((1, 1), (2, 2), (3, 3)).patch({ 1 -> #set(x), 2 -> #set(x), 3 -> #set(x) });
        m[3] else #notFound -> 0
    };
    apply_i(h, a)
};
main() -> int = f(10) else #fuelExhausted -> -1;
"#,
        ),
        (
            "nested_lam_patch",
            r#"
@fuel(1) f(a: int) -> int | #fuelExhausted = {
    local outer = (x: int) -> {
        local inner = (y: int) -> {
            local m = Map((1, 1), (2, 2), (3, 3)).patch({ 1 -> #set(y), 2 -> #set(y), 3 -> #set(y) });
            m[3] else #notFound -> 0
        };
        inner(x)
    };
    outer(a)
};
main() -> int = f(10) else #fuelExhausted -> -1;
"#,
        ),
        (
            "loop_in_lambda",
            r#"
@fuel(2) f(n: int) -> int | #fuelExhausted = {
    local h = (k: int) -> {
        local r = loop t {
            while t < k;
            initial acc = 0;
            acc' = acc + t;
        };
        r.acc
    };
    h(n)
};
main() -> int = f(5) else #fuelExhausted -> -1;
"#,
        ),
        (
            "for_in_lambda",
            r#"
@fuel(2) f(n: int) -> int | #fuelExhausted = {
    local h = (k: int) -> {
        local xs = for i in 0..<k { i + 1 };
        xs.len()
    };
    h(n)
};
main() -> int = f(5) else #fuelExhausted -> -1;
"#,
        ),
        (
            "patch_in_local_fn",
            r#"
@fuel(1) f(a: int) -> int | #fuelExhausted = {
    inner(x: int) -> int = {
        local m = Map((1, 1), (2, 2), (3, 3)).patch({ 1 -> #set(x), 2 -> #set(x), 3 -> #set(x) });
        m[3] else #notFound -> 0
    };
    inner(a)
};
main() -> int = f(10) else #fuelExhausted -> -1;
"#,
        ),
    ];
    for (label, src) in rejected {
        let unit = compile_source(label, src, CompileConfig::default())?;
        assert!(unit.has_errors(), "{label}: expected E_INVALID_FUEL");
        let codes: Vec<&str> = unit
            .diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&"E_INVALID_FUEL"),
            "{label}: expected E_INVALID_FUEL, got {codes:?}"
        );
    }
    Ok(())
}
