#![forbid(unsafe_code)]
//! Dedicated regressions for WTO fixpoint widening, affine descent, BKN07
//! lexicographic domain purity, callback soundness, `@fuel(n)` prerequisites,
//! and `@preallocated` allocation/frame-byte accounting:
//! 1. Multi-head alternating Bourdoncle WTO widening (`> 8` rounds) & nested `(a, (b))`.
//! 2. Uncapped `O(|expr|)` 200-term affine descent & 200-term `@fuel(...)` constant folding.
//! 3. Homogeneous single-domain BKN07 lexicographic levels (rejecting mixed structural + numeric).
//! 4. `struct_by_name` indirect-call soundness, user higher-order callback propagation,
//!    `@fuel(n)` prerequisite & `#fuelExhausted` return-type checks, and `@preallocated`
//!    heap-allocation + destructured/pattern frame-byte accounting.

use std::error::Error;
use std::fmt::Write as _;

use zed_check::{
    CallBound, CycleWitnessReason, E_INVALID_FUEL, E_PREALLOCATED_UNBOUNDED,
    E_TOTAL_UNPROVED_TERMINATION, EndingVerdict, MemoryVerdict, TerminationProofKind, TypedUnit,
    check_module_source,
};
use zed_domains::Interval;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::FileId;
use zed_types::{TypeNode, is_subtype};

type TestRes = Result<(), Box<dyn Error>>;

fn check(src: &str) -> (Interner, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (interner, resolved, typed)
}

fn check_ok(src: &str) -> (Interner, ResolvedUnit, TypedUnit) {
    let (interner, resolved, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected diagnostics: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    (interner, resolved, typed)
}

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("symbol `{name}` not interned"))?;
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.name == sym {
            return Ok(def_id);
        }
    }
    Err(format!("def `{name}` not found"))
}

fn diag_codes(typed: &TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn wto_multi_head_alternating_widening_and_nested_scc_soundness() -> TestRes {
    let src = r#"
outer_fn() = inner_fn(2);
inner_fn(n: int) = if n <= 0 { 42 } else if n == 1 { inner_fn(0) } else { outer_fn() };

h1(n: int) = if n <= 0 { 0 } else if n == 1 { h2(n - 1) } else { h1(n - 1) + 1 };
h2(n: int) = if n <= 0 { h1(0) } else if n == 1 { h3(n - 1) } else { h2(n - 1) + 1 };
h3(n: int) = if n <= 0 { h2(0) } else { h1(n - 1) + h3(n - 1) };

d0(n: int) = d1(n);
d1(n: int) = if n < 0 { d0(0) } else { d2(n) };
d2(n: int) = if n < 0 { d1(0) } else { d3(n) };
d3(n: int) = if n < 0 { d2(0) } else { d4(n) };
d4(n: int) = if n < 0 { d3(0) } else { d5(n) };
d5(n: int) = if n < 0 { d4(0) } else { d6(n) };
d6(n: int) = if n < 0 { d5(0) } else { d7(n) };
d7(n: int) = if n < 0 { d6(0) } else { d8(n) };
d8(n: int) = if n < 0 { d7(0) } else { d9(n) };
d9(n: int) = if n <= 0 { 0 } else { d8(n - 1) + 1 };
"#;
    let (interner, resolved, mut typed) = check_ok(src);
    let i42 = typed.arena.int_singleton(Int::from(42i64));
    let outer_def = find_def(&resolved, &interner, "outer_fn")?;
    let Some(TypeNode::Fn { ret: outer_ret, .. }) =
        typed.def_type(outer_def).and_then(|t| typed.arena.get(t))
    else {
        return Err("missing outer_fn type".into());
    };
    let outer_ret = *outer_ret;
    assert_ne!(outer_ret, typed.arena.never);
    assert!(is_subtype(&typed.arena, i42, outer_ret)?);

    let ge0 = typed.arena.int_interval(Interval::at_least(Int::zero()));
    for name in ["h1", "h2", "h3", "d0", "d9"] {
        let d = find_def(&resolved, &interner, name)?;
        let Some(TypeNode::Fn { ret, .. }) = typed.def_type(d).and_then(|t| typed.arena.get(t))
        else {
            return Err(format!("missing {name} type").into());
        };
        assert_ne!(*ret, typed.arena.never);
        assert!(is_subtype(&typed.arena, *ret, ge0)?);
    }
    let h1_scc = typed
        .rec_summary()
        .fn_scc_of(find_def(&resolved, &interner, "h1")?)
        .ok_or("missing h1 SCC")?;
    assert!(h1_scc.widened);
    let d0_scc = typed
        .rec_summary()
        .fn_scc_of(find_def(&resolved, &interner, "d0")?)
        .ok_or("missing d0 SCC")?;
    assert!(d0_scc.widened);
    assert!(d0_scc.wto_iterations > 8);
    Ok(())
}

#[test]
fn uncapped_200_term_affine_descent_and_200_term_fuel_const_eval() -> TestRes {
    let mut arg_expr = String::from("x - 1");
    let mut fuel_expr = String::from("1");
    for i in 0..200 {
        if i % 2 == 0 {
            arg_expr.push_str(" + 0");
            fuel_expr.push_str(" + 1");
        } else {
            arg_expr.push_str(" - 0");
            fuel_expr.push_str(" + 0");
        }
    }
    let mut src = String::new();
    writeln!(
        src,
        "@total\nbig_aff(x: int[0..]) -> int = if x == 0 {{ 0 }} else {{ 1 + big_aff({arg_expr}) }};"
    )?;
    writeln!(
        src,
        "@total\n@fuel({fuel_expr})\nbig_fuel(n: int) -> int | #fuelExhausted = big_fuel(n + 1);"
    )?;
    writeln!(
        src,
        "@total\nconst_ops(x: int[0..]) -> int = if x == 0 {{ 0 }} else {{ const_ops(x - (2 * 3 div 6)) }};"
    )?;
    writeln!(
        src,
        "@total\n@fuel(-(-10) - 2 * 3 + 8 div 2)\nfuel_arith(n: int) -> int | #fuelExhausted = fuel_arith(n + 1);"
    )?;

    let (interner, resolved, typed) = check_ok(&src);
    let v_aff = typed
        .termination_verdict(find_def(&resolved, &interner, "big_aff")?)
        .ok_or("missing big_aff verdict")?;
    assert!(matches!(
        v_aff.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent { param_index: 0, .. })
    ));
    assert_eq!(v_aff.call_bound, CallBound::Linear);

    let v_fuel = typed
        .termination_verdict(find_def(&resolved, &interner, "big_fuel")?)
        .ok_or("missing big_fuel verdict")?;
    assert_eq!(v_fuel.fuel_limit, Some(101));
    assert!(matches!(
        v_fuel.ending,
        EndingVerdict::FuelBounded { fuel: 101, .. }
    ));

    let v_farith = typed
        .termination_verdict(find_def(&resolved, &interner, "fuel_arith")?)
        .ok_or("missing fuel_arith verdict")?;
    assert_eq!(v_farith.fuel_limit, Some(8));

    let v_ops = typed
        .termination_verdict(find_def(&resolved, &interner, "const_ops")?)
        .ok_or("missing const_ops verdict")?;
    assert!(matches!(
        v_ops.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent { .. })
    ));

    // Negative controls for `const_eval_int`: division by zero, unsupported op `mod`, non-const.
    let bad_const_fuel = r#"
@fuel(10 div 0) bad_div0(n: int) -> int | #fuelExhausted = bad_div0(n);
@fuel(10 mod 3) bad_mod(n: int) -> int | #fuelExhausted = bad_mod(n);
"#;
    let (_, _, bcf) = check(bad_const_fuel);
    assert_eq!(
        diag_codes(&bcf)
            .into_iter()
            .filter(|&c| c == E_INVALID_FUEL)
            .count(),
        2
    );
    Ok(())
}

#[test]
fn bkn07_enforces_single_domain_per_lex_level_and_preserves_pure_levels() -> TestRes {
    // Negative 1: mutual recursion mixing structural subterm (`mix_f -> mix_g`) with
    // numeric decrement (`mix_g -> mix_f` while rebuilding a larger list `#cons(0, xs)`)
    // at the same single lexicographic level MUST be rejected!
    let bad_mixed = r#"
type List = #nil | #cons(int, List);
@total
mix_f(xs: List, n: int[0..]) -> int = match xs {
    #nil -> 0,
    #cons(_, tl) -> mix_g(tl, n + 1),
};
@total
mix_g(ys: List, m: int[0..]) -> int =
    if m == 0 { 0 } else { mix_f(#cons(0, ys), m - 1) };
"#;
    let (bi, br, bt) = check(bad_mixed);
    assert!(diag_codes(&bt).contains(&E_TOTAL_UNPROVED_TERMINATION));
    for name in ["mix_f", "mix_g"] {
        let v = bt
            .termination_verdict(find_def(&br, &bi, name)?)
            .ok_or("missing verdict")?;
        assert!(matches!(
            &v.ending,
            EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::NoLexicographicRank)
        ));
    }

    // Negative 2: single-function SwapSum mixing structural and numeric domains on `Union` type.
    let bad_swap = r#"
type List = #nil | #cons(int, List);
@total
bad_sw(xs: List, n: int[0..], f: bool) -> int =
    if f {
        match xs { #nil -> 0, #cons(_, tl) -> bad_sw(tl, n + 1, false) }
    } else if n == 0 {
        0
    } else {
        bad_sw(#cons(0, xs), n - 1, true)
    };
"#;
    let (_, _, bst) = check(bad_swap);
    assert!(diag_codes(&bst).contains(&E_TOTAL_UNPROVED_TERMINATION));

    // Positive controls:
    // (1) Pure-structural mutual lexicographic recursion (`ps_a` / `ps_b`)
    // (2) Pure-numeric mutual lexicographic recursion with self-call (`pn_a` / `pn_b`)
    // (3) Two-level product where Level 0 is pure structural (`xs`) and Level 1 is pure numeric (`n`)
    let ok_src = r#"
type List = #nil | #cons(int, List);

@total
ps_a(xs: List, ys: List) -> int = match xs {
    #nil -> 0,
    #cons(_, xtl) -> ps_b(xtl, ys),
};
@total
ps_b(xs: List, ys: List) -> int = match ys {
    #nil -> ps_a(xs, #nil),
    #cons(_, ytl) -> ps_a(xs, ytl),
};

@total
pn_a(m: int[0..], n: int[0..]) -> int =
    if m == 0 { 0 } else if n > 0 { pn_a(m, n - 1) } else { pn_b(m - 1, 2) };
@total
pn_b(m: int[0..], n: int[0..]) -> int =
    if m == 0 { 0 } else { pn_a(m, n) };

@total
prod_step(xs: List, n: int[0..]) -> int = match xs {
    #nil -> 0,
    #cons(_, tl) -> if n == 0 { prod_step(tl, 3) } else { prod_step(xs, n - 1) },
};
"#;
    let (oi, or, ot) = check_ok(ok_src);
    for name in ["ps_a", "ps_b", "pn_a", "pn_b", "prod_step"] {
        let v = ot
            .termination_verdict(find_def(&or, &oi, name)?)
            .ok_or("missing positive verdict")?;
        assert!(
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::Lexicographic { .. })
            ),
            "{name} expected Lexicographic, got {:?}",
            v.ending
        );
    }
    Ok(())
}

#[test]
fn struct_name_shadow_user_callbacks_and_fuel_prereqs_fail_closed() -> TestRes {
    // 1. `struct cb` collision MUST NOT suppress indirect call detection on param/local `cb`.
    let shadow_src = r#"
struct cb { x: int }
@total run_cb(cb: int -> int) -> int = cb(0);
@total run_local_cb(f: int -> int) -> int = { local cb = f; cb(0) };
"#;
    let (si, sr, st) = check(shadow_src);
    assert_eq!(
        diag_codes(&st)
            .into_iter()
            .filter(|&c| c == E_TOTAL_UNPROVED_TERMINATION)
            .count(),
        2
    );
    for name in ["run_cb", "run_local_cb"] {
        let v = st
            .termination_verdict(find_def(&sr, &si, name)?)
            .ok_or("missing shadow verdict")?;
        assert!(matches!(
            &v.ending,
            EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::IndirectCall { .. })
        ));
    }

    // 2. Passing non-total function/lambda/punned callback to a `@total` user function or method.
    let ho_src = r#"
struct Boxed { v: int }
diverge(n: int) -> int = diverge(n + 1);
@total Boxed.accept_fn(f: int -> int) -> int = this.v;
@total take_fn(f: int -> int) -> int = 0;
@total take_named(diverge: int -> int) -> int = 0;
@total bad_fn_arg() -> int = take_fn(diverge);
@total bad_pun_arg() -> int = take_named(diverge:);
@total bad_lam_arg() -> int = take_fn((x: int) -> diverge(x));
@total bad_meth_arg(b: Boxed) -> int = b.accept_fn(diverge);
@total bad_param_pun(diverge: int -> int) -> int = take_named(diverge:);
"#;
    let (hi, hr, ht) = check(ho_src);
    let div_def = find_def(&hr, &hi, "diverge")?;
    for name in ["bad_fn_arg", "bad_pun_arg", "bad_lam_arg", "bad_meth_arg"] {
        let v = ht
            .termination_verdict(find_def(&hr, &hi, name)?)
            .ok_or("missing ho verdict")?;
        assert!(matches!(
            &v.ending,
            EndingVerdict::Unproved(w)
                if matches!(w.reason, CycleWitnessReason::UnprovedCallee { callee } if callee == div_def)
        ));
    }
    let v_pun_cb = ht
        .termination_verdict(find_def(&hr, &hi, "bad_param_pun")?)
        .ok_or("missing bad_param_pun verdict")?;
    assert!(matches!(
        &v_pun_cb.ending,
        EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::IndirectCall { .. })
    ));

    // 3. `@fuel(n)` MUST still reject uninstrumented external diverging callees & indirect calls,
    //    AND reject explicit `-> int` omitting `#fuelExhausted` on recursive/loop-bearing fns.
    let fuel_bad = r#"
type Loop = (Loop) -> int;
inf(x: int) -> int = inf(x);
@total @fuel(5) bad_ext() -> int | #fuelExhausted = inf(0);
@total @fuel(5) bad_ind(cb: int -> int) -> int | #fuelExhausted = cb(0);
@total @fuel(5) bad_after_neg(lp: Loop, cb: int -> int) -> int | #fuelExhausted = { _ = lp(lp); cb(0) };
@total @fuel(5) bad_ret_rec(n: int) -> int = if n <= 0 { 0 } else { bad_ret_rec(n - 1) };
@total @fuel(5) bad_ret_loop(n: int[0..]) -> int { _ = for i in 0..<n { i }; 0 }
"#;
    let (fi, fr, ft) = check(fuel_bad);
    let fcodes = diag_codes(&ft);
    assert_eq!(
        fcodes
            .iter()
            .filter(|&&c| c == E_TOTAL_UNPROVED_TERMINATION)
            .count(),
        3
    );
    assert_eq!(fcodes.iter().filter(|&&c| c == E_INVALID_FUEL).count(), 2);
    for name in ["bad_ext", "bad_ind", "bad_after_neg"] {
        let v = ft
            .termination_verdict(find_def(&fr, &fi, name)?)
            .ok_or("missing fuel verdict")?;
        assert!(matches!(v.ending, EndingVerdict::Unproved(_)));
    }
    Ok(())
}

#[test]
fn preallocated_rejects_all_heap_alloc_forms_and_counts_destructured_locals() -> TestRes {
    let bad_pre = r#"
@total @preallocated bad_tup(x: int) -> (int, int) = (x, x);
@total @preallocated bad_lam(x: int) -> (int -> int) = (y: int) -> x + y;
@total @preallocated bad_str() -> Utf8String = "literal";
@total @preallocated bad_interp(x: int) -> Utf8String = "v=${x}";
@total @preallocated bad_rng(n: int) = 0..<n;
@total @preallocated bad_push(xs: [int], v: int) -> [int] = xs.push(v);
@total @preallocated bad_set_ins(s: Set(int), v: int) -> Set(int) = s.insert(v);
@total @preallocated bad_map_set(m: Map(int, int)) -> Map(int, int) = m.set(1, 2);
@total @preallocated bad_map_rem(m: Map(int, int)) -> Map(int, int) = m.remove(1);
@total @preallocated bad_slice(xs: [int]) = xs.slice(0, 1);
"#;
    let (pi, pr, pt) = check(bad_pre);
    assert_eq!(
        diag_codes(&pt)
            .into_iter()
            .filter(|&c| c == E_PREALLOCATED_UNBOUNDED)
            .count(),
        10
    );
    for name in [
        "bad_tup",
        "bad_lam",
        "bad_str",
        "bad_interp",
        "bad_rng",
        "bad_push",
        "bad_set_ins",
        "bad_map_set",
        "bad_map_rem",
        "bad_slice",
    ] {
        let v = pt
            .termination_verdict(find_def(&pr, &pi, name)?)
            .ok_or("missing preallocated verdict")?;
        assert!(!matches!(v.memory, MemoryVerdict::StaticBytes(_)));
    }

    // Positive scalar/unit controls + frame-byte accounting for destructuring & pattern binders.
    let ok_pre = r#"
type Quad = #q(int, int, int, int);
@total @preallocated base_tup(p: (int, int, int, int)) -> int = 0;
@total @preallocated destruct_tup(p: (int, int, int, int)) -> int {
    local a, b, c, d = p;
    a + b + c + d
}
@total @preallocated pat_match(q: Quad) -> int = match q {
    #q(a, b, c, d) -> a + b + c + d,
};
@total @preallocated pat_else(v: int | #err(int, int)) -> int =
    v else #err(a, b) -> a + b;
@total @preallocated unit_ret() -> () = ();
"#;
    let (oi, or, ot) = check_ok(ok_pre);
    let b_base = match ot
        .termination_verdict(find_def(&or, &oi, "base_tup")?)
        .ok_or("base_tup")?
        .memory
    {
        MemoryVerdict::StaticBytes(b) => b,
        other => return Err(format!("expected StaticBytes, got {other:?}").into()),
    };
    let b_destr = match ot
        .termination_verdict(find_def(&or, &oi, "destruct_tup")?)
        .ok_or("destruct_tup")?
        .memory
    {
        MemoryVerdict::StaticBytes(b) => b,
        other => return Err(format!("expected StaticBytes, got {other:?}").into()),
    };
    let b_match = match ot
        .termination_verdict(find_def(&or, &oi, "pat_match")?)
        .ok_or("pat_match")?
        .memory
    {
        MemoryVerdict::StaticBytes(b) => b,
        other => return Err(format!("expected StaticBytes, got {other:?}").into()),
    };
    let b_else = match ot
        .termination_verdict(find_def(&or, &oi, "pat_else")?)
        .ok_or("pat_else")?
        .memory
    {
        MemoryVerdict::StaticBytes(b) => b,
        other => return Err(format!("expected StaticBytes, got {other:?}").into()),
    };
    assert!(
        b_destr >= b_base + 64,
        "4 destructured binders must add >= 64 bytes ({b_destr} vs {b_base})"
    );
    assert!(
        b_match >= b_base + 64,
        "4 match pattern binders must add >= 64 bytes ({b_match} vs {b_base})"
    );
    assert!(
        b_else >= b_base + 32,
        "2 else pattern binders must add >= 32 bytes ({b_else} vs {b_base})"
    );
    Ok(())
}

#[test]
fn fix_loop_invariant_join_covers_call_arg_orders_and_rejects_non_joins() -> TestRes {
    let ok_fix = r#"
@total
fix_max_rev(c: int) {
    loop {
        initial x = 0;
        x' = max(c, x);
        until x' == x;
    }
}
@total
fix_max_fwd(c: int) {
    loop {
        initial x = 0;
        x' = max(x, c);
        until x' == x;
    }
}
@total
fix_set_ins(c: int) {
    loop {
        initial s = Set();
        s' = s.insert(c);
        until s' == s;
    }
}
"#;
    let (oi, or, ot) = check_ok(ok_fix);
    for name in ["fix_max_rev", "fix_max_fwd", "fix_set_ins"] {
        let v = ot
            .termination_verdict(find_def(&or, &oi, name)?)
            .ok_or("missing fix verdict")?;
        assert!(matches!(v.ending, EndingVerdict::AlwaysEnds(_)));
    }

    let bad_fix = r#"
@total combine(a: int, b: int) -> int = a + b;
@total
fix_bad_fn(c: int) {
    loop {
        initial x = 0;
        x' = combine(x, c);
        until x' == x;
    }
}
@total
fix_no_self(c: int) {
    loop {
        initial x = 0;
        x' = max(c, c + 1);
        until x' == x;
    }
}
@total
fix_bad_arity(c: int) {
    loop {
        initial x = 0;
        x' = abs(x);
        until x' == x;
    }
}
"#;
    let (_, _, bt) = check(bad_fix);
    assert_eq!(
        diag_codes(&bt)
            .into_iter()
            .filter(|&c| c == E_TOTAL_UNPROVED_TERMINATION)
            .count(),
        3
    );
    Ok(())
}

#[test]
fn wto_nested_inner_component_ever_changed_propagates_to_outer_head() -> TestRes {
    // 2-level nested Bourdoncle WTO `(f0 (f1 f2))`:
    // - `f0` calls `f2` (`2 -> 0` in callee->caller dataflow graph), initially `never` (`ch = false`).
    // - `f1` calls `f0` and `f2` (`0 -> 1`, `2 -> 1`), starting at `1` then growing to `1 | bool`.
    // - `f2` calls `f1` (`1 -> 2`), growing to `1 | bool`.
    // Inner component `(f1 f2)` converges with `ever_changed == true, changed_in_round == false`.
    // Propagating `ever_changed` re-runs outer head `f0` inside `run_wto_fixpoint` so the SCC
    // converges cleanly WITHOUT triggering fallback widening in `run_final_narrowing_pass`!
    // Reverting `wto.rs:267` from `frame.ever_changed` to `frame.changed_in_round` causes
    // `run_wto_fixpoint` to exit prematurely with `f0 = never`, forcing `scc.widened == true`.
    let src = r#"
f0(n: int) = f2(n);
f1(n: int) = if n <= 0 { 1 } else if n == 1 { f2(0) } else { f0(0) };
f2(n: int) = if n <= 0 { n == 0 } else { f1(0) };
"#;
    let (interner, resolved, mut typed) = check_ok(src);
    let f0_def = find_def(&resolved, &interner, "f0")?;
    let scc = typed
        .rec_summary()
        .fn_scc_of(f0_def)
        .ok_or("missing nested WTO SCC")?;
    assert_eq!(
        scc.wto_heads.len(),
        2,
        "expected 2-level nested WTO `(f0 (f1 f2))`, got heads {:?}",
        scc.wto_heads
    );
    assert!(
        !scc.widened,
        "nested WTO must propagate inner `ever_changed` to outer head without fallback widening (iters={})",
        scc.wto_iterations
    );
    let i1 = typed.arena.int_singleton(Int::from(1i64));
    let bool_ty = typed.arena.bool_ty;
    let expected_union = typed.arena.union([i1, bool_ty]);
    for name in ["f0", "f1", "f2"] {
        let d = find_def(&resolved, &interner, name)?;
        let Some(TypeNode::Fn { ret, .. }) = typed.def_type(d).and_then(|t| typed.arena.get(t))
        else {
            return Err(format!("missing {name} fn type").into());
        };
        let ret = *ret;
        assert!(is_subtype(&typed.arena, i1, ret)?);
        assert!(is_subtype(&typed.arena, bool_ty, ret)?);
        assert!(is_subtype(&typed.arena, ret, expected_union)?);
    }
    Ok(())
}
