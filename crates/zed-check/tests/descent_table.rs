#![forbid(unsafe_code)]
//! Comprehensive integration tests & negative controls for `R4-02a/descent-table`:
//! - Closed 6-entry termination catalog (`Acyclic`, `StructuralDescent`,
//!   `NumericDescent`, `FiniteCombinator`, `BoundedLoop`, `Lexicographic`)
//! - Polynomial BKN07 lexicographic rank synthesis (Ackermann, dual-list merge,
//!   mutual recursion, asymmetric mutual recursion, symmetric swap descent)
//! - Explicit `@measure(e)` / `@decreases(e)` UTVPI verification & negative controls
//! - Explicit `@fuel(n)` capping (`#fuelExhausted`) & negative controls
//! - Negative recursive types, unbounded signed recursion, unbounded loops,
//!   guarded `match` fallthrough, variable shadowing, and unproved callee propagation
//! - Closed-form `CallBound` & `MemoryVerdict` synthesis + `@preallocated` enforcement.

use std::error::Error;

use zed_check::{
    CallBound, CycleWitnessReason, DefTerminationVerdict, E_INVALID_FUEL, E_INVALID_MEASURE,
    E_PREALLOCATED_UNBOUNDED, E_TOTAL_UNPROVED_TERMINATION, EndingVerdict, MemoryVerdict,
    TerminationProofKind, TypedUnit, check_module_source,
};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::FileId;
use zed_syntax::ParseOutput;

type TestRes = Result<(), Box<dyn Error>>;

fn check(src: &str) -> (Interner, ParseOutput, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    (interner, parsed, resolved, typed)
}

fn check_ok(src: &str) -> (Interner, ParseOutput, ResolvedUnit, TypedUnit) {
    let (interner, parsed, resolved, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected type/termination errors:\n{src}\ndiags: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    (interner, parsed, resolved, typed)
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

fn verdict_of<'a>(
    typed: &'a TypedUnit,
    resolved: &ResolvedUnit,
    interner: &Interner,
    name: &str,
) -> Result<&'a DefTerminationVerdict, Box<dyn Error>> {
    let def_id = find_def(resolved, interner, name)?;
    typed
        .termination_verdict(def_id)
        .ok_or_else(|| format!("missing termination verdict for `{name}`").into())
}

fn diag_codes(typed: &TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

fn count_code(typed: &TypedUnit, code: &str) -> usize {
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == code)
        .count()
}

fn assert_each(
    typed: &TypedUnit,
    resolved: &ResolvedUnit,
    interner: &Interner,
    names: &str,
    check_fn: impl Fn(&DefTerminationVerdict) -> bool,
) -> TestRes {
    for name in names.split_whitespace() {
        let v = verdict_of(typed, resolved, interner, name)?;
        assert!(check_fn(v), "{name} failed verdict check: {:?}", v.ending);
    }
    Ok(())
}

#[test]
fn entry1_acyclic_and_preallocated_memory_verdicts() -> TestRes {
    let src = r#"
struct Pt { x: int, y: int }
@total @preallocated add1(x: int) -> int = x + 1;
@total @preallocated chain(x: int) -> int = add1(add1(x));
@total alloc_arr(x: int) = [x, x + 1];
@total alloc_rec(x: int) = { a: x, b: x + 1 };
@total alloc_set_map(x: int) = { local s = { x, x + 1 }; local m = { x -> x + 1 }; (s, m) };
@total alloc_with_and_str(p: Pt, xs: [int], ys: [int], s: Utf8String) = {
    local q = p with { x = p.x + 1 }; local zs = xs ++ ys; local t = "val=${s}"; (q, zs, t)
};
@total use_alloc(x: int) = alloc_arr(x);
"#;
    let (interner, _parsed, resolved, typed) = check_ok(src);
    let table = typed.termination_table();
    assert!(!table.is_empty());
    assert!(table.len() >= 7);
    assert!(!table.def_order.is_empty());

    let v_add = verdict_of(&typed, &resolved, &interner, "add1")?;
    assert_eq!(
        v_add.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::Acyclic)
    );
    assert_eq!(v_add.call_bound, CallBound::Constant);
    assert!(matches!(v_add.memory, MemoryVerdict::StaticBytes(b) if b > 0));
    assert!(v_add.is_total_annotated);
    assert!(v_add.is_preallocated);
    assert!(table.is_proven_total(v_add.def_id));

    let v_chain = verdict_of(&typed, &resolved, &interner, "chain")?;
    assert!(matches!(v_chain.memory, MemoryVerdict::StaticBytes(b) if b >= 32));

    for name in [
        "alloc_arr",
        "alloc_rec",
        "alloc_set_map",
        "alloc_with_and_str",
        "use_alloc",
    ] {
        let v = verdict_of(&typed, &resolved, &interner, name)?;
        assert_eq!(
            v.ending,
            EndingVerdict::AlwaysEnds(TerminationProofKind::Acyclic)
        );
        assert_eq!(v.call_bound, CallBound::Constant);
        assert_eq!(v.memory, MemoryVerdict::Bounded, "{name} should be Bounded");
    }

    // Transitive `@preallocated` rejection when calling an allocating callee.
    let bad_pre = r#"
mk(x: int) = [x];
@preallocated
bad_wrap(x: int) = mk(x);
"#;
    let (_, _, _, bad_typed) = check(bad_pre);
    assert!(diag_codes(&bad_typed).contains(&E_PREALLOCATED_UNBOUNDED));
    Ok(())
}

#[test]
fn entry2_structural_descent_mu_lists_trees_structs_and_patterns() -> TestRes {
    let src = r#"
type List = #nil | #cons(int, List);
type Tree = #leaf(int) | #node(Tree, Tree);
struct Chain { val: int, next: Chain | #none }
@total len_list(xs: List) -> int = match xs { #nil -> 0, #cons(_, t) -> 1 + len_list(t) };
@total @preallocated len_acc(xs: List, acc: int) -> int = match xs { #nil -> acc, #cons(_, t) -> len_acc(acc: acc + 1, xs: t) };
@total len_punned(xs: List, acc: int) -> int = match xs { #nil -> acc, #cons(_, xs) -> len_punned(xs:, acc: acc + 1) };
@total sum_tree(t: Tree) -> int = match t { #leaf(v) -> v, #node(l, r) -> sum_tree(l) + sum_tree(r) };
@total slice_len(xs: [int]) -> int = match xs { [] -> 0, [_, ..rest] -> 1 + slice_len(rest), _ -> 0 };
@total chain_sum(c: Chain | #none) -> int = match c { #none -> 0, Chain(val:, next:) -> val + chain_sum(next) };
@total chain_field(c: Chain | #none) -> int = match c { #none -> 0, node -> node.val + chain_field(node.next) };
@total or_pat_desc(xs: List) -> int = match xs { #nil -> 0, (#cons(0, t) | #cons(_, t)) -> 1 + or_pat_desc(t) };
"#;
    let (interner, _parsed, resolved, typed) = check_ok(src);

    let v_len = verdict_of(&typed, &resolved, &interner, "len_list")?;
    assert!(matches!(
        v_len.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::StructuralDescent { param_index: 0, .. })
    ));
    assert_eq!(v_len.call_bound, CallBound::Linear);
    let xs_sym = interner.get("xs").ok_or("missing xs")?;
    assert_eq!(v_len.memory, MemoryVerdict::LinearIn(xs_sym));

    let v_acc = verdict_of(&typed, &resolved, &interner, "len_acc")?;
    assert!(matches!(
        v_acc.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::StructuralDescent { param_index: 0, .. })
    ));
    assert!(matches!(v_acc.memory, MemoryVerdict::StaticBytes(_)));

    assert_each(
        &typed,
        &resolved,
        &interner,
        "len_punned sum_tree slice_len chain_sum chain_field or_pat_desc",
        |v| {
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::StructuralDescent { .. })
            )
        },
    )?;

    // Non-tail structural recursion rejected under `@preallocated`.
    let bad_pre = "type List = #nil | #cons(int, List);\n@total @preallocated bad_len(xs: List) -> int = match xs { #nil -> 0, #cons(_, t) -> 1 + bad_len(t) };";
    let (_, _, _, bad_typed) = check(bad_pre);
    assert!(diag_codes(&bad_typed).contains(&E_PREALLOCATED_UNBOUNDED));
    Ok(())
}

#[test]
fn entry3_numeric_descent_guards_locals_div_and_match() -> TestRes {
    let src = r#"
@total sum_nat(n: int[0..]) -> int = if n == 0 { 0 } else { n + sum_nat(n - 1) };
@total fact(n: int) -> int = if n <= 0 { 1 } else { n * fact(n - 1) };
@total early_ret(n: int) -> int = { if n <= 0 { return 0; }; n + early_ret(n - 1) };
@total local_step(n: int[0..]) -> int = if n == 0 { 0 } else { local m = n - 1; 1 + local_step(m) };
@total @preallocated log2_steps(n: int[0..], acc: int) -> int = if n <= 1 { acc } else { log2_steps(n div 2, acc + 1) };
@total local_div(n: int[0..]) -> int = if n <= 1 { 0 } else { local h = n div 2; 1 + local_div(h) };
@total dc_merge(n: int[0..]) -> int = if n <= 1 { 1 } else { dc_merge(n div 2) + dc_merge(n div 2) };
@total match_nat(n: int[0..]) -> int = match n { 0 -> 1, (1..=2) -> 2, _ -> 1 + match_nat(n - 1) };
@total compound_guard(n: int) -> int = if !(n <= 0) && n < 1000 { 1 + compound_guard(n - 1) } else { 0 };
@total demorgan_guard(n: int) -> int = if n == 0 || n < 0 { 0 } else { 1 + demorgan_guard(n - 1) };
@total dead_rec(n: int) -> int = if n > 0 && n < 0 { dead_rec(n) } else { 42 };
"#;
    let (interner, _parsed, resolved, typed) = check_ok(src);

    let v_sum = verdict_of(&typed, &resolved, &interner, "sum_nat")?;
    assert!(matches!(
        v_sum.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent { param_index: 0, .. })
    ));
    assert_eq!(v_sum.call_bound, CallBound::Linear);

    let v_log = verdict_of(&typed, &resolved, &interner, "log2_steps")?;
    assert!(matches!(
        v_log.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent { .. })
    ));
    assert_eq!(v_log.call_bound, CallBound::Log);
    assert!(matches!(v_log.memory, MemoryVerdict::StaticBytes(_)));

    let v_ldiv = verdict_of(&typed, &resolved, &interner, "local_div")?;
    assert_eq!(v_ldiv.call_bound, CallBound::Log);

    let v_dc = verdict_of(&typed, &resolved, &interner, "dc_merge")?;
    assert_eq!(v_dc.call_bound, CallBound::LinearLog);
    assert_eq!(v_dc.memory, MemoryVerdict::Bounded);

    assert_each(
        &typed,
        &resolved,
        &interner,
        "fact early_ret local_step match_nat compound_guard demorgan_guard",
        |v| {
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::NumericDescent { .. })
            )
        },
    )?;

    // Dead call site is statically unreachable (`Unsat`), so `dead_rec` is Acyclic.
    assert_eq!(
        verdict_of(&typed, &resolved, &interner, "dead_rec")?.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::Acyclic)
    );
    Ok(())
}

#[test]
fn entry4_finite_combinators_and_entry5_bounded_and_fix_loops() -> TestRes {
    let src = r#"
@total inc_map(xs: [int]) = xs.map(x -> x + 1);
@total pos_filter(xs: [int]) = xs.filter(x -> x > 0);
@total prefix_scan(xs: [int]) = xs.scan(0, (a, b) -> a + b);
@total map_join(a: Map(int, int), b: Map(int, int)) = a.join(b);
@total range_for(n: int[0..]) = for i in 0..<n { i * 2 };
@total nested_for(n: int[0..]) = for i in 0..<n { for j in 0..=n { i + j } };
@total arr_for(xs: [int]) = for x in xs where x > 0 { x };
@total fix_lattice(extra: Set(int)) { loop { initial s = Set(); s' = s.union(extra); until s' == s; } }
@total gen_step_clock(n: int[0..]) { loop t { initial acc = 0; while t < n; acc' = acc + t; } }
@total gen_countdown(n: int[0..]) { loop { initial k = n; while k > 0; k' = k - 1; } }
@total gen_countup(n: int[0..]) { loop { initial i = 0; i' = i + 1; until i' >= n; } }
@total gen_halving(n: int[0..]) { loop { initial k = n; while k > 0; k' = k div 2; } }
"#;
    let (interner, _parsed, resolved, typed) = check_ok(src);

    assert_each(
        &typed,
        &resolved,
        &interner,
        "inc_map pos_filter prefix_scan map_join",
        |v| {
            matches!(v.ending, EndingVerdict::AlwaysEnds(TerminationProofKind::FiniteCombinator { combinator_count }) if combinator_count >= 1)
                && v.call_bound == CallBound::Linear
        },
    )?;
    let v_rfor = verdict_of(&typed, &resolved, &interner, "range_for")?;
    assert!(matches!(
        v_rfor.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop {
            loop_count: 1,
            fix_count: 0
        })
    ));
    assert_eq!(v_rfor.call_bound, CallBound::Linear);
    assert_eq!(
        verdict_of(&typed, &resolved, &interner, "nested_for")?.call_bound,
        CallBound::Poly(2)
    );
    assert!(matches!(
        verdict_of(&typed, &resolved, &interner, "arr_for")?.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop { .. })
    ));
    let v_fix = verdict_of(&typed, &resolved, &interner, "fix_lattice")?;
    assert!(matches!(
        v_fix.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop {
            loop_count: 1,
            fix_count: 1
        })
    ));
    assert_eq!(v_fix.call_bound, CallBound::Constant);
    assert_each(
        &typed,
        &resolved,
        &interner,
        "gen_step_clock gen_countdown gen_countup",
        |v| {
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop { .. })
            ) && v.call_bound == CallBound::Linear
        },
    )?;
    let v_half = verdict_of(&typed, &resolved, &interner, "gen_halving")?;
    assert!(matches!(
        v_half.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop { .. })
    ));
    assert_eq!(v_half.call_bound, CallBound::Log);
    Ok(())
}

#[test]
fn entry6_bkn07_lexicographic_ackermann_merge_mutual_and_swap() -> TestRes {
    let src = r#"
type List = #nil | #cons(int, List);
@total ack(m: int[0..], n: int[0..]) -> int[0..] = if m == 0 { n + 1 } else if n == 0 { ack(m - 1, 1) } else { ack(m - 1, ack(m, n - 1)) };
@total merge(xs: List, ys: List) -> List = match xs {
    #nil -> ys,
    #cons(x, xt) -> match ys { #nil -> xs, #cons(y, yt) -> if x <= y { #cons(x, merge(xt, ys)) } else { #cons(y, merge(xs, yt)) } },
};
@total even_nat(n: int[0..]) -> bool = if n == 0 { true } else { odd_nat(n - 1) };
@total odd_nat(n: int[0..]) -> bool = if n == 0 { false } else { even_nat(n - 1) };
@total ping(a: int[0..], b: int[0..]) -> int = if a == 0 { 0 } else { pong(b, a - 1) };
@total pong(x: int[0..], y: int[0..]) -> int = if y == 0 { 1 } else { ping(y, x) };
@total swap_dec(a: int[0..], b: int[0..]) -> int = if a == 0 || b == 0 { 0 } else { swap_dec(b, a - 1) };
@total half_a(n: int[0..]) -> int = if n <= 1 { 0 } else { 1 + half_b(n div 2) };
@total half_b(n: int[0..]) -> int = if n <= 1 { 0 } else { 1 + half_a(n div 2) };
"#;
    let (interner, _parsed, resolved, typed) = check_ok(src);
    assert!(!typed.termination_table().scc_graphs.is_empty());

    let v_ack = verdict_of(&typed, &resolved, &interner, "ack")?;
    assert!(matches!(
        &v_ack.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::Lexicographic { levels }) if levels.len() == 2
    ));
    assert_eq!(v_ack.call_bound, CallBound::LexBound);

    let v_merge = verdict_of(&typed, &resolved, &interner, "merge")?;
    assert!(matches!(
        &v_merge.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::Lexicographic { levels }) if levels.len() == 2
    ));
    assert_eq!(v_merge.call_bound, CallBound::LexBound);

    let v_even = verdict_of(&typed, &resolved, &interner, "even_nat")?;
    let v_odd = verdict_of(&typed, &resolved, &interner, "odd_nat")?;
    assert!(matches!(
        v_even.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::Lexicographic { .. })
    ));
    assert!(matches!(
        v_odd.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::Lexicographic { .. })
    ));
    assert_eq!(v_even.call_bound, CallBound::Linear);

    for name in ["ping", "pong", "swap_dec"] {
        let v = verdict_of(&typed, &resolved, &interner, name)?;
        assert!(
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::Lexicographic { .. })
            ),
            "{name} expected Lexicographic, got {:?}",
            v.ending
        );
    }

    let v_ha = verdict_of(&typed, &resolved, &interner, "half_a")?;
    assert_eq!(v_ha.call_bound, CallBound::Log);
    Ok(())
}

#[test]
fn explicit_measure_decreases_and_fuel_positive_and_negative_controls() -> TestRes {
    let ok_src = r#"
type Loop = (Loop) -> int;
@total @measure(n) m_nat(n: int[0..]) -> int = if n == 0 { 0 } else { m_nat(n - 1) };
@total @decreases(hi - lo) m_diff(lo: int, hi: int) -> int = if lo >= hi { 0 } else { 1 + m_diff(lo + 1, hi) };
@total @measure(m + n) m_sum(m: int[0..], n: int[0..]) -> int =
    if m + n <= 0 { 0 } else if m > 0 { 1 + m_sum(m - 1, n) } else if n > 0 { 1 + m_sum(m, n - 1) } else { 0 };
@total @measure(100 - i) m_up(i: int[0..=100]) -> int = if i >= 100 { 0 } else { 1 + m_up(i + 1) };
@total @measure(n) m_div(n: int[0..]) -> int = if n <= 0 { 0 } else { 1 + m_div(n div 2) };
@total @fuel(100) fueled_diverge(n: int) -> int | #fuelExhausted = fueled_diverge(n + 1);
@total @fuel(2 + 3 * 4) fueled_const_expr(n: int) -> int | #fuelExhausted = fueled_const_expr(n);
@total @fuel(0x10 - 0b10 + 0o10 div 2) fueled_radix(n: int) = fueled_radix(n);
@total @fuel(64) fueled_neg_rec(f: Loop) -> int = f(f);
"#;
    let (interner, _parsed, resolved, typed) = check_ok(ok_src);
    assert_each(
        &typed,
        &resolved,
        &interner,
        "m_nat m_diff m_sum m_up m_div",
        |v| {
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::ExplicitMeasure { .. })
            )
        },
    )?;

    let exhaust_sym = interner
        .get("fuelExhausted")
        .ok_or("missing fuelExhausted")?;
    let v_f1 = verdict_of(&typed, &resolved, &interner, "fueled_diverge")?;
    assert_eq!(
        v_f1.ending,
        EndingVerdict::FuelBounded {
            fuel: 100,
            exhaust_atom: exhaust_sym
        }
    );
    assert_eq!(
        (v_f1.call_bound, v_f1.fuel_limit),
        (CallBound::Constant, Some(100))
    );
    assert_eq!(
        verdict_of(&typed, &resolved, &interner, "fueled_const_expr")?.fuel_limit,
        Some(14)
    );
    assert_eq!(
        verdict_of(&typed, &resolved, &interner, "fueled_radix")?.fuel_limit,
        Some(18)
    );
    assert_eq!(
        verdict_of(&typed, &resolved, &interner, "fueled_neg_rec")?.fuel_limit,
        Some(64)
    );

    // Negative controls for invalid `@fuel` and invalid `@measure`.
    let bad_fuel = [
        "@fuel(0)",
        "@fuel(-5)",
        "@fuel(n)",
        "@fuel()",
        "@fuel(1, 2)",
        "@fuel(1 div 0)",
    ];
    for ann in bad_fuel {
        let (_, _, _, t) = check(&format!("@total {ann} f(n: int) -> int = f(n);"));
        assert!(
            diag_codes(&t).contains(&E_INVALID_FUEL),
            "expected E_INVALID_FUEL for {ann}"
        );
    }
    let bad_measures = [
        "@total @measure() f(n: int[0..]) -> int = if n == 0 { 0 } else { f(n - 1) };",
        "@total @measure(n * n) f(n: int[0..]) -> int = if n == 0 { 0 } else { f(n - 1) };",
        "@total @measure(n) f(n: int[0..]) -> int = f(n + 1);",
        "@total @measure(n) f(n: int) -> int = if n == 0 { 0 } else { f(n - 1) };",
        "@total @measure(hi - lo) f(lo: int, hi: int) -> int = if lo == hi { 0 } else { f(lo + 1, hi) };",
        "@total @measure(m + n) f(m: int, n: int) -> int = if m == 0 { 0 } else { f(m - 1, n) };",
        "@total @measure(100 - i) f(i: int) -> int = if i == 100 { 0 } else { f(i + 1) };",
    ];
    for src in bad_measures {
        let (_, _, _, t) = check(src);
        assert!(
            diag_codes(&t).contains(&E_INVALID_MEASURE),
            "expected E_INVALID_MEASURE for {src}"
        );
    }
    Ok(())
}

#[test]
fn negative_controls_total_witnesses_loops_shadowing_and_unit_annots() -> TestRes {
    // 1. Unbounded signed recursion (`n == 0` diverges on negative `n`), infinite cycle,
    //    zero-param spin, mutual unranked cycle, negative recursive type, unproved callee.
    let bad_total_src = r#"
type Loop = (Loop) -> int;
@total signed_eq(n: int) -> int = if n == 0 { 0 } else { signed_eq(n - 1) };
@total inc_inf(n: int[0..]) -> int = inc_inf(n + 1);
@total spin() -> int = spin();
@total mut_a(n: int) -> int = mut_b(n);
@total mut_b(n: int) -> int = mut_a(n);
@total run_neg(f: Loop) -> int = f(f);
unproved_helper(n: int) -> int = unproved_helper(n + 1);
@total calls_unproved(n: int) -> int = unproved_helper(n);
"#;
    let (interner, _parsed, resolved, typed) = check(bad_total_src);
    let total_err_count = diag_codes(&typed)
        .into_iter()
        .filter(|&c| c == E_TOTAL_UNPROVED_TERMINATION)
        .count();
    assert_eq!(total_err_count, 7);

    let v_signed = verdict_of(&typed, &resolved, &interner, "signed_eq")?;
    assert!(matches!(
        &v_signed.ending,
        EndingVerdict::Unproved(w)
            if matches!(w.reason, CycleWitnessReason::NoLexicographicRank)
                && !w.cycle_defs.is_empty()
                && !w.call_sites.is_empty()
    ));
    assert_eq!(v_signed.call_bound, CallBound::Unbounded);
    assert_eq!(v_signed.memory, MemoryVerdict::Unbounded);
    assert!(!typed.termination_table().is_proven_total(v_signed.def_id));

    let v_neg = verdict_of(&typed, &resolved, &interner, "run_neg")?;
    assert!(matches!(
        &v_neg.ending,
        EndingVerdict::Unproved(w)
            if matches!(w.reason, CycleWitnessReason::NegativeRecursiveCall { .. })
    ));

    let helper_def = find_def(&resolved, &interner, "unproved_helper")?;
    let v_caller = verdict_of(&typed, &resolved, &interner, "calls_unproved")?;
    assert!(matches!(
        &v_caller.ending,
        EndingVerdict::Unproved(w)
            if matches!(w.reason, CycleWitnessReason::UnprovedCallee { callee } if callee == helper_def)
    ));

    // 2. Unbounded loops: equality stop with step 2, loop-variant bound, halving to >= 0,
    //    conditional update, non-binary stop, non-const halving bound, and open `for` range.
    let bad_loops_src = r#"
@total bad_eq_stop() { loop { initial k = 0; k' = k + 2; until k' == 5; } }
@total bad_variant_bound() { loop t { initial lim = 1; while t < lim; lim' = lim * 2; } }
@total bad_div_zero_floor(n: int[0..]) { loop { initial k = n; while k >= 0; k' = k div 2; } }
@total bad_cond_update(flag: bool) { loop { initial k = 10; while k > 0; if flag { k' = k - 1; } else { k' = k + 1; }; } }
@total bad_non_bin(flag: bool) { loop { initial k = 10; while flag; k' = k - 1; } }
@total bad_div_non_const(n: int[0..], lo: int) { loop { initial k = n; while k > lo; k' = k div 2; } }
@total bad_div_eq(n: int[0..]) { loop { initial k = n; until k' == 0; k' = k div 2; } }
@total bad_open_for() = for i in 0.. { i };
"#;
    let (li, _lp, lr, lt) = check(bad_loops_src);
    assert_each(
        &lt,
        &lr,
        &li,
        "bad_eq_stop bad_variant_bound bad_div_zero_floor bad_cond_update bad_non_bin bad_div_non_const bad_div_eq bad_open_for",
        |v| matches!(&v.ending, EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::UnboundedLoop { .. })),
    )?;

    // 3. Guarded `match` fallthrough & shadowing soundness negative controls.
    let bad_sound_src = r#"
type List = #nil | #cons(int, List);
@total bad_guarded_match(n: int[0..], flag: bool) -> int = match n { 0 where flag -> 1, _ -> bad_guarded_match(n - 1, flag) };
@total bad_sub_shadow(xs: List) -> int = match xs { #nil -> 0, #cons(_, t) -> { local t = #cons(1, xs); bad_sub_shadow(t) } };
@total bad_num_shadow(n: int[0..]) -> int = if n == 0 { 0 } else { local n = n + 1; bad_num_shadow(n - 1) };
"#;
    let (si, _sp, sr, st) = check(bad_sound_src);
    assert_each(
        &st,
        &sr,
        &si,
        "bad_guarded_match bad_sub_shadow bad_num_shadow",
        |v| matches!(v.ending, EndingVerdict::Unproved(_)),
    )?;
    assert_eq!(count_code(&st, E_TOTAL_UNPROVED_TERMINATION), 3);

    // 4. Unit-level `@total;`, `@preallocated;`, and non-term `@checked;`.
    let unit_ann_src = r#"
@checked;
@total;
@preallocated;
@checked good(x: int) -> int = x + 1;
bad_inf(n: int) -> int = bad_inf(n + 1);
bad_alloc(x: int) = [x];
"#;
    let (_, _, _, ut) = check(unit_ann_src);
    let ucodes = diag_codes(&ut);
    assert!(ucodes.contains(&E_TOTAL_UNPROVED_TERMINATION));
    assert!(ucodes.contains(&E_PREALLOCATED_UNBOUNDED));

    // 5. Intra-SCC unproved propagation: mutual partner with unbounded loop taints peer.
    let scc_taint_src = r#"
@total peer_ok(n: int[0..]) -> int = if n == 0 { 0 } else { peer_bad(n - 1) };
@total peer_bad(n: int[0..]) -> int = { _ = for i in 0.. { i }; if n == 0 { 0 } else { peer_ok(n - 1) } };
"#;
    let (ti, _tp, tr, tt) = check(scc_taint_src);
    let v_pok = verdict_of(&tt, &tr, &ti, "peer_ok")?;
    assert!(matches!(
        &v_pok.ending,
        EndingVerdict::Unproved(w)
            if matches!(w.reason, CycleWitnessReason::UnprovedCallee { .. })
    ));
    Ok(())
}

#[test]
fn edge_cases_annots_bkn07_loops_numeric_and_measures() -> TestRes {
    // 1. Overflow `@fuel` > u64::MAX + non-affine const expr.
    let (_, _, _, ovf) =
        check("@total\n@fuel(999999999999999999999999999)\nf(n: int) -> int = f(n);");
    assert!(diag_codes(&ovf).contains(&E_INVALID_FUEL));

    // 2. BKN07: 3-way mutual SCC with multi-candidate param pruning, failing-seed mutual SCC,
    //    and symmetric swap with `b - 1` on first slot.
    let bkn_src = r#"
@total tri_a(m: int[0..], n: int[0..]) -> int = if m == 0 { n } else if n == 0 { tri_a(m - 1, m) } else { tri_b(m - 1, n) };
@total tri_b(x: int[0..], y: int[0..]) -> int = if x == 0 { y } else { tri_c(x, x) };
@total tri_c(p: int[0..], q: int[0..]) -> int = if p == 0 { q } else { tri_a(p, q) };
@total swap2(a: int, b: int) -> int = if a <= 0 || b <= 0 { 0 } else if a == b { swap2(a - 1, b - 1) } else { swap2(b - 1, a) };
@total swap_tie(a: int, b: int) -> int = if a <= 0 || b <= 0 { 0 } else if a == b { swap_tie(a, b - 1) } else { swap_tie(b, a - 1) };
"#;
    let (bi, _, br, bt) = check_ok(bkn_src);
    for name in ["tri_a", "tri_b", "tri_c", "swap2"] {
        let v = verdict_of(&bt, &br, &bi, name)?;
        assert!(matches!(v.ending, EndingVerdict::AlwaysEnds(_)));
    }
    let bkn_fail = r#"
@total seed_a(m: int[0..], n: int[0..]) -> int = if m == 0 { 0 } else { seed_b(m - 1, n + 1) };
@total seed_b(x: int[0..], y: int[0..]) -> int = seed_a(x + 1, y);
"#;
    let (_, _, _, bf) = check(bkn_fail);
    assert!(diag_codes(&bf).contains(&E_TOTAL_UNPROVED_TERMINATION));

    // 3. Loops: array literal `for`, flipped comparisons, invariant compound bounds, and untyped iter fallback.
    let loop_src = r#"
struct Lim { hi: int }
@total arr_lit_for() = for x in [1, 2, 3] { x };
@total flip_down(n: int[0..], p: Lim, xs: [int]) { loop { initial k = n; while 0 < k; k' = k - 1; } }
@total flip_up(n: int[0..], p: Lim, xs: [int]) { loop t { initial s = 0; while p.hi + 1 > t; s' = s + xs[0] else _ -> 0; } }
@total flip_half(n: int[0..]) { loop { initial k = n; while 0 < k; k' = k div 2; } }
@total half_until(n: int[0..]) { loop { initial k = n; k' = k div 2; until k' < 1; } }
@total down_until_neg(n: int) { loop { initial k = n; k' = k - 1; until k' <= -1; } }
"#;
    let (li, _, lr, lt) = check_ok(loop_src);
    assert_each(
        &lt,
        &lr,
        &li,
        "arr_lit_for flip_down flip_up flip_half half_until down_until_neg",
        |v| {
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop { .. })
            )
        },
    )?;
    let (_, _, _, mf) = check("@total mapped_for(xs: [int]) = for x in xs.map(v -> v + 1) { x };");
    assert!(mf.termination_table().len() == 1);

    // 4. Numeric & affine edges: flipped const cmps, `!(n != 0)`, `NeConst` upper tightening,
    //    `SumUpper`/`SumLower`, unary neg, `n - n`, `div` with `src != param`, `dst_lo > 0`, weak div,
    //    const local, and explicit measures with offsets / `diff_upper` (`mid < hi`).
    let num_src = r#"
@total flip_cmps(n: int) -> int = if 0 < n && 100 >= n && 100 > n && 0 <= n && !(n != n) { 1 + flip_cmps(n - 1) } else { 0 };
@total ne_upper(n: int) -> int = if n <= 10 && n != 10 && n > 0 { 1 + ne_upper(n - 1) } else { 0 };
@total sum_guards(m: int[0..], n: int[0..]) -> int = if m + n < 50 && m + n >= 1 && m > 0 { 1 + sum_guards(m - 1, n) } else { 0 };
@total div_sub(n: int[0..], m: int[0..]) -> int = if m <= n && m >= 1 { 1 + div_sub(m div 2, m - 1) } else { 0 };
@total const_local(n: int[0..]) -> int = if n == 0 { 0 } else { local z = 0; local c = n - n; local m = n - 1; z + c + 1 + const_local(m) };
@total @measure(hi - lo + 1) m_diff_off(lo: int, hi: int, mid: int) -> int =
    if lo >= hi { 0 } else if mid < hi && mid >= lo { 1 + m_diff_off(lo, mid, mid) } else { 1 + m_diff_off(lo + 1, hi, mid) };
@total @measure(m + n + 1) m_sum_off(m: int[0..], n: int[0..]) -> int = if m == 0 { 0 } else { 1 + m_sum_off(m - 1, n) };
@total @measure(-(lo - hi)) m_neg_diff(lo: int, hi: int) -> int = if lo >= hi { 0 } else { 1 + m_neg_diff(lo + 1, hi) };
"#;
    let (ni, _, nr, nt) = check_ok(num_src);
    assert_each(
        &nt,
        &nr,
        &ni,
        "flip_cmps ne_upper sum_guards div_sub const_local m_diff_off m_sum_off m_neg_diff",
        |v| matches!(v.ending, EndingVerdict::AlwaysEnds(_)),
    )?;

    // 5. Negative numeric/measure edge controls (`n div 1`, `(n+1) div 2`, `dst_lo > 0`, weak div,
    //    `diff_upper` weak/none, non-affine negation/add/sub, unknown measure var, non-param guards).
    let num_neg = r#"
@total bad_div1(n: int[0..]) -> int = if n == 0 { 0 } else { bad_div1(n div 1) };
@total bad_div_expr(n: int[0..]) -> int = if n == 0 { 0 } else { bad_div_expr((n + 1) div 2) };
@total bad_div_pos_floor(n: int[1..]) -> int = if n <= 2 { 0 } else { bad_div_pos_floor(n div 2) };
@total bad_div_weak(n: int[0..], f: bool) -> int = if f { local h = n div 2; bad_div_weak(h, false) } else { 0 };
@total @measure(0) bad_m_const(n: int[0..]) -> int = if n == 0 { 0 } else { bad_m_const(n - 1) };
@total @measure(n div 2) bad_m_div_expr(n: int[0..]) -> int = if n <= 1 { 0 } else { bad_m_div_expr(n - 1) };
@total @measure(n) bad_m_div_zero(n: int[0..], f: bool) -> int = if f { bad_m_div_zero(n div 2, false) } else { 0 };
@total @measure(n) bad_m_non_aff(n: int[0..]) -> int = if n == 0 { 0 } else { bad_m_non_aff(n * 2) };
@total @measure(hi - lo) bad_m_diff_unrel(lo: int, hi: int, z: int) -> int =
    if lo >= hi { 0 } else if z <= hi && 0 == z { bad_m_diff_unrel(lo, z, z) } else { bad_m_diff_unrel(lo, hi + 1, z) };
@total @measure(hi - lo) bad_m_diff_bad(lo: int, hi: int, z: int) -> int = if lo >= hi { 0 } else { bad_m_diff_bad(lo, z, z) };
@total @measure(m + n) bad_m_sum_bad(m: int[0..], n: int[0..], z: int[0..]) -> int =
    if m == 0 { 0 } else if -(m + n) < 0 && (m + n) + (m + n) > 0 && (m + n) - (m + n) == 0 && -(100 - m) < 0 { bad_m_sum_bad(z, n, z) } else { 0 };
@total @measure(100 - i) bad_m_neg_bad(i: int[0..=100], z: int[0..=100]) -> int =
    if i >= 100 { 0 } else { bad_m_neg_bad(z, z) };
@total @measure(hi - lo) bad_m_non_aff_diff(lo: int, hi: int) -> int =
    if lo >= hi { 0 } else { bad_m_non_aff_diff(lo * 2, hi) };
@total @measure(m + n) bad_m_non_aff_sum(m: int[0..], n: int[0..]) -> int =
    if m == 0 { 0 } else { bad_m_non_aff_sum(m * 2, n) };
@total guard_untracked(n: int[0..]) -> int = if n == 0 { 0 } else {
    local k = n * 2;
    if k > 0 && k < 100 && k != 5 && k > n && k + n < 200 && k + n > 0 { 1 + guard_untracked(n - 1) } else { 0 }
};
@total @measure(n + 1) bad_m_add_div(n: int[0..], m: int[0..]) -> int =
    if m + n == 0 && m != n && 0 != n { bad_m_add_div(n div 2, 0) } else { bad_m_add_div(0, m) };
"#;
    let (_, _, _, nn) = check(num_neg);
    assert!(diag_codes(&nn).contains(&E_TOTAL_UNPROVED_TERMINATION));
    assert!(diag_codes(&nn).contains(&E_INVALID_MEASURE));
    Ok(())
}

#[test]
fn round2_soundness_local_fn_indirect_measure_fix_and_methods() -> TestRes {
    // 1a. Local functions: cyclic local fn, mutual local fns, local calling enclosing fn,
    //     and `@preallocated` local heap allocation rejected; acyclic pure local fn passes.
    let local_bad = r#"
@total sneaky(n: int) -> int { local inf(k: int) -> int = inf(k + 1); inf(n) }
@total sneaky_mut(n: int) -> int { local a(k: int) -> int = b(k); local b(k: int) -> int = a(k); a(n) }
@total sneaky_self(n: int) -> int { local f(k: int) -> int = sneaky_self(k + 1); f(n) }
@total sneaky_local_ov(n: int) -> int { local f(x: int) -> int = f(x + 1); local f(x: bool) -> int = 0; f(n) }
@total sneaky_local_ov_mut(n: int) -> int { local f(x: int) -> int = f(x == 0); local f(x: bool) -> int = if x { 0 } else { f(1) }; f(n) }
@total @preallocated sneaky_alloc(x: int) { local mk(a: int) = [a]; mk(x) }
"#;
    let (lbi, _, lbr, lbt) = check(local_bad);
    assert_eq!(count_code(&lbt, E_TOTAL_UNPROVED_TERMINATION), 5);
    assert!(diag_codes(&lbt).contains(&E_PREALLOCATED_UNBOUNDED));
    assert_each(
        &lbt,
        &lbr,
        &lbi,
        "sneaky sneaky_mut sneaky_self sneaky_local_ov sneaky_local_ov_mut",
        |v| matches!(v.ending, EndingVerdict::Unproved(_)),
    )?;

    let local_ok = r#"
@total @preallocated good_local(x: int) -> int { local h2(a: int) -> int = a + 1; local h1(a: int) -> int = h2(a); h1(x) }
@total @preallocated good_local_ov(n: int) -> int { local h(x: bool) -> int = if x { 1 } else { 0 }; local h(x: int) -> int = h(x > 0); h(n) }
@total inc_cb(x: int) -> int = x + 1;
@total ov_cb(x: int) -> int = x + 1;
@total ov_cb(x: bool) -> bool = x;
@total good_map_cb(xs: [int]) = xs.map(inc_cb);
@total good_map_ov(xs: [int]) = xs.map(ov_cb);
"#;
    let (loi, _, lor, lot) = check_ok(local_ok);
    for name in ["good_local", "good_local_ov"] {
        let v = verdict_of(&lot, &lor, &loi, name)?;
        assert_eq!(
            v.ending,
            EndingVerdict::AlwaysEnds(TerminationProofKind::Acyclic)
        );
        assert!(matches!(v.memory, MemoryVerdict::StaticBytes(_)));
    }
    for name in ["good_map_cb", "good_map_ov"] {
        assert!(matches!(
            verdict_of(&lot, &lor, &loi, name)?.ending,
            EndingVerdict::AlwaysEnds(TerminationProofKind::FiniteCombinator {
                combinator_count: 1
            })
        ));
    }

    // 1b. Unproved combinator callback & indirect higher-order calls rejected.
    let ho_bad = r#"
diverge_cb(x: int) -> int = diverge_cb(x + 1);
@total bad_map_cb(xs: [int]) = xs.map(diverge_cb);
@total bad_map_param(xs: [int], f: int -> int) = xs.map(f);
@total bad_map_expr(xs: [int], g: int -> (int -> int)) = xs.map(g(0));
@total apply_fn(f: int -> int, x: int) -> int = f(x);
@total apply_compound(g: int -> (int -> int), x: int) -> int = g(x)(x);
@preallocated apply_pre(f: int -> int, x: int) -> int = f(x);
@total self_cb(n: int) -> int = { _ = [n].map(self_cb); 0 };
@total bad_shadow_lam(xs: [int], f: int -> int) = { local fe = (x: int) -> x + 1; _ = { local fe = f; xs.map(fe) }; xs.map(fe) };
@total local_cb_rec(n: int) -> int { local lf(k: int) -> int = { _ = [k].map(lf); 0 }; lf(n) }
"#;
    let (hi, _, hr, ht) = check(ho_bad);
    assert!(diag_codes(&ht).contains(&E_PREALLOCATED_UNBOUNDED));
    let div_def = find_def(&hr, &hi, "diverge_cb")?;
    assert!(matches!(
        &verdict_of(&ht, &hr, &hi, "bad_map_cb")?.ending,
        EndingVerdict::Unproved(w)
            if matches!(w.reason, CycleWitnessReason::UnprovedCallee { callee } if callee == div_def)
    ));
    assert!(matches!(
        &verdict_of(&ht, &hr, &hi, "local_cb_rec")?.ending,
        EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::UnprovedCallee { .. })
    ));
    for name in [
        "bad_map_param",
        "bad_map_expr",
        "apply_fn",
        "apply_compound",
        "self_cb",
        "bad_shadow_lam",
    ] {
        assert!(matches!(
            &verdict_of(&ht, &hr, &hi, name)?.ending,
            EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::IndirectCall { .. })
        ));
    }

    // 2. Mutual recursion distinct `@measure`: infinite flip-flop & half-measured SCC rejected;
    //    aligned mutual `@measure` accepted.
    let m_bad = r#"
@total @measure(n) f_flip(n: int[0..=100]) -> int = if n == 0 { 0 } else { g_flip(n - 1) };
@total @measure(100 - n) g_flip(n: int[0..=100]) -> int = if n == 100 { 0 } else { f_flip(n + 1) };
@total @measure(n) m_half_a(n: int[0..]) -> int = if n == 0 { 0 } else { m_half_b(n - 1) };
@total m_half_b(n: int[0..]) -> int = if n == 0 { 0 } else { m_half_a(n - 1) };
"#;
    let (mbi, _, mbr, mbt) = check(m_bad);
    assert!(diag_codes(&mbt).contains(&E_INVALID_MEASURE));
    for name in ["f_flip", "g_flip", "m_half_a", "m_half_b"] {
        assert!(matches!(
            verdict_of(&mbt, &mbr, &mbi, name)?.ending,
            EndingVerdict::Unproved(_)
        ));
    }
    let m_ok = r#"
@total @measure(n) m_even(n: int[0..]) -> bool = if n == 0 { true } else { m_odd(n - 1) };
@total @measure(k) m_odd(k: int[0..]) -> bool = if k == 0 { false } else { m_even(k - 1) };
"#;
    let (moi, _, mor, mot) = check_ok(m_ok);
    for name in ["m_even", "m_odd"] {
        assert!(matches!(
            verdict_of(&mot, &mor, &moi, name)?.ending,
            EndingVerdict::AlwaysEnds(TerminationProofKind::ExplicitMeasure { .. })
        ));
    }

    // 3a/3b. Loop step-local shadowing & unbounded-height `Fix` rejected; finite `Fix` passes.
    let fix_bad = r#"
@total bad_loop_shadow() { loop { initial k = 10; k = 10; while k > 0; k' = k - 1; } }
@total bad_clock_shadow(n: int[0..]) { loop t { initial a = 0; t = 0; while t < n; a' = a + 1; } }
@total bad_inf_fix() { loop { initial s = Set(); s' = s.union({ s.len() }); until s' == s; } }
"#;
    let (fbi, _, fbr, fbt) = check(fix_bad);
    for name in ["bad_loop_shadow", "bad_clock_shadow", "bad_inf_fix"] {
        assert!(matches!(
            &verdict_of(&fbt, &fbr, &fbi, name)?.ending,
            EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::UnboundedLoop { .. })
        ));
    }
    let fix_ok = r#"
@total fix_bool(flag: bool) { loop { initial b = false; b' = b || flag; until b' == b; } }
@total fix_max(hi: int) { loop { initial m = 0; m' = max(m, hi); until m' == m; } }
@total fix_fin_set() { loop { initial s: Set(bool) = Set(); s' = s.union({ true }); until s' == s; } }
"#;
    let (foi, _, for_, fot) = check_ok(fix_ok);
    for name in ["fix_bool", "fix_max", "fix_fin_set"] {
        assert!(matches!(
            verdict_of(&fot, &for_, &foi, name)?.ending,
            EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop { fix_count: 1, .. })
        ));
    }

    // 5. User-defined methods named `map`/`fold` + fold-eligible `Mu` `.fold`/`.map` accepted;
    //    non-finite range `.map` rejected as `NonFiniteCombinator`.
    let user_meth_src = r#"
struct Wrapper { v: int }
@total Wrapper.map() -> int = this.v + 1;
@total Wrapper.fold(init: int) -> int = this.v + init;
@total use_user_methods(w: Wrapper) -> int = w.map() + w.fold(1);
"#;
    let (ui, _, ur, ut) = check_ok(user_meth_src);
    assert_eq!(
        verdict_of(&ut, &ur, &ui, "use_user_methods")?.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::Acyclic)
    );

    let rec_plan_src = r#"
type Expr = #lit(int) | #block(Stmt);
type Stmt = #eval(Expr) | #seq(Stmt, Stmt);
struct Pair(A, B) { first: A, second: B }
@total fold_stmt(s: Stmt) -> bool {
    local fe = (x: #lit(int) | #block(bool)) -> match x { #lit(n) -> n, #block(f) -> if f { 1 } else { 0 } };
    local fs = (st: #eval(int) | #seq(bool, bool)) -> match st { #eval(n) -> n > 0, #seq(a, b) -> a && b };
    s.fold(Expr: fe, Stmt: fs)
}
@total map_pair(p: Pair(int, bool)) = p.map(A: (x: int) -> x + 1);
"#;
    let (rpi, _, rpr, rpt) = check_ok(rec_plan_src);
    for name in ["fold_stmt", "map_pair"] {
        assert!(matches!(
            verdict_of(&rpt, &rpr, &rpi, name)?.ending,
            EndingVerdict::AlwaysEnds(TerminationProofKind::FiniteCombinator {
                combinator_count: 1
            })
        ));
    }

    let mu_fold_src = r#"
type Tree = #leaf(int) | #node(Tree, Tree);
struct Chain { val: int, next: Chain | #none }
struct Pair(A, B) { first: A, second: B }
diverge_p(x: int) -> int = diverge_p(x + 1);
@total tree_fold(t: Tree) = t.fold(0, x -> x);
@total tree_map(t: Tree) = t.map(x -> x);
@total chain_map(c: Chain | #none) = c.map(x -> x);
@total bad_pair_cb(p: Pair(int, bool)) = p.map(A: diverge_p);
@total bad_inf_range_map() = (0..).map(x -> x + 1);
"#;
    let (mui, _, mur, mut_) = check(mu_fold_src);
    for name in ["tree_fold", "tree_map", "chain_map"] {
        assert!(matches!(
            verdict_of(&mut_, &mur, &mui, name)?.ending,
            EndingVerdict::AlwaysEnds(TerminationProofKind::FiniteCombinator {
                combinator_count: 1
            })
        ));
    }
    assert!(matches!(
        &verdict_of(&mut_, &mur, &mui, "bad_pair_cb")?.ending,
        EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::UnprovedCallee { .. })
    ));
    assert!(matches!(
        &verdict_of(&mut_, &mur, &mui, "bad_inf_range_map")?.ending,
        EndingVerdict::Unproved(w) if matches!(w.reason, CycleWitnessReason::NonFiniteCombinator)
    ));

    // Round-4 soundness regressions: (1a-1d) shadowed binders in for/else/loop/initial/annotated-bind/indexed-def,
    // (2a-2b) @preallocated heap-allocating combinators/for & mutual-SCC external non-static callees, (3) Fix Definedness map.
    let r4_bad = r#"
@total sneaky_for_num(n: int, xs: [int]) -> int = if n <= 0 { 0 } else { _ = for n in xs { sneaky_for_num(n - 1, xs) }; 0 };
@total sneaky_else_num(n: int) -> int = if n <= 0 { 0 } else { #err(100) else #err(n) -> sneaky_else_num(n - 1) };
@total sneaky_loop_init(n: int) -> int = if n <= 0 { 0 } else { _ = loop t { initial n = 100; while t < 1; _ = sneaky_loop_init(n - 1); n' = n; }; 0 };
@total sneaky_loop_step(n: int) -> int = if n <= 0 { 0 } else { _ = loop n { initial a = 0; while n < 1; _ = sneaky_loop_step(n - 1); a' = a; }; 0 };
@total sneaky_annot_bind(n: int) -> int = if n <= 0 { 0 } else { @checked n = 100; sneaky_annot_bind(n - 1) };
@total sneaky_idx_def(n: int) -> int = if n <= 0 { 0 } else { a[n in 0..<2] = sneaky_idx_def(n - 1); 0 };
"#;
    let (r4i, _, r4r, r4t) = check(r4_bad);
    assert_eq!(count_code(&r4t, E_TOTAL_UNPROVED_TERMINATION), 6);
    assert_each(
        &r4t,
        &r4r,
        &r4i,
        "sneaky_for_num sneaky_else_num sneaky_loop_init sneaky_loop_step sneaky_annot_bind sneaky_idx_def",
        |v| matches!(v.ending, EndingVerdict::Unproved(_)),
    )?;

    let r4_pre_bad = r#"
mk_arr(x: int) = [x];
@total @preallocated sneaky_pre_map(n: int[0..], xs: [int]) -> int = if n == 0 { 0 } else { _ = xs.map(x -> x + 1); sneaky_pre_map(n - 1, xs) };
@total @preallocated sneaky_pre_for(n: int[0..]) -> int = if n == 0 { 0 } else { _ = for i in 0..<n { i }; sneaky_pre_for(n - 1) };
@total @preallocated mut_pre_a(n: int[0..]) -> int = if n == 0 { 0 } else { mut_pre_b(n - 1) };
@total mut_pre_b(n: int[0..]) -> int = if n == 0 { 0 } else { _ = mk_arr(n); mut_pre_a(n - 1) };
"#;
    let (_, _, _, r4pt) = check(r4_pre_bad);
    assert_eq!(count_code(&r4pt, E_PREALLOCATED_UNBOUNDED), 3);

    let r4_ok = r#"
@total @preallocated mut_ok_a(n: int[0..]) -> int = if n == 0 { 0 } else { mut_ok_b(n - 1) };
@total @preallocated mut_ok_b(n: int[0..]) -> int = if n == 0 { 1 } else { mut_ok_a(n - 1) };
@total fix_def_map(k: bool) { loop { initial m: Map(bool, int) = Map(); m' = if !(k in m) { m.set(k, 1) } else { m }; until m' == m; } }
"#;
    let (r4oi, _, r4or, r4ot) = check_ok(r4_ok);
    assert!(matches!(
        verdict_of(&r4ot, &r4or, &r4oi, "mut_ok_a")?.memory,
        MemoryVerdict::StaticBytes(_)
    ));
    assert!(matches!(
        verdict_of(&r4ot, &r4or, &r4oi, "fix_def_map")?.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop { fix_count: 1, .. })
    ));
    Ok(())
}
