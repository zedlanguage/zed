//! Targeted edge-case coverage tests for the termination, cost, `where`-refinement,
//! type-lowering, and `@cryptosafe` fixes.

#![forbid(unsafe_code)]

use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

fn check_msgs(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.headline.clone())
        .collect()
}

fn check_cost_refusal_count(src: &str) -> usize {
    let mut interner = Interner::new();
    let (parsed, resolved, _typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let plan = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    );
    plan.refusals.len()
}

#[test]
fn container_where_refinement_implication_failure_and_intersection_merge() {
    let src = r#"
type NoNl = (s: Utf8String where !s.contains("\n"));
type NoTab = (s: Utf8String where !s.contains("\t"));
type HasNl = (s: Utf8String where s.contains("\n"));

type CleanArr = [NoNl] & [NoTab];
type EmptyArr = [NoNl] & [HasNl];
type CleanTup = (NoNl, Utf8String) & (NoTab, NoNl);
type EmptyTup = (NoNl, Utf8String) & (HasNl, Utf8String);

need_clean_arr(xs: [NoNl]) -> int { 0 }
need_clean_tup(p: (NoNl, Utf8String)) -> int { 0 }

pass_unrefined_arr(xs: [Utf8String]) -> int {
    need_clean_arr(xs)
}

pass_same_arr(xs: [NoNl]) -> int {
    need_clean_arr(xs)
}

pass_unrefined_tup(p: (Utf8String, Utf8String)) -> int {
    need_clean_tup(p)
}

pass_same_tup(p: (NoNl, Utf8String)) -> int {
    need_clean_tup(p)
}

use_intersections(a: CleanArr, b: EmptyArr, c: CleanTup, d: EmptyTup) -> int {
    0
}
"#;
    let msgs = check_msgs(src);
    assert!(
        msgs.iter()
            .any(|m| m.contains("element `where` refinement constraint")),
        "expected element where error, got: {msgs:?}"
    );
    assert!(
        msgs.iter()
            .any(|m| m.contains("tuple element `where` refinement constraint")),
        "expected tuple element where error, got: {msgs:?}"
    );
}

#[test]
fn ty_lower_forward_cyclic_aliases_cyclic_struct_and_ffi_ptr() {
    let src = r#"
local_cyc() -> int {
    type LocalCyc = LocalCyc;
    0
}

type CycA = CycB;
type CycB = CycA;
use_cyc(x: CycA) -> int { 0 }

struct CycStruct { next: CycStruct }
use_cyc_struct(s: CycStruct) -> int { 0 }

use_ptr(p: Ptr(u8)) -> int { 0 }
"#;
    let msgs = check_msgs(src);
    assert!(
        msgs.iter()
            .any(|m| m.contains("cyclic") || m.contains("cycle")),
        "expected cyclic type diagnostic, got: {msgs:?}"
    );
}

#[test]
fn cryptosafe_par_bool_dead_branch_ret_secret_and_binders() {
    let src = r#"
sec_sig : int with taint(#secret);

@cryptosafe
ret_secret(x: int with taint(#secret)) -> int with taint(#secret) {
    x
}

@cryptosafe
par_bool_and_dead_branch(s: u32 with taint(#secret), p: bool) -> bool {
    local dead_const = (false && (s == 0));
    local live_sec = ((s == 1) && p);
    local dead_sec = if (s < 0) { 1 } else { 2 };
    dead_const || live_sec || (dead_sec == 1)
}

@cryptosafe
loop_initial_and_match_secret(s: int with taint(#secret), n: int) -> int {
    local m = match s {
        v -> v + 1,
    };
    local ys = for v in [s] { v + 1 };
    local r = loop i {
        initial acc = s;
        while i < n;
        acc' = acc + i;
    };
    r.acc + m + ys::len
}
"#;
    let msgs = check_msgs(src);
    assert!(
        !msgs.is_empty(),
        "expected cryptosafe diagnostics on secret-dependent branches"
    );
}

#[test]
fn descent_loop_decreases_local_fn_edges_and_preallocated_alloc() {
    let src = r#"
@total
loop_with_decreases(n: int[0..]) -> int {
    local r = @decreases(k) loop i {
        initial k = n;
        while k > 0;
        k' = k - 1;
    };
    r.k
}

@total
loop_with_facet_decreases(n: int[0..]) -> int {
    local r = (loop i {
        initial k = n;
        while k > 0;
        k' = k - 1;
    } with decreases(k));
    r.k
}

@total
local_fn_chain(n: int[0..]) -> int {
    h2(x: int[0..]) -> int { x }
    h1(x: int[0..]) -> int { h2(x) }
    h1(n)
}

@preallocated
alloc_in_preallocated(n: int) -> [int] {
    [n, n + 1]
}
"#;
    let msgs = check_msgs(src);
    assert!(
        msgs.iter()
            .any(|m| m.to_lowercase().contains("prealloc") || m.to_lowercase().contains("alloc")),
        "expected preallocated diagnostic, got: {msgs:?}"
    );
}

#[test]
fn cost_derive_rec_multi_param_non_increasing_const_shift_and_growing() {
    let src = r#"
@cost(O(m))
work_m(m: int) -> int = loop {
    initial i = m;
    while i > 0;
    i' = i - 1;
};

@cost(O(2^m), reason: "exp")
exp_m(m: int) -> int =
    if m <= 0 { 1 } else { exp_m(m - 1) + exp_m(m - 1) };

id_m(m: int) -> int = m;

@cost(O(n * 2^m), reason: "exp step")
rec_exp_step(n: int, m: int) -> int =
    if n <= 0 { 0 } else { exp_m(m) + rec_exp_step(n - 1, m) };

@cost(O(n * m + n))
rec_const_shift(n: int, m: int) -> int =
    if n <= 0 { 0 } else { work_m(m) + rec_const_shift(n - 1, 5) };

@cost(O(n * m))
rec_zero_arg(n: int, m: int) -> int =
    if n <= 0 { 0 } else { work_m(m) + rec_zero_arg(n - 1, 0) };

@cost(O(n * m))
rec_sub_arg(n: int, m: int) -> int =
    if n <= 0 { 0 } else { work_m(m) + rec_sub_arg(n - 1, m - 1) };

@cost(O(n * m))
rec_div_arg(n: int, m: int) -> int =
    if n <= 0 { 0 } else { work_m(m) + rec_div_arg(n - 1, m / 2) };

@cost(O(n * m))
rec_shr_arg(n: int, m: int) -> int =
    if n <= 0 { 0 } else { work_m(m) + rec_shr_arg(n - 1, shr(m, 1)) };

@cost(O(n * m))
rec_call_arg(n: int, m: int) -> int =
    if n <= 0 { 0 } else { work_m(m) + rec_call_arg(n - 1, id_m(m)) };

@cost(O(n * m))
rec_growing_second(n: int, m: int) -> int =
    if n <= 0 { 0 } else { work_m(m) + rec_growing_second(n - 1, m + 1) };

@cost(O(n * m))
rec_neg_const_second(n: int, m: int) -> int =
    if n <= 0 { 0 } else { work_m(m) + rec_neg_const_second(n - 1, -1) };

@cost(O(n * xs::len))
rec_coll_mutated(n: int, xs: [int]) -> int =
    if n <= 0 { 0 } else { work_m(xs::len) + rec_coll_mutated(n - 1, [1]) };

@cost(O(n))
rec_unbounded_step(n: int) -> int =
    if n <= 0 {
        0
    } else {
        local u = loop { initial k = n; while k > 0; k' = k + 1; };
        u.k + rec_unbounded_step(n - 1)
    };

@cost(O(n))
rec_three_way_halve(n: int) -> int =
    if n <= 1 {
        1
    } else {
        rec_three_way_halve(n / 2)
            + rec_three_way_halve(n / 2)
            + rec_three_way_halve(n / 2)
    };
"#;
    let refusals = check_cost_refusal_count(src);
    assert!(
        refusals > 0,
        "expected cost refusals for growing/three-way recurrences"
    );
}
