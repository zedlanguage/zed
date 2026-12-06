//! Dedicated soundness regression tests for `zed-check::cost_check` covering
//! `[P0-2]`, `[P0-3]`, `[P0-4A/B/C]`, `[P0-5A/B/C]`, and `[P1-1]`.

#![forbid(unsafe_code)]

use zed_check::cost_check::{
    CostCheckConfig, CostCheckReport, CostExpr, E_COST_CLAIM_EXCEEDED, E_COST_INVALID_ANNOT,
    E_COST_MEMORY_CONTRACT, E_COST_REQUIRED_MISSING, E_COST_UNBOUNDED_CLAIM, SizeVar,
    check_unit_cost_plan, to_zir_cost_hint,
};
use zed_check::standard_prelude_with_collections;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_zir::CostHint;

fn run(src: &str) -> CostCheckReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    )
}

#[test]
fn p0_2_cost_required_cannot_be_bypassed_by_depth_or_reason_only() {
    let bypass = run(r#"
@cost(#required);
@cost(reason: "bypass") a(n: int) -> int = b(n);
@cost(depth: O(1), reason: "bypass") b(n: int) -> int = a(n);
"#);
    assert!(!bypass.is_ok());
    let missing: Vec<&str> = bypass
        .refusals
        .iter()
        .filter_map(|r| match r {
            zed_check::cost_check::CostRefusal::RequiredMissing { fn_name, .. } => {
                Some(fn_name.as_str())
            }
            _ => None,
        })
        .collect();
    assert!(
        missing.contains(&"a"),
        "missing work claim on `a`: {missing:?}"
    );
    assert!(
        missing.contains(&"b"),
        "missing work claim on `b`: {missing:?}"
    );
    assert!(
        bypass
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_CLAIM_EXCEEDED)
    );

    // Terminating functions with only depth: or reason: still fail RequiredMissing.
    let term = run(r#"
@cost(#required);
@cost(depth: O(1)) f(n: int) -> int = n + 1;
@cost(reason: "ok") g(n: int) -> int = n + 2;
"#);
    assert!(!term.is_ok());
    assert_eq!(
        term.refusals
            .iter()
            .filter(|r| r.code() == E_COST_REQUIRED_MISSING)
            .count(),
        2
    );

    // Overflowing claim expression promotes to Unbounded and is rejected.
    let overflow = run(r#"
@cost(O(n^999))
bad_exp(n: int) -> int = n;
"#);
    assert!(!overflow.is_ok());
    assert!(
        overflow
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_UNBOUNDED_CLAIM)
    );
}

#[test]
fn p0_3_loop_trip_count_countdown_halving_unrelated_var_and_infinite_loops() {
    // A1: Countdown loop is O(n) and allocates O(n), NEVER O(1) / @noalloc!
    let countdown_bad = run(r#"
@cost(O(1))
@noalloc
cd(n: int) -> int = loop {
    initial i = n;
    while i > 0;
    _ = [i];
    i' = i - 1;
};
"#);
    assert!(!countdown_bad.is_ok());
    assert!(
        countdown_bad
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_CLAIM_EXCEEDED)
    );
    assert!(
        countdown_bad
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_MEMORY_CONTRACT)
    );

    let countdown_ok = run(r#"
@cost(O(n))
cd(n: int) -> int = loop {
    initial i = n;
    while i > 0;
    _ = [i];
    i' = i - 1;
};
"#);
    assert!(countdown_ok.is_ok(), "{:?}", countdown_ok.refusals);

    // A2: Halving countdown loop is O(log n) and allocates, NEVER O(1) / @noalloc!
    let halve_bad = run(r#"
@cost(O(1))
@noalloc
hlv(n: int) -> int = loop {
    initial i = n;
    while i > 0;
    _ = [i];
    i' = i / 2;
};
"#);
    assert!(!halve_bad.is_ok());
    assert!(
        halve_bad
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_CLAIM_EXCEEDED)
    );
    assert!(
        halve_bad
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_MEMORY_CONTRACT)
    );

    let halve_ok = run(r#"
@cost(O(log(n)))
hlv(n: int) -> int = loop {
    initial i = n;
    while i > 0;
    i' = i / 2;
};
"#);
    assert!(halve_ok.is_ok(), "{:?}", halve_ok.refusals);

    // B: Unrelated primed variable `acc' = acc * 2` cannot downgrade O(n) loop to O(log n)!
    let acc_bad = run(r#"
@cost(O(log(n)))
acc_loop(n: int) -> int = loop {
    initial i = 0;
    initial acc = 1;
    while i < n;
    i' = i + 1;
    acc' = acc * 2;
};
"#);
    assert!(!acc_bad.is_ok());
    assert!(
        acc_bad
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_CLAIM_EXCEEDED)
    );

    let acc_ok = run(r#"
@cost(O(n))
acc_loop(n: int) -> int = loop {
    initial i = 0;
    initial acc = 1;
    while i < n;
    i' = i + 1;
    acc' = acc * 2;
};
"#);
    assert!(acc_ok.is_ok(), "{:?}", acc_ok.refusals);

    // C: Infinite or unproved loops must ALL derive Unbounded!
    let inf_cases = [
        "loop { while i < 10; j' = j + 1; }",
        "loop { initial i = 0; while i < n; i' = i - 1; }",
        "loop { initial i = 0; while i < n; i' = i + 0; }",
        "loop { initial i = 0; while i < n; i' = i * 2; }",
        "loop { initial i = n; while i >= 0; i' = i / 2; }",
        "loop { initial i = -5; while i < n; i' = i + 1; }",
        "loop { initial i = 0; initial lim = n; while i < lim; i' = i + 1; lim' = lim + 2; }",
        "loop { initial i = 0; while i < n; i' = i + 1; i' = i + 2; }",
    ];
    for (idx, body) in inf_cases.iter().enumerate() {
        let src = format!("@cost(O(n^2))\ninf_{idx}(n: int) -> int = {body};");
        let rep = run(&src);
        let f = rep.get_fn(&format!("inf_{idx}")).expect("fn present");
        assert!(
            f.facets.cost_with_multipliers.is_unbounded(),
            "infinite/unproved loop #{idx} must be Unbounded, got {:?}",
            f.facets.cost_with_multipliers
        );
        assert!(!rep.is_ok());
    }

    // Valid upward doubling (init = 1) and `until` guards pass.
    let valid_loops = run(r#"
@cost(O(log(n)))
up_dbl(n: int) -> int = loop {
    initial i = 1;
    while i < n;
    i' = i * 2;
};

@cost(O(log(n)))
up_shl(n: int) -> int = loop {
    initial i = 1;
    until i >= n;
    i' = shl(i, 1);
};

@cost(O(log(n)))
down_ge_one(n: int) -> int = loop {
    initial i = n;
    while i >= 1;
    i' = i / 2;
};
"#);
    assert!(valid_loops.is_ok(), "{:?}", valid_loops.refusals);
}

#[test]
fn p0_4_self_recursion_slot_matching_master_theorem_and_loops() {
    // A: Wrong parameter in slot (`bad(m - 1, m)`) is infinite -> Unbounded!
    let wrong_slot = run(r#"
@cost(O(m))
bad(n: int, m: int) -> int = if n <= 0 { 0 } else { bad(m - 1, m) };
"#);
    assert!(!wrong_slot.is_ok());
    assert!(
        wrong_slot
            .get_fn("bad")
            .expect("bad")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );

    // A: Labeled recursion decreasing its own slot `m` -> O(m), NOT O(n)!
    let lbl_ok = run(r#"
@cost(O(m))
good_lbl(n: int, m: int) -> int = if m <= 0 { 0 } else { good_lbl(m: m - 1, n: n) };
"#);
    assert!(lbl_ok.is_ok(), "{:?}", lbl_ok.refusals);

    let lbl_wrong_var = run(r#"
@cost(O(n))
good_lbl(n: int, m: int) -> int = if m <= 0 { 0 } else { good_lbl(m: m - 1, n: n) };
"#);
    assert!(!lbl_wrong_var.is_ok());

    // A: Mixed decreasing params across two calls -> Unbounded!
    let mixed = run(r#"
@cost(O(2^(n + m)))
bad_mix(n: int, m: int) -> int = if n <= 0 { 0 } else { bad_mix(n - 1, m) + bad_mix(n, m - 1) };
"#);
    assert!(
        mixed
            .get_fn("bad_mix")
            .expect("bad_mix")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );

    // B1: T(n) = 2*T(n/2) + log(n) is NOT O(log^2(n))!
    let log_step_bad = run(r#"
@cost(O(log(n)^2))
rec_log(n: int) -> int = if n <= 1 {
    0
} else {
    _ = loop { initial k = n; while k > 0; k' = k / 2; };
    rec_log(n / 2) + rec_log(n / 2)
};
"#);
    assert!(!log_step_bad.is_ok());

    // B2: T(n, m) = 2*T(n/2, m) + m is Theta(n * m), NOT O(m * log(n))!
    let m_step_bad = run(r#"
@cost(O(m * log(n)))
rec_m(n: int, m: int) -> int = if n <= 1 {
    0
} else {
    _ = for j in 0..<m { j };
    rec_m(n / 2, m) + rec_m(n / 2, m)
};
"#);
    assert!(!m_step_bad.is_ok());

    let m_step_ok = run(r#"
@cost(O(n * m))
rec_m(n: int, m: int) -> int = if n <= 1 {
    0
} else {
    _ = for j in 0..<m { j };
    rec_m(n / 2, m) + rec_m(n / 2, m)
};
"#);
    assert!(m_step_ok.is_ok(), "{:?}", m_step_ok.refusals);

    // C: Self-call inside loop or collection callback -> Unbounded!
    let in_loop = run(r#"
@cost(O(n))
exp_in_loop(n: int) -> int = if n <= 0 {
    0
} else {
    _ = for i in 0..<2 { exp_in_loop(n - 1) };
    0
};
"#);
    assert!(!in_loop.is_ok());
    assert!(
        in_loop
            .get_fn("exp_in_loop")
            .expect("exp_in_loop")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );

    let in_cb = run(r#"
@cost(O(n))
cb_rec(xs: [int], n: int) -> int = if n <= 0 {
    0
} else {
    _ = xs.map(x -> cb_rec(xs, n - 1));
    0
};
"#);
    assert!(!in_cb.is_ok());
    assert!(
        in_cb
            .get_fn("cb_rec")
            .expect("cb_rec")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
}

#[test]
fn p0_5a_indirect_calls_callbacks_methods_infix_and_match_guards() {
    // Indirect HOF param call, immediately-invoked lambda, unknown call, unknown method:
    let hof = run(r#"
@cost(O(n^2))
quad(n: int) -> int = {
    _ = for i in 0..<n { for j in 0..<n { i + j } };
    0
};

@cost(O(1))
@noalloc
run_cb(f: (int) -> int, n: int) -> int = f(n);

@cost(O(1))
@noalloc
iife(n: int) -> int = ((x: int) -> quad(n))(0);

@cost(O(1))
@noalloc
unk_call(n: int) -> int = mystery(n);

@cost(O(1))
@noalloc
unk_method(xs: [int]) -> int = xs.mysteryMethod(1);
"#);
    assert!(!hof.is_ok());
    for name in ["run_cb", "iife", "unk_call", "unk_method"] {
        let f = hof.get_fn(name).expect("fn present");
        assert!(
            f.facets.cost_with_multipliers.is_unbounded(),
            "`{name}` must fail closed to Unbounded"
        );
        assert!(
            f.facets.alloc_bytes_ub.is_unbounded(),
            "`{name}` alloc must fail closed to Unbounded"
        );
        assert_eq!(f.facets.stack_bytes_ub, u64::MAX);
        assert!(!f.facets.fused);
    }

    // Non-lambda collection callbacks: quad_fn and param cb fail closed; const_fn succeeds; alloc_fn fails @noalloc!
    let cbs = run(r#"
quad_fn(x: int) -> int = {
    _ = for i in 0..<x { for j in 0..<x { i + j } };
    0
};
const_fn(x: int) -> int = x + 1;
alloc_fn(x: int) -> [int] = [x];

@cost(O(xs::len))
map_quad(xs: [int]) -> int = xs.map(quad_fn).sum();

@cost(O(xs::len))
@noalloc
map_cb(xs: [int], cb: (int) -> int) -> int = xs.map(cb).sum();

@cost(O(xs::len))
@noalloc
map_const(xs: [int]) -> int = xs.map(const_fn).sum();

@cost(O(xs::len))
@noalloc
map_alloc(xs: [int]) -> int = xs.map(alloc_fn).count();
"#);
    assert!(
        cbs.get_fn("map_quad")
            .expect("map_quad")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
    assert!(
        cbs.get_fn("map_cb")
            .expect("map_cb")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
    assert!(
        !cbs.get_fn("map_const")
            .expect("map_const")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
    assert!(
        cbs.get_fn("map_const")
            .expect("map_const")
            .facets
            .alloc_bytes_ub
            .is_zero()
    );
    assert!(
        !cbs.get_fn("map_alloc")
            .expect("map_alloc")
            .facets
            .alloc_bytes_ub
            .is_zero()
    );

    // User Decl::Method, Expr::InfixCall, and Expr::Match guard all propagate O(n^2)!
    let user_calls_bad = run(r#"
struct Box { v: int }

Box.slow(n: int) -> int = {
    _ = for i in 0..<n { for j in 0..<n { i + j } };
    0
};

slow_inf(a: int, b: int) -> int = {
    _ = for i in 0..<b { for j in 0..<b { a + i + j } };
    0
};

@cost(O(n))
call_method(b: Box, n: int) -> int = b.slow(n);

@cost(O(n))
call_infix(a: int, n: int) -> int = a ~slow_inf~ n;

@cost(O(n))
match_guard(x: int, b: Box, n: int) -> int = match x {
    k where b.slow(n) > 0 -> k,
    _ -> 0,
};
"#);
    assert!(!user_calls_bad.is_ok());
    let exceeded: Vec<&str> = user_calls_bad
        .refusals
        .iter()
        .filter_map(|r| match r {
            zed_check::cost_check::CostRefusal::ClaimExceeded { fn_name, .. } => {
                Some(fn_name.as_str())
            }
            _ => None,
        })
        .collect();
    assert!(exceeded.contains(&"call_method"));
    assert!(exceeded.contains(&"call_infix"));
    assert!(exceeded.contains(&"match_guard"));

    let user_calls_ok = run(r#"
struct Box { v: int }

Box.slow(n: int) -> int = {
    _ = for i in 0..<n { for j in 0..<n { i + j } };
    0
};

slow_inf(a: int, b: int) -> int = {
    _ = for i in 0..<b { for j in 0..<b { a + i + j } };
    0
};

@cost(O(n^2))
call_method(b: Box, n: int) -> int = b.slow(n);

@cost(O(n^2))
call_infix(a: int, n: int) -> int = a ~slow_inf~ n;

@cost(O(n^2))
match_guard(x: int, b: Box, n: int) -> int = match x {
    k where b.slow(n) > 0 -> k,
    _ -> 0,
};
"#);
    assert!(user_calls_ok.is_ok(), "{:?}", user_calls_ok.refusals);
}

#[test]
fn p0_5b_exponential_multipliers_preserved_and_non_integer_rejected() {
    // 1. @cost(O(2^(2 * n))) parses as 4^n (NOT 2^n):
    let rep = run(r#"
@cost(O(2^(2 * n)))
f(n: int) -> int = n;
"#);
    assert!(rep.is_ok(), "{:?}", rep.refusals);
    let claim = rep
        .get_fn("f")
        .expect("f")
        .work_claim
        .as_ref()
        .expect("work_claim");
    assert_eq!(
        claim.bound,
        CostExpr::exp_var(SizeVar::Param(0), Int::from(4), 1)
    );

    // 2. Non-integer exponential multiplier @cost(O(2^(1.5r * n))) is rejected:
    let bad_rat = run(r#"
@cost(O(2^(1.5r * n)))
g(n: int) -> int = n;
"#);
    assert!(!bad_rat.is_ok());
    assert!(
        bad_rat
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_INVALID_ANNOT)
    );

    // 3. Call-site substitution `exp_fn(k + k)` derives 4^k (rejects O(2^k) & O(3^k), accepts O(4^k)):
    let call_bad = run(r#"
exp_fn(n: int) -> int = if n <= 0 { 1 } else { exp_fn(n - 1) + exp_fn(n - 1) };

@cost(O(3^k))
caller(k: int) -> int = exp_fn(k + k);
"#);
    assert!(!call_bad.is_ok());
    assert!(
        call_bad
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_CLAIM_EXCEEDED)
    );

    let call_ok = run(r#"
exp_fn(n: int) -> int = if n <= 0 { 1 } else { exp_fn(n - 1) + exp_fn(n - 1) };

@cost(O(4^k))
caller(k: int) -> int = exp_fn(k + k);
"#);
    assert!(call_ok.is_ok(), "{:?}", call_ok.refusals);

    // 4. Higher power 2^(n^2) with n = 2*k yields 16^(k^2):
    let exp_n2 = CostExpr::exp_var(SizeVar::Param(0), Int::from(2), 2);
    let two_k = CostExpr::constant(2).mul(&CostExpr::var(SizeVar::Param(1)));
    assert_eq!(
        exp_n2.substitute(&[(SizeVar::Param(0), two_k)]),
        CostExpr::exp_var(SizeVar::Param(1), Int::from(16), 2)
    );
}

#[test]
fn p0_5c_and_p1_1_labeled_punned_args_leaked_vars_work_lb_and_neg_ranges() {
    // 1. Reordered labeled args `g(b: small, a: big)` bind exact parameter slots:
    let lbl_bad = run(r#"
g(a: int, b: int) -> int = {
    _ = for i in 0..<a { for j in 0..<a { i + j } };
    b
};

@cost(O(small^2 + big))
caller(small: int, big: int) -> int = g(b: small, a: big);
"#);
    assert!(!lbl_bad.is_ok());

    let lbl_ok = run(r#"
g(a: int, b: int) -> int = {
    _ = for i in 0..<a { for j in 0..<a { i + j } };
    b
};

@cost(O(big^2 + small))
caller(small: int, big: int) -> int = g(b: small, a: big);
"#);
    assert!(lbl_ok.is_ok(), "{:?}", lbl_ok.refusals);

    // 2. Punned argument `g(n:)` binds `n` properly (NOT dropped to Unbounded):
    let pun_ok = run(r#"
lin(n: int) -> int = {
    _ = for i in 0..<n { i };
    0
};

@cost(O(n))
caller(n: int) -> int = lin(n:);
"#);
    assert!(pun_ok.is_ok(), "{:?}", pun_ok.refusals);

    // 3. Unmapped callee FieldSize fails closed to Unbounded (never hijacks caller FieldSize):
    let leak = run(r#"
struct G { nodes: [int] }

walk_g(g: G) -> int = {
    _ = for i in 0..<g.nodes::card { i };
    0
};

@cost(O(g.nodes::card))
caller(g: G) -> int = walk_g(g);
"#);
    assert!(!leak.is_ok());
    assert!(
        leak.get_fn("caller")
            .expect("caller")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
    assert!(
        !leak
            .get_fn("caller")
            .expect("caller")
            .facets
            .work_lb
            .is_unbounded()
    );

    // 4. Symbolic `for i in 5..<n` and `for i in 0..<unknown(n)` keep sound constant work_lb:
    let lb_rep = run(r#"
@cost(O(n))
shifted(n: int) -> [int] = for i in 5..<n { i };

@cost(O(n))
unk_rng(n: int) -> [int] = for i in 0..<unknown(n) { i };
"#);
    let shifted = lb_rep.get_fn("shifted").expect("shifted");
    assert!(!shifted.facets.work_lb.is_super_constant());
    let unk = lb_rep.get_fn("unk_rng").expect("unk_rng");
    assert!(!unk.facets.work_lb.is_unbounded());
    assert!(!unk.facets.work_lb.is_super_constant());

    // 5. Negative-start range `(-10)..<n` adds +10 (rejects atMost(n)), unknown start fails closed:
    let neg_bad = run(r#"
@cost(atMost(n))
neg_start(n: int) -> [int] = for i in (-10)..<n { i };

@cost(O(n))
unk_start(a: int, n: int) -> [int] = for i in a..<n { i };
"#);
    assert!(!neg_bad.is_ok());
    assert!(
        neg_bad
            .get_fn("unk_start")
            .expect("unk_start")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
    assert!(
        neg_bad
            .refusals
            .iter()
            .any(|r| matches!(r, zed_check::cost_check::CostRefusal::ClaimExceeded { fn_name, .. } if fn_name == "neg_start"))
    );

    // 6. [P1-1] to_zir_cost_hint clamps depth_ub <= work_ub:
    assert_eq!(
        to_zir_cost_hint(
            &CostExpr::constant(1),
            &CostExpr::constant(8),
            &CostExpr::constant(20),
            &CostExpr::zero(),
        ),
        CostHint::WorkSpan {
            work_lb: 1,
            work_ub: 8,
            depth_ub: 8,
            alloc_bytes_ub: 0,
            super_constant: false,
        }
    );
}

#[test]
fn coverage_edges_for_calls_loops_rec_coll_and_annot() {
    // 1. Overloaded functions, overloaded infix, UFCS free fn, prelude callbacks, bad arities/labels:
    let calls = run(r#"
struct Tag { v: int }
ov(x: int) -> int = x + 1;
ov(x: int, y: int) -> int = { _ = for i in 0..<y { i }; x };
ufcs_add(x: int, n: int) -> int = { _ = for i in 0..<n { i }; x };
zero_fn() -> int = 1;
two_p(a: int, b: int) -> int = a + b;

@cost(O(n))
call_ufcs(x: int, n: int) -> int = x.ufcs_add(n);

@cost(O(xs::len))
coll_edges(xs: [int]) -> int = {
    _ = [].map(x -> x + 1);
    _ = [].sum();
    _ = [].sort();
    _ = [].collect();
    _ = xs.rev().all();
    _ = xs.any(x -> x > 0);
    _ = xs.map(abs).count();
    _ = xs.map(show).count();
    _ = xs.map(ov).count();
    _ = shl(1, 2);
    0
};

@cost(O(1))
bad_call_edges(xs: [int], a: int) -> int = {
    _ = ov(a);
    _ = a ~ov~ a;
    _ = a ~unk_op~ a;
    _ = map(xs, abs);
    _ = xs.map(a, a);
    _ = xs.fold(0);
    _ = xs.all(a, a);
    _ = xs.sum(a);
    _ = xs.push();
    _ = xs.map(a:);
    _ = xs.map(1 + 2);
    _ = a.zero_fn();
    _ = two_p(a: 1, a: 2);
    _ = two_p(a: 1);
    _ = two_p(unknown_lbl: 1);
    _ = two_p(1, 2, 3);
    _ = two_p(a: 1, 2);
    _ = xs.fold(0, two_p);
    0
};
"#);
    assert!(
        !calls
            .get_fn("call_ufcs")
            .expect("call_ufcs")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
    assert!(
        calls
            .get_fn("bad_call_edges")
            .expect("bad_call_edges")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );

    // 2. Loop state & guard edge cases (typed initial, multi-initial, duplicate initial, multi-bind,
    //    `<=`, `until >`, `until <=`, `until <`, RHS var `+`/`*`, `shr`, non-cmp guard, unknown call):
    let loops = run(r#"
@cost(O(n))
typed_and_le(n: int) -> int = loop {
    initial i: int = 0;
    while i <= n;
    i' = 1 + i;
};

@cost(O(log(n)))
rhs_mul_and_until(n: int) -> int = loop {
    initial i: int = 1;
    until i > n;
    i' = 2 * i;
};

@cost(O(n))
until_down_le(n: int) -> int = loop {
    initial i = n;
    until i <= 0;
    i' = i - 1;
};

@cost(O(log(n)))
until_down_lt_one(n: int) -> int = loop {
    initial i = n;
    until i < 1;
    i' = shr(i, 1);
};

@cost(O(n))
flipped_down(n: int) -> int = loop {
    initial i = n;
    while 0 < i;
    i' = i - 1;
};

@cost(O(n))
flipped_up_le(n: int) -> int = loop {
    initial i = 0;
    while n >= i;
    i' = i + 1;
};

@cost(O(n))
bad_loop_edges(n: int) -> int = {
    _ = loop { initial a, b = (0, 1); while a < n; a' = a + 1; };
    _ = loop { initial i = 0; initial i = 1; while i < n; i' = i + 1; };
    _ = loop { initial i = 0; while i < n; i', j' = (i + 1, 0); };
    _ = loop { initial i = 0; while i == 0; i' = i + 1; };
    _ = loop { initial i = 0; while i < n; i' = unknown_step(i, 1); };
    _ = loop { initial i = 0; while i < n; i' = shr(i:, 1); };
    _ = loop { initial i = 0; while i < n; i' = (i + 1)(i, 1); };
    _ = loop { initial i = 0; while i < n; i' = shr(i, 0); };
    _ = loop { initial i = 0; while i < n; i' = 5; };
    _ = loop { initial i = 0; while true; i' = i + 1; };
    0
};
"#);
    for ok_fn in [
        "typed_and_le",
        "rhs_mul_and_until",
        "until_down_le",
        "until_down_lt_one",
        "flipped_down",
        "flipped_up_le",
    ] {
        assert!(
            !loops
                .get_fn(ok_fn)
                .expect("loop fn")
                .facets
                .cost_with_multipliers
                .is_unbounded(),
            "`{ok_fn}` should derive bounded trip count"
        );
    }
    assert!(
        loops
            .get_fn("bad_loop_edges")
            .expect("bad_loop_edges")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );

    // 3. Self-recursion edge cases (shr halving, single halving, collection param skipped,
    //    method self-call, infix self-call, indirect Name self-ref, overloaded self-call,
    //    for-guard self-call, loop self-call, unbounded step):
    let recs = run(r#"
struct Box { v: int }

@cost(O(log(n)))
rec_shr(xs: [int], n: int) -> int = if n <= 1 { 0 } else { rec_shr(xs, shr(n, 1)) };

@cost(O(log(n)))
rec_div(n: int) -> int = if n <= 1 { 0 } else { rec_div(n / 2) };

@cost(O(n))
Box.m_rec(n: int) -> int = if n <= 0 { 0 } else { this.m_rec(n - 1) };

@cost(O(n))
inf_rec(a: int, b: int) -> int = if a <= 0 { 0 } else { (a - 1) ~inf_rec~ b };

@cost(O(n))
indir_rec(xs: [int]) -> int = xs.map(indir_rec).count();

@cost(O(n))
ov_rec(n: int) -> int = if n <= 0 { 0 } else { ov_rec(n - 1) };
ov_rec(n: int, m: int) -> int = n + m;

@cost(O(n))
guard_rec(n: int) -> int = if n <= 0 { 0 } else { _ = for i in 0..<2 where guard_rec(n - 1) > 0 { i }; 0 };

@cost(O(n))
loop_rec(n: int) -> int = if n <= 0 { 0 } else { _ = loop { initial i = 0; while i < 2; _ = loop_rec(n - 1); i' = i + 1; }; 0 };

@cost(O(n))
unb_step_rec(n: int) -> int = if n <= 0 { 0 } else { _ = mystery(n); unb_step_rec(n - 1) };

@cost(O(n))
pun_halve_rec(n: int) -> int = if n <= 1 { 0 } else { pun_halve_rec(shr(n:, 1)) };
"#);
    assert!(
        !recs
            .get_fn("rec_shr")
            .expect("rec_shr")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
    assert!(
        !recs
            .get_fn("rec_div")
            .expect("rec_div")
            .facets
            .cost_with_multipliers
            .is_unbounded()
    );
    for unb in [
        "m_rec",
        "inf_rec",
        "indir_rec",
        "ov_rec",
        "guard_rec",
        "loop_rec",
        "unb_step_rec",
        "pun_halve_rec",
    ] {
        assert!(
            recs.get_fn(unb)
                .expect("rec fn")
                .facets
                .cost_with_multipliers
                .is_unbounded(),
            "`{unb}` must fail closed to Unbounded"
        );
    }

    // 4. Annotation edge cases: empty @cost() and missing-value @cost(work:):
    let ann = run(r#"
@cost(#required);
@cost() empty_c(n: int) -> int = n;
@cost(work:) pun_c(n: int) -> int = n;
"#);
    assert!(!ann.is_ok());
    assert!(
        ann.refusals
            .iter()
            .any(|r| r.code() == E_COST_INVALID_ANNOT)
    );
}
