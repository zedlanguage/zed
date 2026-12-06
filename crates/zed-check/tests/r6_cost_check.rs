//! Unit, surface-syntax, diagnostic-repair, memory-contract, `@equivalent`,
//! recurrence, and `25,000`-deep iterative AST stress tests for
//! `zed-check::cost_check` (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::cost_check::{
    CostCheckConfig, CostCheckReport, CostExpr, CostMonomial, CostRefusal, E_COST_BARE_EXPR,
    E_COST_CLAIM_EXCEEDED, E_COST_INVALID_ANNOT, E_COST_LOWER_BOUND, E_COST_MEMORY_CONTRACT,
    E_COST_REASON_REQUIRED, E_COST_REQUIRED_MISSING, E_COST_TIME_UNIT, E_COST_UNBOUNDED_CLAIM,
    E_EQUIV_INVALID, SizeVar, W_EQUIV_MISSING_INPUTS, at_most_dominates, big_o_dominates,
    check_unit_cost_plan, little_o_dominates,
};
use zed_check::standard_prelude_with_collections;
use zed_diag::Severity;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_zir::CostHint;

type TestRes = Result<(), Box<dyn Error>>;

fn run_cost_check(src: &str, cfg: CostCheckConfig) -> CostCheckReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    check_unit_cost_plan(&parsed.arena, &parsed.top_decls, &resolved, &interner, cfg)
}

#[test]
fn unannotated_unit_skips_cost_analysis_on_demand() {
    let src = r#"
add(x: int, y: int) -> int = x + y;
main() -> int = add(2, 3);
"#;
    let rep = run_cost_check(src, CostCheckConfig::default());
    assert!(!rep.ran_analysis);
    assert!(!rep.unit_cost_required);
    assert!(rep.functions.is_empty());
    assert!(rep.is_ok());
}

#[test]
fn valid_cost_forms_block_bindings_with_cost_facets_and_edge_hint() -> TestRes {
    let src = r#"
struct Graph {
    nodes: [int],
    edges: [int],
}

@cost(O(1))
@noalloc
@stack(bytes: 1 with units("KiB"))
const_op(x: int, y: int) -> int = {
    a = x + y;
    b = a * 2;
    b
};

@cost(O(n), depth: O(log(n)))
par_scan(n: int) -> [int] = for i in 0..<n { i * 2 };

@cost(atMost(20 * n + 50))
exact_linear(n: int) -> [int] = for i in 0..<n { i + 1 };

@cost(o(n^2))
subquad(n: int) -> [int] = for i in 0..<n { i };

with_facet_fn(n: int) -> [int] =
    (for i in 0..<n { i + 1 }) with cost(O(n));

@cost({
    n = g.nodes::card;
    m = g.edges::card;
    O((n + m) * log(n))
})
graph_walk(g: Graph) -> int = {
    a = for v in g.nodes { v };
    b = for e in g.edges { e };
    a::len + b::len
};

@cost(O(1))
read_cost_facets(x: int) -> int = {
    _ = const_op::cost;
    _ = const_op::depth;
    _ = const_op::costWithMultipliers;
    _ = const_op::depthWithMultipliers;
    x + 1
};
"#;
    let rep = run_cost_check(src, CostCheckConfig::default());
    assert!(rep.ran_analysis);
    assert!(rep.is_ok(), "unexpected refusals: {:?}", rep.refusals);

    let cf = rep.get_fn("const_op").ok_or("const_op missing")?;
    assert!(!cf.facets.cost_with_multipliers.is_super_constant());
    assert!(cf.facets.alloc_bytes_ub.is_zero());
    assert!(matches!(
        cf.edge_cost_hint,
        CostHint::WorkSpan {
            alloc_bytes_ub: 0,
            super_constant: false,
            ..
        }
    ));

    let ps = rep.get_fn("par_scan").ok_or("par_scan missing")?;
    assert!(ps.facets.cost_with_multipliers.is_super_constant());
    assert!(matches!(
        ps.edge_cost_hint,
        CostHint::WorkSpan {
            super_constant: true,
            ..
        }
    ));

    let gw = rep.get_fn("graph_walk").ok_or("graph_walk missing")?;
    assert!(gw.work_claim.is_some());
    assert!(rep.get_fn("with_facet_fn").is_some());
    assert!(rep.get_fn("exact_linear").is_some());
    assert!(rep.get_fn("subquad").is_some());
    assert!(rep.get_fn("read_cost_facets").is_some());
    Ok(())
}

#[test]
fn surface_cost_refusals_and_verified_repairs() {
    // 1. Bare @cost(expr) -> E_COST_BARE_EXPR + repair @cost(O(...))
    let bare = run_cost_check(
        "@cost(n * log(n))\nf(n: int) -> int = n;",
        CostCheckConfig::default(),
    );
    assert!(!bare.is_ok());
    assert_eq!(bare.refusals[0].code(), E_COST_BARE_EXPR);
    let d_bare = bare.refusals[0].to_diag();
    assert_eq!(d_bare.severity, Severity::Error);
    assert!(!d_bare.repairs.is_empty());
    assert!(d_bare.repairs[0].edits[0].replacement.contains("@cost(O("));

    // 2. Omega & Theta -> E_COST_LOWER_BOUND + repair O(...)
    for bad_kw in ["Omega", "Theta"] {
        let src = format!("@cost({bad_kw}(n))\nf(n: int) -> int = n;");
        let r = run_cost_check(&src, CostCheckConfig::default());
        assert_eq!(r.refusals[0].code(), E_COST_LOWER_BOUND);
        let d = r.refusals[0].to_diag();
        assert_eq!(d.repairs[0].edits[0].replacement, "O(n)");
    }

    // 3. @cost(#unbounded) -> E_COST_UNBOUNDED_CLAIM
    let unb = run_cost_check(
        "@cost(#unbounded)\nf(n: int) -> int = n;",
        CostCheckConfig::default(),
    );
    assert_eq!(unb.refusals[0].code(), E_COST_UNBOUNDED_CLAIM);
    assert_eq!(unb.refusals[0].to_diag().code, E_COST_UNBOUNDED_CLAIM);

    // 4. Time units inside @cost -> E_COST_TIME_UNIT + repair @timeout(...)
    let time_rep = run_cost_check(
        r#"@cost(O(10 with units("ms")))
f(n: int) -> int = n;"#,
        CostCheckConfig::default(),
    );
    assert_eq!(time_rep.refusals[0].code(), E_COST_TIME_UNIT);
    let d_time = time_rep.refusals[0].to_diag();
    assert!(
        d_time.repairs[0].edits[0]
            .replacement
            .starts_with("@timeout(")
    );

    // 5. Invalid annotation forms
    let bad_unit = run_cost_check(
        "@cost(O(1));\nf(n: int) -> int = n;",
        CostCheckConfig::default(),
    );
    assert_eq!(bad_unit.refusals[0].code(), E_COST_INVALID_ANNOT);

    let bad_param = run_cost_check(
        "@cost(bogus: O(1))\nf(n: int) -> int = n;",
        CostCheckConfig::default(),
    );
    assert_eq!(bad_param.refusals[0].code(), E_COST_INVALID_ANNOT);
    assert_eq!(bad_param.refusals[0].to_diag().code, E_COST_INVALID_ANNOT);

    let bad_var = run_cost_check(
        "@cost(O(unknown_var))\nf(n: int) -> int = n;",
        CostCheckConfig::default(),
    );
    assert_eq!(bad_var.refusals[0].code(), E_COST_INVALID_ANNOT);
}

#[test]
fn unit_cost_required_and_super_linearithmic_reason_enforcement() {
    let missing = run_cost_check(
        r#"
@cost(#required);
@cost(O(1))
ok_fn(x: int) -> int = x + 1;
main() -> int = ok_fn(5);
"#,
        CostCheckConfig::default(),
    );
    assert!(missing.unit_cost_required);
    assert!(
        missing.refusals.iter().any(|r| {
            r.code() == E_COST_REQUIRED_MISSING && r.to_diag().headline.contains("main")
        })
    );

    let no_reason = run_cost_check(
        r#"
@cost(#required);
@cost(O(n^2))
quad(n: int) -> [int] = for i in 0..<n, j in 0..<n { i + j };
"#,
        CostCheckConfig::default(),
    );
    assert!(
        no_reason.refusals.iter().any(|r| {
            r.code() == E_COST_REASON_REQUIRED && r.to_diag().headline.contains("quad")
        })
    );

    let with_reason = run_cost_check(
        r#"
@cost(#required);
@cost(O(n^2), reason: "exact dense pairwise matrix")
quad(n: int) -> [int] = for i in 0..<n, j in 0..<n { i + j };
"#,
        CostCheckConfig::default(),
    );
    assert!(with_reason.is_ok(), "refusals: {:?}", with_reason.refusals);
}

#[test]
fn memory_contracts_lossless_info_units_and_fusion() {
    // Lossless information unit rescaling on @stack & @preallocated
    let units_ok = run_cost_check(
        r#"
@cost(O(1)) @stack(bytes: 1 with units("Gbit")) gbit_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("kB")) kb_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("MB")) mb_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("GB")) gb_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("MiB")) mib_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("GiB")) gib_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("kbit")) kbit_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("Mbit")) mbit_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("Kibit")) kibit_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("Mibit")) mibit_ok(x: int) -> int = x + 1;
@cost(O(1)) @stack(bytes: 1 with units("Gibit")) gibit_ok(x: int) -> int = x + 1;
@cost(O(1)) @preallocated(bytes: 128 with units("B")) prealloc_ok(x: int) -> [int] = [x, x + 1];
"#,
        CostCheckConfig::default(),
    );
    assert!(units_ok.is_ok(), "refusals: {:?}", units_ok.refusals);
    assert_eq!(
        units_ok
            .get_fn("gbit_ok")
            .and_then(|f| f.memory_contract.stack_bytes_limit),
        Some(125_000_000)
    );

    // Lossy bit-to-byte conversion MUST be refused
    let lossy = run_cost_check(
        r#"@stack(bytes: 3 with units("bit"))
f(x: int) -> int = x;"#,
        CostCheckConfig::default(),
    );
    assert_eq!(lossy.refusals[0].code(), E_COST_MEMORY_CONTRACT);
    assert!(lossy.refusals[0].to_diag().headline.contains("lossy"));

    // Unknown unit & tiny stack budget & @noalloc violation & @preallocated overflow
    let mem_fails = run_cost_check(
        r#"
@stack(bytes: 1 with units("meters"))
bad_unit(x: int) -> int = x;

@stack(bytes: 4)
tiny_stack(x: int) -> int = {
    a = x + 1;
    b = a + 2;
    b
};

@noalloc
allocates(x: int) -> [int] = [x, x + 1, x + 2];

@preallocated(bytes: 16)
over_prealloc(x: int) -> [int] = [x, x + 1, x + 2];
"#,
        CostCheckConfig::default(),
    );
    assert_eq!(
        mem_fails
            .refusals
            .iter()
            .filter(|r| r.code() == E_COST_MEMORY_CONTRACT)
            .count(),
        4
    );

    // @fused passes on lazy map->filter->sum pipeline, fails on intermediate .collect()
    let fused_ok = run_cost_check(
        r#"
@cost(O(xs::len), depth: O(log(xs::len)))
@noalloc
@fused
fused_pipe(xs: [int]) -> int =
    xs.map(x -> x + 1).filter(x -> x > 0).sum();
"#,
        CostCheckConfig::default(),
    );
    assert!(fused_ok.is_ok(), "refusals: {:?}", fused_ok.refusals);

    let fused_fail = run_cost_check(
        r#"
@cost(O(xs::len))
@fused
unfused_pipe(xs: [int]) -> int =
    xs.map(x -> x + 1).collect().filter(x -> x > 0).sum();
"#,
        CostCheckConfig::default(),
    );
    assert!(
        fused_fail
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_MEMORY_CONTRACT)
    );

    // Local materialized intermediate binding breaks @fused
    let fused_local_fail = run_cost_check(
        r#"
@cost(O(xs::len))
@fused
unfused_local(xs: [int]) -> int = {
    mid = xs.map(x -> x + 1).collect();
    mid.sum()
};
"#,
        CostCheckConfig::default(),
    );
    assert!(
        fused_local_fail
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_MEMORY_CONTRACT)
    );
}

#[test]
fn loops_recursions_collections_and_depth_claims() {
    let src = r#"
@cost(O(n), depth: O(n))
lin_loop(n: int) -> int = loop {
    initial i = 0;
    while i < n;
    i' = i + 1;
};

@cost(O(log(n)), depth: O(log(n)))
log_loop(n: int) -> int = loop {
    initial k = n;
    while k > 1;
    k' = k / 2;
};

@cost(O(n), depth: O(n))
lin_rec(n: int) -> int = if n <= 0 { 0 } else { 1 + lin_rec(n - 1) };

@cost(O(log(n)), depth: O(log(n)))
log_rec(n: int) -> int = if n <= 1 { 0 } else { 1 + log_rec(n / 2) };

@cost(O(n), depth: O(log(n)))
dc_rec(n: int) -> int = if n <= 1 { 1 } else { dc_rec(n / 2) + dc_rec(n / 2) };

@cost(O(2^n), depth: O(n))
exp_rec(n: int) -> int = if n <= 1 { n } else { exp_rec(n - 1) + exp_rec(n - 2) };

@cost(O(xs::len * log(xs::len)), depth: O(log(xs::len)^2))
sorted(xs: [int]) -> [int] = xs.sort();

@cost(O(xs::len), depth: O(xs::len))
seq_fold(xs: [int]) -> int = xs.fold(0, (a, b) -> a + b);

@cost(O(n))
caller_sub(n: int) -> int = lin_rec(n);
"#;
    let ok = run_cost_check(src, CostCheckConfig::default());
    assert!(ok.is_ok(), "unexpected refusals: {:?}", ok.refusals);

    // Claim exceeded cases: fold claiming O(log n) depth, recursive fn claiming @stack,
    // unproved loop claiming O(n), mutual recursion claiming O(n)
    let fails = run_cost_check(
        r#"
@cost(O(xs::len), depth: O(log(xs::len)))
bad_fold_depth(xs: [int]) -> int = xs.fold(0, (a, b) -> a + b);

@stack(bytes: 256)
rec_stack(n: int) -> int = if n <= 0 { 0 } else { rec_stack(n - 1) };

@cost(O(n))
unproved_loop(n: int) -> int = loop {
    initial x = n;
    x' = x;
};

@cost(O(n))
mut_a(n: int) -> int = if n <= 0 { 0 } else { mut_b(n - 1) };

@cost(O(n))
mut_b(n: int) -> int = if n <= 0 { 0 } else { mut_a(n - 1) };
"#,
        CostCheckConfig::default(),
    );
    assert!(fails.refusals.iter().any(|r| {
        matches!(r, CostRefusal::ClaimExceeded { fn_name, axis: "depth", .. } if fn_name == "bad_fold_depth")
    }));
    assert!(fails.refusals.iter().any(|r| {
        matches!(
            r,
            CostRefusal::MemoryContract {
                contract: "stack",
                ..
            }
        )
    }));
    assert!(fails.refusals.iter().any(|r| {
        matches!(r, CostRefusal::ClaimExceeded { fn_name, axis: "work", .. } if fn_name == "unproved_loop")
    }));
    assert!(fails.refusals.iter().any(|r| {
        matches!(r, CostRefusal::ClaimExceeded { fn_name, axis: "work", .. } if fn_name == "mut_a")
    }));
    assert_eq!(fails.refusals[0].to_diag().code, E_COST_CLAIM_EXCEEDED);
}

#[test]
fn equivalent_switches_valid_warnings_and_refusals() {
    let valid = run_cost_check(
        r#"
@cost(O(xs::len^2), reason: "small array insertion sort")
small_sort(xs: [int]) -> [int] = for i in 0..<xs::len, j in 0..<xs::len { i + j };

@cost(O(xs::len * log(xs::len)))
big_sort(xs: [int]) -> [int] = xs.sort();

@equivalent(inputs: gen_arrays, cases: [[1, 2], [3, 1, 2]])
sort_auto(xs: [int]) -> [int] = if xs::len < 32 { small_sort(xs) } else { big_sort(xs) };
"#,
        CostCheckConfig::default(),
    );
    assert!(valid.is_ok(), "refusals: {:?}", valid.refusals);
    assert_eq!(valid.equivalents.len(), 1);
    assert_eq!(valid.equivalents[0].then_fn, "small_sort");
    assert_eq!(valid.equivalents[0].else_fn, "big_sort");
    assert_eq!(valid.equivalents[0].threshold, 32);
    assert_eq!(valid.equivalents[0].explicit_cases, 2);

    // Missing inputs: warns in non-strict mode, errors in strict mode
    let missing_inputs_src = r#"
@cost(O(xs::len))
f_a(xs: [int]) -> int = xs.sum();

@cost(O(xs::len))
f_b(xs: [int]) -> int = xs.fold(0, (a, b) -> a + b);

@equivalent(cases: [[1, 2]])
pick(xs: [int]) -> int = if xs::len < 16 { f_a(xs) } else { f_b(xs) };
"#;
    let warn_rep = run_cost_check(missing_inputs_src, CostCheckConfig { strict_mode: false });
    assert!(warn_rep.is_ok());
    assert!(warn_rep.refusals.iter().any(|r| {
        r.code() == W_EQUIV_MISSING_INPUTS
            && r.is_warning()
            && r.to_diag().severity == Severity::Warning
    }));
    let strict_rep = run_cost_check(missing_inputs_src, CostCheckConfig { strict_mode: true });
    assert!(!strict_rep.is_ok());
    assert!(
        strict_rep
            .refusals
            .iter()
            .any(|r| r.code() == E_EQUIV_INVALID)
    );

    // Structural @equivalent refusals: f == g, arg mismatch, t == 0, missing @cost, bad param
    let bad_equivs = run_cost_check(
        r#"
@cost(O(xs::len))
f_a(xs: [int]) -> int = xs.sum();

no_cost_b(xs: [int]) -> int = xs.sum();

@equivalent(inputs: g)
same_fn(xs: [int]) -> int = if xs::len < 8 { f_a(xs) } else { f_a(xs) };

@equivalent(inputs: g)
bad_thresh(xs: [int]) -> int = if xs::len < 0 { f_a(xs) } else { no_cost_b(xs) };

@equivalent(inputs: g)
missing_cost(xs: [int]) -> int = if xs::len < 8 { f_a(xs) } else { no_cost_b(xs) };

@equivalent(inputs: g)
arg_mismatch(xs: [int], ys: [int]) -> int = if xs::len < 8 { f_a(xs) } else { no_cost_b(ys) };

@equivalent(badkey: 1)
bad_key(xs: [int]) -> int = if xs::len < 8 { f_a(xs) } else { no_cost_b(xs) };
"#,
        CostCheckConfig::default(),
    );
    assert_eq!(
        bad_equivs
            .refusals
            .iter()
            .filter(|r| r.code() == E_EQUIV_INVALID)
            .count(),
        5
    );
}

#[test]
fn cost_expr_portable_ops_and_25000_deep_iterative_ast_stress() -> TestRes {
    // Portable CostExpr ops coverage
    let n = CostExpr::var(SizeVar::Param(0));
    let m = CostExpr::var(SizeVar::Param(1));
    let lg = CostExpr::log_var(SizeVar::Param(0));
    assert!(big_o_dominates(&n.mul(&lg), &n));
    assert!(little_o_dominates(&n.mul(&n), &n.mul(&lg)));
    assert!(at_most_dominates(&n.mul(&n), &n));
    assert!(!at_most_dominates(&n.mul(&m), &m));
    let e = CostExpr::exp_var(SizeVar::Param(0), Int::from(2), 1);
    assert_eq!(
        e.substitute(&[(SizeVar::Param(0), CostExpr::constant(3))]),
        CostExpr::constant(8)
    );
    assert_eq!(
        e.substitute(&[(SizeVar::Param(0), CostExpr::var(SizeVar::Param(1)))]),
        CostExpr::exp_var(SizeVar::Param(1), Int::from(2), 1)
    );
    assert_eq!(CostExpr::from_rat(Rat::zero()), CostExpr::zero());
    assert!(CostMonomial::exp_var(SizeVar::Param(0), Int::from(1), 1).is_none());

    // 25,000-deep left-nested binary expression verified iteratively with zero stack overflow
    let depth = 25_000usize;
    let mut src = String::with_capacity(depth * 4 + 64);
    src.push_str("@cost(O(1))\ndeep_expr(x: int) -> int = x");
    for _ in 0..depth {
        src.push_str(" + 1");
    }
    src.push(';');
    let rep = run_cost_check(&src, CostCheckConfig::default());
    assert!(rep.ran_analysis);
    assert!(rep.is_ok(), "refusals: {:?}", rep.refusals);
    let df = rep.get_fn("deep_expr").ok_or("deep_expr missing")?;
    assert!(!df.facets.cost_with_multipliers.is_super_constant());
    Ok(())
}

#[test]
fn ast_forms_annot_errors_block_equiv_and_expr_edge_coverage() -> TestRes {
    use zed_check::cost_check::{CostTerm, ExpFactor, MAX_COST_TERMS};

    // 1. Rich AST coverage: unary, is, match+guard, else, tuple, record, with-update,
    //    display empty/set/map, string interp, index, open/const/empty/inclusive ranges,
    //    guarded for, one-armed if, short-circuit &&/||, return/break/empty block,
    //    push, unknown method, show builtin, RHS-var loop, shr halving, allocating & unproved rec,
    //    nested block @equivalent, rational & shape dims in @cost, shadowed cost block aliases
    let rich_src = r#"
struct Pt { x: int, y: int }
struct Mat { rows: [int] }

@cost(O(1))
fallible(x: int) -> int = x;

@cost(O(1))
@preallocated
all_expr_forms(x: int, xs: [int], p: Pt) -> int = {
    a = -x;
    b = a is int;
    c = (a, b);
    r = { x: 1, y: 2 };
    r2 = r with { x = 3 };
    e1 = {};
    e2 = { 1, 2 };
    e3 = { 1 -> 2 };
    s = "v=${a}";
    z = xs[0];
    _ = 0..;
    _ = for i in 2..=5 { i };
    _ = for i in 5..=2 { i };
    _ = if x > 0 { 1 };
    _ = (x > 0) && (x < 10) || (x == 0);
    _ = {};
    _ = show(x);
    _ = xs.push(1);
    _ = xs.unknownMethod(1);
    _ = match x { 0 -> 1, _ where x > 0 -> 2 };
    _ = fallible(x) else #err -> 0;
    _ = r2.x;
    c;
    if x < 0 { return 0; };
    z
};

@cost(O(1.5r * t::shape[0] + n))
shape_and_rat(t: [int], n: int) -> [int] =
    for i in 0..=n where i > 0 { i };

@cost({
    k = 1;
    k = xs::card;
    O(k)
})
card_shadow(xs: [int]) -> int = xs.sum();

@cost(O(n))
rhs_var_loop(n: int) -> int = loop {
    initial i = 0;
    while n > i;
    i' = i + 1;
    if i > n { break; };
};

@cost(O(log(n)))
shr_loop(n: int) -> int = loop {
    initial k = n;
    while k > 1;
    k' = shr(k, 1);
};

@cost(O(n * log(n)))
dc_nlogn(n: int) -> int = if n <= 1 {
    0
} else {
    _ = for i in 0..<n { i };
    dc_nlogn(n / 2) + dc_nlogn(n / 2)
};

@cost(O(n))
unproved_rec(n: int) -> int = unproved_rec(n);

@cost(O(n))
unproved_rec_noargs() -> int = unproved_rec_noargs();

@cost(O(n))
alloc_rec(n: int) -> [int] = if n <= 0 { [0] } else { alloc_rec(n - 1) };

@cost(O(xs::len))
nested_equiv_fn(xs: [int], m: Mat) -> int = {
    _ = for i in [1, 2, 3] { i };
    _ = for i in 0..<xs::card { i };
    _ = for i in 0..<m.rows::card { i };
    _ = for i in 0..<m.rows::bad { i };
    _ = for i in 0..<1::len { i };
    _ = for i in 0..<(xs::len + 1).f { i };
    _ = for i in 0.. { i };
    _ = if xs::len > 0 { xs.map(x -> x + 1) } else { xs.map(x -> x + 2) };
    _ = loop { initial i = 0; while 10 > i; i' = i + 1; };
    _ = loop { initial i = 0; while i < 10; j = 1; };
    mid = xs.collect();
    mid = xs.collect();
    _ = mid;
    @equivalent(inputs: gen_xs)
    if 16 > xs::len { card_shadow(xs) } else { card_shadow(xs) };
    0
};

@cost(O(n))
non_param_dec_rec(n: int) -> int = non_param_dec_rec((n + 1) - 1);

@cost(O(n))
non_param_halve_rec(n: int) -> int = non_param_halve_rec((n + 1) / 2);
"#;
    let rich_rep = run_cost_check(rich_src, CostCheckConfig::default());
    assert!(rich_rep.ran_analysis);
    assert!(
        rich_rep
            .refusals
            .iter()
            .any(|r| r.code() == E_COST_CLAIM_EXCEEDED)
    );
    assert!(
        rich_rep
            .refusals
            .iter()
            .any(|r| r.code() == E_EQUIV_INVALID)
    );
    for r in &rich_rep.refusals {
        let _ = r.to_diag();
    }

    // 2. Standalone @equivalent-only trigger (no @cost on top decls) + nested decl trigger
    let equiv_only_1 = run_cost_check(
        r#"
@inline
f_a(x: int) -> int = x;
f_b(x: int) -> int = x + 1;
@equivalent(inputs: g)
pick(x: int) -> int = if x < 8 { f_a(x) } else { f_b(x) };
"#,
        CostCheckConfig::default(),
    );
    assert!(equiv_only_1.ran_analysis);

    let equiv_only_2 = run_cost_check(
        r#"
f_a(x: int) -> int = x;
f_b(x: int) -> int = x + 1;
wrap(x: int) -> int = {
    @inline
    @equivalent(inputs: g)
    if x < 8 { f_a(x) } else { f_b(x) };
    0
};
"#,
        CostCheckConfig::default(),
    );
    assert!(equiv_only_2.ran_analysis);

    // 3. Invalid annotation, unit, and @equivalent error branches
    let bad_annots = run_cost_check(
        r#"
@equivalent(inputs: g) struct BadStruct { x: int }
@cost() a0(x: int) -> int = x;
@cost(O(1, 2)) a1(x: int) -> int = x;
@cost(reason: 123) a2(x: int) -> int = x;
@cost({ k = 1; }) a3(x: int) -> int = x;
@cost({ 1 + 2; O(1) }) a4(x: int) -> int = x;
@cost({ k = bogus; O(k) }) a5(x: int) -> int = x;
@cost(O(x::badfacet)) a6(x: int) -> int = x;
@cost(O(1::len)) a7(x: int) -> int = x;
@cost(O(bogus::len)) a8(x: int) -> int = x;
@cost(O(bogus.f::len)) a9(x: int) -> int = x;
@cost(O((x + 1).f::len)) a10(x: int) -> int = x;
@cost(O(x[0])) a11(x: int) -> int = x;
@cost(O(foo(x))) a12(x: int) -> int = x;
@cost(O((1 + 2)(x))) a13(x: int) -> int = x;
@cost(O(x - 1)) a14(x: int) -> int = x;
@cost(O(x^x)) a15(x: int) -> int = x;
@cost(O("str")) a16(x: int) -> int = x;
@cost(10 with units("s")) a17(x: int) -> int = x;
@cost(O(-(5 with units("ns")))) a18(x: int) -> int = x;
@cost({ t = 5 with units("us"); O(t) }) a19(x: int) -> int = x;
@cost(O(f(5 with units("ms")))) a20(x: int) -> int = x;
@cost(O((1 with units("B")) + 1)) a21(x: int) -> int = x;
@cost(#foo) b0(x: int) -> int = x;
@cost(a.b) b1(x: int) -> int = x;
@cost(x::len) b2(x: int) -> int = x;
@cost(x + 1 - 2 / 3 ^ 2) b3(x: int) -> int = x;
@cost(foo(x, 1)) b4(x: int) -> int = x;
@stack(other: 1) s0(x: int) -> int = x;
@stack(bytes: x) s1(x: int) -> int = x;
@stack(bytes: -8) s2(x: int) -> int = x;
@stack(bytes: 1 with units(123)) s3(x: int) -> int = x;
@stack(bytes: 1 with units()) s4(x: int) -> int = x;
@stack(bytes: 9999999999999999999999999999999999999999) s5(x: int) -> int = x;
@stack(bytes: 99999999999999999999999999) s6(x: int) -> int = x;
@stack(bytes: 99999999999999999999999999999999 with units("GB")) s7(x: int) -> int = x;
@stack(bytes: 9999999999999999999 with units("GB")) s8(x: int) -> int = x;
@preallocated(bytes: -4) p0(x: int) -> int = x;
@equivalent(inputs: g) e0(x: int) -> int = x;
@equivalent(inputs: g) e1(x: int) -> int = if x { a0(x) } else { a1(x) };
@equivalent(inputs: g) e2(x: int) -> int = if x == 4 { a0(x) } else { a1(x) };
@equivalent(inputs: g) e3(x: int) -> int = if x < x { a0(x) } else { a1(x) };
@equivalent(inputs: g) e4(x: int) -> int = if (x + 1) < 4 { a0(x) } else { a1(x) };
@equivalent(inputs: g) e5(x: int) -> int = if x < 4 { 1 } else { a1(x) };
@equivalent(inputs: g) e6(x: int) -> int = if x < 4 { a0(x) } else { 2 };
@equivalent(inputs: g) e7(x: int) -> int = if x < 4 { abs(x) } else { a1(x) };
@equivalent(inputs: g) e7b(x: int) -> int = if x < 4 { y = x; a0(y) } else { a1(x) };
@equivalent(cases: 42) e8(x: int) -> int = if x < 4 { a0(x) } else { a1(x) };
@equivalent(inputs:) e8b(x: int) -> int = if x < 4 { a0(x) } else { a1(x) };
@equivalent(cases:) e8c(x: int) -> int = if x < 4 { a0(x) } else { a1(x) };
@equivalent(inputs: g) e9(x: int) -> int = if x < 4 { a0(1) } else { a1(x) };
"#,
        CostCheckConfig::default(),
    );
    assert!(!bad_annots.is_ok());

    // 4. Direct CostExpr / CostMonomial / expr_ops / expr_dom unit coverage
    let n = CostExpr::var(SizeVar::Param(0));
    let m = CostExpr::var(SizeVar::Param(1));
    let lg_n = CostExpr::log_var(SizeVar::Param(0));
    let lg_m = CostExpr::log_var(SizeVar::Param(1));
    let e2n = CostMonomial::exp_var(SizeVar::Param(0), Int::from(2), 1).ok_or("e2n")?;
    let e3n = CostMonomial::exp_var(SizeVar::Param(0), Int::from(3), 1).ok_or("e3n")?;
    let e2m = CostMonomial::exp_var(SizeVar::Param(1), Int::from(2), 1).ok_or("e2m")?;
    assert_eq!(
        e2n.exps[0].partial_cmp(&e3n.exps[0]),
        Some(std::cmp::Ordering::Less)
    );
    assert_eq!(e2n.partial_cmp(&e2m), Some(std::cmp::Ordering::Less));
    assert_eq!(e2n.mul(&e3n).ok_or("e6n")?.exps[0].base, Int::from(6));
    assert_eq!(e2m.mul(&e2n), e2n.mul(&e2m));
    let huge = CostMonomial::exp_var(SizeVar::Param(0), Int::from(1u128 << 70), 1).ok_or("h")?;
    assert!(huge.mul(&huge).is_none());
    assert_eq!(m.mul(&n), n.mul(&m));
    assert_eq!(CostExpr::constant(0), CostExpr::zero());
    assert_eq!(n.pow_u16(0), CostExpr::constant(1));
    assert_eq!(n.pow_u16(100), CostExpr::Unbounded);
    assert_eq!(n.pow_u16(65), CostExpr::Unbounded);
    let big_sum = CostExpr::from_terms(
        (0..=(MAX_COST_TERMS as u16))
            .map(|i| CostTerm {
                coeff: Rat::one(),
                monomial: CostMonomial::var(SizeVar::Param(i)),
            })
            .collect(),
    );
    assert_eq!(big_sum, CostExpr::Unbounded);
    let dup = CostExpr::from_terms(vec![
        CostTerm {
            coeff: Rat::one(),
            monomial: CostMonomial::var(SizeVar::Param(0)),
        },
        CostTerm {
            coeff: Rat::one(),
            monomial: CostMonomial::var(SizeVar::Param(0)),
        },
    ]);
    assert_eq!(dup, CostExpr::constant(2).mul(&n));
    let ha = CostExpr::from_terms(
        (0..200u16)
            .map(|i| CostTerm {
                coeff: Rat::one(),
                monomial: CostMonomial::var(SizeVar::Param(i)),
            })
            .collect(),
    );
    let hb = CostExpr::from_terms(
        (200..300u16)
            .map(|i| CostTerm {
                coeff: Rat::one(),
                monomial: CostMonomial::var(SizeVar::Param(i)),
            })
            .collect(),
    );
    assert_eq!(ha.add(&hb), CostExpr::Unbounded);
    assert_eq!(ha.max_join(&hb), CostExpr::Unbounded);
    assert_eq!(CostExpr::Unbounded.max_join(&n), CostExpr::Unbounded);
    assert_eq!(CostExpr::Unbounded.min_join(&n), n);
    assert_eq!(n.min_join(&CostExpr::Unbounded), n);
    assert_eq!(CostExpr::constant(1).min_join(&n), CostExpr::zero());
    assert_eq!(
        CostExpr::zero().asymptotic_normal_form(),
        CostExpr::constant(1)
    );
    assert_eq!(
        CostExpr::Unbounded.asymptotic_normal_form(),
        CostExpr::Unbounded
    );
    assert_eq!(CostExpr::Unbounded.substitute(&[]), CostExpr::Unbounded);
    assert_eq!(lg_n.substitute(&[]), CostExpr::Unbounded);
    let exp_n = CostExpr::exp_var(SizeVar::Param(0), Int::from(2), 1);
    assert_eq!(exp_n.substitute(&[]), CostExpr::Unbounded);
    assert_eq!(CostExpr::Unbounded.substitute_lower(&[]), CostExpr::zero());
    assert_eq!(lg_n.substitute_lower(&[]), CostExpr::zero());
    assert_eq!(n.substitute_lower(&[]), CostExpr::zero());
    assert_eq!(
        n.substitute_lower(&[(SizeVar::Param(0), CostExpr::constant(5))]),
        CostExpr::constant(5)
    );
    assert_eq!(
        exp_n.substitute(&[(SizeVar::Param(0), CostExpr::constant(70))]),
        CostExpr::Unbounded
    );
    assert_eq!(
        exp_n.substitute(&[(SizeVar::Param(0), n.add(&m))]),
        CostExpr::Unbounded
    );
    assert_eq!(CostExpr::Unbounded.log_upper(), CostExpr::Unbounded);
    assert_eq!(CostExpr::zero().log_upper(), CostExpr::constant(1));
    assert_eq!(CostExpr::constant(8).log_upper(), CostExpr::constant(3));
    assert_eq!(lg_n.log_upper(), lg_n);
    assert_eq!(exp_n.log_upper(), CostExpr::constant(2).mul(&n));

    // expr_dom edge cases
    let exp_3n = CostExpr::exp_var(SizeVar::Param(0), Int::from(3), 1);
    assert!(big_o_dominates(&CostExpr::Unbounded, &n));
    assert!(!big_o_dominates(&n, &exp_n));
    assert!(little_o_dominates(&CostExpr::Unbounded, &n));
    assert!(!little_o_dominates(&n, &CostExpr::Unbounded));
    assert!(little_o_dominates(&exp_3n, &exp_n));
    assert!(!little_o_dominates(&exp_n, &exp_3n));
    assert!(!little_o_dominates(&exp_n, &exp_n));
    assert!(!little_o_dominates(&lg_m, &lg_n));
    assert!(!little_o_dominates(&lg_n, &lg_n));
    assert!(little_o_dominates(&exp_n, &n));
    assert!(at_most_dominates(&CostExpr::Unbounded, &n));
    assert!(!at_most_dominates(&n, &CostExpr::Unbounded));
    assert!(!at_most_dominates(&n, &lg_n));
    assert!(at_most_dominates(
        &CostExpr::constant(2)
            .mul(&n.mul(&n))
            .add(&CostExpr::constant(5)),
        &CostExpr::constant(2).mul(&n).add(&CostExpr::constant(1)),
    ));
    assert!(!at_most_dominates(&n, &CostExpr::constant(2).mul(&n)));
    let _ = ExpFactor {
        var: SizeVar::Param(0),
        var_power: 1,
        base: Int::from(2),
    };
    Ok(())
}
