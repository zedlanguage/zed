//! Round-2 soundness regression tests for `R6-01b/approx-annot` (`zed_check::approx`)
//! covering every confirmed P0 defect:
//! - `P0-1`: inner `Decl::Bind`/`Decl::Expr`/`Decl::Push` secret checking and
//!   isolation from outer function `ret_ty` and `BudgetCache`.
//! - `P0-2`: `Decl::Method` receiver-offset parameter alignment and `Expr::This`
//!   domain lowering in direct symbolic Taylor verification.
//! - `P0-3`: nested `@cryptosafe` subtree detection and secret control flow across
//!   `match` guards, short-circuit `&&`/`||`, `&&&`/`|||`, `for` guards,
//!   `while`/`until` loop guards, and `else` scrutinees.
//! - `P0-4`: non-numeric `Utf8String`/`AtomPayload`/`[bool]`/`[Utf8String]`
//!   rejection, `f64::MAX` division overflow & `1e-3000` underflow handling,
//!   dead-branch-excluded strategy scanning (`InfixCall`/`MutMethodCall`), and
//!   strict single-minus `int:` token decoding.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::approx::{
    ApproxConfig, ApproxReport, BudgetVerdict, E_APPROX_BELOW_ROUNDOFF, E_APPROX_CRYPTOSAFE,
    E_APPROX_NEGATIVE_TOLERANCE, E_APPROX_NON_NUMERIC, E_APPROX_NONFINITE_TOLERANCE,
    E_APPROX_SECRET_DEPENDENT, E_APPROX_STRATEGY_MISMATCH, E_APPROX_ZERO_TOLERANCE,
    check_unit_approx_with_config, parse_canonical_float_token,
};
use zed_check::error_bounds::{E_APPROX_BUDGET_EXCEEDED, E_APPROX_UNBOUNDED_INPUT};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn run(src: &str, cfg: ApproxConfig) -> ApproxReport {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    check_unit_approx_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        cfg,
    )
}

fn enclosing_decl(src: &str, offset: u32) -> String {
    let end = usize::try_from(offset).unwrap_or(usize::MAX).min(src.len());
    let mut name = String::new();
    for line in src[..end].lines() {
        let first = line.chars().next();
        if first.is_some_and(|c| c.is_ascii_alphabetic()) {
            let raw: String = line
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                .collect();
            name = raw.rsplit('.').next().unwrap_or_default().to_owned();
        }
    }
    name
}

fn diag_pairs(report: &ApproxReport, src: &str) -> Vec<(String, String)> {
    report
        .diags
        .as_slice()
        .iter()
        .map(|d| {
            let start = usize::try_from(d.primary_span().map_or(0, |s| s.start.0)).unwrap_or(0);
            let line_start = src[..start].rfind('\n').map_or(0, |i| i + 1);
            let line_end = src[start..].find('\n').map_or(src.len(), |i| i + start);
            let probe = if src[line_start..].starts_with('@') {
                src[line_end + 1..]
                    .find('\n')
                    .map_or(src.len(), |i| i + line_end + 1)
            } else {
                line_end
            };
            let owner = enclosing_decl(src, u32::try_from(probe).unwrap_or(u32::MAX));
            (d.code.as_str().to_owned(), owner)
        })
        .collect()
}

fn site_by_owner<'a>(
    report: &'a ApproxReport,
    owner: &str,
) -> Option<&'a zed_check::approx::ApproxSite> {
    report.sites.iter().find(|s| s.owner == owner)
}

#[test]
fn p0_1_inner_decls_check_secret_and_never_inherit_outer_ret_ty_or_budget_cache() -> TestRes {
    let src = r#"
leak_local_bind(s: f64 with secret(), x: f64[1.0..=2.0]) -> f64 {
    @approx(relErr: 1e-4) local bad = s * 2.0;
    x
}

strict_outer(x: f64[1.0..=2.0]) -> f64 with precision(#ieee) {
    @approx(relErr: 1e-4) local tmp = x * x;
    x
}

inner_tight_bad(x: f64[-0.5..=0.5]) -> f64 {
    @approx(absErr: 1e-30) local tmp = ((x + 0.5) * x - 0.25) * x + 1.0;
    x
}
"#;
    let rep = run(src, ApproxConfig::default());
    let pairs = diag_pairs(&rep, src);

    assert!(
        pairs.contains(&(
            E_APPROX_SECRET_DEPENDENT.to_owned(),
            "leak_local_bind".to_owned()
        )),
        "inner secret local bind must be rejected: {pairs:?}"
    );
    assert_eq!(
        site_by_owner(&rep, "leak_local_bind").map(|s| s.accepted),
        Some(false)
    );

    let strict = site_by_owner(&rep, "strict_outer").ok_or("strict_outer")?;
    assert!(
        strict.accepted,
        "inner bind must not inherit outer `precision(#ieee)`: {pairs:?}"
    );
    assert!(
        matches!(strict.budget, BudgetVerdict::Verified { .. }),
        "inner bind must verify its own budget: {:?}",
        strict.budget
    );

    assert!(
        pairs.contains(&(
            E_APPROX_BUDGET_EXCEEDED.to_owned(),
            "inner_tight_bad".to_owned()
        )),
        "inner tight bind must fail budget verification: {pairs:?}"
    );
    assert_eq!(
        site_by_owner(&rep, "inner_tight_bad").map(|s| s.accepted),
        Some(false)
    );
    Ok(())
}

#[test]
fn p0_2_method_receiver_and_param_slot_alignment() -> TestRes {
    let src = r#"
type Small = f64[0.0..=0.001];

Small.bad_method(x: f64) -> f64 = @approx(absErr: 1e-12) (x * x);
f64.ok_method(x: f64[-0.5..=0.5]) -> f64 = @approx(absErr: 1e-6) (x * x);
Small.this_ok(x: f64[0.0..=0.001]) -> f64 = @approx(absErr: 1e-12) (this * x + this);
f64.this_unbounded() -> f64 = @approx(absErr: 1e-6) (this * this);
@approx(absErr: 1e-12)
Small.decl_bad_method(x: f64) -> f64 = x * x;
@approx(absErr: 1e-6)
Small.decl_this_ok(x: f64[0.0..=0.001]) -> f64 = this * x + this;
@approx(absErr: 1e-30)
fn_after_method_refusal(x: f64[-0.5..=0.5]) -> f64 = ((x + 0.5) * x - 0.25) * x + 1.0;
free_this_warn() -> f64 = @approx(absErr: 1e-6) (this + 1.0);
not_op_warn(x: f64[0.0..=1.0]) -> f64 = @approx(absErr: 1e-6) (1.0 + !x);
"#;
    let rep = run(src, ApproxConfig::default());
    let pairs = diag_pairs(&rep, src);

    let bad = site_by_owner(&rep, "bad_method").ok_or("bad_method")?;
    assert!(!bad.accepted, "unbounded method param must fail: {pairs:?}");
    assert_eq!(bad.budget, BudgetVerdict::Refused(E_APPROX_UNBOUNDED_INPUT));

    let ok = site_by_owner(&rep, "ok_method").ok_or("ok_method")?;
    assert!(ok.accepted, "bounded method param must verify: {pairs:?}");
    assert!(matches!(ok.budget, BudgetVerdict::Verified { .. }));

    let this_ok = site_by_owner(&rep, "this_ok").ok_or("this_ok")?;
    assert!(
        this_ok.accepted,
        "bounded receiver `this` must verify: {pairs:?}"
    );
    assert!(matches!(this_ok.budget, BudgetVerdict::Verified { .. }));

    let this_unb = site_by_owner(&rep, "this_unbounded").ok_or("this_unbounded")?;
    assert!(
        !this_unb.accepted,
        "unbounded receiver `this` must fail: {pairs:?}"
    );
    assert_eq!(
        this_unb.budget,
        BudgetVerdict::Refused(E_APPROX_UNBOUNDED_INPUT)
    );

    let decl_bad = site_by_owner(&rep, "decl_bad_method").ok_or("decl_bad_method")?;
    assert!(!decl_bad.accepted, "decl method param must fail: {pairs:?}");
    assert_eq!(
        decl_bad.budget,
        BudgetVerdict::Refused(E_APPROX_UNBOUNDED_INPUT)
    );

    let decl_ok = site_by_owner(&rep, "decl_this_ok").ok_or("decl_this_ok")?;
    assert!(
        decl_ok.accepted,
        "decl method `this` must verify: {pairs:?}"
    );
    assert!(matches!(decl_ok.budget, BudgetVerdict::Verified { .. }));

    let after = site_by_owner(&rep, "fn_after_method_refusal").ok_or("fn_after_method_refusal")?;
    assert_eq!(
        after.budget,
        BudgetVerdict::Refused(E_APPROX_BUDGET_EXCEEDED)
    );

    let free_this = site_by_owner(&rep, "free_this_warn").ok_or("free_this_warn")?;
    assert_eq!(free_this.budget, BudgetVerdict::NotChecked);

    let not_op = site_by_owner(&rep, "not_op_warn").ok_or("not_op_warn")?;
    assert_eq!(not_op.budget, BudgetVerdict::NotChecked);
    Ok(())
}

#[test]
fn p0_3_nested_cryptosafe_and_all_secret_control_flow_forms() -> TestRes {
    let src = r#"
fallible_secret(s: bool with secret()) -> f64 | #err = if s { #err } else { 1.0 };

cs_inner_decl(x: f64[1.0..=2.0]) -> f64 =
    @approx(relErr: 1e-4) { @cryptosafe local a = x * x; a };
cs_inner_annot(x: f64[1.0..=2.0]) -> f64 =
    @approx(relErr: 1e-4) { local _ = 0; @cryptosafe { x * x } };
cs_nested_facet(x: f64[1.0..=2.0]) -> f64 =
    @approx(relErr: 1e-4) (1.0 + (x with cryptosafe()));
cs_dead_ok(x: f64[1.0..=2.0]) -> f64 =
    @approx(absErr: 1e-4) (if false { x with cryptosafe() } else { x + 1.0 });

match_guard_sec(k: int, s: bool with secret(), y: f64[1.0..=2.0]) -> f64 =
    match k {
        n where s -> @approx(absErr: 1e-4) (y * y),
        _ -> y,
    };
and_sec(s: bool with secret(), y: f64[1.0..=2.0]) -> bool =
    s && ((@approx(absErr: 1e-4) (y * y)) > 0.0);
or_sec(s: bool with secret(), y: f64[1.0..=2.0]) -> bool =
    s || ((@approx(absErr: 1e-4) (y * y)) > 0.0);
parbool_sec(s: bool with secret(), y: f64[1.0..=2.0]) -> bool =
    s &&& ((@approx(absErr: 1e-4) (y * y)) > 0.0);
for_guard_sec(xs: [int], s: bool with secret(), y: f64[1.0..=2.0]) -> [f64] =
    for v in xs where s { @approx(absErr: 1e-4) (y * y) };
loop_while_sec(s: bool with secret(), y: f64[1.0..=2.0]) -> f64 {
    loop {
        while s;
        local _t = @approx(absErr: 1e-4) (y * y);
        break;
    };
    y
}
loop_until_sec(s: bool with secret(), y: f64[1.0..=2.0]) -> f64 {
    loop {
        until s;
        local _t = @approx(absErr: 1e-4) (y * y);
        break;
    };
    y
}
else_sec(s: bool with secret(), y: f64[1.0..=2.0]) -> f64 =
    fallible_secret(s) else #err -> @approx(absErr: 1e-4) (y * y);
"#;
    let rep = run(
        src,
        ApproxConfig {
            verify_budgets: false,
            check_secret_flows: true,
        },
    );
    let pairs = diag_pairs(&rep, src);

    for cs_owner in ["cs_inner_decl", "cs_inner_annot", "cs_nested_facet"] {
        assert!(
            pairs.contains(&(E_APPROX_CRYPTOSAFE.to_owned(), cs_owner.to_owned())),
            "missing E_APPROX_CRYPTOSAFE on `{cs_owner}`: {pairs:?}"
        );
    }
    assert_eq!(
        site_by_owner(&rep, "cs_dead_ok").map(|s| s.accepted),
        Some(true)
    );

    for ctrl_owner in [
        "match_guard_sec",
        "and_sec",
        "or_sec",
        "parbool_sec",
        "for_guard_sec",
        "loop_while_sec",
        "loop_until_sec",
        "else_sec",
    ] {
        assert!(
            pairs.contains(&(E_APPROX_SECRET_DEPENDENT.to_owned(), ctrl_owner.to_owned())),
            "missing E_APPROX_SECRET_DEPENDENT on `{ctrl_owner}`: {pairs:?}"
        );
    }
    Ok(())
}

#[test]
fn p0_4_non_numeric_types_div_overflow_underflow_dead_ops_and_oracle_int_nit() -> TestRes {
    let src = r#"
nonnum_str() -> Utf8String = @approx(relErr: 1e-4) "hello";
nonnum_atom() -> #err(int) = @approx(relErr: 1e-4) #err(1);
nonnum_bool_arr() -> [bool] = @approx(relErr: 1e-4) [true, false];
nonnum_str_arr() -> [Utf8String] = @approx(relErr: 1e-4) ["a", "b"];
nonnum_union(ok: bool) -> Utf8String | #err =
    @approx(relErr: 1e-4) (if ok { "a" } else { #err });

@approx(relErr: 1e308 / 1e-308)
div_overflow(x: f64[1.0..=2.0]) -> f64 = x * x;
@approx(relErr: 1.0 / 1e-3000)
div_underflow_inf(x: f64[1.0..=2.0]) -> f64 = x * x;
@approx(relErr: 1e-3000 / 0.0)
underflow_div_zero(x: f64[1.0..=2.0]) -> f64 = x * x;
@approx(relErr: 0.0 / 1e-3000)
zero_div_underflow(x: f64[1.0..=2.0]) -> f64 = x * x;
@approx(relErr: -1e-3000)
neg_underflow(x: f64[1.0..=2.0]) -> f64 = x * x;
@approx(relErr: 1e-3000 / -2.0)
underflow_div_neg(x: f64[1.0..=2.0]) -> f64 = x * x;
@approx(relErr: 1e-3000)
exact_underflow(n: int[1..=4]) -> int = n + 1;
@approx(relErr: 1e-3000 / 2.0)
underflow_div_pos(x: f64[1.0..=2.0]) -> f64 = x * x;

dead_matmul_bad(a: [f64], b: [f64], x: f64[1.0..=2.0]) -> f64 =
    @approx(relErr: 1e-4, strategy: #ozaki2) (if false { a.matmul(b)[0] } else { x * x });
infix_matmul_ok(a: [f64], b: [f64]) -> [f64] =
    @approx(relErr: 1e-12, strategy: #ozaki2) (a ~matmul~ b);
"#;
    let rep = run(
        src,
        ApproxConfig {
            verify_budgets: false,
            check_secret_flows: true,
        },
    );
    let pairs = diag_pairs(&rep, src);

    for (code, owner) in [
        (E_APPROX_NON_NUMERIC, "nonnum_str"),
        (E_APPROX_NON_NUMERIC, "nonnum_atom"),
        (E_APPROX_NON_NUMERIC, "nonnum_bool_arr"),
        (E_APPROX_NON_NUMERIC, "nonnum_str_arr"),
        (E_APPROX_NON_NUMERIC, "nonnum_union"),
        (E_APPROX_NONFINITE_TOLERANCE, "div_overflow"),
        (E_APPROX_NONFINITE_TOLERANCE, "div_underflow_inf"),
        (E_APPROX_NONFINITE_TOLERANCE, "underflow_div_zero"),
        (E_APPROX_ZERO_TOLERANCE, "zero_div_underflow"),
        (E_APPROX_NEGATIVE_TOLERANCE, "neg_underflow"),
        (E_APPROX_NEGATIVE_TOLERANCE, "underflow_div_neg"),
        (E_APPROX_BELOW_ROUNDOFF, "exact_underflow"),
        (E_APPROX_BELOW_ROUNDOFF, "underflow_div_pos"),
        (E_APPROX_STRATEGY_MISMATCH, "dead_matmul_bad"),
    ] {
        assert!(
            pairs.contains(&(code.to_owned(), owner.to_owned())),
            "missing {code} on `{owner}`: {pairs:?}"
        );
        assert_eq!(
            site_by_owner(&rep, owner).map(|s| s.accepted),
            Some(false),
            "{owner}"
        );
    }
    assert_eq!(
        site_by_owner(&rep, "infix_matmul_ok").map(|s| s.accepted),
        Some(true),
        "infix matmul must satisfy `#ozaki2`: {pairs:?}"
    );

    // Oracle strict single-minus `int:` token nit.
    assert_eq!(parse_canonical_float_token("int:--42"), None);
    assert_eq!(parse_canonical_float_token("int:-"), None);
    Ok(())
}

#[test]
fn p0_3r_post_test_loops_parbool_siblings_and_local_fn_cryptosafe() -> TestRes {
    let src = r#"
post_until_local(s: bool with secret(), y: f64[1.0..=2.0]) -> f64 {
    loop {
        local _t = @approx(absErr: 1e-4) (y * y);
        until s;
    };
    y
}
post_until_state(s: bool with secret(), y: f64[1.0..=2.0]) -> f64 {
    loop {
        initial acc = y;
        acc' = @approx(absErr: 1e-4) (acc * y);
        until s;
    };
    y
}
mid_while_after_approx(s: bool with secret(), y: f64[1.0..=2.0]) -> f64 {
    loop {
        local _t = @approx(absErr: 1e-4) (y * y);
        while s;
        break;
    };
    y
}
post_until_clean_ok(y: f64[1.0..=2.0]) -> f64 {
    loop {
        local _t = @approx(absErr: 1e-4) (y * y);
        until true;
    };
    y
}
parbool_middle_sec(s: bool with secret(), y: f64[1.0..=2.0]) -> bool =
    true &&& s &&& ((@approx(absErr: 1e-4) (y * y)) > 0.0);
parbool_trailing_sec(s: bool with secret(), y: f64[1.0..=2.0]) -> bool =
    ((@approx(absErr: 1e-4) (y * y)) > 0.0) &&& s;
parbool_two_sec(s1: bool with secret(), s2: bool with secret(), y: f64[1.0..=2.0]) -> bool =
    s1 &&& (((@approx(absErr: 1e-4) (y * y)) > 0.0) && s2);
parbool_cache_reuse(s: bool with secret(), y: f64[1.0..=2.0]) -> bool =
    ((@approx(absErr: 1e-4) (y * y)) > 0.0) ||| ((@approx(absErr: 1e-4) (y * y)) > 0.0) ||| s;
parbool_self_taint_ok(s: bool with secret(), y: f64[1.0..=2.0]) -> bool =
    true &&& (((@approx(absErr: 1e-4) (y * y)) > 0.0) && s);
parbool_clean_ok(y: f64[1.0..=2.0]) -> bool =
    true &&& ((@approx(absErr: 1e-4) (y * y)) > 0.0);
cs_local_fn(x: f64[1.0..=2.0]) -> f64 =
    @approx(relErr: 1e-4) {
        h(v: f64) -> f64 = @cryptosafe { v * v };
        h(x)
    };
"#;
    let rep = run(
        src,
        ApproxConfig {
            verify_budgets: false,
            check_secret_flows: true,
        },
    );
    let pairs = diag_pairs(&rep, src);

    for bad_owner in [
        "post_until_local",
        "post_until_state",
        "mid_while_after_approx",
        "parbool_middle_sec",
        "parbool_trailing_sec",
        "parbool_two_sec",
        "parbool_cache_reuse",
    ] {
        assert!(
            pairs.contains(&(E_APPROX_SECRET_DEPENDENT.to_owned(), bad_owner.to_owned())),
            "missing E_APPROX_SECRET_DEPENDENT on `{bad_owner}`: {pairs:?}"
        );
        assert_eq!(
            site_by_owner(&rep, bad_owner).map(|s| s.accepted),
            Some(false),
            "{bad_owner}"
        );
    }

    for ok_owner in [
        "post_until_clean_ok",
        "parbool_self_taint_ok",
        "parbool_clean_ok",
    ] {
        assert_eq!(
            site_by_owner(&rep, ok_owner).map(|s| s.accepted),
            Some(true),
            "false positive on `{ok_owner}`: {pairs:?}"
        );
    }

    assert!(
        pairs.contains(&(E_APPROX_CRYPTOSAFE.to_owned(), "cs_local_fn".to_owned())),
        "missing E_APPROX_CRYPTOSAFE on `cs_local_fn`: {pairs:?}"
    );
    assert_eq!(
        site_by_owner(&rep, "cs_local_fn").map(|s| s.accepted),
        Some(false)
    );
    Ok(())
}
