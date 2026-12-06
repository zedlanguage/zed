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
    E_APPROX_SECRET_DEPENDENT, E_APPROX_STRATEGY_MISMATCH, E_APPROX_UNVERIFIED_BUDGET,
    E_APPROX_ZERO_TOLERANCE, check_unit_approx_with_config, parse_canonical_float_token,
};
use zed_check::error_bounds::{
    E_APPROX_BUDGET_EXCEEDED, E_APPROX_SINGULARITY, E_APPROX_UNBOUNDED_INPUT,
};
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

#[test]
fn r6_r1_u6_top_level_approx_and_fail_closed_unverified_budgets() -> TestRes {
    // 1. Exact B4 reproducer: top-level `Decl::Bind` referencing unbounded `x` and dividing by `x - x`.
    let b4_unb = r#"
x: f64 = 1.0;
@approx(absErr: 1e-30)
y: f64 = (x + 1.0) / (x - x);
"#;
    let r_unb = run(b4_unb, ApproxConfig::default());
    assert!(r_unb.has_errors(), "top-level B4 reproducer must fail");
    assert_eq!(r_unb.sites.len(), 1);
    assert!(!r_unb.sites[0].accepted);
    assert_eq!(
        r_unb.sites[0].budget,
        BudgetVerdict::Refused(E_APPROX_UNBOUNDED_INPUT)
    );

    // 2. Bounded top-level `Decl::Bind` singularity (`(bx + 1.0) / (bx - bx)`) -> `E_APPROX_SINGULARITY`.
    let b4_sing = r#"
bx: f64[1.0..=1.0] = 1.0;
@approx(absErr: 1e-30)
by: f64 = (bx + 1.0) / (bx - bx);
"#;
    let r_sing = run(b4_sing, ApproxConfig::default());
    assert_eq!(
        r_sing.sites[0].budget,
        BudgetVerdict::Refused(E_APPROX_SINGULARITY)
    );
    assert!(!r_sing.sites[0].accepted);

    // 3. Bounded top-level `Decl::Bind` exceeding budget -> `E_APPROX_BUDGET_EXCEEDED`.
    let b4_tight = r#"
tx: f64[-0.5..=0.5] = 0.25;
@approx(absErr: 1e-30)
ty: f64 = ((tx + 0.5) * tx - 0.25) * tx + 1.0;
"#;
    let r_tight = run(b4_tight, ApproxConfig::default());
    assert_eq!(
        r_tight.sites[0].budget,
        BudgetVerdict::Refused(E_APPROX_BUDGET_EXCEEDED)
    );
    assert!(!r_tight.sites[0].accepted);

    // 4. Valid top-level `Decl::Bind`, `Decl::Expr`, `Decl::IndexedDef`, `Decl::Push` verify cleanly.
    let top_ok = r#"
bx: f64[0.0..=1.0] = 0.5;
@approx(absErr: 1e-12)
good_bind: f64 = bx * bx + 1.0;
@approx(absErr: 1e-12) (2.0 * 3.0);
@approx(absErr: 1e-12)
tbl[i in 0..<2] = 1.0 + 2.0;
@approx(absErr: 1e-12)
out_buf[0] <- 1.0 + 2.0;
"#;
    let r_ok = run(top_ok, ApproxConfig::default());
    assert!(!r_ok.has_errors(), "unexpected diags: {:?}", r_ok.diags);
    assert_eq!(r_ok.sites.len(), 4);
    for s in &r_ok.sites {
        assert!(
            s.accepted && matches!(s.budget, BudgetVerdict::Verified { .. }),
            "{s:?}"
        );
    }

    // 5. Top-level `Decl::Expr` / `Decl::IndexedDef` / `Decl::Push` singularities fail closed.
    let top_bad = r#"
@approx(absErr: 1e-12) (1.0 / (1.0 - 1.0));
@approx(absErr: 1e-12)
tbl[i in 0..<2] = 1.0 / (1.0 - 1.0);
@approx(absErr: 1e-12)
out_buf[0] <- 1.0 / (1.0 - 1.0);
"#;
    let r_top_bad = run(top_bad, ApproxConfig::default());
    assert_eq!(r_top_bad.sites.len(), 3);
    for s in &r_top_bad.sites {
        assert!(
            !s.accepted && s.budget == BudgetVerdict::Refused(E_APPROX_SINGULARITY),
            "{s:?}"
        );
    }

    // 6. Unknown carrier / unlowerable site fails closed with `E_APPROX_UNVERIFIED_BUDGET` when `verify_budgets: true`.
    let unv_src = r#"
@approx(absErr: 1e-6)
unk_top = unknown_ext_var;
"#;
    let r_unv = run(unv_src, ApproxConfig::default());
    assert!(r_unv.has_code(E_APPROX_UNVERIFIED_BUDGET));
    assert!(!r_unv.sites[0].accepted);
    assert_eq!(r_unv.sites[0].budget, BudgetVerdict::NotChecked);

    let r_unv_off = run(
        unv_src,
        ApproxConfig {
            verify_budgets: false,
            check_secret_flows: true,
        },
    );
    assert!(!r_unv_off.has_errors(), "{:?}", r_unv_off.diags);
    assert!(r_unv_off.sites[0].accepted);
    Ok(())
}

#[test]
fn r6_r2_u5_indexed_def_keys_and_boundaries_approx_audited() -> TestRes {
    // 1. Top-level `Decl::IndexedDef` boundary value & boundary key & domain key `@approx` sites.
    let top_boundary_bad = r#"
x: f64[0.0..=1.0] = 0.5;
tbl[i in 0..<4] = 1.0 with tbl[0] = @approx(absErr: 1e-30) ((x + 1.0) / (x - x));
"#;
    let r_tb = run(top_boundary_bad, ApproxConfig::default());
    assert_eq!(
        r_tb.sites.len(),
        1,
        "boundary `@approx` in top-level Decl::IndexedDef must be audited: {:?}",
        r_tb.diags
    );
    assert!(
        r_tb.has_errors() && !r_tb.sites[0].accepted,
        "boundary singularity must fail closed: {:?}",
        r_tb.sites
    );

    let top_key_bad = r#"
x: f64[0.0..=1.0] = 0.5;
tbl_k[i in 0..<(@approx(absErr: 1e-30) ((x + 1.0) / (x - x)))] = 1.0
    with tbl_k[@approx(absErr: 1e-30) ((x + 1.0) / (x - x))] = 0.0;
"#;
    let r_tk = run(top_key_bad, ApproxConfig::default());
    assert_eq!(
        r_tk.sites.len(),
        2,
        "domain key and boundary key `@approx` in top-level Decl::IndexedDef must both be audited: {:?}",
        r_tk.sites
    );
    assert!(
        r_tk.sites.iter().all(|s| !s.accepted),
        "all key singularities must fail closed: {:?}",
        r_tk.sites
    );

    // 2. Function-local `Stmt::IndexedDef` boundary value, boundary key, domain key, and
    // `Stmt::Initial` indexed key `@approx` sites.
    let local_bad = r#"
f(x: f64[0.0..=1.0]) -> f64 {
    tbl[i in 0..<(@approx(absErr: 1e-30) ((x + 1.0) / (x - x)))] = 1.0
        with tbl[@approx(absErr: 1e-30) ((x + 1.0) / (x - x))] =
            @approx(absErr: 1e-30) ((x + 1.0) / (x - x));
    local lp = loop {
        initial acc[@approx(absErr: 1e-30) ((x + 1.0) / (x - x))] = 0.0;
        while false;
        acc' = acc;
    };
    1.0
}
"#;
    let r_loc = run(local_bad, ApproxConfig::default());
    assert_eq!(
        r_loc.sites.len(),
        4,
        "local Stmt::IndexedDef keys/boundaries + Stmt::Initial key must all be audited: {:?}",
        r_loc.sites
    );
    assert!(
        r_loc.sites.iter().all(|s| !s.accepted),
        "all local key/boundary singularities must fail closed: {:?}",
        r_loc.sites
    );

    // 3. Positive control: verified `@approx` in top-level and local `IndexedDef` boundary passes.
    let ok_src = r#"
x: f64[0.0..=1.0] = 0.5;
tbl_ok[i in 0..<4] = 1.0 with tbl_ok[0] = @approx(absErr: 1e-12) (x * x + 1.0);
f_ok(y: f64[0.0..=1.0]) -> f64 {
    loc[i in 0..<2] = 1.0 with loc[0] = @approx(absErr: 1e-12) (y * y + 1.0);
    1.0
}
"#;
    let r_ok = run(ok_src, ApproxConfig::default());
    assert!(!r_ok.has_errors(), "unexpected diags: {:?}", r_ok.diags);
    assert_eq!(r_ok.sites.len(), 2);
    assert!(
        r_ok.sites
            .iter()
            .all(|s| s.accepted && matches!(s.budget, BudgetVerdict::Verified { .. })),
        "{:?}",
        r_ok.sites
    );
    Ok(())
}
