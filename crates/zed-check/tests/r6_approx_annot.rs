//! Unit tests for `R6-01b/approx-annot` (`zed_check::approx`): `@approx`
//! argument validation, carrier-dependent roundoff checks, composition with
//! `@cryptosafe`, `#secret`, purity, `Fixed`/`Quant`/strict targets, strategy
//! applicability, dead-branch exclusion, nested declarations, static budget
//! bridging, `O(1)` site lookups, and the exact reference oracle.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::approx::{
    ApproxAnnotSpec, ApproxConfig, ApproxOracleVerdict, ApproxPreferHint, ApproxReport,
    ApproxSiteKind, ApproxStrategy, BudgetVerdict, E_APPROX_BELOW_ROUNDOFF, E_APPROX_CRYPTOSAFE,
    E_APPROX_DUPLICATE_PARAM, E_APPROX_IMPURE, E_APPROX_MISSING_TOLERANCE,
    E_APPROX_NEGATIVE_TOLERANCE, E_APPROX_NON_NUMERIC, E_APPROX_NONCONST_TOLERANCE,
    E_APPROX_NONFINITE_TOLERANCE, E_APPROX_POSITIONAL_ARG, E_APPROX_SECRET_DEPENDENT,
    E_APPROX_STRATEGY_MISMATCH, E_APPROX_STRICT_CONFLICT, E_APPROX_TARGET_CONFLICT,
    E_APPROX_UNKNOWN_PARAM, E_APPROX_UNKNOWN_PREFER, E_APPROX_UNKNOWN_STRATEGY,
    E_APPROX_UNVERIFIED_BUDGET, E_APPROX_ZERO_TOLERANCE, OracleFailure, OracleValue,
    W_APPROX_PREFER_UNSATISFIABLE, check_approx_oracle, check_unit_approx,
    check_unit_approx_with_config, parse_canonical_float_token, total_order_key_f32,
    total_order_key_f64,
};
use zed_check::error_bounds::{E_APPROX_BUDGET_EXCEEDED, E_APPROX_UNBOUNDED_INPUT, NumericCarrier};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{FileId, Span};

type TestRes = Result<(), Box<dyn Error>>;

struct Checked {
    report: ApproxReport,
    parsed: zed_syntax::ParseOutput,
}

fn run(src: &str, config: ApproxConfig) -> Checked {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let report = check_unit_approx_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        config,
    );
    Checked { report, parsed }
}

const NO_BUDGET: ApproxConfig = ApproxConfig {
    verify_budgets: false,
    check_secret_flows: true,
};

/// Name of the top-level declaration whose line precedes `offset`.
fn enclosing_decl(src: &str, offset: u32) -> String {
    let end = usize::try_from(offset).unwrap_or(usize::MAX).min(src.len());
    let mut name = String::new();
    for line in src[..end].lines() {
        let first = line.chars().next();
        if first.is_some_and(|c| c.is_ascii_alphabetic()) {
            name = line
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
        }
    }
    name
}

/// `(code, owner)` for every diagnostic (owner = next declaration after the span).
fn diag_pairs(report: &ApproxReport, src: &str) -> Vec<(String, String)> {
    report
        .diags
        .as_slice()
        .iter()
        .map(|d| {
            let start = usize::try_from(d.primary_span().map_or(0, |s| s.start.0)).unwrap_or(0);
            let line_start = src[..start].rfind('\n').map_or(0, |i| i + 1);
            let line_end = src[start..].find('\n').map_or(src.len(), |i| i + start);
            // Column-0 `@approx(...)` lines annotate the declaration on the next line.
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

fn site_accepted(report: &ApproxReport, owner: &str) -> Option<bool> {
    report
        .sites
        .iter()
        .find(|s| s.owner == owner)
        .map(|s| s.accepted)
}

fn rat(n: i64, d: i64) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(n), Int::from(d))?)
}

const VALIDATION_SRC: &str = r#"
@approx(relErr: 1e-4, relErr: 1e-3)
dup(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(rel: 1e-4)
unk(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(1e-4)
pos(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr:)
punned(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: -1e-4)
neg(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 1.0 / 0.0)
inftol(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(absErr: 0.0 / 0.0)
nantol(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 1e400)
hugetol(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: -inf)
neginf(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 0.0)
zeroonly(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 0, absErr: 0)
zeroboth(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(prefer: #fast)
missing(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: k)
nonconst(x: f64[0.0..=1.0], k: f64) -> f64 = x * x;
@approx(relErr: 1e-4, prefer: #turbo)
badprefer(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 1e-4, strategy: 3)
badstrategy(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 1e-20)
below64(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 1e-9)
below32(x: f32[0.0..=1.0]) -> f32 = x * x;
@approx(absErr: 1e-400)
belowabs(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 0.0, absErr: 1e-6)
zerocompanion(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 1e-4f32, prefer: #speed, strategy: #auto)
suffixok(x: f32[0.0..=1.0]) -> f32 = x * x;
@approx(absErr: 0x1, relErr: 1/1024)
hexok(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(absErr: 1.5e-3bf16, relErr: 25e-3r)
lexok(x: f64[0.0..=1.0]) -> f64 = x * x;
"#;

#[test]
fn argument_validation_rejects_every_malformed_budget_with_closed_repairs() -> TestRes {
    let c = run(VALIDATION_SRC, NO_BUDGET);
    let pairs = diag_pairs(&c.report, VALIDATION_SRC);
    let expect = [
        (E_APPROX_DUPLICATE_PARAM, "dup"),
        (E_APPROX_UNKNOWN_PARAM, "unk"),
        (E_APPROX_POSITIONAL_ARG, "pos"),
        (E_APPROX_POSITIONAL_ARG, "punned"),
        (E_APPROX_NEGATIVE_TOLERANCE, "neg"),
        (E_APPROX_NONFINITE_TOLERANCE, "inftol"),
        (E_APPROX_NONFINITE_TOLERANCE, "nantol"),
        (E_APPROX_NONFINITE_TOLERANCE, "hugetol"),
        (E_APPROX_NONFINITE_TOLERANCE, "neginf"),
        (E_APPROX_ZERO_TOLERANCE, "zeroonly"),
        (E_APPROX_ZERO_TOLERANCE, "zeroboth"),
        (E_APPROX_MISSING_TOLERANCE, "missing"),
        (E_APPROX_NONCONST_TOLERANCE, "nonconst"),
        (E_APPROX_UNKNOWN_PREFER, "badprefer"),
        (E_APPROX_UNKNOWN_STRATEGY, "badstrategy"),
        (E_APPROX_BELOW_ROUNDOFF, "below64"),
        (E_APPROX_BELOW_ROUNDOFF, "below32"),
        (E_APPROX_BELOW_ROUNDOFF, "belowabs"),
    ];
    for (code, owner) in expect {
        assert!(
            pairs.contains(&(code.to_owned(), owner.to_owned())),
            "missing {code} on `{owner}`: {pairs:?}"
        );
        assert_eq!(site_accepted(&c.report, owner), Some(false), "{owner}");
    }
    for ok in ["zerocompanion", "suffixok", "hexok", "lexok"] {
        assert_eq!(site_accepted(&c.report, ok), Some(true), "{ok}: {pairs:?}");
        assert!(!pairs.iter().any(|(_, o)| o == ok), "{ok}: {pairs:?}");
    }
    // Repairs: duplicate removal, renamed parameter, magnitude for negative budgets.
    let docs = c.report.diags.as_slice();
    for code in [
        E_APPROX_DUPLICATE_PARAM,
        E_APPROX_UNKNOWN_PARAM,
        E_APPROX_NEGATIVE_TOLERANCE,
    ] {
        let d = docs
            .iter()
            .find(|d| d.code.as_str() == code)
            .ok_or("missing diag")?;
        assert!(!d.repairs.is_empty(), "{code} must offer a repair");
    }
    let zc = c
        .report
        .sites
        .iter()
        .find(|s| s.owner == "zerocompanion")
        .and_then(|s| s.spec.clone())
        .ok_or("zerocompanion spec")?;
    assert_eq!(zc.rel_err, None);
    assert_eq!(zc.abs_err, Some(rat(1, 1_000_000)?));
    let lex = c
        .report
        .sites
        .iter()
        .find(|s| s.owner == "lexok")
        .and_then(|s| s.spec.clone())
        .ok_or("lexok spec")?;
    assert_eq!(lex.abs_err, Some(rat(3, 2000)?));
    assert_eq!(lex.rel_err, Some(rat(1, 40)?));
    let sx = c
        .report
        .sites
        .iter()
        .find(|s| s.owner == "suffixok")
        .and_then(|s| s.spec.clone())
        .ok_or("suffixok spec")?;
    assert_eq!(sx.prefer, Some(ApproxPreferHint::Speed));
    assert_eq!(sx.strategy, Some(ApproxStrategy::Auto));
    Ok(())
}

const COMPOSITION_SRC: &str = r#"
@cryptosafe
csfn(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-4) (x * x);
cslocal(x: f64[0.0..=1.0]) -> f64 = @cryptosafe @approx(relErr: 1e-4) (x * x);
csfacet(x: f64[0.0..=1.0]) -> f64 = (@approx(relErr: 1e-4) (x * x)) with cryptosafe();
secretdep(k: f64 with secret()) -> f64 = @approx(relErr: 1e-4) (k * 2.0);
@approx(relErr: 1e-4)
secretfn(k: f64 with secret()) -> f64 = k * 3.0;
impure() -> f64 = @approx(relErr: 1e-4) (f64(now()) * 2.0);
nonnum(a: bool) -> bool = @approx(relErr: 1e-4) (a && true);
@approx(relErr: 1e-4)
strictret(x: f64[0.0..=1.0]) -> f64 with precision(#ieee) = x * x;
@approx(relErr: 1e-4)
strictinexact(x: f64[0.0..=1.0]) -> f64 with inexact(false) = x * x;
@approx(absErr: 1e-3, prefer: #f16)
fixedtarget(x: f64[0.0..=1.0]) -> Fixed(intBits: 4, fracBits: 12) = x * x;
@approx(absErr: 1e-3, prefer: #fixed)
quanttarget(x: f32[0.0..=1.0]) -> Quant(elem: #i8) = x * x;
@approx(relErr: 1e-4, strategy: #strassen)
strassenscalar(x: f64[0.0..=1.0]) -> f64 = x * x;
ozakif32(a: [f32], b: [f32]) -> [f32] = @approx(relErr: 1e-4, strategy: #ozaki2) a.matmul(b);
newtonexp(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-4, strategy: #newton) exp(x);
cordicdiv(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-4, strategy: #cordic) (1.0 / x);
polyarith(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-4, strategy: #lut) (x * x);
quantnoformat(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-2, strategy: #quantize) (x * x);
tf32ok(a: [f32], b: [f32]) -> [f32] = @approx(relErr: 1e-3, strategy: #tf32) a.matmul(b);
ozakiok(a: [f64], b: [f64]) -> [f64] = @approx(relErr: 1e-12, strategy: #ozaki2) a.matmul(b);
newtonok(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-6, strategy: #newton) sqrt(x);
cordicok(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-6, strategy: #cordic) sin(x);
quantok(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-1, prefer: #i8, strategy: #quantize) (x * x);
preferwarn(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-6, prefer: #bf16) (x * x);
deadsite(x: f64[0.0..=1.0]) -> f64 = if false { @approx(relErr: -1.0) (x * x) } else { x };
nested(x: f64[0.0..=1.0]) -> f64 {
    inner(y: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-5) (y * y);
    @approx(relErr: 1e-5) local z = x * x;
    @doc("plain") w = z;
    local f = (q: f64 = 0.5) -> @approx(relErr: 1e-5) (q * q);
    inner(w) + f(w)
}
@approx(relErr: 1e-4)
type Bad = f64;
@approx(relErr: 1e-4) topbind = 2.0 * 3.0;
"#;

#[test]
fn composition_rules_cryptosafe_secret_purity_targets_strategies_and_dead_branches() -> TestRes {
    let c = run(COMPOSITION_SRC, NO_BUDGET);
    let pairs = diag_pairs(&c.report, COMPOSITION_SRC);
    let expect = [
        (E_APPROX_CRYPTOSAFE, "csfn"),
        (E_APPROX_CRYPTOSAFE, "cslocal"),
        (E_APPROX_CRYPTOSAFE, "csfacet"),
        (E_APPROX_SECRET_DEPENDENT, "secretdep"),
        (E_APPROX_SECRET_DEPENDENT, "secretfn"),
        (E_APPROX_IMPURE, "impure"),
        (E_APPROX_NON_NUMERIC, "nonnum"),
        (E_APPROX_STRICT_CONFLICT, "strictret"),
        (E_APPROX_STRICT_CONFLICT, "strictinexact"),
        (E_APPROX_TARGET_CONFLICT, "fixedtarget"),
        (E_APPROX_TARGET_CONFLICT, "quanttarget"),
        (E_APPROX_STRATEGY_MISMATCH, "strassenscalar"),
        (E_APPROX_STRATEGY_MISMATCH, "ozakif32"),
        (E_APPROX_STRATEGY_MISMATCH, "newtonexp"),
        (E_APPROX_STRATEGY_MISMATCH, "cordicdiv"),
        (E_APPROX_STRATEGY_MISMATCH, "polyarith"),
        (E_APPROX_STRATEGY_MISMATCH, "quantnoformat"),
        (E_APPROX_NON_NUMERIC, "type"),
        (W_APPROX_PREFER_UNSATISFIABLE, "preferwarn"),
    ];
    for (code, owner) in expect {
        assert!(
            pairs.contains(&(code.to_owned(), owner.to_owned())),
            "missing {code} on `{owner}`: {pairs:?}"
        );
    }
    for ok in [
        "tf32ok",
        "ozakiok",
        "newtonok",
        "cordicok",
        "quantok",
        "preferwarn",
        "inner",
        "nested",
    ] {
        assert_eq!(site_accepted(&c.report, ok), Some(true), "{ok}: {pairs:?}");
    }
    // Top-level `type` rejected; top-level numeric bind accepted.
    let top: Vec<bool> = c
        .report
        .sites
        .iter()
        .filter(|s| s.owner == "<top>")
        .map(|s| s.accepted)
        .collect();
    assert_eq!(top, vec![false, true]);
    assert!(
        !pairs.iter().any(|(_, o)| o == "deadsite"),
        "dead branch must be excluded: {pairs:?}"
    );
    assert!(site_accepted(&c.report, "deadsite").is_none());
    // Nested block decl, annotated local bind, and lambda body sites all recorded.
    let nested_sites = c
        .report
        .sites
        .iter()
        .filter(|s| s.owner == "nested")
        .count();
    assert_eq!(nested_sites, 2, "{:?}", c.report.sites);
    // Cryptosafe flag recorded; secret checks can be disabled.
    let cs = c
        .report
        .sites
        .iter()
        .find(|s| s.owner == "csfn")
        .ok_or("csfn")?;
    assert!(cs.in_cryptosafe && !cs.accepted);
    let lax = run(
        COMPOSITION_SRC,
        ApproxConfig {
            verify_budgets: false,
            check_secret_flows: false,
        },
    );
    assert_eq!(site_accepted(&lax.report, "secretdep"), Some(true));
    // `O(1)` lookups by expression and declaration.
    for site in &c.report.sites {
        match site.kind {
            ApproxSiteKind::Expr(e) => {
                assert_eq!(
                    c.report.site_for_expr(e).map(|s| &s.owner),
                    Some(&site.owner)
                );
            }
            ApproxSiteKind::Decl(d) => {
                assert_eq!(
                    c.report.site_for_decl(d).map(|s| &s.owner),
                    Some(&site.owner)
                );
            }
        }
    }
    assert!(
        c.report
            .site_for_expr(zed_syntax::ast::ExprId(u32::MAX))
            .is_none()
    );
    assert!(c.report.has_errors() && c.report.accepted_count() >= 9);
    assert!(c.report.has_code(E_APPROX_CRYPTOSAFE) && !c.report.has_code("E_NOPE"));
    assert!(!c.parsed.top_decls.is_empty());
    Ok(())
}

const BUDGET_SRC: &str = r#"
@approx(absErr: 1e-12, relErr: 1e-12)
horner(x: f64[-0.5..=0.5]) -> f64 = ((x + 0.5) * x - 0.25) * x + 1.0;
@approx(absErr: 1e-30)
tight(x: f64[-0.5..=0.5]) -> f64 = ((x + 0.5) * x - 0.25) * x + 1.0;
@approx(relErr: 1e-6)
unbounded(x: f64) -> f64 = x * x + 1.0;
@approx(relErr: 1e-6)
unsupported(xs: [f64]) -> [f64] = xs.map(v -> v + 1.0);
"#;

#[test]
fn declaration_budgets_bridge_to_symbolic_taylor_verification() -> TestRes {
    let c = run(BUDGET_SRC, ApproxConfig::default());
    let pairs = diag_pairs(&c.report, BUDGET_SRC);
    let horner = c
        .report
        .sites
        .iter()
        .find(|s| s.owner == "horner")
        .ok_or("horner")?;
    assert!(
        matches!(horner.budget, BudgetVerdict::Verified { .. }),
        "{:?} {pairs:?}",
        horner.budget
    );
    assert!(horner.accepted && horner.carrier == Some(NumericCarrier::F64));
    let tight = c
        .report
        .sites
        .iter()
        .find(|s| s.owner == "tight")
        .ok_or("tight")?;
    assert_eq!(
        tight.budget,
        BudgetVerdict::Refused(E_APPROX_BUDGET_EXCEEDED)
    );
    assert!(!tight.accepted);
    let unb = c
        .report
        .sites
        .iter()
        .find(|s| s.owner == "unbounded")
        .ok_or("unbounded")?;
    assert_eq!(unb.budget, BudgetVerdict::Refused(E_APPROX_UNBOUNDED_INPUT));
    let uns = c
        .report
        .sites
        .iter()
        .find(|s| s.owner == "unsupported")
        .ok_or("uns")?;
    assert_eq!(uns.budget, BudgetVerdict::NotChecked);
    assert!(
        !uns.accepted,
        "unverified budget must fail closed: {pairs:?}"
    );
    assert!(
        pairs.contains(&(
            E_APPROX_UNVERIFIED_BUDGET.to_owned(),
            "unsupported".to_owned()
        )),
        "expected E_APPROX_UNVERIFIED_BUDGET on `unsupported`: {pairs:?}"
    );
    // Default entry point equals the default configuration.
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source_with_config(
        FileId(0),
        BUDGET_SRC,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    let d = check_unit_approx(&p.arena, &p.top_decls, &r, &t, &interner);
    assert_eq!(d.sites, c.report.sites);
    Ok(())
}

fn spec(rel: Option<Rat>, abs: Option<Rat>) -> ApproxAnnotSpec {
    ApproxAnnotSpec {
        rel_err: rel,
        abs_err: abs,
        prefer: None,
        strategy: None,
        span: Span::synthetic(),
    }
}

#[test]
fn reference_oracle_exact_budget_and_ieee_special_values() -> TestRes {
    let s = spec(Some(rat(1, 1000)?), Some(rat(1, 1_000_000)?));
    let y = OracleValue::from_rat(rat(2, 1)?);
    // |2.002 - 2| = 0.002 <= 1e-6 + 1e-3 * 2 = 0.002001 -> pass.
    let v = OracleValue::from_rat(rat(1001, 500)?);
    assert!(check_approx_oracle(&v, &y, &s).is_pass());
    // 2.0021 breaches.
    let bad = OracleValue::from_rat(rat(20021, 10000)?);
    match check_approx_oracle(&bad, &y, &s) {
        ApproxOracleVerdict::Fail {
            failure,
            error,
            allowed,
        } => {
            assert_eq!(failure, OracleFailure::BudgetBreach);
            assert_eq!(error, Some(rat(21, 10000)?));
            assert_eq!(allowed, rat(2001, 1_000_000)?);
        }
        other => return Err(format!("expected breach, got {other:?}").into()),
    }
    let nan = OracleValue::from_f64(f64::NAN);
    let pinf = OracleValue::from_f64(f64::INFINITY);
    let ninf = OracleValue::from_f32(f32::NEG_INFINITY);
    let pz = OracleValue::from_f64(0.0);
    let nz = OracleValue::from_f64(-0.0);
    let cases = [
        (&nan, &nan, None),
        (&pz, &nan, Some(OracleFailure::NanMismatch)),
        (&pinf, &pinf, None),
        (&ninf, &pinf, Some(OracleFailure::InfinityMismatch)),
        (&pz, &pz, None),
        (&nz, &pz, Some(OracleFailure::SignedZeroMismatch)),
        (&v, &nz, Some(OracleFailure::SignedZeroMismatch)),
        (&nan, &y, Some(OracleFailure::NonFiniteResult)),
        (&pinf, &y, Some(OracleFailure::NonFiniteResult)),
    ];
    for (approx, exact, want) in cases {
        let got = check_approx_oracle(approx, exact, &s);
        match (want, got) {
            (None, ApproxOracleVerdict::Pass { error, .. }) => assert!(error.is_zero()),
            (Some(f), ApproxOracleVerdict::Fail { failure, .. }) => assert_eq!(failure, f),
            (w, g) => return Err(format!("{approx:?} vs {exact:?}: want {w:?}, got {g:?}").into()),
        }
    }
    // Zero approximation of a finite reference uses |y| as the error.
    let tiny = OracleValue::from_rat(rat(1, 10_000_000)?);
    assert!(check_approx_oracle(&pz, &tiny, &s).is_pass());
    // Pure relative budget: allowed scales with |y|; negative references use magnitude.
    let rel_only = spec(Some(rat(1, 100)?), None);
    let yneg = OracleValue::from_f64(-100.0);
    assert!(check_approx_oracle(&OracleValue::from_f64(-100.5), &yneg, &rel_only).is_pass());
    assert!(!check_approx_oracle(&OracleValue::from_f64(-102.0), &yneg, &rel_only).is_pass());
    assert_eq!(rel_only.allowed_error(&rat(-100, 1)?), rat(1, 1)?);
    assert!(matches!(
        rel_only.precision(),
        zed_check::inexact::PrecisionLevel::Approx(_)
    ));
    // Canonical kernel tokens and totalOrder keys.
    assert_eq!(
        parse_canonical_float_token(&format!("f64:0x{:016x}", 1.5f64.to_bits())),
        Some(OracleValue::from_rat(rat(3, 2)?))
    );
    assert_eq!(
        parse_canonical_float_token(&format!("f32:0x{:08x}", (-0.25f32).to_bits())),
        Some(OracleValue::from_rat(rat(-1, 4)?))
    );
    assert_eq!(
        parse_canonical_float_token("int:-42"),
        Some(OracleValue::from_rat(rat(-42, 1)?))
    );
    assert_eq!(
        parse_canonical_float_token("int:0"),
        Some(OracleValue::Zero { negative: false })
    );
    for bad_tok in ["int:", "int:4x", "f64:0xzz", "f32:0xzz", "str:x"] {
        assert_eq!(parse_canonical_float_token(bad_tok), None, "{bad_tok}");
    }
    let order64 = [
        f64::NEG_INFINITY,
        -1.0,
        -0.0,
        0.0,
        1.0,
        f64::INFINITY,
        f64::NAN,
    ];
    for w in order64.windows(2) {
        assert!(total_order_key_f64(w[0].to_bits()) < total_order_key_f64(w[1].to_bits()));
    }
    assert!(
        total_order_key_f64((-f64::NAN).to_bits())
            < total_order_key_f64(f64::NEG_INFINITY.to_bits())
    );
    let order32 = [f32::NEG_INFINITY, -2.0, -0.0, 0.0, 3.0, f32::INFINITY];
    for w in order32.windows(2) {
        assert!(total_order_key_f32(w[0].to_bits()) < total_order_key_f32(w[1].to_bits()));
    }
    Ok(())
}

const SOUNDNESS_SRC: &str = r#"
type AudioSample = Fixed(intBits: 1, fracBits: 15);
type WeightInt8 = Quant(elem: #i8);

// Design §4 expression-level examples verified directly through Taylor analysis.
biquad_step(x: f32[-1.0..=1.0], a1: f32[-2.0..=2.0], s1: f32[-4.0..=4.0]) -> f32 =
    @approx(absErr: 1e-4, prefer: #fixed) (x - a1 * s1);
expr_tight(x: f64[-0.5..=0.5]) -> f64 =
    @approx(absErr: 1e-30) (((x + 0.5) * x - 0.25) * x + 1.0);
@approx(absErr: 1e-30, prefer: #speed)
decl_speed_tight(x: f64[-0.5..=0.5]) -> f64 =
    ((x + 0.5) * x - 0.25) * x + 1.0;
@approx(relErr: 0.0, absErr: 1e-30)
decl_zero_tight(x: f64[-0.5..=0.5]) -> f64 =
    ((x + 0.5) * x - 0.25) * x + 1.0;

// Secret-dependent control flow around `@approx`.
secret_if(s: bool with secret(), x: f64[0.0..=1.0]) -> f64 =
    if s { @approx(relErr: 1e-4) (x * x) } else { x };
secret_match(s: int with secret(), x: f64[0.0..=1.0]) -> f64 =
    match s { 1 -> @approx(relErr: 1e-4) (x * x), _ -> x };
inner_cs(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-4) ((x * x) with cryptosafe());
stacked_cs(x: f64[0.0..=1.0]) -> f64 = @approx(relErr: 1e-4) @cryptosafe { x * x };

// Aliased Fixed/Quant target conflicts and tighter declared `#approx(...)` return precision.
@approx(absErr: 1e-3, prefer: #f16)
alias_fixed_bad(x: f64[0.0..=1.0]) -> AudioSample = x * x;
@approx(absErr: 1e-3, prefer: #fixed)
alias_quant_bad(x: f32[0.0..=1.0]) -> WeightInt8 = x * x;
@approx(relErr: 1e-3)
ret_tighter_bad(x: f64[0.0..=1.0]) -> f64 with precision(#approx(relErr: 1e-6)) = x * x;
@approx(relErr: 1e-6)
ret_looser_ok(x: f64[1.0..=2.0]) -> f64 with precision(#approx(relErr: 1e-3)) = x * x;
@approx(relErr: 1e-6)
singularity_zero(x: f64[0.0..=1.0]) -> f64 = x * x;

// Duplicate stacked `@approx` annotations and extreme decimal exponents / signed fractions.
@approx(relErr: 1e-4)
@approx(relErr: 1e-3)
stacked_dup(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 0e3000)
zero_big_exp(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: 1e-3000)
tiny_exp(x: f64[0.0..=1.0]) -> f64 = x * x;
@approx(relErr: (-1.0) / 1000.0)
neg_div(x: f64[0.0..=1.0]) -> f64 = x * x;
"#;

#[test]
fn soundness_expr_budgets_aliases_secret_ctrl_and_precision_subtyping() -> TestRes {
    let c = run(SOUNDNESS_SRC, ApproxConfig::default());
    let pairs = diag_pairs(&c.report, SOUNDNESS_SRC);
    for (owner, want_ok, want_budget) in
        [("biquad_step", true, true), ("ret_looser_ok", true, true)]
    {
        let s = c
            .report
            .sites
            .iter()
            .find(|s| s.owner == owner)
            .ok_or_else(|| format!("missing site `{owner}`"))?;
        assert_eq!(s.accepted, want_ok, "{owner}: {pairs:?}");
        if want_budget {
            assert!(
                matches!(s.budget, BudgetVerdict::Verified { .. }),
                "{owner}: {:?}",
                s.budget
            );
        }
    }
    for (code, owner) in [
        (E_APPROX_BUDGET_EXCEEDED, "expr_tight"),
        (E_APPROX_BUDGET_EXCEEDED, "decl_speed_tight"),
        (E_APPROX_BUDGET_EXCEEDED, "decl_zero_tight"),
        (E_APPROX_SECRET_DEPENDENT, "secret_if"),
        (E_APPROX_SECRET_DEPENDENT, "secret_match"),
        (E_APPROX_CRYPTOSAFE, "inner_cs"),
        (E_APPROX_CRYPTOSAFE, "stacked_cs"),
        (E_APPROX_TARGET_CONFLICT, "alias_fixed_bad"),
        (E_APPROX_TARGET_CONFLICT, "alias_quant_bad"),
        (E_APPROX_STRICT_CONFLICT, "ret_tighter_bad"),
        (
            zed_check::error_bounds::E_APPROX_SINGULARITY,
            "singularity_zero",
        ),
        (E_APPROX_DUPLICATE_PARAM, "stacked_dup"),
        (E_APPROX_ZERO_TOLERANCE, "zero_big_exp"),
        (E_APPROX_BELOW_ROUNDOFF, "tiny_exp"),
        (E_APPROX_NEGATIVE_TOLERANCE, "neg_div"),
    ] {
        assert!(
            pairs.contains(&(code.to_owned(), owner.to_owned())),
            "missing {code} on `{owner}`: {pairs:?}"
        );
        assert_eq!(site_accepted(&c.report, owner), Some(false), "{owner}");
    }
    Ok(())
}

const BREADTH_SRC: &str = r#"
// Exercise expression-level lowering: all 7 math builtins, unary neg, div, f16/bf16/int bounds.
@approx(absErr: 1e-4, prefer: #speed)
decl_speed_ok(x: f64[1.0..=2.0]) -> f64 = x + 1.0;
sigmoid_expr(x: f32[-2.0..=2.0]) -> f32 =
    @approx(relErr: 1e-3, prefer: #fast) (1.0f32 / (1.0f32 + exp(-x)));
all_builtins(x: f64[1.0..=2.0], y: f64[1.0..=2.0]) -> f64 =
    @approx(absErr: 1e-6) (abs(x) + sqrt(y) + log(y) + sin(x) + cos(x) + fma(x, y, 1.0));
f16_expr(x: f16[1.0..=2.0]) -> f16 = @approx(absErr: 1e-2) (x + 0.5f16);
bf16_expr(x: bf16[1.0..=2.0]) -> bf16 = @approx(absErr: 1e-1) (x + 1.0bf16);
int_bound_expr(n: int[1..=4], x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-6) (x + n);
exact_carrier(n: int[1..=4]) -> int = @approx(absErr: 1e-2) (n + 1);
fixed_overflow_expr(x: f32[-1.0..=1.0]) -> f32 =
    @approx(absErr: 1e-30, prefer: #fixed) (x * x + 1.0f32);

// Unbounded / non-lowerable expression forms exercising all fallback paths.
unb_f64_expr(x: f64) -> f64 = @approx(absErr: 1e-4) (x + 1.0);
unb_int_expr(n: int, x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) (x + n);
unb_other_expr(s: Utf8String, x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) (x + s);
user_hlp(x: f64) -> f64 = x + 1.0;
call_user_expr(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) user_hlp(x);
call_unk_expr(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) bogusMathFn(x);
call_indirect_expr(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) ((v -> v)(x));
call_arity_fma(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) fma(x, x);
call_arity_sin(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) sin(x, x);
call_pun_expr(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) sin(x:);
local_ref_expr(x: f64[1.0..=2.0]) -> f64 {
    local t = x + 1.0;
    @approx(absErr: 1e-4) (t * 2.0)
}
non_arith_expr(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) (x + (x == 1.0));
not_expr(x: f64[1.0..=2.0], b: bool) -> f64 = @approx(absErr: 1e-4) (x + (!b));
big_const_expr(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) (x + 1e400);
union_ret(x: f64[1.0..=2.0], ok: bool) -> f64 | #err =
    @approx(absErr: 1e-4) (if ok { x + 1.0 } else { #err });
reuse_param(x: f64[1.0..=2.0]) -> f64 = @approx(absErr: 1e-4) (x);

// Strategy, prefer, return-facet, default-param, match-guard, block/loop, and top-push paths.
tf32_bad64(a: [f64], b: [f64]) -> [f64] = @approx(relErr: 1e-3, strategy: #tf32) a.matmul(b);
strassen_ok(a: [f64], b: [f64]) -> [f64] = @approx(relErr: 1e-4, strategy: #strassen) a.matmul(b);
strassen_int_bad(a: [int], b: [int]) -> [int] = @approx(relErr: 1e-4, strategy: #strassen) a.matmul(b);
other_call_strat(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-4, strategy: #auto) user_hlp(x);
poly_ok(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-4, strategy: #poly) sin(x);
pwl_ok(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-4, strategy: #pwl) exp(x);
schr_ok(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-1, strategy: #schraudolph) exp(x);
prefer_both_ok(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-6, absErr: 1e-6, prefer: #bf16) (x + 1.0);
with_other_facet(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-4) (x with taint(#clean));
@approx(relErr: 1e-4)
ret_exact_bad(x: f64[1.0..=2.0]) -> f64 with precision(#exact) = x + 1.0;
@approx(absErr: 1e-3)
ret_abs_tight_bad(x: f64[1.0..=2.0]) -> f64 with precision(#approx(absErr: 1e-6)) = x + 1.0;
@approx(relErr: 1e-4)
ret_quant_ok(x: f64[1.0..=2.0]) -> f64 with precision(#quantized) with units("m") = x + 1.0;
@approx(relErr: 1e-4)
ret_other_call(x: f64[1.0..=2.0]) -> f64 with precision(other(1)) = x + 1.0;
@approx(relErr: 1e-4)
ret_num_prec(x: f64[1.0..=2.0]) -> f64 with precision(1) = x + 1.0;
@approx(relErr: 1e-4)
ret_approx_badarg(x: f64[1.0..=2.0]) -> f64 with precision(#approx(relErr:, absErr: k, extra: 1.0)) = x + 1.0;
@approx(relErr: 1e-4)
ret_empty_prec(x: f64[1.0..=2.0]) -> f64 with precision() = x + 1.0;
def_arg_fn(x: f64[1.0..=2.0] = 1.0) -> f64 = @approx(absErr: 1e-4) (x + 1.0);
match_guard_fn(x: f64[1.0..=2.0], k: int) -> f64 =
    match k { n where n > 0 -> @approx(absErr: 1e-4) (x + 1.0), _ -> x };
block_strategy(x: f64[1.0..=2.0]) -> f64 =
    @approx(relErr: 1e-4, strategy: #newton) { local a = 1.0; a / x };
loop_strategy(x: f64[1.0..=2.0]) -> f64 =
    @approx(relErr: 1e-4, strategy: #auto) { loop { break; }; x + 1.0 };
@approx(absErr: 1e-3, prefer: #i8)
fixed_quant_pref(x: f64[0.0..=1.0]) -> Fixed(intBits: 4, fracBits: 12) = x * x;
out_buf[0] <- 1.0;
"#;

#[test]
fn coverage_all_vocab_builtins_carriers_and_budget_paths() -> TestRes {
    // 1. Exhaustively exercise closed `prefer:` and `strategy:` vocabularies.
    for (atom, expected, bits) in [
        ("fixed", ApproxPreferHint::Fixed, None),
        ("f32", ApproxPreferHint::F32, Some(24)),
        ("f16", ApproxPreferHint::F16, Some(11)),
        ("bf16", ApproxPreferHint::Bf16, Some(8)),
        ("fp8", ApproxPreferHint::Fp8, Some(4)),
        ("i8", ApproxPreferHint::I8, Some(7)),
        ("i4", ApproxPreferHint::I4, Some(3)),
        ("t1_58", ApproxPreferHint::T1_58, Some(1)),
        ("speed", ApproxPreferHint::Speed, None),
        ("area", ApproxPreferHint::Area, None),
        ("fast", ApproxPreferHint::Fast, None),
    ] {
        let p = ApproxPreferHint::from_atom(atom).ok_or(atom)?;
        assert_eq!(p, expected);
        assert_eq!(p.format_precision_bits(), bits);
    }
    assert!(ApproxPreferHint::from_atom("bogus").is_none());
    for (atom, expected) in [
        ("auto", ApproxStrategy::Auto),
        ("poly", ApproxStrategy::Poly),
        ("remez", ApproxStrategy::Poly),
        ("lut", ApproxStrategy::Lut),
        ("newton", ApproxStrategy::Newton),
        ("goldschmidt", ApproxStrategy::Newton),
        ("cordic", ApproxStrategy::Cordic),
        ("strassen", ApproxStrategy::Strassen),
        ("quantize", ApproxStrategy::Quantize),
        ("ozaki2", ApproxStrategy::Ozaki2),
        ("tf32", ApproxStrategy::Tf32),
        ("pwl", ApproxStrategy::Pwl),
        ("schraudolph", ApproxStrategy::Schraudolph),
    ] {
        assert_eq!(ApproxStrategy::from_atom(atom), Some(expected));
    }
    assert!(ApproxStrategy::from_atom("bogus").is_none());

    // 2. Run full checker over `BREADTH_SRC` and verify key verdicts.
    let c = run(BREADTH_SRC, ApproxConfig::default());
    let pairs = diag_pairs(&c.report, BREADTH_SRC);
    for ok in [
        "sigmoid_expr",
        "decl_speed_ok",
        "all_builtins",
        "f16_expr",
        "bf16_expr",
        "int_bound_expr",
        "exact_carrier",
        "poly_ok",
        "pwl_ok",
        "schr_ok",
        "prefer_both_ok",
        "ret_quant_ok",
        "def_arg_fn",
        "match_guard_fn",
    ] {
        assert_eq!(site_accepted(&c.report, ok), Some(true), "{ok}: {pairs:?}");
    }
    // Unlowerable forms fail closed under `verify_budgets: true`, and pass strategy/syntax checks under `NO_BUDGET`.
    let c_nb = run(BREADTH_SRC, NO_BUDGET);
    for unv in [
        "strassen_ok",
        "other_call_strat",
        "with_other_facet",
        "block_strategy",
        "loop_strategy",
    ] {
        assert!(
            pairs.contains(&(E_APPROX_UNVERIFIED_BUDGET.to_owned(), unv.to_owned())),
            "missing E_APPROX_UNVERIFIED_BUDGET on `{unv}`: {pairs:?}"
        );
        assert_eq!(site_accepted(&c.report, unv), Some(false), "{unv}");
        assert_eq!(site_accepted(&c_nb.report, unv), Some(true), "{unv}");
    }
    for (code, owner) in [
        (
            zed_check::error_bounds::E_FIXED_OVERFLOW,
            "fixed_overflow_expr",
        ),
        (E_APPROX_UNBOUNDED_INPUT, "unb_f64_expr"),
        (E_APPROX_UNBOUNDED_INPUT, "unb_int_expr"),
        (E_APPROX_UNBOUNDED_INPUT, "unb_other_expr"),
        (E_APPROX_STRATEGY_MISMATCH, "tf32_bad64"),
        (E_APPROX_STRATEGY_MISMATCH, "strassen_int_bad"),
        (E_APPROX_STRICT_CONFLICT, "ret_exact_bad"),
        (E_APPROX_STRICT_CONFLICT, "ret_abs_tight_bad"),
        (E_APPROX_TARGET_CONFLICT, "fixed_quant_pref"),
    ] {
        assert!(
            pairs.contains(&(code.to_owned(), owner.to_owned())),
            "missing {code} on `{owner}`: {pairs:?}"
        );
    }
    Ok(())
}
